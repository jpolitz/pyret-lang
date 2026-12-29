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
  | empty (aid : Nat) {cTy : Ty} :
      ValList adtId elemTy P (.adtCtor adtId 0 [cTy] (some aid) [])
  | link (aid : Nat) {cTy : Ty} {h t : Expr} :
      P h →
      ValList adtId elemTy P t →
      ValList adtId elemTy P (.adtCtor adtId 1 [cTy] (some aid) [h, t])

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

abbrev ClosedTy (nt nk nr : Nat) (t : Ty) : Prop :=
  freeFrom nt nk nr t = true

def substTyListEnv (τs : List Ty) (i : Nat) : Ty :=
  match τs[i]? with
  | some u => u
  | none => .tvar (i - τs.length)

def substTyListExpr (τs : List Ty) (e : Expr) : Expr :=
  substAllExpr (substTyListEnv τs) ColKey.kvar idRowSubst e

mutual
def vcInstTy (τs : List Ty) (tyDepth : Nat) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr k => .singStr k
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar idx =>
    if idx < tyDepth then .tvar idx
    else
      match τs[idx - tyDepth]? with
      | some τ => τ
      | none => .tvar (idx - τs.length)
  | .arrow ps r => .arrow (vcInstTyList τs tyDepth ps) (vcInstTy τs tyDepth r)
  | .meth s fn => .meth (vcInstTy τs tyDepth s) (vcInstTy τs tyDepth fn)
  | .forall_ b => .forall_ (vcInstTy τs (tyDepth + 1) b)
  | .forallKey av b => .forallKey av (vcInstTy τs tyDepth b)
  | .forallRow av b => .forallRow av (vcInstTy τs tyDepth b)
  | .mu b => .mu (vcInstTy τs (tyDepth + 1) b)
  | .tuple ts => .tuple (vcInstTyList τs tyDepth ts)
  | .record fs => .record (vcInstTyFields τs tyDepth fs)
  | .openRec s => .openRec (vcInstSchema τs tyDepth s)
  | .table s => .table (vcInstSchema τs tyDepth s)
  | .row s => .row (vcInstSchema τs tyDepth s)
  | .ref x => .ref (vcInstTy τs tyDepth x)
  | .rawArray x => .rawArray (vcInstTy τs tyDepth x)
  | .data adtId args => .data adtId (vcInstTyVars τs tyDepth args)
  | .refine rId args vas u => .refine rId (vcInstTyVars τs tyDepth args) vas (vcInstTy τs tyDepth u)
  | .union a b => .union (vcInstTy τs tyDepth a) (vcInstTy τs tyDepth b)

def vcInstRowTail (τs : List Ty) (tyDepth : Nat) : RowTail → RowTail
  | .closed => .closed
  | .rvar idx => .rvar idx
  | .slush t => .slush (vcInstTy τs tyDepth t)

def vcInstSchema (τs : List Ty) (tyDepth : Nat) : Schema → Schema
  | .mk entries tl ord =>
    .mk (vcInstKeyFields τs tyDepth entries) (vcInstRowTail τs tyDepth tl) ord

def vcInstKeyFields (τs : List Ty) (tyDepth : Nat) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (k, t) :: rest => (k, vcInstTy τs tyDepth t) :: vcInstKeyFields τs tyDepth rest

def vcInstTyList (τs : List Ty) (tyDepth : Nat) : List Ty → List Ty
  | [] => []
  | t :: rest => vcInstTy τs tyDepth t :: vcInstTyList τs tyDepth rest

def vcInstTyFields (τs : List Ty) (tyDepth : Nat) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: rest => (k, vcInstTy τs tyDepth t) :: vcInstTyFields τs tyDepth rest

def vcInstTyVars (τs : List Ty) (tyDepth : Nat) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: rest => (v, vcInstTy τs tyDepth t) :: vcInstTyVars τs tyDepth rest
end

def vcInstPolyArg (τs : List Ty) (tyDepth : Nat) : PolyArg → PolyArg
  | .ty t => .ty (vcInstTy τs tyDepth t)
  | .key k => .key k
  | .row s => .row (vcInstSchema τs tyDepth s)

def vcInstPolyArgs (τs : List Ty) (tyDepth : Nat) : List PolyArg → List PolyArg
  | [] => []
  | a :: rest => vcInstPolyArg τs tyDepth a :: vcInstPolyArgs τs tyDepth rest

def vcInstFieldInsts (τs : List Ty) (tyDepth : Nat) : List FieldPolyInst → List FieldPolyInst
  | [] => []
  | (nm, pas, ps) :: rest =>
    (nm, vcInstPolyArgs τs tyDepth pas, vcInstTyList τs tyDepth ps) :: vcInstFieldInsts τs tyDepth rest

def vcInstRecSig (τs : List Ty) (tyDepth : Nat) : RecSig → RecSig
  | (pbs, ps, rt) =>
    let innerTyD := tyDepth + (countPolyBinders pbs).1
    (pbs, vcInstTyList τs innerTyD ps, vcInstTy τs innerTyD rt)

def vcInstRecSigs (τs : List Ty) (tyDepth : Nat) : List RecSig → List RecSig
  | [] => []
  | s :: rest => vcInstRecSig τs tyDepth s :: vcInstRecSigs τs tyDepth rest

mutual
def vcInstExpr (τs : List Ty) (tyDepth : Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (vcInstTyList τs tyDepth ps) (vcInstExpr τs tyDepth body)
  | .recLam sigs bodies idx pArgs =>
    .recLam (vcInstRecSigs τs tyDepth sigs) (vcInstRecBodies τs tyDepth sigs bodies) idx
      (vcInstPolyArgs τs tyDepth pArgs)
  | .letrec sigs bodies body =>
    .letrec (vcInstRecSigs τs tyDepth sigs) (vcInstRecBodies τs tyDepth sigs bodies)
      (vcInstExpr τs tyDepth body)
  | .methVal selfTy fnBody =>
    .methVal (vcInstTy τs tyDepth selfTy) (vcInstExpr τs tyDepth fnBody)
  | .tyLam body => .tyLam (vcInstExpr τs (tyDepth + 1) body)
  | .tyApp x t => .tyApp (vcInstExpr τs tyDepth x) (vcInstTy τs tyDepth t)
  | .keyLam av body => .keyLam av (vcInstExpr τs tyDepth body)
  | .keyApp x k => .keyApp (vcInstExpr τs tyDepth x) k
  | .rowLam av body => .rowLam av (vcInstExpr τs tyDepth body)
  | .rowApp x s => .rowApp (vcInstExpr τs tyDepth x) (vcInstSchema τs tyDepth s)
  | .fold t x => .fold (vcInstTy τs tyDepth t) (vcInstExpr τs tyDepth x)
  | .unfold x => .unfold (vcInstExpr τs tyDepth x)
  | .tuple al es => .tuple al (vcInstExprList τs tyDepth es)
  | .tupleGet x idx => .tupleGet (vcInstExpr τs tyDepth x) idx
  | .record al fs => .record al (vcInstExprFields τs tyDepth fs)
  | .recExtend base updates =>
    .recExtend (vcInstExpr τs tyDepth base) (vcInstExprFields τs tyDepth updates)
  | .instFields x insts =>
    .instFields (vcInstExpr τs tyDepth x) (vcInstFieldInsts τs tyDepth insts)
  | .getField x k => .getField (vcInstExpr τs tyDepth x) k
  | .getFieldDirect x k => .getFieldDirect (vcInstExpr τs tyDepth x) k
  | .rowLit al fs => .rowLit al (vcInstExprFields τs tyDepth fs)
  | .rowLit1 a b => .rowLit1 (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth b)
  | .rowGet a b => .rowGet (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth b)
  | .rowHas a b => .rowHas (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth b)
  | .rowColCount a => .rowColCount (vcInstExpr τs tyDepth a)
  | .rowColNameN a b => .rowColNameN (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth b)
  | .tableLit al cs ts rows =>
    .tableLit al cs (vcInstTyList τs tyDepth ts) (vcInstExprRows τs tyDepth rows)
  | .tableEmpty1 c vt => .tableEmpty1 (vcInstExpr τs tyDepth c) (vcInstTy τs tyDepth vt)
  | .tableEmptyFromRow r => .tableEmptyFromRow (vcInstExpr τs tyDepth r)
  | .tableLen t => .tableLen (vcInstExpr τs tyDepth t)
  | .tableColCount t => .tableColCount (vcInstExpr τs tyDepth t)
  | .tableColNameN t i => .tableColNameN (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth i)
  | .tableRowN t i => .tableRowN (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth i)
  | .tableCell t i c =>
    .tableCell (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth i) (vcInstExpr τs tyDepth c)
  | .tableCellIndex t i j =>
    .tableCellIndex (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth i) (vcInstExpr τs tyDepth j)
  | .tableRow t as_ => .tableRow (vcInstExpr τs tyDepth t) (vcInstExprList τs tyDepth as_)
  | .tableEmpty t => .tableEmpty (vcInstExpr τs tyDepth t)
  | .tableAddRow t r => .tableAddRow (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth r)
  | .tableStack t1 t2 => .tableStack (vcInstExpr τs tyDepth t1) (vcInstExpr τs tyDepth t2)
  | .tableHConcat t1 t2 => .tableHConcat (vcInstExpr τs tyDepth t1) (vcInstExpr τs tyDepth t2)
  | .tableReplaceCol t c vt =>
    .tableReplaceCol (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth c) (vcInstExpr τs tyDepth vt)
  | .tableDrop t c => .tableDrop (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth c)
  | .tableRename t o n =>
    .tableRename (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth o) (vcInstExpr τs tyDepth n)
  | .tableSelect t cs => .tableSelect (vcInstExpr τs tyDepth t) (vcInstExprList τs tyDepth cs)
  | .refVal loc => .refVal loc
  | .allocRef t x => .allocRef (vcInstTy τs tyDepth t) (vcInstExpr τs tyDepth x)
  | .allocUninit t => .allocUninit (vcInstTy τs tyDepth t)
  | .deref x => .deref (vcInstExpr τs tyDepth x)
  | .setRef r v => .setRef (vcInstExpr τs tyDepth r) (vcInstExpr τs tyDepth v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit t es => .rawArrayLit (vcInstTy τs tyDepth t) (vcInstExprList τs tyDepth es)
  | .rawArrayOf t i c =>
    .rawArrayOf (vcInstTy τs tyDepth t) (vcInstExpr τs tyDepth i) (vcInstExpr τs tyDepth c)
  | .rawArrayGet a i => .rawArrayGet (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth i)
  | .rawArraySet a i v =>
    .rawArraySet (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth i) (vcInstExpr τs tyDepth v)
  | .rawArrayLen a => .rawArrayLen (vcInstExpr τs tyDepth a)
  | .adtCtor adtId varIdx ts al args =>
    .adtCtor adtId varIdx (vcInstTyList τs tyDepth ts) al (vcInstExprList τs tyDepth args)
  | .cases_ adtId ts rt scrut brs elseBr =>
    .cases_ adtId (vcInstTyList τs tyDepth ts) (vcInstTy τs tyDepth rt)
      (vcInstExpr τs tyDepth scrut) (vcInstExprBranches τs tyDepth brs) (vcInstExprOpt τs tyDepth elseBr)
  | .isAdt adtId x => .isAdt adtId (vcInstExpr τs tyDepth x)
  | .isVariant adtId varIdx x => .isVariant adtId varIdx (vcInstExpr τs tyDepth x)
  | .asTag tag s eb => .asTag tag (vcInstExpr τs tyDepth s) (vcInstExpr τs tyDepth eb)
  | .app fn args => .app (vcInstExpr τs tyDepth fn) (vcInstExprList τs tyDepth args)
  | .primApp p args => .primApp p (vcInstExprList τs tyDepth args)
  | .eqStep s r m args => .eqStep s r m (vcInstExprList τs tyDepth args)
  | .let_ t val body => .let_ (vcInstTy τs tyDepth t) (vcInstExpr τs tyDepth val) (vcInstExpr τs tyDepth body)
  | .if_ c t eb => .if_ (vcInstExpr τs tyDepth c) (vcInstExpr τs tyDepth t) (vcInstExpr τs tyDepth eb)
  | .seq a b => .seq (vcInstExpr τs tyDepth a) (vcInstExpr τs tyDepth b)
  | .sub x t => .sub (vcInstExpr τs tyDepth x) (vcInstTy τs tyDepth t)
  | .tryCatch b h => .tryCatch (vcInstExpr τs tyDepth b) (vcInstExpr τs tyDepth h)
  | .raise x => .raise (vcInstExpr τs tyDepth x)
  | .refineCast t lbl val cond =>
    .refineCast (vcInstTy τs tyDepth t) lbl (vcInstExpr τs tyDepth val) (vcInstExpr τs tyDepth cond)
  | .refineCheck t lbl val cond =>
    .refineCheck (vcInstTy τs tyDepth t) lbl (vcInstExpr τs tyDepth val) (vcInstExpr τs tyDepth cond)

def vcInstExprList (τs : List Ty) (tyDepth : Nat) : List Expr → List Expr
  | [] => []
  | x :: xs => vcInstExpr τs tyDepth x :: vcInstExprList τs tyDepth xs

def vcInstExprFields (τs : List Ty) (tyDepth : Nat) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, x) :: xs => (k, vcInstExpr τs tyDepth x) :: vcInstExprFields τs tyDepth xs

def vcInstExprRows (τs : List Ty) (tyDepth : Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => vcInstExprList τs tyDepth r :: vcInstExprRows τs tyDepth rs

def vcInstExprBranches (τs : List Ty) (tyDepth : Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vi, b) :: bs => (vi, vcInstExpr τs tyDepth b) :: vcInstExprBranches τs tyDepth bs

def vcInstExprOpt (τs : List Ty) (tyDepth : Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (vcInstExpr τs tyDepth e)

def vcInstRecBodies (τs : List Ty) (tyDepth : Nat) : List RecSig → List Expr → List Expr
  | _, [] => []
  | [], b :: bs => vcInstExpr τs tyDepth b :: vcInstRecBodies τs tyDepth [] bs
  | (pbs, _, _) :: ss, b :: bs =>
    vcInstExpr τs (tyDepth + (countPolyBinders pbs).1) b :: vcInstRecBodies τs tyDepth ss bs
end

private def VcInstSubstMatch
    (τs : List Ty) (tyDepth : Nat)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Prop :=
  (∀ idx, σT idx =
    if idx < tyDepth then .tvar idx
    else match τs[idx - tyDepth]? with | some τ => τ | none => .tvar (idx - τs.length)) ∧
  (∀ i, σK i = .kvar i) ∧
  (∀ i, σR i = idRowSubst i)

private theorem vcInstSubstMatch_zero (τs : List Ty) :
    VcInstSubstMatch τs 0 (substTyListEnv τs) ColKey.kvar idRowSubst := by
  refine ⟨fun idx => ?_, fun _ => rfl, fun _ => rfl⟩
  simp [substTyListEnv]

private theorem vcInstSubstMatch_lift_ty {τs : List Ty} {tyDepth : Nat}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    VcInstSubstMatch τs (tyDepth + 1) (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) := by
  rcases hm with ⟨hT, hK, hR⟩
  refine ⟨fun idx => ?_, hK, fun i => ?_⟩
  · cases idx with
    | zero =>
      simp [liftTySubstAll]
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      simp only [liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, hT j]
      by_cases hj : j < tyDepth
      · have hj1 : j + 1 < tyDepth + 1 := by omega
        simp [hj, hj1, shiftAll, renameAll]
      · have hj1 : ¬ (j + 1 < tyDepth + 1) := by omega
        have hsub : (j + 1) - (tyDepth + 1) = j - tyDepth := by omega
        simp only [hj, hj1, ↓reduceIte, hsub]
        cases hget : τs[j - tyDepth]? with
        | some τ =>
          have hmem : τ ∈ τs := List.mem_of_getElem? hget
          exact renameAll_closed (hClosed τ hmem) _ _ _
        | none =>
          have hge : τs.length ≤ j - tyDepth := List.getElem?_eq_none_iff.mp hget
          have hge2 : τs.length ≤ j := by omega
          simp only [shiftAll, renameAll]
          exact congrArg Ty.tvar (by omega)
  · simp [liftRowSubstAll, hR, idRowSubst, shiftSchemaAll, renameAllSchema,
      renameAllKeyFields, renameAllRowTail]

private theorem vcInstSubstMatch_lift_key {τs : List Ty} {tyDepth : Nat}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    VcInstSubstMatch τs tyDepth (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) := by
  rcases hm with ⟨hT, hK, hR⟩
  refine ⟨fun idx => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hT idx]
    split
    · rfl
    · cases hget : τs[idx - tyDepth]? with
      | some τ => exact renameAll_closed (hClosed τ (List.mem_of_getElem? hget)) _ _ _
      | none => rfl
  · cases i with
    | zero => rfl
    | succ j => simp [liftKeySubstAll, hK, shiftKey, renameColKey]
  · simp [liftRowSubstAll, hR, idRowSubst, shiftSchemaAll, renameAllSchema,
      renameAllKeyFields, renameAllRowTail]

private theorem vcInstSubstMatch_lift_row {τs : List Ty} {tyDepth : Nat}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    VcInstSubstMatch τs tyDepth (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) := by
  rcases hm with ⟨hT, hK, hR⟩
  refine ⟨fun idx => ?_, hK, fun i => ?_⟩
  · simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hT idx]
    split
    · rfl
    · cases hget : τs[idx - tyDepth]? with
      | some τ => exact renameAll_closed (hClosed τ (List.mem_of_getElem? hget)) _ _ _
      | none => rfl
  · cases i with
    | zero => rfl
    | succ j =>
      simp [liftRowSubstAll, hR, idRowSubst, shiftSchemaAll, renameAllSchema,
        renameAllKeyFields, renameAllRowTail]

private theorem vcInstSubstMatch_lift_pbs {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ (pbs : List PolyBinder) {tyDepth : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      VcInstSubstMatch τs (tyDepth + (countPolyBinders pbs).1)
        (liftAllSubstBinders σT σK σR pbs).1
        (liftAllSubstBinders σT σK σR pbs).2.1
        (liftAllSubstBinders σT σK σR pbs).2.2
  | [], _, _, _, _, hm => by
    simpa [liftAllSubstBinders, countPolyBinders] using hm
  | .ty :: bs, tyDepth, σT, σK, σR, hm => by
    have ih := vcInstSubstMatch_lift_pbs hClosed bs (vcInstSubstMatch_lift_ty hClosed hm)
    have hcnt : (countPolyBinders (.ty :: bs)).1 = (countPolyBinders bs).1 + 1 := by
      simp [countPolyBinders]
    have heq : tyDepth + 1 + (countPolyBinders bs).1 = tyDepth + (countPolyBinders (.ty :: bs)).1 := by
      omega
    dsimp only [liftAllSubstBinders]
    rwa [← heq]
  | .key av :: bs, tyDepth, σT, σK, σR, hm => by
    have ih := vcInstSubstMatch_lift_pbs hClosed bs (vcInstSubstMatch_lift_key hClosed hm)
    have hcnt : (countPolyBinders (.key av :: bs)).1 = (countPolyBinders bs).1 := by
      simp [countPolyBinders]
    dsimp only [liftAllSubstBinders]
    rwa [hcnt]
  | .row av :: bs, tyDepth, σT, σK, σR, hm => by
    have ih := vcInstSubstMatch_lift_pbs hClosed bs (vcInstSubstMatch_lift_row hClosed hm)
    have hcnt : (countPolyBinders (.row av :: bs)).1 = (countPolyBinders bs).1 := by
      simp [countPolyBinders]
    dsimp only [liftAllSubstBinders]
    rwa [hcnt]

private theorem substColKey_of_id {σK : Nat → ColKey} (hK : ∀ i, σK i = .kvar i) :
    ∀ k, substColKey σK k = k
  | .lit _ => rfl
  | .kvar i => hK i

private theorem substColKeyList_of_id {σK : Nat → ColKey} (hK : ∀ i, σK i = .kvar i) :
    ∀ ks, substColKeyList σK ks = ks
  | [] => rfl
  | k :: ks => by simp [substColKeyList, substColKey_of_id hK k, substColKeyList_of_id hK ks]

private theorem substPolyBinders_of_id :
    ∀ (pbs : List PolyBinder) {σK : Nat → ColKey},
      (∀ i, σK i = .kvar i) → substPolyBinders σK pbs = pbs
  | [], _, _ => rfl
  | .ty :: bs, _, hK => congrArg (PolyBinder.ty :: ·) (substPolyBinders_of_id bs hK)
  | .key av :: bs, σK, hK => by
    have hK1 : ∀ i, liftKeySubstAll 1 σK i = .kvar i := by
      intro i; cases i <;> simp [liftKeySubstAll, hK, shiftKey, renameColKey]
    simp [substPolyBinders, substColKeyList_of_id hK av, substPolyBinders_of_id bs hK1]
  | .row av :: bs, _, hK => by
    simp [substPolyBinders, substColKeyList_of_id hK av, substPolyBinders_of_id bs hK]

mutual
private theorem vcInstTy_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (t : Ty), vcInstTy τs tyDepth t = substAll σT σK σR t
  | _, _, _, _, _, .num | _, _, _, _, _, .str | _, _, _, _, _, .bool
  | _, _, _, _, _, .nothing | _, _, _, _, _, .top | _, _, _, _, _, .bot => rfl
  | _, _, _, _, hm, .singStr k => by
    simp [vcInstTy, substAll, substColKey_of_id hm.2.1 k]
  | _, _, _, _, hm, .tvar idx => by
    simp [vcInstTy, substAll, hm.1 idx]
  | _, _, _, _, hm, .arrow ps r => by
    simp [vcInstTy, substAll, vcInstTyList_eq_substAll_aux hClosed hm ps,
      vcInstTy_eq_substAll_aux hClosed hm r]
  | _, _, _, _, hm, .meth s fn => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed hm s,
      vcInstTy_eq_substAll_aux hClosed hm fn]
  | _, _, _, _, hm, .forall_ b => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed (vcInstSubstMatch_lift_ty hClosed hm) b]
  | _, _, _, _, hm, .forallKey av b => by
    simp [vcInstTy, substAll, substColKeyList_of_id hm.2.1 av,
      vcInstTy_eq_substAll_aux hClosed (vcInstSubstMatch_lift_key hClosed hm) b]
  | _, _, _, _, hm, .forallRow av b => by
    simp [vcInstTy, substAll, substColKeyList_of_id hm.2.1 av,
      vcInstTy_eq_substAll_aux hClosed (vcInstSubstMatch_lift_row hClosed hm) b]
  | _, _, _, _, hm, .mu b => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed (vcInstSubstMatch_lift_ty hClosed hm) b]
  | _, _, _, _, hm, .tuple ts => by
    simp [vcInstTy, substAll, vcInstTyList_eq_substAll_aux hClosed hm ts]
  | _, _, _, _, hm, .record fs => by
    simp [vcInstTy, substAll, vcInstTyFields_eq_substAll_aux hClosed hm fs]
  | _, _, _, _, hm, .openRec s => by
    simp [vcInstTy, substAll, vcInstSchema_eq_substAll_aux hClosed hm s]
  | _, _, _, _, hm, .table s => by
    simp [vcInstTy, substAll, vcInstSchema_eq_substAll_aux hClosed hm s]
  | _, _, _, _, hm, .row s => by
    simp [vcInstTy, substAll, vcInstSchema_eq_substAll_aux hClosed hm s]
  | _, _, _, _, hm, .ref x => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed hm x]
  | _, _, _, _, hm, .rawArray x => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed hm x]
  | _, _, _, _, hm, .data adtId args => by
    simp [vcInstTy, substAll, vcInstTyVars_eq_substAll_aux hClosed hm args]
  | _, _, _, _, hm, .refine rId args vas u => by
    simp [vcInstTy, substAll, vcInstTyVars_eq_substAll_aux hClosed hm args,
      vcInstTy_eq_substAll_aux hClosed hm u]
  | _, _, _, _, hm, .union a b => by
    simp [vcInstTy, substAll, vcInstTy_eq_substAll_aux hClosed hm a,
      vcInstTy_eq_substAll_aux hClosed hm b]

private theorem vcInstSchema_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (s : Schema), vcInstSchema τs tyDepth s = substAllSchema σT σK σR s
  | _, _, _, _, hm, .mk es .closed ord => by
    simp [vcInstSchema, vcInstRowTail, substAllSchema, vcInstKeyFields_eq_substAll_aux hClosed hm es]
  | _, _, _, _, hm, .mk es (.slush t) ord => by
    simp [vcInstSchema, vcInstRowTail, substAllSchema,
      vcInstKeyFields_eq_substAll_aux hClosed hm es, vcInstTy_eq_substAll_aux hClosed hm t]
  | _, _, _, _, hm, .mk es (.rvar i) ord => by
    simp [vcInstSchema, vcInstRowTail, substAllSchema, hm.2.2 i, idRowSubst,
      vcInstKeyFields_eq_substAll_aux hClosed hm es]

private theorem vcInstKeyFields_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (es : List (ColKey × Ty)), vcInstKeyFields τs tyDepth es = substAllKeyFields σT σK σR es
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, (k, t) :: rest => by
    simp [vcInstKeyFields, substAllKeyFields, substColKey_of_id hm.2.1 k,
      vcInstTy_eq_substAll_aux hClosed hm t, vcInstKeyFields_eq_substAll_aux hClosed hm rest]

private theorem vcInstTyList_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (ts : List Ty), vcInstTyList τs tyDepth ts = substAllList σT σK σR ts
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, t :: rest => by
    simp [vcInstTyList, substAllList, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstTyList_eq_substAll_aux hClosed hm rest]

private theorem vcInstTyFields_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (fs : List (PString × Ty)), vcInstTyFields τs tyDepth fs = substAllFields σT σK σR fs
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, (_, t) :: rest => by
    simp [vcInstTyFields, substAllFields, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstTyFields_eq_substAll_aux hClosed hm rest]

private theorem vcInstTyVars_eq_substAll_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (vs : List (Variance × Ty)), vcInstTyVars τs tyDepth vs = substAllVarList σT σK σR vs
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, (_, t) :: rest => by
    simp [vcInstTyVars, substAllVarList, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstTyVars_eq_substAll_aux hClosed hm rest]
end

theorem vcInstTy_eq_substTyList {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) (t : Ty) :
    vcInstTy τs 0 t = substTyList τs t :=
  vcInstTy_eq_substAll_aux hClosed (vcInstSubstMatch_zero τs) t

private theorem vcInstPolyArgs_eq_substPolyArgs {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    ∀ (pas : List PolyArg), vcInstPolyArgs τs tyDepth pas = substPolyArgs σT σK σR pas
  | [] => rfl
  | .ty t :: rest => by
    simp [vcInstPolyArgs, vcInstPolyArg, substPolyArgs,
      vcInstTy_eq_substAll_aux hClosed hm t, vcInstPolyArgs_eq_substPolyArgs hClosed hm rest]
  | .key k :: rest => by
    simp [vcInstPolyArgs, vcInstPolyArg, substPolyArgs,
      substColKey_of_id hm.2.1 k, vcInstPolyArgs_eq_substPolyArgs hClosed hm rest]
  | .row s :: rest => by
    simp [vcInstPolyArgs, vcInstPolyArg, substPolyArgs,
      vcInstSchema_eq_substAll_aux hClosed hm s, vcInstPolyArgs_eq_substPolyArgs hClosed hm rest]

private theorem vcInstFieldInsts_eq_substFieldInsts {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    ∀ (is_ : List FieldPolyInst), vcInstFieldInsts τs tyDepth is_ = substFieldInsts σT σK σR is_
  | [] => rfl
  | (_, pas, ps) :: rest => by
    simp [vcInstFieldInsts, substFieldInsts,
      vcInstPolyArgs_eq_substPolyArgs hClosed hm pas,
      vcInstTyList_eq_substAll_aux hClosed hm ps,
      vcInstFieldInsts_eq_substFieldInsts hClosed hm rest]

private theorem vcInstRecSigs_eq_substAllSig {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ)
    {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hm : VcInstSubstMatch τs tyDepth σT σK σR) :
    ∀ (sigs : List RecSig), vcInstRecSigs τs tyDepth sigs = substAllSig σT σK σR sigs
  | [] => rfl
  | (pbs, ps, rt) :: rest => by
    have hm' := vcInstSubstMatch_lift_pbs hClosed pbs hm
    rcases hlift : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlift] at hm'
    simp [vcInstRecSigs, vcInstRecSig, substAllSig, hlift,
      substPolyBinders_of_id pbs hm.2.1,
      vcInstTyList_eq_substAll_aux hClosed hm' ps,
      vcInstTy_eq_substAll_aux hClosed hm' rt,
      vcInstRecSigs_eq_substAllSig hClosed hm rest]

mutual
private theorem vcInstExpr_eq_substAllExpr_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (e : Expr), vcInstExpr τs tyDepth e = substAllExpr σT σK σR e
  | _, _, _, _, _, .bvar _ | _, _, _, _, _, .gvar _ | _, _, _, _, _, .lit _
  | _, _, _, _, _, .refVal _ | _, _, _, _, _, .arrVal _ => rfl
  | _, _, _, _, hm, .lam ps body => by
    simp [vcInstExpr, substAllExpr, vcInstTyList_eq_substAll_aux hClosed hm ps,
      vcInstExpr_eq_substAllExpr_aux hClosed hm body]
  | _, _, _, _, hm, .recLam sigs bodies idx pArgs => by
    simp [vcInstExpr, substAllExpr, vcInstRecSigs_eq_substAllSig hClosed hm sigs,
      vcInstRecBodies_eq_substAllBodies_aux hClosed hm sigs bodies,
      vcInstPolyArgs_eq_substPolyArgs hClosed hm pArgs]
  | _, _, _, _, hm, .letrec sigs bodies body => by
    simp [vcInstExpr, substAllExpr, vcInstRecSigs_eq_substAllSig hClosed hm sigs,
      vcInstRecBodies_eq_substAllBodies_aux hClosed hm sigs bodies,
      vcInstExpr_eq_substAllExpr_aux hClosed hm body]
  | _, _, _, _, hm, .methVal selfTy fnBody => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm selfTy,
      vcInstExpr_eq_substAllExpr_aux hClosed hm fnBody]
  | _, _, _, _, hm, .tyLam body => by
    simp [vcInstExpr, substAllExpr,
      vcInstExpr_eq_substAllExpr_aux hClosed (vcInstSubstMatch_lift_ty hClosed hm) body]
  | _, _, _, _, hm, .tyApp x t => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstTy_eq_substAll_aux hClosed hm t]
  | _, _, _, _, hm, .keyLam av body => by
    simp [vcInstExpr, substAllExpr, substColKeyList_of_id hm.2.1 av,
      vcInstExpr_eq_substAllExpr_aux hClosed (vcInstSubstMatch_lift_key hClosed hm) body]
  | _, _, _, _, hm, .keyApp x k => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      substColKey_of_id hm.2.1 k]
  | _, _, _, _, hm, .rowLam av body => by
    simp [vcInstExpr, substAllExpr, substColKeyList_of_id hm.2.1 av,
      vcInstExpr_eq_substAllExpr_aux hClosed (vcInstSubstMatch_lift_row hClosed hm) body]
  | _, _, _, _, hm, .rowApp x s => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstSchema_eq_substAll_aux hClosed hm s]
  | _, _, _, _, hm, .fold t x => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .unfold x => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .tuple al es => by
    simp [vcInstExpr, substAllExpr, vcInstExprList_eq_substAllExprList_aux hClosed hm es]
  | _, _, _, _, hm, .tupleGet x idx => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .record al fs => by
    simp [vcInstExpr, substAllExpr, vcInstExprFields_eq_substAllExprFields_aux hClosed hm fs]
  | _, _, _, _, hm, .recExtend base updates => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm base,
      vcInstExprFields_eq_substAllExprFields_aux hClosed hm updates]
  | _, _, _, _, hm, .instFields x insts => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstFieldInsts_eq_substFieldInsts hClosed hm insts]
  | _, _, _, _, hm, .getField x k => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .getFieldDirect x k => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .rowLit al fs => by
    simp [vcInstExpr, substAllExpr, vcInstExprFields_eq_substAllExprFields_aux hClosed hm fs]
  | _, _, _, _, hm, .rowLit1 a b => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm b]
  | _, _, _, _, hm, .rowGet a b => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm b]
  | _, _, _, _, hm, .rowHas a b => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm b]
  | _, _, _, _, hm, .rowColCount a => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a]
  | _, _, _, _, hm, .rowColNameN a b => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm b]
  | _, _, _, _, hm, .tableLit al cs ts rows => by
    simp [vcInstExpr, substAllExpr, vcInstTyList_eq_substAll_aux hClosed hm ts,
      vcInstExprRows_eq_substAllExprRows_aux hClosed hm rows]
  | _, _, _, _, hm, .tableEmpty1 c vt => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm c,
      vcInstTy_eq_substAll_aux hClosed hm vt]
  | _, _, _, _, hm, .tableEmptyFromRow r => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm r]
  | _, _, _, _, hm, .tableLen t => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t]
  | _, _, _, _, hm, .tableColCount t => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t]
  | _, _, _, _, hm, .tableColNameN t i => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i]
  | _, _, _, _, hm, .tableRowN t i => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i]
  | _, _, _, _, hm, .tableCell t i c => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i, vcInstExpr_eq_substAllExpr_aux hClosed hm c]
  | _, _, _, _, hm, .tableCellIndex t i j => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i, vcInstExpr_eq_substAllExpr_aux hClosed hm j]
  | _, _, _, _, hm, .tableRow t as_ => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExprList_eq_substAllExprList_aux hClosed hm as_]
  | _, _, _, _, hm, .tableEmpty t => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t]
  | _, _, _, _, hm, .tableAddRow t r => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm r]
  | _, _, _, _, hm, .tableStack t1 t2 => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t1,
      vcInstExpr_eq_substAllExpr_aux hClosed hm t2]
  | _, _, _, _, hm, .tableHConcat t1 t2 => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t1,
      vcInstExpr_eq_substAllExpr_aux hClosed hm t2]
  | _, _, _, _, hm, .tableReplaceCol t c vt => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm c, vcInstExpr_eq_substAllExpr_aux hClosed hm vt]
  | _, _, _, _, hm, .tableDrop t c => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm c]
  | _, _, _, _, hm, .tableRename t o n => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm o, vcInstExpr_eq_substAllExpr_aux hClosed hm n]
  | _, _, _, _, hm, .tableSelect t cs => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm t,
      vcInstExprList_eq_substAllExprList_aux hClosed hm cs]
  | _, _, _, _, hm, .allocRef t x => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .allocUninit t => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t]
  | _, _, _, _, hm, .deref x => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .setRef r v => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm r,
      vcInstExpr_eq_substAllExpr_aux hClosed hm v]
  | _, _, _, _, hm, .rawArrayLit t es => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExprList_eq_substAllExprList_aux hClosed hm es]
  | _, _, _, _, hm, .rawArrayOf t i c => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i, vcInstExpr_eq_substAllExpr_aux hClosed hm c]
  | _, _, _, _, hm, .rawArrayGet a i => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i]
  | _, _, _, _, hm, .rawArraySet a i v => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm i, vcInstExpr_eq_substAllExpr_aux hClosed hm v]
  | _, _, _, _, hm, .rawArrayLen a => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a]
  | _, _, _, _, hm, .adtCtor adtId varIdx ts al args => by
    simp [vcInstExpr, substAllExpr, vcInstTyList_eq_substAll_aux hClosed hm ts,
      vcInstExprList_eq_substAllExprList_aux hClosed hm args]
  | _, _, _, _, hm, .cases_ adtId ts rt scrut brs elseBr => by
    simp [vcInstExpr, substAllExpr, vcInstTyList_eq_substAll_aux hClosed hm ts,
      vcInstTy_eq_substAll_aux hClosed hm rt, vcInstExpr_eq_substAllExpr_aux hClosed hm scrut,
      vcInstExprBranches_eq_substAllExprBranches_aux hClosed hm brs,
      vcInstExprOpt_eq_substAllExprOpt_aux hClosed hm elseBr]
  | _, _, _, _, hm, .isAdt adtId x => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .isVariant adtId varIdx x => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .asTag tag s eb => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm s,
      vcInstExpr_eq_substAllExpr_aux hClosed hm eb]
  | _, _, _, _, hm, .app fn args => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm fn,
      vcInstExprList_eq_substAllExprList_aux hClosed hm args]
  | _, _, _, _, hm, .primApp p args => by
    simp [vcInstExpr, substAllExpr, vcInstExprList_eq_substAllExprList_aux hClosed hm args]
  | _, _, _, _, hm, .eqStep s r m args => by
    simp [vcInstExpr, substAllExpr, vcInstExprList_eq_substAllExprList_aux hClosed hm args]
  | _, _, _, _, hm, .let_ t val body => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm val, vcInstExpr_eq_substAllExpr_aux hClosed hm body]
  | _, _, _, _, hm, .if_ c t eb => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm c,
      vcInstExpr_eq_substAllExpr_aux hClosed hm t, vcInstExpr_eq_substAllExpr_aux hClosed hm eb]
  | _, _, _, _, hm, .seq a b => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm a,
      vcInstExpr_eq_substAllExpr_aux hClosed hm b]
  | _, _, _, _, hm, .sub x t => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstTy_eq_substAll_aux hClosed hm t]
  | _, _, _, _, hm, .tryCatch b h => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm b,
      vcInstExpr_eq_substAllExpr_aux hClosed hm h]
  | _, _, _, _, hm, .raise x => by
    simp [vcInstExpr, substAllExpr, vcInstExpr_eq_substAllExpr_aux hClosed hm x]
  | _, _, _, _, hm, .refineCast t lbl val cond => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm val, vcInstExpr_eq_substAllExpr_aux hClosed hm cond]
  | _, _, _, _, hm, .refineCheck t lbl val cond => by
    simp [vcInstExpr, substAllExpr, vcInstTy_eq_substAll_aux hClosed hm t,
      vcInstExpr_eq_substAllExpr_aux hClosed hm val, vcInstExpr_eq_substAllExpr_aux hClosed hm cond]

private theorem vcInstExprList_eq_substAllExprList_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (es : List Expr), vcInstExprList τs tyDepth es = substAllExprList σT σK σR es
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, x :: xs => by
    simp [vcInstExprList, substAllExprList, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstExprList_eq_substAllExprList_aux hClosed hm xs]

private theorem vcInstExprFields_eq_substAllExprFields_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (fs : List (PString × Expr)), vcInstExprFields τs tyDepth fs = substAllExprFields σT σK σR fs
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, (_, x) :: xs => by
    simp [vcInstExprFields, substAllExprFields, vcInstExpr_eq_substAllExpr_aux hClosed hm x,
      vcInstExprFields_eq_substAllExprFields_aux hClosed hm xs]

private theorem vcInstExprRows_eq_substAllExprRows_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (rs : List (List Expr)), vcInstExprRows τs tyDepth rs = substAllExprRows σT σK σR rs
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, r :: rs => by
    simp [vcInstExprRows, substAllExprRows, vcInstExprList_eq_substAllExprList_aux hClosed hm r,
      vcInstExprRows_eq_substAllExprRows_aux hClosed hm rs]

private theorem vcInstExprBranches_eq_substAllExprBranches_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (bs : List (Nat × Expr)), vcInstExprBranches τs tyDepth bs = substAllExprBranches σT σK σR bs
  | _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, (_, b) :: bs => by
    simp [vcInstExprBranches, substAllExprBranches, vcInstExpr_eq_substAllExpr_aux hClosed hm b,
      vcInstExprBranches_eq_substAllExprBranches_aux hClosed hm bs]

private theorem vcInstExprOpt_eq_substAllExprOpt_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (opt : Option Expr), vcInstExprOpt τs tyDepth opt = substAllExprOpt σT σK σR opt
  | _, _, _, _, _, none => rfl
  | _, _, _, _, hm, some e => by
    simp [vcInstExprOpt, substAllExprOpt, vcInstExpr_eq_substAllExpr_aux hClosed hm e]

private theorem vcInstRecBodies_eq_substAllBodies_aux {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) :
    ∀ {tyDepth : Nat} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      VcInstSubstMatch τs tyDepth σT σK σR →
      ∀ (sigs : List RecSig) (bs : List Expr),
        vcInstRecBodies τs tyDepth sigs bs = substAllBodies sigs σT σK σR bs
  | _, _, _, _, _, _, [] => rfl
  | _, _, _, _, hm, [], b :: bs => by
    simp [vcInstRecBodies, substAllBodies, vcInstExpr_eq_substAllExpr_aux hClosed hm b,
      vcInstRecBodies_eq_substAllBodies_aux hClosed hm [] bs]
  | _, σT, σK, σR, hm, (pbs, _, _) :: ss, b :: bs => by
    have hm' := vcInstSubstMatch_lift_pbs hClosed pbs hm
    rcases hlift : liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    rw [hlift] at hm'
    simp [vcInstRecBodies, substAllBodies, hlift,
      vcInstExpr_eq_substAllExpr_aux hClosed hm' b,
      vcInstRecBodies_eq_substAllBodies_aux hClosed hm ss bs]
end

theorem vcInstExpr_eq_substTyListExpr {τs : List Ty}
    (hClosed : ∀ τ ∈ τs, ClosedTy 0 0 0 τ) (e : Expr) :
    vcInstExpr τs 0 e = substTyListExpr τs e :=
  vcInstExpr_eq_substAllExpr_aux hClosed (vcInstSubstMatch_zero τs) e

def vcDirectEnv (keep : Nat) (vs : List Expr) (idx : Nat) : Expr :=
  if idx < keep then .bvar idx
  else if h : idx - keep < vs.length then vs[idx - keep]
  else .bvar (idx - vs.length)

theorem vcDirectEnv_zero_eq_substEnv (vs : List Expr) :
    vcDirectEnv 0 vs = substEnv vs := by
  funext idx
  simp [vcDirectEnv, substEnv]

theorem vcDirectEnv_one_eq_liftN (Δ : Adts) {vs : List Expr}
    (hClosed : ∀ v ∈ vs, rename Δ (fun j => j + 1) v = v) :
    vcDirectEnv 1 vs = liftN Δ 1 (substEnv vs) := by
  funext idx
  cases idx with
  | zero => rfl
  | succ j =>
    have hnl : ¬ (j + 1 < 1) := by omega
    simp only [vcDirectEnv, liftN, substEnv, hnl, ↓reduceIte, Nat.add_sub_cancel]
    split
    · rename_i hj
      exact (hClosed vs[j] (List.getElem_mem hj)).symm
    · dsimp only [rename]
      exact congrArg Expr.bvar (by omega)

def vcOpenExpr (vcAdts : Adts) (cone : ReachableCone) (τs : List Ty) (vs : List Expr) (e : Expr) : Expr :=
  substList vcAdts vs (vcInstExpr τs 0 (remapConeExpr cone e))

mutual
def directSubstBvars (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (directSubstBvars σ body)
  | .recLam sig bodies idx pArgs => .recLam sig (directSubstBvarsList σ bodies) idx pArgs
  | .letrec sig bodies body =>
    .letrec sig (directSubstBvarsList σ bodies) (directSubstBvars σ body)
  | .methVal selfTy fnBody => .methVal selfTy (directSubstBvars σ fnBody)
  | .tyLam body => .tyLam (directSubstBvars σ body)
  | .tyApp e argTy => .tyApp (directSubstBvars σ e) argTy
  | .keyLam avoid body => .keyLam avoid (directSubstBvars σ body)
  | .keyApp e k => .keyApp (directSubstBvars σ e) k
  | .rowLam avoid body => .rowLam avoid (directSubstBvars σ body)
  | .rowApp e sch => .rowApp (directSubstBvars σ e) sch
  | .fold muTy e => .fold muTy (directSubstBvars σ e)
  | .unfold e => .unfold (directSubstBvars σ e)
  | .tuple alloc es => .tuple alloc (directSubstBvarsList σ es)
  | .tupleGet e idx => .tupleGet (directSubstBvars σ e) idx
  | .record alloc fs => .record alloc (directSubstBvarsFields σ fs)
  | .recExtend base updates =>
    .recExtend (directSubstBvars σ base) (directSubstBvarsFields σ updates)
  | .instFields e insts => .instFields (directSubstBvars σ e) insts
  | .getField e k => .getField (directSubstBvars σ e) k
  | .getFieldDirect e k => .getFieldDirect (directSubstBvars σ e) k
  | .rowLit alloc fs => .rowLit alloc (directSubstBvarsFields σ fs)
  | .rowLit1 col val => .rowLit1 (directSubstBvars σ col) (directSubstBvars σ val)
  | .rowGet row col => .rowGet (directSubstBvars σ row) (directSubstBvars σ col)
  | .rowHas row col => .rowHas (directSubstBvars σ row) (directSubstBvars σ col)
  | .rowColCount row => .rowColCount (directSubstBvars σ row)
  | .rowColNameN row idx => .rowColNameN (directSubstBvars σ row) (directSubstBvars σ idx)
  | .tableLit alloc cols hintTys rows =>
    .tableLit alloc cols hintTys (directSubstBvarsRows σ rows)
  | .tableEmpty1 col valTy => .tableEmpty1 (directSubstBvars σ col) valTy
  | .tableEmptyFromRow row => .tableEmptyFromRow (directSubstBvars σ row)
  | .tableLen tbl => .tableLen (directSubstBvars σ tbl)
  | .tableColCount tbl => .tableColCount (directSubstBvars σ tbl)
  | .tableColNameN tbl idx => .tableColNameN (directSubstBvars σ tbl) (directSubstBvars σ idx)
  | .tableRowN tbl idx => .tableRowN (directSubstBvars σ tbl) (directSubstBvars σ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (directSubstBvars σ tbl) (directSubstBvars σ rowIdx) (directSubstBvars σ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (directSubstBvars σ tbl) (directSubstBvars σ rowIdx) (directSubstBvars σ colIdx)
  | .tableRow tbl args => .tableRow (directSubstBvars σ tbl) (directSubstBvarsList σ args)
  | .tableEmpty tbl => .tableEmpty (directSubstBvars σ tbl)
  | .tableAddRow tbl row => .tableAddRow (directSubstBvars σ tbl) (directSubstBvars σ row)
  | .tableStack t1 t2 => .tableStack (directSubstBvars σ t1) (directSubstBvars σ t2)
  | .tableHConcat t1 t2 => .tableHConcat (directSubstBvars σ t1) (directSubstBvars σ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (directSubstBvars σ tbl) (directSubstBvars σ col) (directSubstBvars σ valsTbl)
  | .tableDrop tbl col => .tableDrop (directSubstBvars σ tbl) (directSubstBvars σ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (directSubstBvars σ tbl) (directSubstBvars σ oldCol) (directSubstBvars σ newCol)
  | .tableSelect tbl colsExprs =>
    .tableSelect (directSubstBvars σ tbl) (directSubstBvarsList σ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef ty (directSubstBvars σ init)
  | .allocUninit ty => .allocUninit ty
  | .deref e => .deref (directSubstBvars σ e)
  | .setRef r v => .setRef (directSubstBvars σ r) (directSubstBvars σ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems => .rawArrayLit elemTy (directSubstBvarsList σ elems)
  | .rawArrayOf elemTy init count =>
    .rawArrayOf elemTy (directSubstBvars σ init) (directSubstBvars σ count)
  | .rawArrayGet arr idx => .rawArrayGet (directSubstBvars σ arr) (directSubstBvars σ idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (directSubstBvars σ arr) (directSubstBvars σ idx) (directSubstBvars σ val)
  | .rawArrayLen arr => .rawArrayLen (directSubstBvars σ arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (directSubstBvarsList σ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (directSubstBvars σ scrut) branches elseBr
  | .isAdt adtId e => .isAdt adtId (directSubstBvars σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (directSubstBvars σ e)
  | .asTag tag s e => .asTag tag (directSubstBvars σ s) (directSubstBvars σ e)
  | .app fn args => .app (directSubstBvars σ fn) (directSubstBvarsList σ args)
  | .primApp p args => .primApp p (directSubstBvarsList σ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (directSubstBvarsList σ args)
  | .let_ ty val body => .let_ ty (directSubstBvars σ val) (directSubstBvars σ body)
  | .if_ c t e => .if_ (directSubstBvars σ c) (directSubstBvars σ t) (directSubstBvars σ e)
  | .seq e1 e2 => .seq (directSubstBvars σ e1) (directSubstBvars σ e2)
  | .sub e ty => .sub (directSubstBvars σ e) ty
  | .tryCatch b h => .tryCatch (directSubstBvars σ b) (directSubstBvars σ h)
  | .raise e => .raise (directSubstBvars σ e)
  | .refineCast ty lbl val cond => .refineCast ty lbl (directSubstBvars σ val) (directSubstBvars σ cond)
  | .refineCheck ty lbl val cond => .refineCheck ty lbl (directSubstBvars σ val) (directSubstBvars σ cond)

def directSubstBvarsList (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => directSubstBvars σ e :: directSubstBvarsList σ es

def directSubstBvarsFields (σ : Nat → Expr) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, directSubstBvars σ e) :: directSubstBvarsFields σ fs

def directSubstBvarsRows (σ : Nat → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => directSubstBvarsList σ r :: directSubstBvarsRows σ rs
end

mutual
theorem directSubstBvars_eq_subst_of_not_hasInnerValBinder (Δ : Adts) (σ : Nat → Expr) :
    ∀ {e : Expr}, hasInnerValBinder e = false → directSubstBvars σ e = subst Δ σ e
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .lam _ _, h | .recLam _ _ _ _, h | .letrec _ _ _, h | .methVal _ _, h
  | .cases_ _ _ _ _ _ _, h | .let_ _ _ _, h | .refineCast _ _ _ _, h
  | .tyLam _, h | .keyLam _ _, h | .rowLam _ _, h => by simp [hasInnerValBinder] at h
  | .tyApp x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .keyApp x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .rowApp x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .fold _ x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .unfold x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tuple _ es, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h]
  | .tupleGet x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .record _ fs, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsFields_eq_substFields_of_not_hasInnerValBinder Δ σ h]
  | .recExtend base updates, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsFields_eq_substFields_of_not_hasInnerValBinder Δ σ h.2]
  | .instFields x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .getField x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .getFieldDirect x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .rowLit _ fs, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsFields_eq_substFields_of_not_hasInnerValBinder Δ σ h]
  | .rowLit1 a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rowGet a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rowHas a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rowColCount x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .rowColNameN a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableLit _ _ _ rows, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsRows_eq_substRows_of_not_hasInnerValBinder Δ σ h]
  | .tableEmpty1 x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tableEmptyFromRow x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tableLen x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tableColCount x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tableColNameN a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableRowN a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableCell a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableCellIndex a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableRow tbl args, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h.2]
  | .tableEmpty x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tableAddRow a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableStack a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableHConcat a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableReplaceCol a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableDrop a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableRename a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .tableSelect tbl args, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h.2]
  | .allocRef _ x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .deref x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .setRef a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rawArrayLit _ es, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h]
  | .rawArrayOf _ a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rawArrayGet a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rawArraySet a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .rawArrayLen x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .adtCtor _ _ _ _ es, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h]
  | .isAdt _ x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .isVariant _ _ x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .asTag _ a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .app tbl args, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h.2]
  | .primApp _ es, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h]
  | .eqStep _ _ _ es, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h]
  | .if_ a b c, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1.2,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .seq a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .sub x _, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]
  | .tryCatch a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .refineCheck _ _ a b, h => by
    simp only [hasInnerValBinder, Bool.or_eq_false_iff] at h
    simp [directSubstBvars, subst,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.2]
  | .raise x, h => by
    simp [hasInnerValBinder] at h
    simp [directSubstBvars, subst, directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h]

theorem directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder (Δ : Adts) (σ : Nat → Expr) :
    ∀ {es : List Expr}, hasInnerValBinderList es = false → directSubstBvarsList σ es = substExprs Δ σ es
  | [], _ => rfl
  | x :: xs, h => by
    simp only [hasInnerValBinderList, Bool.or_eq_false_iff] at h
    simp [directSubstBvarsList, substExprs,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h.2]

theorem directSubstBvarsFields_eq_substFields_of_not_hasInnerValBinder (Δ : Adts) (σ : Nat → Expr) :
    ∀ {fs : List (PString × Expr)}, hasInnerValBinderFields fs = false →
      directSubstBvarsFields σ fs = substFields Δ σ fs
  | [], _ => rfl
  | (_, x) :: xs, h => by
    simp only [hasInnerValBinderFields, Bool.or_eq_false_iff] at h
    simp [directSubstBvarsFields, substFields,
      directSubstBvars_eq_subst_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsFields_eq_substFields_of_not_hasInnerValBinder Δ σ h.2]

theorem directSubstBvarsRows_eq_substRows_of_not_hasInnerValBinder (Δ : Adts) (σ : Nat → Expr) :
    ∀ {rs : List (List Expr)}, hasInnerValBinderRows rs = false →
      directSubstBvarsRows σ rs = substRows Δ σ rs
  | [], _ => rfl
  | r :: rs, h => by
    simp only [hasInnerValBinderRows, Bool.or_eq_false_iff] at h
    simp [directSubstBvarsRows, substRows,
      directSubstBvarsList_eq_substExprs_of_not_hasInnerValBinder Δ σ h.1,
      directSubstBvarsRows_eq_substRows_of_not_hasInnerValBinder Δ σ h.2]
end

def resolveValPredArgs
    (cone : ReachableCone)
    (vcDefPure : Nat → Bool)
    (binders : List VcBinderEntry)
    (vs : List Expr) : List ValPredArg → Option (List Expr)
  | [] => some []
  | .localBvar idx :: rest =>
    match binders[idx]?, vs[idx]? with
    | some ent, some v =>
      if ent.isPolyOrRef then none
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
    (vcDefs : Defs)
    (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (τs : List Ty)
    (binders : List VcBinderEntry)
    (vs : List Expr) : ValPredSpec → Expr → Prop
  | .num, v => ValNum v
  | .str, v => ValStr v
  | .bool, v => ValBool v
  | .nothing, v => ValNothing v
  | .anyVal, v => isVal v = true
  | .adtOther _ _ _, v => isVal v = true
  | .recordSeedOnly _, v => isVal v = true
  | .list adtId elemTy elemPred, v =>
    ValList (coneRemapAdt cone adtId)
      (vcInstTy τs 0 (remapConeTy cone elemTy))
      (denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs elemPred)
      v
  | .record [], v => isVal v = true
  | .record (f :: fs), r =>
    isVal r = true ∧
    denoteValPredRecordFields vcAdts vcDefs vcDefPure cone τs binders vs (f :: fs) r
  | .refine base predIdx? tyArgs valArgs, x =>
    match predIdx? with
    | none => denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs base x
    | some predDefIdx =>
      if !coneHasDef cone predDefIdx || !vcDefPure (coneRemapDef cone predDefIdx) then
        denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs base x
      else
        match resolveValPredArgs cone vcDefPure binders vs valArgs with
        | none => denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs base x
        | some argExprs =>
          let fnExpr := tyArgs.foldl
            (fun acc ta => Expr.tyApp acc (vcInstTy τs 0 (remapConeTy cone ta)))
            (.gvar (coneRemapDef cone predDefIdx))
          denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs base x ∧
          EvalPureTrue vcAdts vcDefs (.app fnExpr (argExprs ++ [x]))

def denoteValPredRecordFields
    (vcAdts : Adts)
    (vcDefs : Defs)
    (vcDefPure : Nat → Bool)
    (cone : ReachableCone)
    (τs : List Ty)
    (binders : List VcBinderEntry)
    (vs : List Expr) : List (PString × ValPredSpec) → Expr → Prop
  | [], _ => True
  | [(fnm, fp)], r =>
    HasDirectField fnm (denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs fp) r
  | (fnm, fp) :: f2 :: rest, r =>
    HasDirectField fnm (denoteValPred vcAdts vcDefs vcDefPure cone τs binders vs fp) r ∧
    denoteValPredRecordFields vcAdts vcDefs vcDefPure cone τs binders vs (f2 :: rest) r
end

def denoteVcBinderAt
    (vcAdts : Adts) (vcDefs : Defs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone) (τs : List Ty)
    (allBinders : List VcBinderEntry) (allVs : List Expr)
    (ent : VcBinderEntry) (v : Expr) : Prop :=
  if ent.isPolyOrRef then
    isVal v = true
  else
    let pProp := denoteValPred vcAdts vcDefs vcDefPure cone τs allBinders allVs ent.predSpec v
    match ent.letRhs? with
    | some rhs => pProp ∧ EvalPureEq vcAdts vcDefs (vcOpenExpr vcAdts cone τs allVs rhs) v
    | none => pProp

def ConeBindersHold
    (vcAdts : Adts) (vcDefs : Defs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone) (τs : List Ty)
    (allBinders : List VcBinderEntry) (allVs : List Expr) :
    List VcBinderEntry → List Expr → Prop
  | [], [] => True
  | ent :: bRest, v :: vRest =>
    denoteVcBinderAt vcAdts vcDefs vcDefPure cone τs allBinders allVs ent v ∧
    ConeBindersHold vcAdts vcDefs vcDefPure cone τs allBinders allVs bRest vRest
  | _, _ => False

def denoteVcPathFactAt
    (vcAdts : Adts) (vcDefs : Defs)
    (cone : ReachableCone) (τs : List Ty) (allVs : List Expr)
    (pf : VcPathFact) (cm : Nat × List Ty) : Prop :=
  match pf with
  | .ifCond true c => EvalPureTrue vcAdts vcDefs (vcOpenExpr vcAdts cone τs allVs c)
  | .ifCond false c => EvalPureFalse vcAdts vcDefs (vcOpenExpr vcAdts cone τs allVs c)
  | .casesMatch s adtId vi _ fIdxs =>
    let scrut := vcOpenExpr vcAdts cone τs allVs s
    let fieldVals := fIdxs.map (fun idx => if h : idx < allVs.length then allVs[idx] else .lit .nothing)
    let ctor := Expr.adtCtor (coneRemapAdt cone adtId) vi cm.2 (some cm.1) fieldVals
    match s with
    | .bvar bIdx =>
      if bIdx < allVs.length then
        scrut = ctor
      else
        ∀ a0 : Nat, ∃ a1 : Nat, PureRed vcAdts vcDefs a0 scrut a1 ctor
    | _ =>
      ∀ a0 : Nat, ∃ a1 : Nat, PureRed vcAdts vcDefs a0 scrut a1 ctor

def ConePathFactsHold
    (vcAdts : Adts) (vcDefs : Defs)
    (cone : ReachableCone) (τs : List Ty) (allVs : List Expr) :
    List VcPathFact → Prop
  | [] => True
  | .ifCond pol c :: rest =>
    denoteVcPathFactAt vcAdts vcDefs cone τs allVs (.ifCond pol c) (0, []) ∧
    ConePathFactsHold vcAdts vcDefs cone τs allVs rest
  | .casesMatch s adtId vi ts fIdxs :: rest =>
    (∃ cm : Nat × List Ty, denoteVcPathFactAt vcAdts vcDefs cone τs allVs (.casesMatch s adtId vi ts fIdxs) cm) ∧
    ConePathFactsHold vcAdts vcDefs cone τs allVs rest

def vcPureGoalExpr
    (vcAdts : Adts) (cone : ReachableCone) (τs : List Ty) (vs : List Expr)
    (baseTy : Ty) (valExpr condExpr : Expr) : Expr :=
  if !hasInnerValBinder valExpr && !hasInnerValBinder condExpr then
    .let_ (vcInstTy τs 0 (remapConeTy cone baseTy))
      (directSubstBvars (vcDirectEnv 0 vs) (vcInstExpr τs 0 (remapConeExpr cone valExpr)))
      (directSubstBvars (vcDirectEnv 1 vs) (vcInstExpr τs 0 (remapConeExpr cone condExpr)))
  else
    vcOpenExpr vcAdts cone τs vs (.let_ baseTy valExpr condExpr)

def quantifyVcTys : Nat → List Ty → (List Ty → Prop) → Prop
  | 0, accRev, k => k accRev.reverse
  | n + 1, accRev, k => ∀ ty : Ty, quantifyVcTys n (ty :: accRev) k

def quantifyVcVals : Nat → List Expr → (List Expr → Prop) → Prop
  | 0, accRev, k => k accRev.reverse
  | n + 1, accRev, k => ∀ v : Expr, quantifyVcVals n (v :: accRev) k

def countCasesMatchFacts : List VcPathFact → Nat
  | [] => 0
  | .casesMatch _ _ _ _ _ :: rest => 1 + countCasesMatchFacts rest
  | .ifCond _ _ :: rest => countCasesMatchFacts rest

def quantifyVcCasesMeta : Nat → List (Nat × List Ty) → (List (Nat × List Ty) → Prop) → Prop
  | 0, accRev, k => k accRev.reverse
  | n + 1, accRev, k => ∀ (aid : Nat) (ctys : List Ty), quantifyVcCasesMeta n ((aid, ctys) :: accRev) k

def denoteVcBindersChain
    (vcAdts : Adts) (vcDefs : Defs) (vcDefPure : Nat → Bool)
    (cone : ReachableCone) (τs : List Ty)
    (allBinders : List VcBinderEntry) (allVs : List Expr) :
    List VcBinderEntry → List Expr → Prop → Prop
  | [], _, cont => cont
  | _, [], cont => cont
  | ent :: bRest, v :: vRest, cont =>
    let restProp := denoteVcBindersChain vcAdts vcDefs vcDefPure cone τs allBinders allVs bRest vRest cont
    if ent.isPolyOrRef then
      (isVal v = true) → restProp
    else
      let pProp := denoteValPred vcAdts vcDefs vcDefPure cone τs allBinders allVs ent.predSpec v
      match ent.letRhs? with
      | some rhs =>
        pProp →
        EvalPureEq vcAdts vcDefs (vcOpenExpr vcAdts cone τs allVs rhs) v →
        restProp
      | none =>
        pProp → restProp

def denoteVcPathFactsChain
    (vcAdts : Adts) (vcDefs : Defs)
    (cone : ReachableCone) (τs : List Ty) (allVs : List Expr) :
    List VcPathFact → List (Nat × List Ty) → Prop → Prop
  | [], _, cont => cont
  | .ifCond pol c :: rest, metas, cont =>
    denoteVcPathFactAt vcAdts vcDefs cone τs allVs (.ifCond pol c) (0, []) →
    denoteVcPathFactsChain vcAdts vcDefs cone τs allVs rest metas cont
  | .casesMatch s adtId vi ts fIdxs :: rest, cm :: metasRest, cont =>
    denoteVcPathFactAt vcAdts vcDefs cone τs allVs (.casesMatch s adtId vi ts fIdxs) cm →
    denoteVcPathFactsChain vcAdts vcDefs cone τs allVs rest metasRest cont
  | .casesMatch s adtId vi ts fIdxs :: rest, [], cont =>
    denoteVcPathFactAt vcAdts vcDefs cone τs allVs (.casesMatch s adtId vi ts fIdxs) (0, []) →
    denoteVcPathFactsChain vcAdts vcDefs cone τs allVs rest [] cont

def _root_.StaticPyret.GeneratedVcItem.DenoteAt
    (vc : GeneratedVcItem) (τs : List Ty) (vs : List Expr) : Prop :=
  let vcAdts := coneVcAdts vc.cone
  let vcDefs := coneVcDefs vc.cone
  let vcDefPure := storeFreeDefPred vcDefs
  ConeBindersHold vcAdts vcDefs vcDefPure vc.cone τs vc.binders vs vc.binders vs →
  ConePathFactsHold vcAdts vcDefs vc.cone τs vs vc.pathFacts →
  if vc.isValStoreFree then
    EvalPureTrue vcAdts vcDefs
      (vcPureGoalExpr vcAdts vc.cone τs vs vc.baseTy vc.valExpr vc.condOnBvar0Expr)
  else
    ∀ v_target : Expr,
      denoteValPred vcAdts vcDefs vcDefPure vc.cone τs vc.binders vs vc.actualPred v_target →
      EvalPureTrue vcAdts vcDefs (vcOpenExpr vcAdts vc.cone τs (v_target :: vs) vc.condOnBvar0Expr)

def _root_.StaticPyret.GeneratedVcItem.Denote (vc : GeneratedVcItem) : Prop :=
  let vcAdts := coneVcAdts vc.cone
  let vcDefs := coneVcDefs vc.cone
  let vcDefPure := storeFreeDefPred vcDefs
  quantifyVcTys vc.tyVarCount [] (fun τs =>
    quantifyVcVals vc.binders.length [] (fun vs =>
      quantifyVcCasesMeta (countCasesMatchFacts vc.pathFacts) [] (fun metas =>
        if vc.isValStoreFree then
          denoteVcBindersChain vcAdts vcDefs vcDefPure vc.cone τs vc.binders vs vc.binders vs
            (denoteVcPathFactsChain vcAdts vcDefs vc.cone τs vs vc.pathFacts metas
              (EvalPureTrue vcAdts vcDefs
                (vcPureGoalExpr vcAdts vc.cone τs vs vc.baseTy vc.valExpr vc.condOnBvar0Expr)))
        else
          ∀ v_target : Expr,
            denoteVcBindersChain vcAdts vcDefs vcDefPure vc.cone τs vc.binders vs vc.binders vs
              (denoteVcPathFactsChain vcAdts vcDefs vc.cone τs vs vc.pathFacts metas
                (denoteValPred vcAdts vcDefs vcDefPure vc.cone τs vc.binders vs vc.actualPred v_target →
                  EvalPureTrue vcAdts vcDefs
                    (vcOpenExpr vcAdts vc.cone τs (v_target :: vs) vc.condOnBvar0Expr))))))

private theorem instantiate_quantifyVcTys {k : List Ty → Prop} :
    ∀ (τs accRev : List Ty),
      quantifyVcTys τs.length accRev k →
      k (accRev.reverse ++ τs)
  | [], accRev, h => by
    simp [quantifyVcTys] at h ⊢
    exact h
  | τ :: rest, accRev, h => by
    have ih := instantiate_quantifyVcTys rest (τ :: accRev) (h τ)
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem instantiate_quantifyVcVals {k : List Expr → Prop} :
    ∀ (vs accRev : List Expr),
      quantifyVcVals vs.length accRev k →
      k (accRev.reverse ++ vs)
  | [], accRev, h => by
    simp [quantifyVcVals] at h ⊢
    exact h
  | v :: rest, accRev, h => by
    have ih := instantiate_quantifyVcVals rest (v :: accRev) (h v)
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem instantiate_quantifyVcCasesMeta {k : List (Nat × List Ty) → Prop} :
    ∀ (metas accRev : List (Nat × List Ty)),
      quantifyVcCasesMeta metas.length accRev k →
      k (accRev.reverse ++ metas)
  | [], accRev, h => by
    simp [quantifyVcCasesMeta] at h ⊢
    exact h
  | (a, ctys) :: rest, accRev, h => by
    have ih := instantiate_quantifyVcCasesMeta rest ((a, ctys) :: accRev) (h a ctys)
    simpa [List.reverse_cons, List.append_assoc] using ih

private theorem apply_denoteVcBindersChain
    {vcAdts : Adts} {vcDefs : Defs} {vcDefPure : Nat → Bool}
    {cone : ReachableCone} {τs : List Ty}
    {allBinders : List VcBinderEntry} {allVs : List Expr} {cont : Prop} :
    ∀ {bs : List VcBinderEntry} {vs : List Expr},
      denoteVcBindersChain vcAdts vcDefs vcDefPure cone τs allBinders allVs bs vs cont →
      ConeBindersHold vcAdts vcDefs vcDefPure cone τs allBinders allVs bs vs →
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

private theorem extract_metas_of_conePathFactsHold
    {vcAdts : Adts} {vcDefs : Defs}
    {cone : ReachableCone} {τs : List Ty} {allVs : List Expr} :
    ∀ (pfs : List VcPathFact),
      ConePathFactsHold vcAdts vcDefs cone τs allVs pfs →
      ∃ metas : List (Nat × List Ty),
        metas.length = countCasesMatchFacts pfs ∧
        ∀ {cont : Prop},
          denoteVcPathFactsChain vcAdts vcDefs cone τs allVs pfs metas cont →
          cont
  | [], _ => ⟨[], rfl, fun h => h⟩
  | .ifCond pol c :: rest, hHold => by
    rcases hHold with ⟨hHead, hTail⟩
    obtain ⟨metas, hLen, hApp⟩ := extract_metas_of_conePathFactsHold rest hTail
    exact ⟨metas, hLen, fun hChain => hApp (hChain hHead)⟩
  | .casesMatch s adtId vi ts fIdxs :: rest, hHold => by
    rcases hHold with ⟨⟨cm, hMeta⟩, hTail⟩
    obtain ⟨metas, hLen, hApp⟩ := extract_metas_of_conePathFactsHold rest hTail
    refine ⟨cm :: metas, ?_, fun hChain => hApp (hChain hMeta)⟩
    simp [countCasesMatchFacts, hLen, Nat.add_comm]

theorem GeneratedVcItem.Denote_implies_DenoteAt
    {vc : GeneratedVcItem} {τs : List Ty} {vs : List Expr}
    (hDenote : vc.Denote)
    (hτs : τs.length = vc.tyVarCount)
    (hvs : vs.length = vc.binders.length) :
    vc.DenoteAt τs vs := by
  dsimp only [GeneratedVcItem.Denote] at hDenote
  dsimp only [GeneratedVcItem.DenoteAt]
  rw [← hτs] at hDenote
  have h1 := instantiate_quantifyVcTys τs [] hDenote
  simp only [List.reverse_nil, List.nil_append] at h1
  rw [← hvs] at h1
  have h2 := instantiate_quantifyVcVals vs [] h1
  simp only [List.reverse_nil, List.nil_append] at h2
  intro hBinders hPathFacts
  obtain ⟨metas, hMetasLen, hApplyFacts⟩ := extract_metas_of_conePathFactsHold vc.pathFacts hPathFacts
  rw [← hMetasLen] at h2
  have h3 := instantiate_quantifyVcCasesMeta metas [] h2
  simp only [List.reverse_nil, List.nil_append] at h3
  by_cases hValPure : vc.isValStoreFree
  · simp only [hValPure, ↓reduceIte] at h3 ⊢
    exact hApplyFacts (apply_denoteVcBindersChain h3 hBinders)
  · simp only [hValPure, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
    intro v_target hTarget
    exact hApplyFacts (apply_denoteVcBindersChain (h3 v_target) hBinders) hTarget

mutual
theorem hasInnerValBinder_remapConeExpr (cone : ReachableCone) :
    ∀ (e : Expr), hasInnerValBinder (remapConeExpr cone e) = hasInnerValBinder e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .cases_ _ _ _ _ _ _ | .let_ _ _ _ | .refineCast _ _ _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ => rfl
  | .fold _ x | .unfold x | .getField x _ | .getFieldDirect x _ | .instFields x _
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x | .deref x | .rawArrayLen x
  | .tupleGet x _ | .allocRef _ x => hasInnerValBinder_remapConeExpr cone x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    hasInnerValBinderList_remapConeExprList cone es
  | .record _ fs | .rowLit _ fs => hasInnerValBinderFields_remapConeExprFields cone fs
  | .recExtend base updates => by
    simp [remapConeExpr, hasInnerValBinder, hasInnerValBinder_remapConeExpr cone base,
      hasInnerValBinderFields_remapConeExprFields cone updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => by
    simp [remapConeExpr, hasInnerValBinder, hasInnerValBinder_remapConeExpr cone a,
      hasInnerValBinder_remapConeExpr cone b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => by
    simp [remapConeExpr, hasInnerValBinder, hasInnerValBinder_remapConeExpr cone a,
      hasInnerValBinder_remapConeExpr cone b, hasInnerValBinder_remapConeExpr cone c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [remapConeExpr, hasInnerValBinder, hasInnerValBinder_remapConeExpr cone tbl,
      hasInnerValBinderList_remapConeExprList cone args]
  | .tableLit _ _ _ rows => hasInnerValBinderRows_remapConeExprRows cone rows

theorem hasInnerValBinderList_remapConeExprList (cone : ReachableCone) :
    ∀ (es : List Expr), hasInnerValBinderList (remapConeExprList cone es) = hasInnerValBinderList es
  | [] => rfl
  | x :: xs => by
    simp [remapConeExprList, hasInnerValBinderList, hasInnerValBinder_remapConeExpr cone x,
      hasInnerValBinderList_remapConeExprList cone xs]

theorem hasInnerValBinderFields_remapConeExprFields (cone : ReachableCone) :
    ∀ (fs : List (PString × Expr)),
      hasInnerValBinderFields (remapConeExprFields cone fs) = hasInnerValBinderFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [remapConeExprFields, hasInnerValBinderFields, hasInnerValBinder_remapConeExpr cone x,
      hasInnerValBinderFields_remapConeExprFields cone xs]

theorem hasInnerValBinderRows_remapConeExprRows (cone : ReachableCone) :
    ∀ (rs : List (List Expr)),
      hasInnerValBinderRows (remapConeExprRows cone rs) = hasInnerValBinderRows rs
  | [] => rfl
  | r :: rs => by
    simp [remapConeExprRows, hasInnerValBinderRows, hasInnerValBinderList_remapConeExprList cone r,
      hasInnerValBinderRows_remapConeExprRows cone rs]
end

mutual
theorem hasInnerValBinder_vcInstExpr (τs : List Ty) (tyDepth : Nat) :
    ∀ (e : Expr), hasInnerValBinder (vcInstExpr τs tyDepth e) = hasInnerValBinder e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .cases_ _ _ _ _ _ _ | .let_ _ _ _ | .refineCast _ _ _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ => rfl
  | .fold _ x | .unfold x | .getField x _ | .getFieldDirect x _ | .instFields x _
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x | .deref x | .rawArrayLen x
  | .tupleGet x _ | .allocRef _ x => hasInnerValBinder_vcInstExpr τs tyDepth x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    hasInnerValBinderList_vcInstExprList τs tyDepth es
  | .record _ fs | .rowLit _ fs => hasInnerValBinderFields_vcInstExprFields τs tyDepth fs
  | .recExtend base updates => by
    simp [vcInstExpr, hasInnerValBinder, hasInnerValBinder_vcInstExpr τs tyDepth base,
      hasInnerValBinderFields_vcInstExprFields τs tyDepth updates]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b => by
    simp [vcInstExpr, hasInnerValBinder, hasInnerValBinder_vcInstExpr τs tyDepth a,
      hasInnerValBinder_vcInstExpr τs tyDepth b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c => by
    simp [vcInstExpr, hasInnerValBinder, hasInnerValBinder_vcInstExpr τs tyDepth a,
      hasInnerValBinder_vcInstExpr τs tyDepth b, hasInnerValBinder_vcInstExpr τs tyDepth c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [vcInstExpr, hasInnerValBinder, hasInnerValBinder_vcInstExpr τs tyDepth tbl,
      hasInnerValBinderList_vcInstExprList τs tyDepth args]
  | .tableLit _ _ _ rows => hasInnerValBinderRows_vcInstExprRows τs tyDepth rows

theorem hasInnerValBinderList_vcInstExprList (τs : List Ty) (tyDepth : Nat) :
    ∀ (es : List Expr), hasInnerValBinderList (vcInstExprList τs tyDepth es) = hasInnerValBinderList es
  | [] => rfl
  | x :: xs => by
    simp [vcInstExprList, hasInnerValBinderList, hasInnerValBinder_vcInstExpr τs tyDepth x,
      hasInnerValBinderList_vcInstExprList τs tyDepth xs]

theorem hasInnerValBinderFields_vcInstExprFields (τs : List Ty) (tyDepth : Nat) :
    ∀ (fs : List (PString × Expr)),
      hasInnerValBinderFields (vcInstExprFields τs tyDepth fs) = hasInnerValBinderFields fs
  | [] => rfl
  | (_, x) :: xs => by
    simp [vcInstExprFields, hasInnerValBinderFields, hasInnerValBinder_vcInstExpr τs tyDepth x,
      hasInnerValBinderFields_vcInstExprFields τs tyDepth xs]

theorem hasInnerValBinderRows_vcInstExprRows (τs : List Ty) (tyDepth : Nat) :
    ∀ (rs : List (List Expr)),
      hasInnerValBinderRows (vcInstExprRows τs tyDepth rs) = hasInnerValBinderRows rs
  | [] => rfl
  | r :: rs => by
    simp [vcInstExprRows, hasInnerValBinderRows, hasInnerValBinderList_vcInstExprList τs tyDepth r,
      hasInnerValBinderRows_vcInstExprRows τs tyDepth rs]
end

theorem vcPureGoalExpr_eq_vcOpenExpr
    (vcAdts : Adts) (cone : ReachableCone) (τs : List Ty) {vs : List Expr}
    (hClosed : ∀ v ∈ vs, rename vcAdts (fun j => j + 1) v = v)
    (baseTy : Ty) (valExpr condExpr : Expr) :
    vcPureGoalExpr vcAdts cone τs vs baseTy valExpr condExpr =
      vcOpenExpr vcAdts cone τs vs (.let_ baseTy valExpr condExpr) := by
  unfold vcPureGoalExpr
  by_cases hnb : !hasInnerValBinder valExpr && !hasInnerValBinder condExpr
  · simp only [hnb, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnb
    have hnbVal : hasInnerValBinder (vcInstExpr τs 0 (remapConeExpr cone valExpr)) = false := by
      rw [hasInnerValBinder_vcInstExpr, hasInnerValBinder_remapConeExpr]; exact hnb.1
    have hnbCond : hasInnerValBinder (vcInstExpr τs 0 (remapConeExpr cone condExpr)) = false := by
      rw [hasInnerValBinder_vcInstExpr, hasInnerValBinder_remapConeExpr]; exact hnb.2
    rw [directSubstBvars_eq_subst_of_not_hasInnerValBinder vcAdts _ hnbVal,
        directSubstBvars_eq_subst_of_not_hasInnerValBinder vcAdts _ hnbCond,
        vcDirectEnv_zero_eq_substEnv,
        vcDirectEnv_one_eq_liftN vcAdts hClosed]
    rfl
  · simp [hnb]

private def samplePosDef : DefEntry :=
  { ty := .arrow [.num] .bool
    body := .lam [.num] (.primApp .numGt [.bvar 0, .lit (.num (.exact 0 1))]) }

private def sampleExplicit42Vc : GeneratedVcItem :=
  buildGeneratedVcItem [] #[] #[samplePosDef] (fun i => i == 0) 0 [] 0 [] [] .num
    (.lit (.num (.exact 42 1)))
    (.app (.gvar 0) [.bvar 0])
    .num

theorem sampleExplicit42Vc_denote_defeq :
    sampleExplicit42Vc.Denote =
      EvalPureTrue [] [samplePosDef]
        (.let_ .num (.lit (.num (.exact 42 1))) (.app (.gvar 0) [.bvar 0])) :=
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
    sampleGuardPosThenVc.Denote =
      (∀ v0_x : Expr,
        ValNum v0_x →
        EvalPureTrue [] [samplePosDef] (.primApp .numGt [v0_x, .lit (.num (.exact 0 1))]) →
        EvalPureTrue [] [samplePosDef] (.let_ .num v0_x (.app (.gvar 0) [.bvar 0]))) :=
  rfl

end StaticPyretVerify
