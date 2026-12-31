import StaticPyretVerify.CastUpgradeDefs

namespace StaticPyretVerify

open StaticPyret

theorem prefix_getElem?_map_ty {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {i : Nat} {d1 : DefEntry} (hd1 : D1[i]? = some d1) :
    ∃ d2, D2[i]? = some d2 ∧ d2.ty = d1.ty := by
  have hm1 : (D1.map (·.ty))[i]? = some d1.ty := by simp [List.getElem?_map, hd1]
  obtain ⟨_, hEq⟩ := h
  have hlt : i < (D1.map (·.ty)).length := by
    obtain ⟨hlt0, _⟩ := List.getElem?_eq_some_iff.mp hm1
    exact hlt0
  have hm2 : (D2.map (·.ty))[i]? = some d1.ty := by
    rw [← hEq, List.getElem?_append_left hlt]
    exact hm1
  simp only [List.getElem?_map] at hm2
  cases hd2 : D2[i]? with
  | none => rw [hd2] at hm2; cases hm2
  | some d2 =>
    rw [hd2] at hm2
    simp only [Option.map_some, Option.some.injEq] at hm2
    exact ⟨d2, rfl, hm2⟩

theorem prefix_getElem?_isSome {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {i : Nat} (his : (D1[i]?).isSome = true) : (D2[i]?).isSome = true := by
  cases hd1 : D1[i]? with
  | none => rw [hd1] at his; cases his
  | some d1 =>
    obtain ⟨d2, hd2, _⟩ := prefix_getElem?_map_ty h hd1
    simp [hd2]

theorem wfRefineValIndex_prefixDefTys {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {vd : Nat} {ar : List Nat} {au : Bool} {vi : ValIndex}
    (hvi : WfRefineValIndex D1 vd ar au vi = true) :
    WfRefineValIndex D2 vd ar au vi = true := by
  cases vi with
  | global defIdx hasSelf =>
    cases hasSelf with
    | false => exact prefix_getElem?_isSome h hvi
    | true => exact hvi
  | _ => exact hvi

mutual
theorem wfRefineTy_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty},
      WfRefineTy R D1 vd ar au t = true → WfRefineTy R D2 vd ar au t = true
  | _, _, _, .num, h0 | _, _, _, .str, h0 | _, _, _, .singStr _, h0 | _, _, _, .bool, h0
  | _, _, _, .nothing, h0 | _, _, _, .top, h0 | _, _, _, .bot, h0 | _, _, _, .tvar _, h0 => h0
  | _, _, _, .arrow ps r, h0 => by
    simp only [WfRefineTy, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTyList_prefixDefTys h h0.1, wfRefineTy_prefixDefTys h h0.2⟩
  | _, _, _, .meth s fn, h0 => by
    simp only [WfRefineTy, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h h0.1, wfRefineTy_prefixDefTys h h0.2⟩
  | _, _, _, .forall_ b, h0 | _, _, _, .forallKey _ b, h0 | _, _, _, .forallRow _ b, h0 =>
    wfRefineTy_prefixDefTys h (t := b) h0
  | _, _, _, .ref b, h0 | _, _, _, .rawArray b, h0 =>
    wfRefineTy_prefixDefTys h (t := b) h0
  | _, _, _, .mu b, h0 => wfRefineTy_prefixDefTys h (t := b) h0
  | _, _, _, .tuple ts, h0 => wfRefineTyList_prefixDefTys h (ts := ts) h0
  | _, _, _, .record fs, h0 => wfRefineTyFields_prefixDefTys h (fs := fs) h0
  | _, _, _, .openRec s, h0 => wfRefineSchema_prefixDefTys h (s := s) h0
  | _, _, _, .table s, h0 | _, _, _, .row s, h0 => wfRefineSchema_prefixDefTys h (s := s) h0
  | _, _, _, .data _ args, h0 => wfRefineTyVars_prefixDefTys h (vs := args) h0
  | _, _, _, .refine rId args valArgs u, h0 => by
    unfold WfRefineTy at h0 ⊢
    cases hR : R[rId]? with
    | none => simp [hR] at h0
    | some rd =>
      simp only [hR, Bool.and_eq_true] at h0 ⊢
      have hall : valArgs.all (WfRefineValIndex D2 _ _ _) = true :=
        List.all_eq_true.mpr (fun vi hm =>
          wfRefineValIndex_prefixDefTys h (List.all_eq_true.mp h0.1.1.1.2 vi hm))
      exact ⟨⟨⟨⟨h0.1.1.1.1, hall⟩, h0.1.1.2⟩,
        wfRefineTyVars_prefixDefTys h h0.1.2⟩, wfRefineTy_prefixDefTys h h0.2⟩
  | _, _, _, .union a b, h0 => by
    simp only [WfRefineTy, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h h0.1, wfRefineTy_prefixDefTys h h0.2⟩

theorem wfRefineRowTail_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {tl : RowTail},
      WfRefineRowTail R D1 vd ar au tl = true → WfRefineRowTail R D2 vd ar au tl = true
  | _, _, _, .closed, h0 | _, _, _, .rvar _, h0 => h0
  | _, _, _, .slush t, h0 => wfRefineTy_prefixDefTys h (t := t) h0

theorem wfRefineSchema_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema},
      WfRefineSchema R D1 vd ar au s = true → WfRefineSchema R D2 vd ar au s = true
  | _, _, _, .mk es tl _, h0 => by
    simp only [WfRefineSchema, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineKeyFields_prefixDefTys h h0.1, wfRefineRowTail_prefixDefTys h h0.2⟩

theorem wfRefineKeyFields_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfRefineKeyFields R D1 vd ar au es = true → WfRefineKeyFields R D2 vd ar au es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h0 => by
    simp only [WfRefineKeyFields, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h (t := t) h0.1, wfRefineKeyFields_prefixDefTys h (es := rest) h0.2⟩

theorem wfRefineTyList_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty},
      WfRefineTyList R D1 vd ar au ts = true → WfRefineTyList R D2 vd ar au ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: rest, h0 => by
    simp only [WfRefineTyList, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h (t := t) h0.1, wfRefineTyList_prefixDefTys h (ts := rest) h0.2⟩

theorem wfRefineTyFields_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfRefineTyFields R D1 vd ar au fs = true → WfRefineTyFields R D2 vd ar au fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h0 => by
    simp only [WfRefineTyFields, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h (t := t) h0.1, wfRefineTyFields_prefixDefTys h (fs := rest) h0.2⟩

theorem wfRefineTyVars_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfRefineTyVars R D1 vd ar au vs = true → WfRefineTyVars R D2 vd ar au vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h0 => by
    simp only [WfRefineTyVars, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h (t := t) h0.1, wfRefineTyVars_prefixDefTys h (vs := rest) h0.2⟩
end

theorem wfRefinePolyArgs_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {vd : Nat} {ar : List Nat} {au : Bool} :
    ∀ {pas : List PolyArg}, WfRefinePolyArgs R D1 vd ar au pas = true → WfRefinePolyArgs R D2 vd ar au pas = true
  | [], _ => rfl
  | .ty _ :: _, h0 => by
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineTy_prefixDefTys h h0.1, wfRefinePolyArgs_prefixDefTys h h0.2⟩
  | .key _ :: _, h0 => by
    simp only [WfRefinePolyArgs] at h0 ⊢
    exact wfRefinePolyArgs_prefixDefTys h h0
  | .row _ :: _, h0 => by
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at h0 ⊢
    exact ⟨wfRefineSchema_prefixDefTys h h0.1, wfRefinePolyArgs_prefixDefTys h h0.2⟩

theorem wfRefineFieldInsts_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {vd : Nat} {ar : List Nat} {au : Bool} :
    ∀ {insts : List FieldPolyInst},
      WfRefineFieldInsts R D1 vd ar au insts = true → WfRefineFieldInsts R D2 vd ar au insts = true
  | [], _ => rfl
  | (_, _, _) :: _, h0 => by
    simp only [WfRefineFieldInsts, Bool.and_eq_true] at h0 ⊢
    exact ⟨⟨wfRefinePolyArgs_prefixDefTys h h0.1.1, wfRefineTyList_prefixDefTys h h0.1.2⟩,
      wfRefineFieldInsts_prefixDefTys h h0.2⟩

theorem wfRefineSig_prefixDefTys {R : Refines} {D1 D2 : Defs} (h : D1.map (·.ty) <+: D2.map (·.ty))
    {vd : Nat} :
    ∀ {sig : List RecSig}, WfRefineSig R D1 vd sig = true → WfRefineSig R D2 vd sig = true
  | [], _ => rfl
  | (_, _, _) :: _, h0 => by
    simp only [WfRefineSig, Bool.and_eq_true] at h0 ⊢
    exact ⟨⟨wfRefineTyList_prefixDefTys h h0.1.1, wfRefineTy_prefixDefTys h h0.1.2⟩,
      wfRefineSig_prefixDefTys h h0.2⟩

private theorem applyLetExitExcept_error :
    ∀ (k : Nat) (msg : String), applyLetExitExcept k (.error msg) = .error msg
  | 0, _ => rfl
  | k + 1, msg => applyLetExitExcept_error k msg

private theorem applyLetExitExcept_imp {letExit : Nat} {x1 x2 : Except String Ty} {T : Ty}
    (himp : ∀ t0, x1 = .ok t0 → x2 = .ok t0)
    (hok : applyLetExitExcept letExit x1 = .ok T) :
    applyLetExitExcept letExit x2 = .ok T := by
  cases hx1 : x1 with
  | error err =>
    rw [hx1, applyLetExitExcept_error] at hok
    cases hok
  | ok t0 =>
    rw [hx1] at hok
    rw [himp t0 hx1]
    exact hok

private theorem except_bind_imp {α β : Type} {m1 m2 : Except String α} {f1 f2 : α → Except String β} {b : β}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hf : ∀ a, m1 = .ok a → f1 a = .ok b → f2 a = .ok b)
    (hok : (m1 >>= f1) = .ok b) :
    (m2 >>= f2) = .ok b := by
  cases hm1 : m1 with
  | error _ => rw [hm1] at hok; cases hok
  | ok a =>
    rw [hm1] at hok
    rw [hm a hm1]
    exact hf a hm1 hok

private theorem except_if_imp {α : Type} {c1 c2 : Bool} {x1 x2 : Except String α} {msg : String} {b : α}
    (hc : c1 = true → c2 = true)
    (hx : c1 = true → x1 = .ok b → x2 = .ok b)
    (hok : (if c1 then x1 else .error msg) = .ok b) :
    (if c2 then x2 else .error msg) = .ok b := by
  cases hc1 : c1 with
  | false => simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
  | true =>
    simp only [hc1, ↓reduceIte] at hok
    simp only [hc hc1, ↓reduceIte]
    exact hx hc1 hok

private theorem letExit_bind1 {α : Type} {letExit : Nat} {m1 m2 : Except String α}
    {f : α → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hok : applyLetExitExcept letExit (m1 >>= f) = .ok T) :
    applyLetExitExcept letExit (m2 >>= f) = .ok T :=
  applyLetExitExcept_imp (fun _ => except_bind_imp hm (fun _ _ h => h)) hok

private theorem letExit_bind2 {α β : Type} {letExit : Nat}
    {m1 m2 : Except String α} {n1 n2 : Except String β}
    {f : α → β → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hn : ∀ b, n1 = .ok b → n2 = .ok b)
    (hok : applyLetExitExcept letExit (do let a ← m1; let b ← n1; f a b) = .ok T) :
    applyLetExitExcept letExit (do let a ← m2; let b ← n2; f a b) = .ok T :=
  applyLetExitExcept_imp
    (fun _ => except_bind_imp hm (fun _ _ => except_bind_imp hn (fun _ _ h => h))) hok

private theorem letExit_bind3 {α β γ : Type} {letExit : Nat}
    {m1 m2 : Except String α} {n1 n2 : Except String β} {p1 p2 : Except String γ}
    {f : α → β → γ → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hn : ∀ b, n1 = .ok b → n2 = .ok b)
    (hp : ∀ c, p1 = .ok c → p2 = .ok c)
    (hok : applyLetExitExcept letExit (do let a ← m1; let b ← n1; let c ← p1; f a b c) = .ok T) :
    applyLetExitExcept letExit (do let a ← m2; let b ← n2; let c ← p2; f a b c) = .ok T :=
  applyLetExitExcept_imp
    (fun _ => except_bind_imp hm (fun _ _ =>
      except_bind_imp hn (fun _ _ => except_bind_imp hp (fun _ _ h => h)))) hok

mutual
theorem synthExprTR_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      synthExprTR Δ R D1 tvars ΓK ΓR Γ letExit e = .ok T →
      synthExprTR Δ R D2 tvars ΓK ΓR Γ letExit e = .ok T
  | _, _, _, _, _, .let_ _ _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine except_if_imp (fun hc => ?_) (fun _ h1 => ?_) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineTy_prefixDefTys hD hc.2⟩
    · cases hs : synthExprTR Δ R D1 _ _ _ _ 0 _ with
      | error _ => rw [hs] at h1; cases h1
      | ok valTy =>
        rw [hs] at h1
        rw [synthExprTR_prefixDefTys hD hs]
        exact except_if_imp id (fun _ => synthExprTR_prefixDefTys hD) h1
  | _, _, _, _, _, .seq _ _, _, h => by
    unfold synthExprTR at h ⊢
    cases hs : synthExprTR Δ R D1 _ _ _ _ 0 _ with
    | error _ => rw [hs] at h; cases h
    | ok _ =>
      rw [hs] at h
      rw [synthExprTR_prefixDefTys hD hs]
      exact synthExprTR_prefixDefTys hD h
  | _, _, _, _, _, .bvar _, _, h
  | _, _, _, _, _, .refVal _, _, h | _, _, _, _, _, .arrVal _, _, h => by
    unfold synthExprTR at h ⊢; exact h
  | _, _, _, _, _, .lit l, _, h => by
    cases l <;> (unfold synthExprTR at h ⊢; exact h)
  | _, _, _, _, _, .gvar i, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun t0 hg => ?_) h
    cases hd1 : D1[i]? with
    | none => rw [hd1] at hg; cases hg
    | some d1 =>
      rw [hd1] at hg
      obtain ⟨d2, hd2, hty⟩ := prefix_getElem?_map_ty hD hd1
      rw [hd2]
      dsimp only at hg ⊢
      rw [hty]
      exact hg
  | _, _, _, _, _, .lam _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineTyList_prefixDefTys hD hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | tvars, ΓK, ΓR, _, _, .recLam sig _ idx pArgs, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ h1 => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineSig_prefixDefTys hD hc.1.2⟩, wfRefinePolyArgs_prefixDefTys hD hc.2⟩
    · cases hs : sig[idx]? with
      | none => rw [hs] at h1; cases h1
      | some triple =>
        rcases triple with ⟨pbs, ps, rt⟩
        rw [hs] at h1; dsimp only at h1 ⊢
        cases ha : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => rw [ha] at h1; cases h1
        | some _ =>
          rw [ha] at h1; dsimp only at h1 ⊢
          exact except_bind_imp (fun _ => checkRecBodies_prefixDefTys hD) (fun _ _ h0 => h0) h1
  | _, _, _, _, _, .letrec _ _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineSig_prefixDefTys hD hc.2⟩
    · exact except_bind_imp (fun _ => checkRecBodies_prefixDefTys hD)
        (fun _ _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0))
  | _, _, _, _, _, .methVal _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hc.1.1.1, wfRefineTy_prefixDefTys hD hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .tyLam _, _, h | _, _, _, _, _, .keyLam _ _, _, h
  | _, _, _, _, _, .rowLam _ _, _, h | _, _, _, _, _, .keyApp _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_if_imp id (fun _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0))) h
  | _, _, _, _, _, .isAdt adtId _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ h1 => ?_) h
    by_cases hlt : adtId < Δ.length
    · simp only [hlt, ↓reduceIte] at h1 ⊢
      exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0) h1
    · simp only [hlt, ↓reduceIte] at h1; cases h1
  | _, _, _, _, _, .isVariant adtId varIdx _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some adt =>
      rw [hd] at h1; dsimp only at h1 ⊢
      by_cases hlt : varIdx < adt.variants.length
      · simp only [hlt, ↓reduceIte] at h1 ⊢
        exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0) h1
      · simp only [hlt, ↓reduceIte] at h1; cases h1
  | _, _, _, _, _, .unfold _, _, h | _, _, _, _, _, .tupleGet _ _, _, h
  | _, _, _, _, _, .getField _ _, _, h | _, _, _, _, _, .getFieldDirect _ _, _, h
  | _, _, _, _, _, .rowColCount _, _, h | _, _, _, _, _, .tableEmptyFromRow _, _, h
  | _, _, _, _, _, .tableLen _, _, h | _, _, _, _, _, .tableColCount _, _, h
  | _, _, _, _, _, .tableEmpty _, _, h | _, _, _, _, _, .deref _, _, h
  | _, _, _, _, _, .rawArrayLen _, _, h | _, _, _, _, _, .raise _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind1 (fun _ => synthExprTR_prefixDefTys hD) h
  | _, _, _, _, _, .tyApp _ _, _, h | _, _, _, _, _, .tableEmpty1 _ _, _, h
  | _, _, _, _, _, .allocRef _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineTy_prefixDefTys hD hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .sub _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineTy_prefixDefTys hD hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .rowApp _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineSchema_prefixDefTys hD hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .fold muTy _, _, h => by
    unfold synthExprTR at h ⊢
    cases muTy <;> try (rw [applyLetExitExcept_error] at h; cases h)
    dsimp only at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineTy_prefixDefTys hD hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .tuple _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind1 (fun _ => synthTupleList_prefixDefTys hD) h
  | _, _, _, _, _, .record _ _, _, h | _, _, _, _, _, .rowLit _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_if_imp id (fun _ => except_bind_imp (fun _ => synthFieldList_prefixDefTys hD) (fun _ _ h0 => h0))) h
  | _, _, _, _, _, .recExtend _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_if_imp id (fun _ =>
        except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
          (fun _ _ => except_bind_imp (fun _ => synthFieldList_prefixDefTys hD) (fun _ _ h0 => h0)))) h
  | _, _, _, _, _, .instFields _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨hc.1, wfRefineFieldInsts_prefixDefTys hD hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .asTag _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_if_imp id (fun _ =>
        except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
          (fun _ _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)))) h
  | _, _, _, _, _, .rowLit1 _ _, _, h | _, _, _, _, _, .rowGet _ _, _, h
  | _, _, _, _, _, .rowHas _ _, _, h | _, _, _, _, _, .rowColNameN _ _, _, h
  | _, _, _, _, _, .tableColNameN _ _, _, h | _, _, _, _, _, .tableRowN _ _, _, h
  | _, _, _, _, _, .tableAddRow _ _, _, h | _, _, _, _, _, .tableStack _ _, _, h
  | _, _, _, _, _, .tableHConcat _ _, _, h | _, _, _, _, _, .tableDrop _ _, _, h
  | _, _, _, _, _, .setRef _ _, _, h | _, _, _, _, _, .rawArrayGet _ _, _, h
  | _, _, _, _, _, .tryCatch _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind2 (fun _ => synthExprTR_prefixDefTys hD) (fun _ => synthExprTR_prefixDefTys hD) h
  | _, _, _, _, _, .tableLit _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineTyList_prefixDefTys hD hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => checkTableRows_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .allocUninit _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ h0 => h0)) h
    simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, wfRefineTy_prefixDefTys hD hc.1.2⟩, hc.2⟩
  | _, _, _, _, _, .if_ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ =>
        except_if_imp id (fun _ =>
          except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
            (fun _ _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0))))) h
  | _, _, _, _, _, .tableCell _ _ _, _, h | _, _, _, _, _, .tableCellIndex _ _ _, _, h
  | _, _, _, _, _, .tableReplaceCol _ _ _, _, h | _, _, _, _, _, .tableRename _ _ _, _, h
  | _, _, _, _, _, .rawArraySet _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind3 (fun _ => synthExprTR_prefixDefTys hD)
      (fun _ => synthExprTR_prefixDefTys hD) (fun _ => synthExprTR_prefixDefTys hD) h
  | _, _, _, _, _, .tableRow _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun tblTy0 _ h1 => ?_)) h
    cases hu : unfoldRefineHead tblTy0 <;> rw [hu] at h1 <;> try (cases h1; done)
    rename_i s
    cases s with
    | mk es tl ord =>
      cases tl <;> cases ord <;> try (cases h1; done)
      dsimp only at h1 ⊢
      exact except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ h0 => h0) h1
  | _, _, _, _, _, .tableSelect _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp (fun _ =>
      except_if_imp id (fun _ =>
        except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
          (fun _ _ => except_bind_imp (fun _ => synthTupleList_prefixDefTys hD) (fun _ _ h0 => h0)))) h
  | _, _, _, _, _, .rawArrayLit _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineTy_prefixDefTys hD hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .rawArrayOf _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, wfRefineTy_prefixDefTys hD hc.1.2⟩, hc.2⟩
    · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
        (fun _ _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0))
  | _, _, _, _, _, .adtCtor adtId varIdx _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some adt =>
      rw [hd] at h1; dsimp only at h1 ⊢
      cases hv : adt.variants[varIdx]? with
      | none => rw [hv] at h1; cases h1
      | some _ =>
        rw [hv] at h1; dsimp only at h1 ⊢
        refine except_if_imp id (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h1
        · simp only [Bool.and_eq_true] at hc ⊢
          exact ⟨⟨⟨hc.1.1.1, wfRefineTyList_prefixDefTys hD hc.1.1.2⟩, hc.1.2⟩,
            wfRefineTyVars_prefixDefTys hD hc.2⟩
        · exact except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .cases_ adtId _ _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some _ =>
      rw [hd] at h1; dsimp only at h1 ⊢
      refine except_if_imp id (fun _ => except_if_imp (fun hc => ?_) (fun _ => ?_)) h1
      · simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨⟨⟨⟨hc.1.1.1.1.1, wfRefineTyList_prefixDefTys hD hc.1.1.1.1.2⟩, hc.1.1.1.2⟩,
          hc.1.1.2⟩, wfRefineTy_prefixDefTys hD hc.1.2⟩,
          wfRefineTyVars_prefixDefTys hD hc.2.1, hc.2.2⟩
      · exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
          (fun _ _ => except_if_imp id (fun _ =>
            except_bind_imp (fun _ => checkCasesBranches_prefixDefTys hD)
              (fun _ _ => except_bind_imp (fun _ => checkCasesElse_prefixDefTys hD) (fun _ _ h0 => h0))))
  | _, _, _, _, _, .app _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun fnTy0 _ h1 => ?_)) h
    cases hu : unfoldRefineHead fnTy0 <;> rw [hu] at h1 <;> try (cases h1; done)
    dsimp only at h1 ⊢
    exact except_if_imp id (fun _ =>
      except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ h0 => h0)) h1
  | _, _, _, _, _, .primApp p args, _, h => by
    unfold synthExprTR at h ⊢
    cases hp1 : isStructEq2Prim p with
    | some _ =>
      rw [hp1] at h; dsimp only at h ⊢
      cases args with
      | nil => rw [applyLetExitExcept_error] at h; cases h
      | cons _ es1 =>
        cases es1 with
        | nil => rw [applyLetExitExcept_error] at h; cases h
        | cons _ es2 =>
          cases es2 with
          | nil =>
            exact letExit_bind2 (fun _ => synthExprTR_prefixDefTys hD) (fun _ => synthExprTR_prefixDefTys hD) h
          | cons _ _ => rw [applyLetExitExcept_error] at h; cases h
    | none =>
      rw [hp1] at h; dsimp only at h ⊢
      cases hp2 : isStructWithin3Prim p with
      | some _ =>
        rw [hp2] at h; dsimp only at h ⊢
        cases args with
        | nil => rw [applyLetExitExcept_error] at h; cases h
        | cons _ es1 =>
          cases es1 with
          | nil => rw [applyLetExitExcept_error] at h; cases h
          | cons _ es2 =>
            cases es2 with
            | nil => rw [applyLetExitExcept_error] at h; cases h
            | cons _ es3 =>
              cases es3 with
              | nil =>
                exact letExit_bind3 (fun _ => synthExprTR_prefixDefTys hD)
                  (fun _ => synthExprTR_prefixDefTys hD) (fun _ => synthExprTR_prefixDefTys hD) h
              | cons _ _ => rw [applyLetExitExcept_error] at h; cases h
      | none =>
        rw [hp2] at h; dsimp only at h ⊢
        exact letExit_bind1 (fun _ => checkArgList_prefixDefTys hD) h
  | _, _, _, _, _, .eqStep _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ => except_if_imp id (fun _ => ?_)) h
    exact except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ h0 => h0)
  | _, _, _, _, _, .unverifiedCast ty _ _ _, _, h
  | _, _, _, _, _, .verifiedCast ty _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp (fun _ h1 => ?_) h
    cases ty with
    | refine rId _ _ _ =>
      dsimp only at h1 ⊢
      refine except_if_imp (fun hc => ?_) (fun _ h2 => ?_) h1
      · simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨hc.1, wfRefineTy_prefixDefTys hD hc.2⟩
      · cases hR : R[rId]? with
        | none => rw [hR] at h2; cases h2
        | some _ =>
          rw [hR] at h2; dsimp only at h2 ⊢
          exact except_if_imp id (fun _ =>
            except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
              (fun _ _ => except_if_imp id (fun _ =>
                except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0)))) h2
    | _ => cases h1

theorem synthTupleList_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      synthTupleList Δ R D1 tvars ΓK ΓR Γ es = .ok ts →
      synthTupleList Δ R D2 tvars ΓK ΓR Γ es = .ok ts
  | _, _, _, _, [], _, h => h
  | _, _, _, _, _ :: _, _, h => by
    unfold synthTupleList at h ⊢
    exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
      (fun _ _ => except_bind_imp (fun _ => synthTupleList_prefixDefTys hD) (fun _ _ h0 => h0)) h

theorem synthFieldList_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D1 tvars ΓK ΓR Γ fs = .ok fts →
      synthFieldList Δ R D2 tvars ΓK ΓR Γ fs = .ok fts
  | _, _, _, _, [], _, h => h
  | _, _, _, _, (_, _) :: _, _, h => by
    unfold synthFieldList at h ⊢
    exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
      (fun _ _ => except_bind_imp (fun _ => synthFieldList_prefixDefTys hD) (fun _ _ h0 => h0)) h

theorem checkArgList_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty} {u : Unit},
      checkArgList Δ R D1 tvars ΓK ΓR Γ es ts = .ok u →
      checkArgList Δ R D2 tvars ΓK ΓR Γ es ts = .ok u
  | _, _, _, _, [], [], _, h => h
  | _, _, _, _, [], _ :: _, _, h | _, _, _, _, _ :: _, [], _, h => by cases h
  | _, _, _, _, _ :: _, _ :: _, _, h => by
    unfold checkArgList at h ⊢
    exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
      (fun _ _ => except_if_imp id (fun _ => checkArgList_prefixDefTys hD)) h

theorem checkTableRows_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rs : List (List Expr)} {colTys : List Ty} {u : Unit},
      checkTableRows Δ R D1 tvars ΓK ΓR Γ rs colTys = .ok u →
      checkTableRows Δ R D2 tvars ΓK ΓR Γ rs colTys = .ok u
  | _, _, _, _, [], _, _, h => h
  | _, _, _, _, _ :: _, _, _, h => by
    unfold checkTableRows at h ⊢
    exact except_bind_imp (fun _ => checkArgList_prefixDefTys hD) (fun _ _ => checkTableRows_prefixDefTys hD) h

theorem checkRecBodies_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr} {u : Unit},
      checkRecBodies Δ R D1 k tvars ΓK ΓR Γ_rec ss bs = .ok u →
      checkRecBodies Δ R D2 k tvars ΓK ΓR Γ_rec ss bs = .ok u
  | _, _, _, _, _, [], [], _, h => h
  | _, _, _, _, _, _ :: _, [], _, h | _, _, _, _, _, [], _ :: _, _, h => by cases h
  | _, tvars, ΓK, ΓR, Γ_rec, (pbs, _, _) :: _, _ :: _, _, h => by
    unfold checkRecBodies at h ⊢; dsimp only at h ⊢
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      rw [hep] at h
      dsimp only at h ⊢
      exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
        (fun _ _ => except_if_imp id (fun _ => checkRecBodies_prefixDefTys hD)) h

theorem checkCasesBranches_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty}
      {brs : List (Nat × Expr)} {u : Unit},
      checkCasesBranches Δ R D1 tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok u →
      checkCasesBranches Δ R D2 tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok u
  | _, _, _, _, _, _, _, [], _, h => h
  | _, _, _, _, adt, _, _, (vIdx, _) :: _, _, h => by
    unfold checkCasesBranches at h ⊢
    cases hv : adt.variants[vIdx]? with
    | none => rw [hv] at h; cases h
    | some _ =>
      rw [hv] at h; dsimp only at h ⊢
      exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD)
        (fun _ _ => except_if_imp id (fun _ => checkCasesBranches_prefixDefTys hD)) h

theorem checkCasesElse_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty)) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {numVars : Nat} {brs : List (Nat × Expr)}
      {retTy : Ty} {eb : Option Expr} {u : Unit},
      checkCasesElse Δ R D1 tvars ΓK ΓR Γ numVars brs retTy eb = .ok u →
      checkCasesElse Δ R D2 tvars ΓK ΓR Γ numVars brs retTy eb = .ok u
  | _, _, _, _, _, _, _, none, _, h => h
  | _, _, _, _, _, _, _, some _, _, h => by
    unfold checkCasesElse at h ⊢
    exact except_bind_imp (fun _ => synthExprTR_prefixDefTys hD) (fun _ _ h0 => h0) h
end

theorem synthExpr_prefixDefTys {Δ : Adts} {R : Refines} {D1 D2 : Defs}
    (hD : D1.map (·.ty) <+: D2.map (·.ty))
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : synthExpr Δ R D1 tvars ΓK ΓR Γ e = .ok T) :
    synthExpr Δ R D2 tvars ΓK ΓR Γ e = .ok T :=
  synthExprTR_prefixDefTys hD h

theorem DynStepFnStar.strip_one_to_val {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 v : DynExpr}
    (hnv : isDynVal e0 = false)
    (hstep : dynStepFn Δ D σ0 a0 e0 = some (σ1, a1, .step e1))
    (hstar : DynStepFnStar Δ D σ0 a0 e0 σ2 a2 v)
    (hv : isDynVal v = true) :
    DynStepFnStar Δ D σ1 a1 e1 σ2 a2 v := by
  cases hstar with
  | refl => rw [hnv] at hv; cases hv
  | head _ hs hrest =>
    rw [hstep] at hs
    simp only [Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs
    rcases hs with ⟨rfl, rfl, rfl⟩
    exact hrest

theorem DynStepFnStar.strip_prefix_to_val {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 e1 v : DynExpr}
    (hpre : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1)
    (hstar : DynStepFnStar Δ D σ0 a0 e0 σ2 a2 v)
    (hv : isDynVal v = true) :
    DynStepFnStar Δ D σ1 a1 e1 σ2 a2 v := by
  induction hpre with
  | refl => exact hstar
  | head hnv hstep _ ih =>
    exact ih (DynStepFnStar.strip_one_to_val hnv hstep hstar hv)

theorem DynStepFnStar.det_to_val {Δ : Adts} {D : DynDefs}
    {σ0 σ1 σ2 : DynStore} {a0 a1 a2 : Nat} {e0 v1 v2 : DynExpr}
    (h1 : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 v1)
    (hv1 : isDynVal v1 = true)
    (h2 : DynStepFnStar Δ D σ0 a0 e0 σ2 a2 v2)
    (hv2 : isDynVal v2 = true) :
    σ1 = σ2 ∧ a1 = a2 ∧ v1 = v2 := by
  have htail := DynStepFnStar.strip_prefix_to_val h1 h2 hv2
  cases htail with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | head hnv => rw [hv1] at hnv; cases hnv

theorem rtDynStoreFree_preserved_star {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr}
    (he0 : rtDynStoreFree defPure e0 = true)
    (hstar : DynStepFnStar Δ D σ0 a0 e0 σ1 a1 e1) :
    rtDynStoreFree defPure e1 = true := by
  induction hstar with
  | refl => exact he0
  | head _ hstep _ ih =>
    obtain ⟨_, hout, _⟩ := rtDynStoreFree_dynStepFn_pure hDefs he0 hstep
    exact ih (hout _ rfl)

theorem evalPureTrue_let_stepStar_val {Δ : Adts} {D : DynDefs} {defPure : Nat → Bool}
    (hDefs : DynDefsStoreFreeOn D defPure)
    {val cond : DynExpr}
    (hvalSf : rtDynStoreFree defPure val = true)
    (hcondSf : rtDynStoreFree defPure cond = true)
    (hlet : EvalPureTrue Δ D (.let_ val cond))
    {σ0 σ1 : DynStore} {a0 a1 : Nat} {v1 : DynExpr}
    (hstar : DynStepFnStar Δ D σ0 a0 val σ1 a1 v1)
    (hv1 : isDynVal v1 = true) :
    EvalPureTrue Δ D (dynSubstList Δ [v1] cond) := by
  obtain ⟨_, hvalPure⟩ := dynStepFnStar_to_pureRed_of_rtDynStoreFree hDefs hvalSf hstar
  obtain ⟨a2, hletRed⟩ := hlet a0
  obtain ⟨a1', v1', hv1', hvalPure', hcondPure⟩ := PureRed.let_inv_val hletRed rfl
  obtain ⟨_, haEq, hvEq⟩ := DynStepFnStar.det_to_val
    (hvalPure.to_dynStepFnStar []) hv1 (hvalPure'.to_dynStepFnStar []) hv1'
  subst haEq; subst hvEq
  have hv1Sf : rtDynStoreFree defPure v1 = true :=
    rtDynStoreFree_preserved_star hDefs hvalSf hstar
  have hsubSf : rtDynStoreFree defPure (dynSubstList Δ [v1] cond) = true := by
    have hlistSf : dynExprListStoreFreeParam true defPure [v1] = true := by
      simp [dynExprListStoreFreeParam, rtDynStoreFree] at hv1Sf ⊢
      exact hv1Sf
    exact dynExprStoreFreeParam_dynSubstList true defPure Δ hlistSf hcondSf
  intro a_any
  obtain ⟨a_out, u, hred, hsim⟩ := PureRed.scrubSim hDefs hcondPure hsubSf (ScrubSim.refl _) a_any
  have hu : u = .lit (.bool true) := by
    cases u <;> simp [ScrubSim, scrubAllocIds] at hsim
    rename_i l
    cases l <;> simp at hsim
    subst hsim; rfl
  subst hu
  exact ⟨a_out, hred⟩

private theorem eraseExpr_peelSubOnly : ∀ (e : Expr), eraseExpr (peelSubOnly e) = eraseExpr e
  | .sub inner _ => eraseExpr_peelSubOnly inner
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyLam _ | .tyApp _ _ | .keyLam _ _ | .keyApp _ _ | .rowLam _ _ | .rowApp _ _
  | .fold _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _ | .record _ _ | .recExtend _ _
  | .instFields _ _ | .getField _ _ | .getFieldDirect _ _ | .rowLit _ _ | .rowLit1 _ _
  | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _ | .tableLit _ _ _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _ | .arrVal _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _
  | .rawArrayLen _ | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _
  | .isVariant _ _ _ | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _
  | .let_ _ _ _ | .if_ _ _ _ | .seq _ _ | .tryCatch _ _ | .raise _
  | .unverifiedCast _ _ _ _ | .verifiedCast _ _ _ _ => rfl

private theorem eraseExpr_peelValArgExpr : ∀ (e : Expr), eraseExpr (peelValArgExpr e) = eraseExpr e
  | .sub inner _ => eraseExpr_peelValArgExpr inner
  | .tyApp inner _ => eraseExpr_peelValArgExpr inner
  | .keyApp inner _ => eraseExpr_peelValArgExpr inner
  | .rowApp inner _ => eraseExpr_peelValArgExpr inner
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ | .fold _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _
  | .record _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _ | .arrVal _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _
  | .rawArrayLen _ | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _
  | .isVariant _ _ _ | .asTag _ _ _ | .app _ _ | .primApp _ _ | .eqStep _ _ _ _
  | .let_ _ _ _ | .if_ _ _ _ | .seq _ _ | .tryCatch _ _ | .raise _
  | .unverifiedCast _ _ _ _ | .verifiedCast _ _ _ _ => rfl

private theorem extractPredFnGvar_eraseExpr :
    ∀ {fn : Expr} {fnIdx : Nat} {fnTyArgs : List Ty},
      extractPredFnGvar fn = some (fnIdx, fnTyArgs) →
      eraseExpr fn = .gvar fnIdx
  | .sub inner _, _, _, h => extractPredFnGvar_eraseExpr (fn := inner) h
  | .gvar _, _, _, h => by simp [extractPredFnGvar] at h; rw [← h.1]; rfl
  | .tyApp inner _, _, _, h => by
    dsimp only [extractPredFnGvar] at h
    cases hex : extractPredFnGvar inner with
    | none => rw [hex] at h; cases h
    | some p =>
      rw [hex] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact extractPredFnGvar_eraseExpr (fn := inner) hex
  | .bvar _, _, _, h | .lit _, _, _, h | .lam _ _, _, _, h | .recLam _ _ _ _, _, _, h
  | .letrec _ _ _, _, _, h | .methVal _ _, _, _, h | .tyLam _, _, _, h | .keyLam _ _, _, _, h
  | .keyApp _ _, _, _, h | .rowLam _ _, _, _, h | .rowApp _ _, _, _, h | .fold _ _, _, _, h
  | .unfold _, _, _, h | .tuple _ _, _, _, h | .tupleGet _ _, _, _, h | .record _ _, _, _, h
  | .recExtend _ _, _, _, h | .instFields _ _, _, _, h | .getField _ _, _, _, h
  | .getFieldDirect _ _, _, _, h | .rowLit _ _, _, _, h | .rowLit1 _ _, _, _, h
  | .rowGet _ _, _, _, h | .rowHas _ _, _, _, h | .rowColCount _, _, _, h
  | .rowColNameN _ _, _, _, h | .tableLit _ _ _ _, _, _, h | .tableEmpty1 _ _, _, _, h
  | .tableEmptyFromRow _, _, _, h | .tableLen _, _, _, h | .tableColCount _, _, _, h
  | .tableColNameN _ _, _, _, h | .tableRowN _ _, _, _, h | .tableCell _ _ _, _, _, h
  | .tableCellIndex _ _ _, _, _, h | .tableRow _ _, _, _, h | .tableEmpty _, _, _, h
  | .tableAddRow _ _, _, _, h | .tableStack _ _, _, _, h | .tableHConcat _ _, _, _, h
  | .tableReplaceCol _ _ _, _, _, h | .tableDrop _ _, _, _, h | .tableRename _ _ _, _, _, h
  | .tableSelect _ _, _, _, h | .refVal _, _, _, h | .allocRef _ _, _, _, h
  | .allocUninit _, _, _, h | .deref _, _, _, h | .setRef _ _, _, _, h | .arrVal _, _, _, h
  | .rawArrayLit _ _, _, _, h | .rawArrayOf _ _ _, _, _, h | .rawArrayGet _ _, _, _, h
  | .rawArraySet _ _ _, _, _, h | .rawArrayLen _, _, _, h | .adtCtor _ _ _ _ _, _, _, h
  | .cases_ _ _ _ _ _ _, _, _, h | .isAdt _ _, _, _, h | .isVariant _ _ _, _, _, h
  | .asTag _ _ _, _, _, h | .app _ _, _, _, h | .primApp _ _, _, _, h | .eqStep _ _ _ _, _, _, h
  | .let_ _ _ _, _, _, h | .if_ _ _ _, _, _, h | .seq _ _, _, _, h | .tryCatch _ _, _, _, h
  | .raise _, _, _, h | .unverifiedCast _ _ _ _, _, _, h | .verifiedCast _ _ _ _, _, _, h => by
    cases h

private theorem extractArgValIdx_eraseExpr {e : Expr} :
    (∀ {idx : Nat}, extractArgValIdx e = some (.local idx) → eraseExpr e = .bvar idx) ∧
    (∀ {defIdx : Nat}, extractArgValIdx e = some (.global defIdx false) → eraseExpr e = .gvar defIdx) := by
  rw [← eraseExpr_peelValArgExpr e]
  unfold extractArgValIdx
  cases peelValArgExpr e <;> simp [eraseExpr]

theorem resolveRefineValArgs_of_wf {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr}
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    ∀ {valArgs : List ValIndex},
      valArgs.all (WfRefineValIndex D Γ.length [] false) = true →
      ∃ argExprs,
        resolveRefineValArgs (wBase w).defs1 γ1 [] valArgs = some argExprs ∧
        ∀ u ∈ argExprs, isDynVal u = true
  | [], _ => ⟨[], rfl, fun _ h => nomatch h⟩
  | va :: rest, hall => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨tailEs, htail, htailVal⟩ := resolveRefineValArgs_of_wf hG hL hall.2
    have hhead : ∃ e, resolveRefineValIndex (wBase w).defs1 γ1 [] va = some e ∧ isDynVal e = true := by
      cases va with
      | «local» idx =>
        have hlt : idx < Γ.length := decide_eq_true_iff.mp hall.1
        have ht : Γ[idx]? = some Γ[idx] := List.getElem?_eq_getElem hlt
        obtain ⟨u1, _, hu1, _, hvu1, _⟩ := hL.2.2 idx Γ[idx] ht
        exact ⟨u1, hu1, hvu1⟩
      | param ad _ => simp [WfRefineValIndex] at hall
      | global defIdx hasSelf =>
        cases hasSelf with
        | true => cases hall.1
        | false =>
          dsimp only [WfRefineValIndex] at hall
          cases hd : D[defIdx]? with
          | none => rw [hd] at hall; cases hall.1
          | some d =>
            obtain ⟨u1, _, hu1, _, hvu1, _⟩ := hG.1 defIdx d hd
            exact ⟨u1, hu1, hvu1⟩
      | unres => cases hall.1
    obtain ⟨e, he, hve⟩ := hhead
    refine ⟨e :: tailEs, ?_, fun u hu => ?_⟩
    · simp [resolveRefineValArgs, he, htail]
    · rcases List.mem_cons.mp hu with rfl | hm
      · exact hve
      · exact htailVal u hm

private theorem dynStepArgList_val_prefix_step {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} {e e' : DynExpr} (rest : List DynExpr)
    (hnv : isDynVal e = false)
    (hstep : dynStepFn Δ D σ a e = some (σ', a', .step e')) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ a (vs ++ e :: rest) = .stepped σ' a' vs e' rest
  | [], _ => by simp [dynStepArgList, hnv, hstep]
  | v :: vs, hvs => by
    have hv : isDynVal v = true := hvs v List.mem_cons_self
    have hrest := dynStepArgList_val_prefix_step rest hnv hstep
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    simp [dynStepArgList, hv, hrest]

private theorem dynStepArgList_val_prefix_err {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} {e : DynExpr} {err : DynErr} {optV : Option DynExpr}
    (rest : List DynExpr)
    (hnv : isDynVal e = false)
    (herr : dynStepFn Δ D σ a e = some (σ', a', .err err optV)) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ a (vs ++ e :: rest) = .errored σ' a' err optV
  | [], _ => by simp [dynStepArgList, hnv, herr]
  | v :: vs, hvs => by
    have hv : isDynVal v = true := hvs v List.mem_cons_self
    have hrest := dynStepArgList_val_prefix_err rest hnv herr
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    simp [dynStepArgList, hv, hrest]

private theorem app_resolve_matchCastValArgs {Δ : Adts} {defs1 : DynDefs}
    {γ1 : List DynExpr} {v1 fval : DynExpr}
    (hfval : isDynVal fval = true)
    (hv1 : isDynVal v1 = true)
    (hγVal : ∀ u ∈ γ1, isDynVal u = true)
    (σ : DynStore) (a : Nat) :
    ∀ {valArgs : List ValIndex} {callArgs : List Expr} {argExprs : List DynExpr} {vsPre : List DynExpr},
      (∀ u ∈ vsPre, isDynVal u = true) →
      resolveRefineValArgs defs1 γ1 [] valArgs = some argExprs →
      (∀ u ∈ argExprs, isDynVal u = true) →
      matchCastValArgs valArgs callArgs = true →
      DynStepFnStar Δ defs1 σ a
        (.app fval (vsPre ++ (eraseExprList callArgs).map (dynSubstList Δ (v1 :: γ1))))
        σ a (.app fval (vsPre ++ argExprs ++ [v1]))
  | [], [lastArg], argExprs, vsPre, _, hres, _, hm => by
    simp only [resolveRefineValArgs, Option.some.injEq] at hres
    subst hres
    dsimp only [matchCastValArgs] at hm
    have her : eraseExpr lastArg = .bvar 0 := by
      rw [← eraseExpr_peelSubOnly lastArg]
      cases hp : peelSubOnly lastArg <;> simp only [hp] at hm ⊢ <;> try cases hm
      rename_i idx0
      cases idx0 with
      | zero => rfl
      | succ _ => cases hm
    simp [eraseExprList, her, dynSubstList, dynSubst, dynSubstEnv, List.append_nil]
    exact .refl _ _ _
  | [], [], _, _, _, _, _, hm => by cases hm
  | [], _ :: _ :: _, _, _, _, _, _, hm => by cases hm
  | _ :: _, [], _, _, _, _, _, hm => by cases hm
  | va :: vas, arg :: args, _, vsPre, hvsPre, hres, hargVals, hm => by
    simp only [matchCastValArgs, Bool.and_eq_true] at hm
    dsimp only [resolveRefineValArgs] at hres
    cases h1 : resolveRefineValIndex defs1 γ1 [] va with
    | none => rw [h1] at hres; cases hres
    | some u =>
      rw [h1] at hres
      cases h2 : resolveRefineValArgs defs1 γ1 [] vas with
      | none => rw [h2] at hres; cases hres
      | some restEs =>
        rw [h2] at hres
        injection hres with heq; subst heq
        have huVal : isDynVal u = true := hargVals u List.mem_cons_self
        have hrestVals : ∀ x ∈ restEs, isDynVal x = true :=
          fun x hx => hargVals x (List.mem_cons_of_mem _ hx)
        have hvsPre' : ∀ x ∈ vsPre ++ [u], isDynVal x = true := by
          intro x hx
          rcases List.mem_append.mp hx with hxp | hxu
          · exact hvsPre x hxp
          · simp only [List.mem_singleton] at hxu; subst hxu; exact huVal
        have ih := app_resolve_matchCastValArgs (Δ := Δ) hfval hv1 hγVal σ a hvsPre' h2 hrestVals hm.2
        simp only [List.append_assoc, List.singleton_append] at ih
        cases va with
        | «local» idx =>
          dsimp only [matchCastValArg] at hm
          rw [beq_iff_eq] at hm
          have her : eraseExpr arg = .bvar (idx + 1) := extractArgValIdx_eraseExpr.1 hm.1
          dsimp only [resolveRefineValIndex] at h1
          have hlt : idx < γ1.length := (List.getElem?_eq_some_iff.mp h1).1
          have hlt1 : idx + 1 < (v1 :: γ1).length := by simp; omega
          have hsub : dynSubstList Δ (v1 :: γ1) (.bvar (idx + 1)) = u := by
            simp only [dynSubstList, dynSubst, dynSubstEnv, hlt1, ↓reduceDIte, List.getElem_cons_succ]
            have hget := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans h1)
            exact hget
          simp only [eraseExprList, List.map_cons, her, hsub]
          exact by simpa only [List.append_assoc, List.cons_append] using ih
        | global defIdx hasSelf =>
          cases hasSelf with
          | true => cases hm.1
          | false =>
            dsimp only [matchCastValArg] at hm
            rw [beq_iff_eq] at hm
            have her : eraseExpr arg = .gvar defIdx := extractArgValIdx_eraseExpr.2 hm.1
            dsimp only [resolveRefineValIndex] at h1
            have hsub : dynSubstList Δ (v1 :: γ1) (.gvar defIdx) = .gvar defIdx := rfl
            simp only [eraseExprList, List.map_cons, her, hsub]
            have hstep1 : dynStepFn Δ defs1 σ a
                (.app fval (vsPre ++ .gvar defIdx :: (eraseExprList args).map (dynSubstList Δ (v1 :: γ1)))) =
                some (σ, a, .step
                  (.app fval (vsPre ++ u :: (eraseExprList args).map (dynSubstList Δ (v1 :: γ1))))) := by
              have hargStep := dynStepArgList_val_prefix_step
                (Δ := Δ) (D := defs1) (σ := σ) (σ' := σ) (a := a) (a' := a)
                ((eraseExprList args).map (dynSubstList Δ (v1 :: γ1)))
                (e := .gvar defIdx) (e' := u) rfl (by simp [dynStepFn, h1]) hvsPre
              simp [dynStepFn, hfval, hargStep]
            exact .head rfl hstep1 (by simpa only [List.append_assoc, List.cons_append] using ih)
        | param _ _ => cases hm.1
        | unres => cases hm.1

private theorem eraseExprList_eq_map : ∀ (es : List Expr), eraseExprList es = es.map eraseExpr
  | [] => rfl
  | e :: es => congrArg (eraseExpr e :: ·) (eraseExprList_eq_map es)

private theorem dynSubstExprs_eq_map (Δ : Adts) (σ : Nat → DynExpr) :
    ∀ (es : List DynExpr), dynSubstExprs Δ σ es = es.map (dynSubst Δ σ)
  | [] => rfl
  | e :: es => congrArg (dynSubst Δ σ e :: ·) (dynSubstExprs_eq_map Δ σ es)

theorem checkRefineCastCond_to_refineSide1Holds {Δ : Adts} {R : Refines}
    {rId : Nat} {rd : RefineDecl} {tyArgs : List Ty} {valArgs : List ValIndex}
    {cond : Expr} {defs1 : DynDefs} {γ1 : List DynExpr} {v1 : DynExpr}
    {argExprs : List DynExpr}
    (hR : R[rId]? = some rd)
    (hchk : checkRefineCastCond rd tyArgs valArgs cond = true)
    (hres : resolveRefineValArgs defs1 γ1 [] valArgs = some argExprs)
    (hargVals : ∀ u ∈ argExprs, isDynVal u = true)
    (hγVal : ∀ u ∈ γ1, isDynVal u = true)
    (hv1 : isDynVal v1 = true)
    (hdefsVal : ∀ (i : Nat) (d : DynExpr), defs1[i]? = some d → isDynVal d = true)
    {σ0 σ1 : DynStore} {a0 a1 : Nat}
    (hstar : DynStepFnStar Δ defs1 σ0 a0 (dynSubstList Δ (v1 :: γ1) (eraseExpr cond)) σ1 a1 (.lit (.bool true))) :
    RefineSide1Holds Δ R rId valArgs γ1 [] defs1 v1 := by
  unfold RefineSide1Holds
  rw [hres, hR]
  dsimp only
  unfold checkRefineCastCond at hchk
  cases hp : rd.predDefIdx with
  | none => trivial
  | some predIdx =>
    rw [hp] at hchk
    dsimp only at hchk ⊢
    cases hpeel : peelSubOnly cond <;> rw [hpeel] at hchk <;> try cases hchk
    rename_i fn callArgs
    dsimp only at hchk
    cases hex : extractPredFnGvar fn with
    | none => rw [hex] at hchk; cases hchk
    | some pair =>
      rcases pair with ⟨fnIdx, fnTyArgs⟩
      rw [hex] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨rfl, _⟩, hmatch⟩
      have herCond : eraseExpr cond = .app (.gvar fnIdx) (eraseExprList callArgs) := by
        rw [← eraseExpr_peelSubOnly cond, hpeel]
        simp [eraseExpr, extractPredFnGvar_eraseExpr hex]
      have hsubCond : dynSubstList Δ (v1 :: γ1) (eraseExpr cond) =
          .app (.gvar fnIdx) ((eraseExprList callArgs).map (dynSubstList Δ (v1 :: γ1))) := by
        rw [herCond]
        dsimp only [dynSubstList, dynSubst]
        rw [dynSubstExprs_eq_map]; rfl
      rw [hsubCond] at hstar
      cases hstar with
      | head _ hs0 hstarRest =>
        dsimp only [dynStepFn, isDynVal] at hs0
        simp only [Bool.false_eq_true, ↓reduceIte] at hs0
        cases hfnDef : defs1[fnIdx]? with
        | none => simp [hfnDef] at hs0
        | some fval =>
          simp only [hfnDef, Option.some.injEq, Prod.mk.injEq, DynStepOutcome.step.injEq] at hs0
          rcases hs0 with ⟨rfl, rfl, rfl⟩
          have hfval : isDynVal fval = true := hdefsVal fnIdx fval hfnDef
          have hpre := app_resolve_matchCastValArgs (Δ := Δ) hfval hv1 hγVal σ0 a0
            (vsPre := []) (fun _ h => nomatch h) hres hargVals hmatch
          simp only [List.nil_append] at hpre
          have hstripped := DynStepFnStar.strip_prefix_to_val hpre hstarRest rfl
          have hhead : dynStepFn Δ defs1 σ0 a0 (.app (.gvar fnIdx) (argExprs ++ [v1])) =
              some (σ0, a0, .step (.app fval (argExprs ++ [v1]))) := by
            simp [dynStepFn, isDynVal, hfnDef]
          exact ⟨defs1, List.prefix_refl defs1, σ0, σ1, a0, a1, .head rfl hhead hstripped⟩

def idEvalCtx (Δ : Adts) : DynEvalCtx Δ where
  K := id
  nonVal := id
  mapStep := fun _ h => h
  mapErr := fun _ h => h

def refineCastValCtx (Δ : Adts) (lbl : PString) (cond : DynExpr) : DynEvalCtx Δ where
  K := fun e => .refineCast lbl e cond
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def refineCheckCondCtx (Δ : Adts) {v : DynExpr} (lbl : PString) (hv : isDynVal v = true) :
    DynEvalCtx Δ where
  K := fun c => .refineCheck lbl v c
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hv, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hv, hnv, hs]

structure ArgListCtx (Δ : Adts) where
  K : List DynExpr → DynExpr
  nonVal : ∀ {vs : List DynExpr} {e : DynExpr} {rest : List DynExpr},
    isDynVal e = false → isDynVal (K (vs ++ e :: rest)) = false
  mapStep : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat}
    {vs : List DynExpr} {e e' : DynExpr} {rest : List DynExpr},
    (∀ v ∈ vs, isDynVal v = true) →
    isDynVal e = false →
    dynStepArgList Δ D σ a (vs ++ e :: rest) = .stepped σ' a' vs e' rest →
    dynStepFn Δ D σ a (K (vs ++ e :: rest)) = some (σ', a', .step (K (vs ++ e' :: rest)))
  mapErr : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat}
    {vs : List DynExpr} {e : DynExpr} {rest : List DynExpr}
    {err : DynErr} {optV : Option DynExpr},
    (∀ v ∈ vs, isDynVal v = true) →
    isDynVal e = false →
    dynStepArgList Δ D σ a (vs ++ e :: rest) = .errored σ' a' err optV →
    dynStepFn Δ D σ a (K (vs ++ e :: rest)) = some (σ', a', .err err optV)

def ArgListCtx.focus {Δ : Adts} (C : ArgListCtx Δ) {vs : List DynExpr}
    (hvs : ∀ v ∈ vs, isDynVal v = true) (rest : List DynExpr) : DynEvalCtx Δ where
  K := fun e => C.K (vs ++ e :: rest)
  nonVal := C.nonVal
  mapStep := fun hnv hs => C.mapStep hvs hnv (dynStepArgList_val_prefix_step rest hnv hs hvs)
  mapErr := fun hnv hs => C.mapErr hvs hnv (dynStepArgList_val_prefix_err rest hnv hs hvs)

private theorem exprRel_argList_aux {Δ : Adts} {R : Refines} (C1 C2 : ArgListCtx Δ) :
    ∀ (Rs_rem : List SemTypeFam) (es1 es2 : List DynExpr)
      {k : Nat} {w : World k}
      {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      (Rs_pre : List SemTypeFam) (vs1 vs2 : List DynExpr),
      es1.length = Rs_rem.length →
      es2.length = Rs_rem.length →
      vs1.length = Rs_pre.length →
      vs2.length = Rs_pre.length →
      (∀ v ∈ vs1, isDynVal v = true) →
      (∀ v ∈ vs2, isDynVal v = true) →
      (∀ (i : Nat) (hi : i < Rs_pre.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        (Rs_pre[i]'hi).rel k w (vs1[i]'h1) (vs2[i]'h2)) →
      (∀ (i : Nat) (hi : i < Rs_rem.length) (h1 : i < es1.length) (h2 : i < es2.length)
        (j : Nat) (hjk : j ≤ k) (w1 : World j),
        WExtKeepDefs j (truncLe hjk w) w1 →
        exprRel Δ R j w1 (Rs_rem[i]'hi).rel (es1[i]'h1) (es2[i]'h2)) →
      (∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (all1 all2 : List DynExpr),
        WExtKeepDefs j (truncLe hjk w) w' →
        all1.length = (Rs_pre ++ Rs_rem).length →
        all2.length = (Rs_pre ++ Rs_rem).length →
        (∀ v ∈ all1, isDynVal v = true) →
        (∀ v ∈ all2, isDynVal v = true) →
        (∀ (i : Nat) (hi : i < (Rs_pre ++ Rs_rem).length) (h1 : i < all1.length) (h2 : i < all2.length),
          ((Rs_pre ++ Rs_rem)[i]'hi).rel j w' (all1[i]'h1) (all2[i]'h2)) →
        exprRel Δ R j w' Q (C1.K all1) (C2.K all2)) →
      exprRel Δ R k w Q (C1.K (vs1 ++ es1)) (C2.K (vs2 ++ es2))
  | [], [], [], _, w, _, _, vs1, vs2, _, _, hlen1, hlen2, hvs1, hvs2, hpreRel, _, hAll => by
    simp only [List.append_nil] at hAll ⊢
    exact hAll _ (Nat.le_refl _) w vs1 vs2 (by simpa using WExtKeepDefs.refl _ w) hlen1 hlen2 hvs1 hvs2 hpreRel
  | [], _ :: _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _ => by simp at h1
  | [], [], _ :: _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _ => by simp at h2
  | _ :: _, [], _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _ => by simp at h2
  | Rf :: Rs_rem, e1 :: rest1, e2 :: rest2, k, w, Q, Rs_pre, vs1, vs2,
      he1, he2, hlen1, hlen2, hvs1, hvs2, hpreRel, hremRel, hAll => by
    have hkeepSelf : WExtKeepDefs k (truncLe (Nat.le_refl k) w) w := by
      simpa using WExtKeepDefs.refl k w
    have hhead : exprRel Δ R k w Rf.rel e1 e2 :=
      hremRel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        k (Nat.le_refl k) w hkeepSelf
    refine exprRelWith_bind (C1.focus hvs1 rest1) (C2.focus hvs2 rest2) hhead ?_
    intro j hjk w1 v1 v2 hkeep1 hv1 hv2 hvRel
    have hvs1' : ∀ u ∈ vs1 ++ [v1], isDynVal u = true := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hvs1 u h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv1
    have hvs2' : ∀ u ∈ vs2 ++ [v2], isDynVal u = true := by
      intro u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hvs2 u h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv2
    have hpreRel' : ∀ (i : Nat) (hi : i < (Rs_pre ++ [Rf]).length)
        (h1 : i < (vs1 ++ [v1]).length) (h2 : i < (vs2 ++ [v2]).length),
        ((Rs_pre ++ [Rf])[i]'hi).rel j w1 ((vs1 ++ [v1])[i]'h1) ((vs2 ++ [v2])[i]'h2) := by
      intro i hi h1 h2
      by_cases hlt : i < Rs_pre.length
      · have hlt1 : i < vs1.length := hlen1 ▸ hlt
        have hlt2 : i < vs2.length := hlen2 ▸ hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hlt1, List.getElem_append_left hlt2]
        exact (Rs_pre[i]'hlt).mono hkeep1.1 ((Rs_pre[i]'hlt).antiLe hjk (hpreRel i hlt hlt1 hlt2))
      · have heq : i = Rs_pre.length := by simp at hi; omega
        subst heq
        have hgeR : Rs_pre.length ≤ Rs_pre.length := Nat.le_refl _
        have hge1 : vs1.length ≤ Rs_pre.length := by omega
        have hge2 : vs2.length ≤ Rs_pre.length := by omega
        rw [List.getElem_append_right hgeR, List.getElem_append_right hge1, List.getElem_append_right hge2]
        simp only [Nat.sub_self, hlen1, hlen2, List.getElem_singleton]
        exact hvRel
    have hremRel' : ∀ (i : Nat) (hi : i < Rs_rem.length)
        (h1 : i < rest1.length) (h2 : i < rest2.length)
        (m : Nat) (hmj : m ≤ j) (w2 : World m),
        WExtKeepDefs m (truncLe hmj w1) w2 →
        exprRel Δ R m w2 (Rs_rem[i]'hi).rel (rest1[i]'h1) (rest2[i]'h2) := by
      intro i hi h1 h2 m hmj w2 hkeep2
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hremRel (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        m (Nat.le_trans hmj hjk) w2 hkeepTot
    have heq1 : vs1 ++ v1 :: rest1 = (vs1 ++ [v1]) ++ rest1 := by simp
    have heq2 : vs2 ++ v2 :: rest2 = (vs2 ++ [v2]) ++ rest2 := by simp
    change exprRel Δ R j w1 Q (C1.K (vs1 ++ v1 :: rest1)) (C2.K (vs2 ++ v2 :: rest2))
    rw [heq1, heq2]
    refine exprRel_argList_aux C1 C2 Rs_rem rest1 rest2 (Rs_pre ++ [Rf]) (vs1 ++ [v1]) (vs2 ++ [v2])
      (Nat.succ.inj he1) (Nat.succ.inj he2) (by simp [hlen1]) (by simp [hlen2])
      hvs1' hvs2' hpreRel' hremRel' ?_
    intro m hmj w2 all1 all2 hkeep2 hall1 hall2 hval1 hval2 hallRel
    simp only [List.append_assoc, List.singleton_append] at hall1 hall2 hallRel
    have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
      rw [← truncLe_trans hmj hjk w]
      exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
    exact hAll m (Nat.le_trans hmj hjk) w2 all1 all2 hkeepTot hall1 hall2 hval1 hval2 hallRel

theorem exprRel_argList {Δ : Adts} {R : Refines} (C1 C2 : ArgListCtx Δ)
    (Rs : List SemTypeFam) {es1 es2 : List DynExpr}
    {k : Nat} {w : World k}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    (hlen1 : es1.length = Rs.length)
    (hlen2 : es2.length = Rs.length)
    (hes : ∀ (i : Nat) (hi : i < Rs.length) (h1 : i < es1.length) (h2 : i < es2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (Rs[i]'hi).rel (es1[i]'h1) (es2[i]'h2))
    (hAll : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (vs1 vs2 : List DynExpr),
      WExtKeepDefs j (truncLe hjk w) w' →
      vs1.length = Rs.length →
      vs2.length = Rs.length →
      (∀ v ∈ vs1, isDynVal v = true) →
      (∀ v ∈ vs2, isDynVal v = true) →
      (∀ (i : Nat) (hi : i < Rs.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        (Rs[i]'hi).rel j w' (vs1[i]'h1) (vs2[i]'h2)) →
      exprRel Δ R j w' Q (C1.K vs1) (C2.K vs2)) :
    exprRel Δ R k w Q (C1.K es1) (C2.K es2) :=
  exprRel_argList_aux C1 C2 Rs es1 es2 [] [] [] hlen1 hlen2 rfl rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hes hAll

private theorem dynStepFieldList_val_prefix_step {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} (fk : PString) {e e' : DynExpr} (rest : List (PString × DynExpr))
    (hnv : isDynVal e = false)
    (hstep : dynStepFn Δ D σ a e = some (σ', a', .step e')) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) →
      dynStepFieldList Δ D σ a (vfs ++ (fk, e) :: rest) = .stepped σ' a' vfs fk e' rest
  | [], _ => by simp [dynStepFieldList, hnv, hstep]
  | (k0, v0) :: vfs, hvfs => by
    have hv0 : isDynVal v0 = true := hvfs (k0, v0) List.mem_cons_self
    have hrest := dynStepFieldList_val_prefix_step fk rest hnv hstep
      (fun p hp => hvfs p (List.mem_cons_of_mem _ hp))
    simp [dynStepFieldList, hv0, hrest]

private theorem dynStepFieldList_val_prefix_err {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} (fk : PString) {e : DynExpr}
    {err : DynErr} {optV : Option DynExpr} (rest : List (PString × DynExpr))
    (hnv : isDynVal e = false)
    (herr : dynStepFn Δ D σ a e = some (σ', a', .err err optV)) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) →
      dynStepFieldList Δ D σ a (vfs ++ (fk, e) :: rest) = .errored σ' a' err optV
  | [], _ => by simp [dynStepFieldList, hnv, herr]
  | (k0, v0) :: vfs, hvfs => by
    have hv0 : isDynVal v0 = true := hvfs (k0, v0) List.mem_cons_self
    have hrest := dynStepFieldList_val_prefix_err fk rest hnv herr
      (fun p hp => hvfs p (List.mem_cons_of_mem _ hp))
    simp [dynStepFieldList, hv0, hrest]

structure FieldListCtx (Δ : Adts) where
  K : List (PString × DynExpr) → DynExpr
  nonVal : ∀ {vfs : List (PString × DynExpr)} {fk : PString} {e : DynExpr} {rest : List (PString × DynExpr)},
    isDynVal e = false → isDynVal (K (vfs ++ (fk, e) :: rest)) = false
  mapStep : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat}
    {vfs : List (PString × DynExpr)} {fk : PString} {e e' : DynExpr} {rest : List (PString × DynExpr)},
    (∀ p ∈ vfs, isDynVal p.2 = true) →
    isDynVal e = false →
    dynStepFieldList Δ D σ a (vfs ++ (fk, e) :: rest) = .stepped σ' a' vfs fk e' rest →
    dynStepFn Δ D σ a (K (vfs ++ (fk, e) :: rest)) = some (σ', a', .step (K (vfs ++ (fk, e') :: rest)))
  mapErr : ∀ {D : DynDefs} {σ σ' : DynStore} {a a' : Nat}
    {vfs : List (PString × DynExpr)} {fk : PString} {e : DynExpr} {rest : List (PString × DynExpr)}
    {err : DynErr} {optV : Option DynExpr},
    (∀ p ∈ vfs, isDynVal p.2 = true) →
    isDynVal e = false →
    dynStepFieldList Δ D σ a (vfs ++ (fk, e) :: rest) = .errored σ' a' err optV →
    dynStepFn Δ D σ a (K (vfs ++ (fk, e) :: rest)) = some (σ', a', .err err optV)

def FieldListCtx.focus {Δ : Adts} (C : FieldListCtx Δ) {vfs : List (PString × DynExpr)}
    (hvfs : ∀ p ∈ vfs, isDynVal p.2 = true) (fk : PString) (rest : List (PString × DynExpr)) :
    DynEvalCtx Δ where
  K := fun e => C.K (vfs ++ (fk, e) :: rest)
  nonVal := C.nonVal
  mapStep := fun hnv hs => C.mapStep hvfs hnv (dynStepFieldList_val_prefix_step fk rest hnv hs hvfs)
  mapErr := fun hnv hs => C.mapErr hvfs hnv (dynStepFieldList_val_prefix_err fk rest hnv hs hvfs)

private theorem exprRel_fieldList_aux {Δ : Adts} {R : Refines} (C1 C2 : FieldListCtx Δ) :
    ∀ (Rs_rem : List (PString × SemTypeFam)) (fs1 fs2 : List (PString × DynExpr))
      {k : Nat} {w : World k}
      {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      (Rs_pre : List (PString × SemTypeFam)) (vfs1 vfs2 : List (PString × DynExpr)),
      fs1.map Prod.fst = Rs_rem.map Prod.fst →
      fs2.map Prod.fst = Rs_rem.map Prod.fst →
      vfs1.map Prod.fst = Rs_pre.map Prod.fst →
      vfs2.map Prod.fst = Rs_pre.map Prod.fst →
      (∀ p ∈ vfs1, isDynVal p.2 = true) →
      (∀ p ∈ vfs2, isDynVal p.2 = true) →
      (∀ (i : Nat) (hi : i < Rs_pre.length) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
        (Rs_pre[i]'hi).2.rel k w (vfs1[i]'h1).2 (vfs2[i]'h2).2) →
      (∀ (i : Nat) (hi : i < Rs_rem.length) (h1 : i < fs1.length) (h2 : i < fs2.length)
        (j : Nat) (hjk : j ≤ k) (w1 : World j),
        WExtKeepDefs j (truncLe hjk w) w1 →
        exprRel Δ R j w1 (Rs_rem[i]'hi).2.rel (fs1[i]'h1).2 (fs2[i]'h2).2) →
      (∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (all1 all2 : List (PString × DynExpr)),
        WExtKeepDefs j (truncLe hjk w) w' →
        all1.map Prod.fst = (Rs_pre ++ Rs_rem).map Prod.fst →
        all2.map Prod.fst = (Rs_pre ++ Rs_rem).map Prod.fst →
        (∀ p ∈ all1, isDynVal p.2 = true) →
        (∀ p ∈ all2, isDynVal p.2 = true) →
        (∀ (i : Nat) (hi : i < (Rs_pre ++ Rs_rem).length) (h1 : i < all1.length) (h2 : i < all2.length),
          ((Rs_pre ++ Rs_rem)[i]'hi).2.rel j w' (all1[i]'h1).2 (all2[i]'h2).2) →
        exprRel Δ R j w' Q (C1.K all1) (C2.K all2)) →
      exprRel Δ R k w Q (C1.K (vfs1 ++ fs1)) (C2.K (vfs2 ++ fs2))
  | [], [], [], _, w, _, _, vfs1, vfs2, _, _, hfst1, hfst2, hvfs1, hvfs2, hpreRel, _, hAll => by
    simp only [List.append_nil] at hAll ⊢
    exact hAll _ (Nat.le_refl _) w vfs1 vfs2 (by simpa using WExtKeepDefs.refl _ w) hfst1 hfst2 hvfs1 hvfs2 hpreRel
  | [], _ :: _, _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _ => by simp at h1
  | [], [], _ :: _, _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _ => by simp at h2
  | _ :: _, [], _, _, _, _, _, _, _, h1, _, _, _, _, _, _, _, _ => by simp at h1
  | _ :: _, _ :: _, [], _, _, _, _, _, _, _, h2, _, _, _, _, _, _, _ => by simp at h2
  | (fk, Rf) :: Rs_rem, (fk1, e1) :: rest1, (fk2, e2) :: rest2, k, w, Q, Rs_pre, vfs1, vfs2,
      hf1, hf2, hfst1, hfst2, hvfs1, hvfs2, hpreRel, hremRel, hAll => by
    simp only [List.map_cons, List.cons.injEq] at hf1 hf2
    rcases hf1 with ⟨hfk1, hf1Rest⟩
    rcases hf2 with ⟨hfk2, hf2Rest⟩
    subst fk1; subst fk2
    have hlen1 : vfs1.length = Rs_pre.length := by
      have hl := congrArg List.length hfst1; simpa using hl
    have hlen2 : vfs2.length = Rs_pre.length := by
      have hl := congrArg List.length hfst2; simpa using hl
    have hkeepSelf : WExtKeepDefs k (truncLe (Nat.le_refl k) w) w := by
      simpa using WExtKeepDefs.refl k w
    have hhead : exprRel Δ R k w Rf.rel e1 e2 :=
      hremRel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        k (Nat.le_refl k) w hkeepSelf
    refine exprRelWith_bind (C1.focus hvfs1 fk rest1) (C2.focus hvfs2 fk rest2) hhead ?_
    intro j hjk w1 v1 v2 hkeep1 hv1 hv2 hvRel
    have hvfs1' : ∀ p ∈ vfs1 ++ [(fk, v1)], isDynVal p.2 = true := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hvfs1 p h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv1
    have hvfs2' : ∀ p ∈ vfs2 ++ [(fk, v2)], isDynVal p.2 = true := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hvfs2 p h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hv2
    have hpreRel' : ∀ (i : Nat) (hi : i < (Rs_pre ++ [(fk, Rf)]).length)
        (h1 : i < (vfs1 ++ [(fk, v1)]).length) (h2 : i < (vfs2 ++ [(fk, v2)]).length),
        ((Rs_pre ++ [(fk, Rf)])[i]'hi).2.rel j w1 ((vfs1 ++ [(fk, v1)])[i]'h1).2 ((vfs2 ++ [(fk, v2)])[i]'h2).2 := by
      intro i hi h1 h2
      by_cases hlt : i < Rs_pre.length
      · have hlt1 : i < vfs1.length := hlen1 ▸ hlt
        have hlt2 : i < vfs2.length := hlen2 ▸ hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hlt1, List.getElem_append_left hlt2]
        exact (Rs_pre[i]'hlt).2.mono hkeep1.1 ((Rs_pre[i]'hlt).2.antiLe hjk (hpreRel i hlt hlt1 hlt2))
      · have heq : i = Rs_pre.length := by simp at hi; omega
        subst heq
        have hgeR : Rs_pre.length ≤ Rs_pre.length := Nat.le_refl _
        have hge1 : vfs1.length ≤ Rs_pre.length := by omega
        have hge2 : vfs2.length ≤ Rs_pre.length := by omega
        rw [List.getElem_append_right hgeR, List.getElem_append_right hge1, List.getElem_append_right hge2]
        simp only [Nat.sub_self, hlen1, hlen2, List.getElem_singleton]
        exact hvRel
    have hremRel' : ∀ (i : Nat) (hi : i < Rs_rem.length)
        (h1 : i < rest1.length) (h2 : i < rest2.length)
        (m : Nat) (hmj : m ≤ j) (w2 : World m),
        WExtKeepDefs m (truncLe hmj w1) w2 →
        exprRel Δ R m w2 (Rs_rem[i]'hi).2.rel (rest1[i]'h1).2 (rest2[i]'h2).2 := by
      intro i hi h1 h2 m hmj w2 hkeep2
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hremRel (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
        m (Nat.le_trans hmj hjk) w2 hkeepTot
    have heq1 : vfs1 ++ (fk, v1) :: rest1 = (vfs1 ++ [(fk, v1)]) ++ rest1 := by simp
    have heq2 : vfs2 ++ (fk, v2) :: rest2 = (vfs2 ++ [(fk, v2)]) ++ rest2 := by simp
    change exprRel Δ R j w1 Q (C1.K (vfs1 ++ (fk, v1) :: rest1)) (C2.K (vfs2 ++ (fk, v2) :: rest2))
    rw [heq1, heq2]
    refine exprRel_fieldList_aux C1 C2 Rs_rem rest1 rest2 (Rs_pre ++ [(fk, Rf)])
      (vfs1 ++ [(fk, v1)]) (vfs2 ++ [(fk, v2)])
      hf1Rest hf2Rest (by simp [hfst1]) (by simp [hfst2])
      hvfs1' hvfs2' hpreRel' hremRel' ?_
    intro m hmj w2 all1 all2 hkeep2 hall1 hall2 hval1 hval2 hallRel
    simp only [List.append_assoc, List.singleton_append] at hall1 hall2 hallRel
    have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
      rw [← truncLe_trans hmj hjk w]
      exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
    exact hAll m (Nat.le_trans hmj hjk) w2 all1 all2 hkeepTot hall1 hall2 hval1 hval2 hallRel

theorem exprRel_fieldList {Δ : Adts} {R : Refines} (C1 C2 : FieldListCtx Δ)
    (Rs : List (PString × SemTypeFam)) {fs1 fs2 : List (PString × DynExpr)}
    {k : Nat} {w : World k}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    (hfst1 : fs1.map Prod.fst = Rs.map Prod.fst)
    (hfst2 : fs2.map Prod.fst = Rs.map Prod.fst)
    (hfs : ∀ (i : Nat) (hi : i < Rs.length) (h1 : i < fs1.length) (h2 : i < fs2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (Rs[i]'hi).2.rel (fs1[i]'h1).2 (fs2[i]'h2).2)
    (hAll : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (vfs1 vfs2 : List (PString × DynExpr)),
      WExtKeepDefs j (truncLe hjk w) w' →
      vfs1.map Prod.fst = Rs.map Prod.fst →
      vfs2.map Prod.fst = Rs.map Prod.fst →
      (∀ p ∈ vfs1, isDynVal p.2 = true) →
      (∀ p ∈ vfs2, isDynVal p.2 = true) →
      (∀ (i : Nat) (hi : i < Rs.length) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
        (Rs[i]'hi).2.rel j w' (vfs1[i]'h1).2 (vfs2[i]'h2).2) →
      exprRel Δ R j w' Q (C1.K vfs1) (C2.K vfs2)) :
    exprRel Δ R k w Q (C1.K fs1) (C2.K fs2) :=
  exprRel_fieldList_aux C1 C2 Rs fs1 fs2 [] [] [] hfst1 hfst2 rfl rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hfs hAll

private theorem dynStepArgList_allVals_of_forall (Δ : Adts) (D : DynDefs) (σ : DynStore) (a : Nat) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ a vs = .allVals
  | [], _ => rfl
  | v :: vs, hvs => by
    have hv : isDynVal v = true := hvs v List.mem_cons_self
    have hrest := dynStepArgList_allVals_of_forall Δ D σ a (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    simp [dynStepArgList, hv, hrest]

private theorem dynStepRowList_val_prefix_step {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} {vs : List DynExpr} {e e' : DynExpr}
    (restCells : List DynExpr) (restRows : List (List DynExpr))
    (hvs : ∀ v ∈ vs, isDynVal v = true)
    (hnv : isDynVal e = false)
    (hstep : dynStepFn Δ D σ a e = some (σ', a', .step e')) :
    ∀ {vrows : List (List DynExpr)}, (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      dynStepRowList Δ D σ a (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .stepped σ' a' vrows vs e' restCells restRows
  | [], _ => by
    simp [dynStepRowList, dynStepArgList_val_prefix_step restCells hnv hstep hvs]
  | r0 :: vrows, hvrows => by
    have hr0 : dynStepArgList Δ D σ a r0 = .allVals :=
      dynStepArgList_allVals_of_forall Δ D σ a (hvrows r0 List.mem_cons_self)
    have hrest := dynStepRowList_val_prefix_step restCells restRows hvs hnv hstep
      (fun r hr => hvrows r (List.mem_cons_of_mem _ hr))
    simp [dynStepRowList, hr0, hrest]

private theorem dynStepRowList_val_prefix_err {Δ : Adts} {D : DynDefs}
    {σ σ' : DynStore} {a a' : Nat} {vs : List DynExpr} {e : DynExpr}
    {err : DynErr} {optV : Option DynExpr}
    (restCells : List DynExpr) (restRows : List (List DynExpr))
    (hvs : ∀ v ∈ vs, isDynVal v = true)
    (hnv : isDynVal e = false)
    (herr : dynStepFn Δ D σ a e = some (σ', a', .err err optV)) :
    ∀ {vrows : List (List DynExpr)}, (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      dynStepRowList Δ D σ a (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .errored σ' a' err optV
  | [], _ => by
    simp [dynStepRowList, dynStepArgList_val_prefix_err restCells hnv herr hvs]
  | r0 :: vrows, hvrows => by
    have hr0 : dynStepArgList Δ D σ a r0 = .allVals :=
      dynStepArgList_allVals_of_forall Δ D σ a (hvrows r0 List.mem_cons_self)
    have hrest := dynStepRowList_val_prefix_err restCells restRows hvs hnv herr
      (fun r hr => hvrows r (List.mem_cons_of_mem _ hr))
    simp [dynStepRowList, hr0, hrest]

def tableRowFocusArgCtx (Δ : Adts) (cols : List PString)
    {vrows : List (List DynExpr)} (hvrows : ∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true)
    (restRows : List (List DynExpr)) : ArgListCtx Δ where
  K := fun row => .tableLit none cols (vrows ++ row :: restRows)
  nonVal := fun _ => rfl
  mapStep := fun {D σ σ' a a' vs e e' restCells} hvs hnv hargStep => by
    cases hfn : dynStepFn Δ D σ a e with
    | none =>
      rw [dynStepArgList_val_prefix_none] at hargStep; cases hargStep
      exact hvs
      exact hnv
      exact hfn
    | some res =>
      rcases res with ⟨σ1, a1, out⟩
      cases out with
      | err err0 opt0 =>
        rw [dynStepArgList_val_prefix_err restCells hnv hfn hvs] at hargStep
        cases hargStep
      | step e1 =>
        have hstepEq := dynStepArgList_val_prefix_step restCells hnv hfn hvs
        rw [hstepEq] at hargStep
        injection hargStep with h1 h2 _ h4 _
        subst h1; subst h2; subst h4
        have hrow := dynStepRowList_val_prefix_step restCells restRows hvs hnv hfn hvrows
        simp [dynStepFn, hrow]
  mapErr := fun {D σ σ' a a' vs e restCells err optV} hvs hnv hargErr => by
    cases hfn : dynStepFn Δ D σ a e with
    | none =>
      rw [dynStepArgList_val_prefix_none] at hargErr; cases hargErr
      exact hvs
      exact hnv
      exact hfn
    | some res =>
      rcases res with ⟨σ1, a1, out⟩
      cases out with
      | step e1 =>
        rw [dynStepArgList_val_prefix_step restCells hnv hfn hvs] at hargErr
        cases hargErr
      | err err0 opt0 =>
        have herrEq := dynStepArgList_val_prefix_err restCells hnv hfn hvs
        rw [herrEq] at hargErr
        injection hargErr with h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4
        have hrow := dynStepRowList_val_prefix_err restCells restRows hvs hnv hfn hvrows
        simp [dynStepFn, hrow]
where
  dynStepArgList_val_prefix_none {D : DynDefs} {σ : DynStore} {a : Nat}
      {vs : List DynExpr} {e : DynExpr} {rest : List DynExpr}
      (hvs : ∀ v ∈ vs, isDynVal v = true)
      (hnv : isDynVal e = false)
      (hnone : dynStepFn Δ D σ a e = none) :
      dynStepArgList Δ D σ a (vs ++ e :: rest) = .stuck := by
    induction vs with
    | nil => simp [dynStepArgList, hnv, hnone]
    | cons v vs ih =>
      have hv := hvs v List.mem_cons_self
      simp [dynStepArgList, hv, ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu))]

private theorem exprRel_tableRows_aux {Δ : Adts} {R : Refines}
    (cols : List PString) (Rs : List SemTypeFam) :
    ∀ (rs1 rs2 : List (List DynExpr))
      {k : Nat} {w : World k}
      {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      (vrows1 vrows2 : List (List DynExpr)),
      rs1.length = rs2.length →
      vrows1.length = vrows2.length →
      (∀ r ∈ vrows1, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ vrows2, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
      (∀ (rIdx : Nat) (hr1 : rIdx < vrows1.length) (hr2 : rIdx < vrows2.length)
        (cIdx : Nat) (hc : cIdx < Rs.length)
        (hc1 : cIdx < (vrows1[rIdx]'hr1).length) (hc2 : cIdx < (vrows2[rIdx]'hr2).length),
        (Rs[cIdx]'hc).rel k w ((vrows1[rIdx]'hr1)[cIdx]'hc1) ((vrows2[rIdx]'hr2)[cIdx]'hc2)) →
      (∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
        (rs1[rIdx]'hr1).length = Rs.length ∧
        (rs2[rIdx]'hr2).length = Rs.length ∧
        ∀ (cIdx : Nat) (hc : cIdx < Rs.length)
          (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length)
          (j : Nat) (hjk : j ≤ k) (w1 : World j),
          WExtKeepDefs j (truncLe hjk w) w1 →
          exprRel Δ R j w1 (Rs[cIdx]'hc).rel ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2)) →
      (∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (all1 all2 : List (List DynExpr)),
        WExtKeepDefs j (truncLe hjk w) w' →
        all1.length = vrows1.length + rs1.length →
        all2.length = vrows2.length + rs2.length →
        (∀ r ∈ all1, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
        (∀ r ∈ all2, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
        (∀ (rIdx : Nat) (hr1 : rIdx < all1.length) (hr2 : rIdx < all2.length)
          (cIdx : Nat) (hc : cIdx < Rs.length)
          (hc1 : cIdx < (all1[rIdx]'hr1).length) (hc2 : cIdx < (all2[rIdx]'hr2).length),
          (Rs[cIdx]'hc).rel j w' ((all1[rIdx]'hr1)[cIdx]'hc1) ((all2[rIdx]'hr2)[cIdx]'hc2)) →
        exprRel Δ R j w' Q (.tableLit none cols all1) (.tableLit none cols all2)) →
      exprRel Δ R k w Q (.tableLit none cols (vrows1 ++ rs1)) (.tableLit none cols (vrows2 ++ rs2))
  | [], [], _, w, _, vrows1, vrows2, _, _, hv1, hv2, hpreRel, _, hAll => by
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hAll ⊢
    exact hAll _ (Nat.le_refl _) w vrows1 vrows2 (by simpa using WExtKeepDefs.refl _ w) rfl rfl hv1 hv2 hpreRel
  | [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | row1 :: rest1, row2 :: rest2, k, w, Q, vrows1, vrows2,
      hlenR, hlenV, hv1, hv2, hpreRel, hremRel, hAll => by
    obtain ⟨hrowLen1, hrowLen2, hrowCells⟩ := hremRel 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    let C1 := tableRowFocusArgCtx Δ cols (fun r hr => (hv1 r hr).2) rest1
    let C2 := tableRowFocusArgCtx Δ cols (fun r hr => (hv2 r hr).2) rest2
    refine exprRel_argList C1 C2 Rs hrowLen1 hrowLen2 hrowCells ?_
    intro j hjk w1 vs1 vs2 hkeep1 hvsLen1 hvsLen2 hvsVal1 hvsVal2 hvsRel
    have hv1' : ∀ r ∈ vrows1 ++ [vs1], r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hv1 r h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hvsLen1, hvsVal1⟩
    have hv2' : ∀ r ∈ vrows2 ++ [vs2], r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true := by
      intro r hr
      rcases List.mem_append.mp hr with h1 | h2
      · exact hv2 r h1
      · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hvsLen2, hvsVal2⟩
    have hpreRel' : ∀ (rIdx : Nat) (hr1 : rIdx < (vrows1 ++ [vs1]).length) (hr2 : rIdx < (vrows2 ++ [vs2]).length)
        (cIdx : Nat) (hc : cIdx < Rs.length)
        (hc1 : cIdx < ((vrows1 ++ [vs1])[rIdx]'hr1).length)
        (hc2 : cIdx < ((vrows2 ++ [vs2])[rIdx]'hr2).length),
        (Rs[cIdx]'hc).rel j w1 (((vrows1 ++ [vs1])[rIdx]'hr1)[cIdx]'hc1)
          (((vrows2 ++ [vs2])[rIdx]'hr2)[cIdx]'hc2) := by
      intro rIdx hr1 hr2 cIdx hc hc1 hc2
      by_cases hlt : rIdx < vrows1.length
      · have hlt2 : rIdx < vrows2.length := hlenV ▸ hlt
        simp only [List.getElem_append_left hlt, List.getElem_append_left hlt2] at hc1 hc2 ⊢
        exact (Rs[cIdx]'hc).mono hkeep1.1
          ((Rs[cIdx]'hc).antiLe hjk (hpreRel rIdx hlt hlt2 cIdx hc hc1 hc2))
      · have heq1 : rIdx = vrows1.length := by simp at hr1; omega
        subst heq1
        have hge1 : vrows1.length ≤ vrows1.length := Nat.le_refl _
        have hge2 : vrows2.length ≤ vrows2.length := Nat.le_refl _
        simp only [List.getElem_append_right hge1, Nat.sub_self, List.getElem_singleton] at hc1 ⊢
        simp only [hlenV, List.getElem_append_right hge2, Nat.sub_self, List.getElem_singleton] at hc2 ⊢
        exact hvsRel cIdx hc hc1 hc2
    have hremRel' : ∀ (rIdx : Nat) (hr1 : rIdx < rest1.length) (hr2 : rIdx < rest2.length),
        (rest1[rIdx]'hr1).length = Rs.length ∧
        (rest2[rIdx]'hr2).length = Rs.length ∧
        ∀ (cIdx : Nat) (hc : cIdx < Rs.length)
          (hc1 : cIdx < (rest1[rIdx]'hr1).length) (hc2 : cIdx < (rest2[rIdx]'hr2).length)
          (m : Nat) (hmj : m ≤ j) (w2 : World m),
          WExtKeepDefs m (truncLe hmj w1) w2 →
          exprRel Δ R m w2 (Rs[cIdx]'hc).rel ((rest1[rIdx]'hr1)[cIdx]'hc1) ((rest2[rIdx]'hr2)[cIdx]'hc2) := by
      intro rIdx hr1 hr2
      obtain ⟨hl1, hl2, hcells⟩ := hremRel (rIdx + 1) (Nat.succ_lt_succ hr1) (Nat.succ_lt_succ hr2)
      refine ⟨hl1, hl2, fun cIdx hc hc1 hc2 m hmj w2 hkeep2 => ?_⟩
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hcells cIdx hc hc1 hc2 m (Nat.le_trans hmj hjk) w2 hkeepTot
    have heq1 : vrows1 ++ vs1 :: rest1 = (vrows1 ++ [vs1]) ++ rest1 := by simp
    have heq2 : vrows2 ++ vs2 :: rest2 = (vrows2 ++ [vs2]) ++ rest2 := by simp
    change exprRel Δ R j w1 Q (.tableLit none cols (vrows1 ++ vs1 :: rest1))
      (.tableLit none cols (vrows2 ++ vs2 :: rest2))
    rw [heq1, heq2]
    refine exprRel_tableRows_aux cols Rs rest1 rest2 (vrows1 ++ [vs1]) (vrows2 ++ [vs2])
      (Nat.succ.inj hlenR) (by simp [hlenV]) hv1' hv2' hpreRel' hremRel' ?_
    intro m hmj w2 all1 all2 hkeep2 hall1 hall2 hval1 hval2 hallRel
    have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
      rw [← truncLe_trans hmj hjk w]
      exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
    exact hAll m (Nat.le_trans hmj hjk) w2 all1 all2 hkeepTot
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hall1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using hall2)
      hval1 hval2 hallRel

theorem exprRel_tableRows {Δ : Adts} {R : Refines}
    (cols : List PString) (Rs : List SemTypeFam) {rs1 rs2 : List (List DynExpr)}
    {k : Nat} {w : World k}
    {Q : (j : Nat) → World j → DynExpr → DynExpr → Prop}
    (hlen : rs1.length = rs2.length)
    (hrs : ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
      (rs1[rIdx]'hr1).length = Rs.length ∧
      (rs2[rIdx]'hr2).length = Rs.length ∧
      ∀ (cIdx : Nat) (hc : cIdx < Rs.length)
        (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length)
        (j : Nat) (hjk : j ≤ k) (w1 : World j),
        WExtKeepDefs j (truncLe hjk w) w1 →
        exprRel Δ R j w1 (Rs[cIdx]'hc).rel ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2))
    (hAll : ∀ (j : Nat) (hjk : j ≤ k) (w' : World j) (vrows1 vrows2 : List (List DynExpr)),
      WExtKeepDefs j (truncLe hjk w) w' →
      vrows1.length = rs1.length →
      vrows2.length = rs2.length →
      (∀ r ∈ vrows1, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ vrows2, r.length = Rs.length ∧ ∀ v ∈ r, isDynVal v = true) →
      (∀ (rIdx : Nat) (hr1 : rIdx < vrows1.length) (hr2 : rIdx < vrows2.length)
        (cIdx : Nat) (hc : cIdx < Rs.length)
        (hc1 : cIdx < (vrows1[rIdx]'hr1).length) (hc2 : cIdx < (vrows2[rIdx]'hr2).length),
        (Rs[cIdx]'hc).rel j w' ((vrows1[rIdx]'hr1)[cIdx]'hc1) ((vrows2[rIdx]'hr2)[cIdx]'hc2)) →
      exprRel Δ R j w' Q (.tableLit none cols vrows1) (.tableLit none cols vrows2)) :
    exprRel Δ R k w Q (.tableLit none cols rs1) (.tableLit none cols rs2) := by
  simpa using exprRel_tableRows_aux cols Rs rs1 rs2 [] [] hlen rfl
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hrs
    (fun j hjk w' all1 all2 hkeep h1 h2 hv1 hv2 hrel =>
      hAll j hjk w' all1 all2 hkeep (by simpa using h1) (by simpa using h2) hv1 hv2 hrel)

theorem topSlice_lit_str (Δ : Adts) (R : Refines) (k : Nat) (w : World k) (s : PString) :
    topSlice Δ R k w (.lit (.str s)) (.lit (.str s)) := by
  have hstr : interpSlice Δ R k [] [] [] [] [] .str w (.lit (.str s)) (.lit (.str s)) := by
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_str]
    exact ⟨s, rfl, rfl⟩
  exact noSurfaceMeth_semTop (t := .str) rfl (by intro _ h; cases h) hstr

private theorem localEnvRel_all_vals {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {w : World k} {γ1 γ2 : List DynExpr}
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2) :
    ∀ u ∈ γ1, isDynVal u = true := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hiΓ : i < Γ.length := hL.1 ▸ hi
  obtain ⟨v1, _, hv1Eq, _, hv1Val, _⟩ := hL.2.2 i Γ[i] (List.getElem?_eq_getElem hiΓ)
  rw [List.getElem?_eq_getElem hi] at hv1Eq
  injection hv1Eq with heq
  rw [heq]; exact hv1Val

theorem exprRel_unverifiedCast {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (hwfK : WfKeyCtx ΓK = true)
    {rId : Nat} {args : List (Variance × Ty)} {valArgs : List ValIndex} {unfolded : Ty}
    {rd : RefineDecl} {lbl : PString} {val1 val2 cond : Expr} {valTy condTy : Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hdefs1Val : ∀ (i : Nat) (d : DynExpr), (wBase w).defs1[i]? = some d → isDynVal d = true)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hwfCastTy : WfTy Δ tvars ΓK ΓR (.refine rId args valArgs unfolded) = true)
    (hwfRefTy : WfRefineTy R D Γ.length [] false (.refine rId args valArgs unfolded) = true)
    (hR_lk : R[rId]? = some rd)
    (hchkCond : checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true)
    (hwfValTy : WfSubTy Δ ΓK ΓR valTy = true)
    (hsubVal : strictSubCheck subCheckFuel valTy unfolded = true)
    (hwfCondTy : WfSubTy Δ ΓK ΓR condTy = true)
    (hsubCond : strictSubCheck subCheckFuel condTy .bool = true)
    (hexprVal : exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] valTy wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr val1))
      (dynSubstList Δ γ2 (eraseExpr val2)))
    (hexprCond : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j) (v1 v2 : DynExpr),
      WExtKeepDefs j (truncLe hjk w) w1 →
      isDynVal v1 = true →
      isDynVal v2 = true →
      interpSlice Δ R j ρT ρK ρR γ1 [] unfolded w1 v1 v2 →
      exprRel Δ R j w1
        (fun m wm b1 b2 => interpSlice Δ R m ρT ρK ρR (v1 :: γ1) [] condTy wm b1 b2)
        (dynSubstList Δ (v1 :: γ1) (eraseExpr cond))
        (dynSubstList Δ (v2 :: γ2) (eraseExpr cond))) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.refine rId args valArgs unfolded) wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.unverifiedCast (.refine rId args valArgs unfolded) lbl val1 cond)))
      (dynSubstList Δ γ2 (eraseExpr (.unverifiedCast (.refine rId args valArgs unfolded) lbl val2 cond))) := by
  have hwfUnf : WfSubTy Δ ΓK ΓR unfolded = true := by
    have hs := wfTy_wfSubTy hwfCastTy hwfRefTy
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hs
    simp [WfSubTy, WfExtraTy, hs.1.2, hs.2.1.2, hs.2.2.2]
  have hvalArgsWf : valArgs.all (WfRefineValIndex D Γ.length [] false) = true := by
    unfold WfRefineTy at hwfRefTy
    rw [hR_lk] at hwfRefTy
    simp only [Bool.and_eq_true] at hwfRefTy
    exact hwfRefTy.1.1.1.2
  obtain ⟨argExprs, hres0, hargVals⟩ := resolveRefineValArgs_of_wf hG hL hvalArgsWf
  have hγVal := localEnvRel_all_vals hL
  let cond1' := dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (eraseExpr cond)
  let cond2' := dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ2)) (eraseExpr cond)
  change exprRel Δ R k w _
    (.refineCast lbl (dynSubstList Δ γ1 (eraseExpr val1)) cond1')
    (.refineCast lbl (dynSubstList Δ γ2 (eraseExpr val2)) cond2')
  refine exprRelWith_bind (refineCastValCtx Δ lbl cond1') (refineCastValCtx Δ lbl cond2') hexprVal ?_
  intro j hjk w1 v1 v2 hkeep1 hv1 hv2 hvalRel
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F :=
    fun F hF m hm => hT F hF m (Nat.le_trans hm hjk)
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs :=
    fun rs hrs => ⟨(hR_env rs hrs).1, (hR_env rs hrs).2.1,
      fun p hp m hm => (hR_env rs hrs).2.2.1 p hp m (Nat.le_trans hm hjk),
      fun Rt hrt m hm => (hR_env rs hrs).2.2.2 Rt hrt m (Nat.le_trans hm hjk)⟩
  have hunf : interpSlice Δ R j ρT ρK ρR γ1 [] unfolded w1 v1 v2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfValTy hwfUnf hsubVal henv hTj hRj hvalRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
  refine exprRelWith_step_pair rfl ?_
  intro _ hjEq σ1 σ2 a1 a2; cases hjEq; dsimp only
  intro hsat ha1 ha2
  have hkeepTr1 : WExtKeepDefs j' (truncLe (Nat.le_trans (Nat.le_succ j') hjk) w) (trunc1 w1) := by
    have htrEq : truncLe (Nat.le_trans (Nat.le_succ j') hjk) w = trunc1 (truncLe hjk w) := by
      rw [← truncLe_trans (Nat.le_succ j') hjk w,
        truncLe_proof_irrel (Nat.le_succ j') (Nat.le_succ_of_le (Nat.le_refl j')),
        truncLe_succ_right (Nat.le_refl j'), truncLe_refl (Nat.le_refl j')]
    rw [htrEq]
    exact trunc1_mono_keepDefs hkeep1
  have hunf_tr : interpSlice Δ R j' ρT ρK ρR γ1 [] unfolded (trunc1 w1) v1 v2 := by
    have h0 := (interpFam Δ R ρT ρK ρR γ1 [] unfolded).antiLe (Nat.le_succ j') hunf
    rwa [truncLe_proof_irrel (Nat.le_succ j') (Nat.le_succ_of_le (Nat.le_refl j')),
      truncLe_succ_right (Nat.le_refl j'), truncLe_refl (Nat.le_refl j')] at h0
  have hs1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.refineCast lbl v1 cond1') =
      some (σ1, a1, .step (.refineCheck lbl v1 (dynSubstList Δ (v1 :: γ1) (eraseExpr cond)))) := by
    have hsub1 : dynSubstList Δ [v1] cond1' = dynSubstList Δ (v1 :: γ1) (eraseExpr cond) :=
      dynSubstList_append_dynLiftN_dynSubstEnv Δ [v1] γ1 (eraseExpr cond)
    simp [dynStepFn, hv1, hsub1]
  have hs2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.refineCast lbl v2 cond2') =
      some (σ2, a2, .step (.refineCheck lbl v2 (dynSubstList Δ (v2 :: γ2) (eraseExpr cond)))) := by
    have hsub2 : dynSubstList Δ [v2] cond2' = dynSubstList Δ (v2 :: γ2) (eraseExpr cond) :=
      dynSubstList_append_dynLiftN_dynSubstEnv Δ [v2] γ2 (eraseExpr cond)
    simp [dynStepFn, hv2, hsub2]
  refine ⟨σ2, a2, _, σ1, a1, _, trunc1 w1, hs2, .single rfl hs1,
    WExtKeepDefs.refl j' (trunc1 w1), StoreSat.trunc1 hsat,
    by simpa [wBase_trunc1] using ha1, by simpa [wBase_trunc1] using ha2, ?_⟩
  have hcondRel := hexprCond j' (Nat.le_trans (Nat.le_succ j') hjk) (trunc1 w1) v1 v2 hkeepTr1 hv1 hv2 hunf_tr
  refine exprRelWith_bind_trace (refineCheckCondCtx Δ lbl hv1) (refineCheckCondCtx Δ lbl hv2) hcondRel ?_
  intro m hmj' w2 b1 b2 hkeep2 hb1 hb2 htr hbRel
  have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
    fun F hF n hn => hTj F hF n (Nat.le_trans hn (Nat.le_succ_of_le hmj'))
  have hRm : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m rs :=
    fun rs hrs => ⟨(hRj rs hrs).1, (hRj rs hrs).2.1,
      fun p hp n hn => (hRj rs hrs).2.2.1 p hp n (Nat.le_trans hn (Nat.le_succ_of_le hmj')),
      fun Rt hrt n hn => (hRj rs hrs).2.2.2 Rt hrt n (Nat.le_trans hn (Nat.le_succ_of_le hmj'))⟩
  have hbool : interpSlice Δ R m ρT ρK ρR (v1 :: γ1) [] .bool w2 b1 b2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfCondTy rfl hsubCond henv hTm hRm hbRel
  dsimp only [interpSlice, interpFam] at hbool
  rw [rawInterp_bool] at hbool
  rcases hbool with ⟨b, rfl, rfl⟩
  cases b with
  | true =>
    cases m with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ m' =>
    refine exprRelWith_step_pair rfl ?_
    intro _ hmEq σ1_b σ2_b a1_b a2_b; cases hmEq; dsimp only
    intro hsat_b ha1_b ha2_b
    have hchkStep1 : dynStepFn Δ (wBase w2).defs1 σ1_b a1_b (.refineCheck lbl v1 (.lit (.bool true))) =
        some (σ1_b, a1_b, .step v1) := by
      simp [dynStepFn, hv1, isDynVal]
    have hchkStep2 : dynStepFn Δ (wBase w2).defs2 σ2_b a2_b (.refineCheck lbl v2 (.lit (.bool true))) =
        some (σ2_b, a2_b, .step v2) := by
      simp [dynStepFn, hv2, isDynVal]
    refine ⟨σ2_b, a2_b, v2, σ1_b, a1_b, v1, trunc1 w2, hchkStep2, .single rfl hchkStep1,
      WExtKeepDefs.refl m' (trunc1 w2), StoreSat.trunc1 hsat_b,
      by simpa [wBase_trunc1] using ha1_b, by simpa [wBase_trunc1] using ha2_b, ?_⟩
    refine exprRelWith_val hv1 hv2 ?_
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_refine]
    have hunf_w2 : interpSlice Δ R (m' + 1) ρT ρK ρR γ1 [] unfolded w2 v1 v2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] unfolded).mono hkeep2.1
        ((interpFam Δ R ρT ρK ρR γ1 [] unfolded).antiLe hmj' hunf_tr)
    have hunf_m' : interpSlice Δ R m' ρT ρK ρR γ1 [] unfolded (trunc1 w2) v1 v2 := by
      have h0 := (interpFam Δ R ρT ρK ρR γ1 [] unfolded).antiLe (Nat.le_succ m') hunf_w2
      rwa [truncLe_proof_irrel (Nat.le_succ m') (Nat.le_succ_of_le (Nat.le_refl m')),
        truncLe_succ_right (Nat.le_refl m'), truncLe_refl (Nat.le_refl m')] at h0
    have hdEq : (wBase w2).defs1 = (wBase w).defs1 := by
      have h1 := hkeep2.2.1
      rw [wBase_truncLe] at h1
      have h0 := hkeepTr1.2.1
      rw [wBase_truncLe] at h0
      exact h1.trans h0
    have hdEqTr : (wBase (trunc1 w2)).defs1 = (wBase w2).defs1 := by rw [wBase_trunc1]
    rcases htr with ⟨σ0_c, σ1_c, a0_c, a1_c, hstarCond⟩
    have hres_w2 : resolveRefineValArgs (wBase (trunc1 w2)).defs1 γ1 [] valArgs = some argExprs := by
      rw [hdEqTr, hdEq]; exact hres0
    have hdefs_w2 : ∀ (i : Nat) (d : DynExpr), (wBase (trunc1 w2)).defs1[i]? = some d → isDynVal d = true := by
      rw [hdEqTr, hdEq]; exact hdefs1Val
    rw [← hdEqTr] at hstarCond
    have hrefHold : RefineSide1Holds Δ R rId valArgs γ1 [] (wBase (trunc1 w2)).defs1 v1 :=
      checkRefineCastCond_to_refineSide1Holds hR_lk hchkCond hres_w2 hargVals hγVal hv1 hdefs_w2 hstarCond
    exact ⟨hunf_m', hrefHold⟩
  | false =>
    cases m with
    | zero => exact exprRelWith_err_pair rfl (fun _ h => nomatch h)
    | succ m' =>
    refine exprRelWith_err_pair rfl ?_
    intro _ hmEq σ1_b σ2_b a1_b a2_b; cases hmEq; dsimp only
    intro hsat_b ha1_b ha2_b
    let msg := predicateFailureMsg lbl
    have herr1 : dynStepFn Δ (wBase w2).defs1 σ1_b a1_b (.refineCheck lbl v1 (.lit (.bool false))) =
        some (σ1_b, a1_b, .err .predicateFailure (some (.lit (.str msg)))) := by
      simp [dynStepFn, hv1, isDynVal, msg]
    have herr2 : dynStepFn Δ (wBase w2).defs2 σ2_b a2_b (.refineCheck lbl v2 (.lit (.bool false))) =
        some (σ2_b, a2_b, .err .predicateFailure (some (.lit (.str msg)))) := by
      simp [dynStepFn, hv2, isDynVal, msg]
    exact ⟨σ2_b, a2_b, .predicateFailure, some (.lit (.str msg)),
      σ1_b, a1_b, .refineCheck lbl v1 (.lit (.bool false)),
      σ1_b, a1_b, some (.lit (.str msg)), trunc1 w2,
      herr2, .refl _ _ _, rfl, herr1, WExtKeepDefs.refl m' (trunc1 w2), StoreSat.trunc1 hsat_b,
      by simpa [wBase_trunc1] using ha1_b, by simpa [wBase_trunc1] using ha2_b,
      rfl, rfl, topSlice_lit_str Δ R m' (trunc1 w2) msg⟩

theorem exprRel_elideCast {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {rId : Nat} {args : List (Variance × Ty)} {valArgs : List ValIndex} {unfolded : Ty}
    {rd : RefineDecl} {lbl : PString} {val1 val2 cond : Expr} {t_peel : Ty}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hwfΔ : WfAdts Δ)
    (hsepΓ : SepTyList ΓK ΓR Γ = true)
    (hsemΓ : WfSemList Δ [] Γ = true)
    (hsepUnf : SepTy ΓK ΓR unfolded = true)
    (hsemUnf : WfSemTy Δ [] unfolded = true)
    (hsepPeel : SepTy ΓK ΓR t_peel = true)
    (hsemPeel : WfSemTy Δ [] t_peel = true)
    (hdefs : WorldDefsWf Δ R k w)
    (hlenT : ρT.length = tvars)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hF : LocalFactsHold Δ (wBase w).defs1 γ1 facts)
    (hwfRefTy : WfRefineTy R D Γ.length [] false (.refine rId args valArgs unfolded) = true)
    (hR_lk : R[rId]? = some rd)
    (hchkCond : checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true)
    (hsafe : SemanticCastSafe Δ R D canonDefs tvars ΓK ΓR Γ facts unfolded val1 cond)
    (hsynPeel : synthExpr Δ R D tvars ΓK ΓR Γ (peeledVal val1) = .ok t_peel)
    (hexprPeel : exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 [] t_peel wj u1 u2 ∧
        interpSlice Δ R j ρT ρK ρR γ1 [] unfolded wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr val1))
      (dynSubstList Δ γ2 (eraseExpr val2))) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.refine rId args valArgs unfolded) wj u1 u2)
      (dynSubstList Δ γ1 (eraseExpr (.unverifiedCast (.refine rId args valArgs unfolded) lbl val1 cond)))
      (dynSubstList Δ γ2 (eraseExpr (.verifiedCast (.refine rId args valArgs unfolded) lbl val2 cond))) := by
  have hdefs1Val := hdefs.2.1
  have hvalArgsWf : valArgs.all (WfRefineValIndex D Γ.length [] false) = true := by
    unfold WfRefineTy at hwfRefTy
    rw [hR_lk] at hwfRefTy
    simp only [Bool.and_eq_true] at hwfRefTy
    exact hwfRefTy.1.1.1.2
  obtain ⟨argExprs, hres0, hargVals⟩ := resolveRefineValArgs_of_wf hG hL hvalArgsWf
  have hγVal := localEnvRel_all_vals hL
  have hdisj := hsafe hwfΔ hsepΓ hsemΓ hsepUnf hsemUnf k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hG hdefs hL hF
  let cond1' := dynSubst Δ (dynLiftN Δ 1 (dynSubstEnv γ1)) (eraseExpr cond)
  change exprRel Δ R k w _
    (.refineCast lbl (dynSubstList Δ γ1 (eraseExpr val1)) cond1')
    (dynSubstList Δ γ2 (eraseExpr val2))
  refine exprRelWith_bind_trace (refineCastValCtx Δ lbl cond1') (idEvalCtx Δ) hexprPeel ?_
  intro j hjk w1 v1 v2 hkeep1 hv1 hv2 htr ⟨hpeelRel, hunfRel⟩
  have hdEq : (wBase w1).defs1 = (wBase w).defs1 := by
    have h1 := hkeep1.2.1
    rwa [wBase_truncLe] at h1
  have hsub1 : dynSubstList Δ [v1] cond1' = dynSubstList Δ (v1 :: γ1) (eraseExpr cond) :=
    dynSubstList_append_dynLiftN_dynSubstEnv Δ [v1] γ1 (eraseExpr cond)
  have hro_of : ∀ (σ1' σ2' : DynStore) (a1' : Nat),
      StoreSat j w1 σ1' σ2' →
      (wBase w1).alloc1 ≤ a1' →
      EvalReadOnlyTrue Δ (wBase w1).defs1 σ1' a1' (dynSubstList Δ [v1] cond1') := by
    intro σ1' σ2' a1' hsat1 ha1'
    rcases hdisj with ⟨d_sub, hDefsSf, hValSf, hCondSf, hLetPure⟩ | hImpure
    · rcases htr with ⟨σ0_v, σ1_v, a0_v, a1_v, hstarVal⟩
      rw [hdEq] at hstarVal ⊢
      have hpure := evalPureTrue_let_stepStar_val hDefsSf hValSf hCondSf hLetPure hstarVal hv1
      exact hpure.toEvalReadOnlyTrue σ1' a1'
    · rw [hsub1]
      refine hImpure j hjk w1 σ1' σ2' a1' v1 v2 hkeep1 hsat1 ha1' hv1 hv2 hunfRel ?_
      intro D_sup t_peel' hpreD hsynSup
      have hsynSupEq := synthExpr_prefixDefTys hpreD hsynPeel
      rw [hsynSup] at hsynSupEq
      injection hsynSupEq with hteq
      subst hteq
      exact ⟨hsepPeel, hsemPeel, hpeelRel⟩
  intro σ1' σ2' a1' a2' hsat1 ha1' ha2'
  have hro := hro_of σ1' σ2' a1' hsat1 ha1'
  obtain ⟨σ1'', a1'', hpreStore, hcondStar⟩ := hro
  have hcastStar : DynStepFnStar Δ (wBase w1).defs1 σ1' a1' (.refineCast lbl v1 cond1') σ1'' a1'' v1 := by
    have hs0 : dynStepFn Δ (wBase w1).defs1 σ1' a1' (.refineCast lbl v1 cond1') =
        some (σ1', a1', .step (.refineCheck lbl v1 (dynSubstList Δ [v1] cond1'))) := by
      simp [dynStepFn, hv1]
    have hsTrue : dynStepFn Δ (wBase w1).defs1 σ1'' a1'' (.refineCheck lbl v1 (.lit (.bool true))) =
        some (σ1'', a1'', .step v1) := by
      simp [dynStepFn, hv1, isDynVal]
    exact .head rfl hs0 (((refineCheckCondCtx Δ lbl hv1).mapStar hcondStar).trans (.single rfl hsTrue))
  have ha1''_ge : (wBase w1).alloc1 ≤ a1'' :=
    Nat.le_trans ha1' (DynStepFnStar.mono hcastStar).1
  obtain ⟨w2, hkeep2, hsat2, halloc1Eq, halloc2Eq⟩ :=
    stepSide1Private hsat1 ha1''_ge hpreStore
  have ha1_w2 : (wBase w2).alloc1 ≤ a1'' := by rw [halloc1Eq]; exact Nat.le_refl _
  have ha2_w2 : (wBase w2).alloc2 ≤ a2' := by rw [halloc2Eq]; exact ha2'
  have hdEq2 : (wBase w2).defs1 = (wBase w).defs1 := hkeep2.2.1.trans hdEq
  have hres_w2 : resolveRefineValArgs (wBase w2).defs1 γ1 [] valArgs = some argExprs := by
    rw [hdEq2]; exact hres0
  have hdefs_w2 : ∀ (i : Nat) (d : DynExpr), (wBase w2).defs1[i]? = some d → isDynVal d = true := by
    rw [hdEq2]; exact hdefs1Val
  rw [hsub1, ← hkeep2.2.1] at hcondStar
  have hrefHold : RefineSide1Holds Δ R rId valArgs γ1 [] (wBase w2).defs1 v1 :=
    checkRefineCastCond_to_refineSide1Holds hR_lk hchkCond hres_w2 hargVals hγVal hv1 hdefs_w2 hcondStar
  have hunf_w2 : interpSlice Δ R j ρT ρK ρR γ1 [] unfolded w2 v1 v2 :=
    (interpFam Δ R ρT ρK ρR γ1 [] unfolded).mono hkeep2.1 hunfRel
  have hpost : interpSlice Δ R j ρT ρK ρR γ1 [] (.refine rId args valArgs unfolded) w2 v1 v2 := by
    dsimp only [interpSlice, interpFam]
    rw [rawInterp_refine]
    exact ⟨hunf_w2, hrefHold⟩
  cases j with
  | zero =>
    intro _
    exact ⟨σ1'', a1'', v1, w2, hcastStar, hv1, hkeep2, hsat2, ha1_w2, ha2_w2, hpost⟩
  | succ j' =>
    dsimp only [stepSimWith, idEvalCtx, id]
    simp only [hv2, ↓reduceIte]
    exact ⟨σ1'', a1'', v1, w2, hcastStar, hv1, hkeep2, hsat2, ha1_w2, ha2_w2, hpost⟩

end StaticPyretVerify

