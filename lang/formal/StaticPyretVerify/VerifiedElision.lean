import StaticPyretVerify.VerifiedElisionFund

namespace StaticPyretVerify

open StaticPyret

mutual
theorem wfRefineTy_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty},
      WfRefineTy R D vd ar au t = true → WfRefineTy (R ++ R') D vd ar au t = true
  | _, _, _, .num, h | _, _, _, .str, h | _, _, _, .singStr _, h | _, _, _, .bool, h
  | _, _, _, .nothing, h | _, _, _, .top, h | _, _, _, .bot, h | _, _, _, .tvar _, h => h
  | _, _, _, .arrow ps r, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTyList_refinesExt h.1, wfRefineTy_refinesExt h.2⟩
  | _, _, _, .meth s fn, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt h.1, wfRefineTy_refinesExt h.2⟩
  | _, _, _, .forall_ b, h | _, _, _, .forallKey _ b, h | _, _, _, .forallRow _ b, h =>
    wfRefineTy_refinesExt (t := b) h
  | _, _, _, .ref b, h | _, _, _, .rawArray b, h =>
    wfRefineTy_refinesExt (t := b) h
  | _, _, _, .mu b, h => wfRefineTy_refinesExt (t := b) h
  | _, _, _, .tuple ts, h => wfRefineTyList_refinesExt (ts := ts) h
  | _, _, _, .record fs, h => wfRefineTyFields_refinesExt (fs := fs) h
  | _, _, _, .openRec s, h => wfRefineSchema_refinesExt (s := s) h
  | _, _, _, .table s, h | _, _, _, .row s, h => wfRefineSchema_refinesExt (s := s) h
  | _, _, _, .data _ args, h => wfRefineTyVars_refinesExt (vs := args) h
  | _, _, _, .refine rId args _ u, h => by
    unfold WfRefineTy at h ⊢
    cases hR : R[rId]? with
    | none => simp [hR] at h
    | some rd =>
      rw [hR] at h
      rw [getElem?_append_of_some hR]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, wfRefineTyVars_refinesExt (vs := args) h.1.2⟩,
        wfRefineTy_refinesExt (t := u) h.2⟩
  | _, _, _, .union a b, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt h.1, wfRefineTy_refinesExt h.2⟩

theorem wfRefineRowTail_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {tl : RowTail},
      WfRefineRowTail R D vd ar au tl = true → WfRefineRowTail (R ++ R') D vd ar au tl = true
  | _, _, _, .closed, h | _, _, _, .rvar _, h => h
  | _, _, _, .slush t, h => wfRefineTy_refinesExt (t := t) h

theorem wfRefineSchema_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema},
      WfRefineSchema R D vd ar au s = true → WfRefineSchema (R ++ R') D vd ar au s = true
  | _, _, _, .mk es tl _, h => by
    simp only [WfRefineSchema, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineKeyFields_refinesExt (es := es) h.1, wfRefineRowTail_refinesExt (tl := tl) h.2⟩

theorem wfRefineKeyFields_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfRefineKeyFields R D vd ar au es = true → WfRefineKeyFields (R ++ R') D vd ar au es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp only [WfRefineKeyFields, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt (t := t) h.1, wfRefineKeyFields_refinesExt (es := rest) h.2⟩

theorem wfRefineTyList_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty},
      WfRefineTyList R D vd ar au ts = true → WfRefineTyList (R ++ R') D vd ar au ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: rest, h => by
    simp only [WfRefineTyList, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt (t := t) h.1, wfRefineTyList_refinesExt (ts := rest) h.2⟩

theorem wfRefineTyFields_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfRefineTyFields R D vd ar au fs = true → WfRefineTyFields (R ++ R') D vd ar au fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp only [WfRefineTyFields, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt (t := t) h.1, wfRefineTyFields_refinesExt (fs := rest) h.2⟩

theorem wfRefineTyVars_refinesExt {R R' : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfRefineTyVars R D vd ar au vs = true → WfRefineTyVars (R ++ R') D vd ar au vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp only [WfRefineTyVars, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt (t := t) h.1, wfRefineTyVars_refinesExt (vs := rest) h.2⟩
end

theorem wfRefinePolyArgs_refinesExt {R R' : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} :
    ∀ {pas : List PolyArg},
      WfRefinePolyArgs R D vd ar au pas = true → WfRefinePolyArgs (R ++ R') D vd ar au pas = true
  | [], _ => rfl
  | .ty _ :: _, h => by
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineTy_refinesExt h.1, wfRefinePolyArgs_refinesExt h.2⟩
  | .key _ :: _, h => by
    simp only [WfRefinePolyArgs] at h ⊢
    exact wfRefinePolyArgs_refinesExt h
  | .row _ :: _, h => by
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at h ⊢
    exact ⟨wfRefineSchema_refinesExt h.1, wfRefinePolyArgs_refinesExt h.2⟩

theorem wfRefineFieldInsts_refinesExt {R R' : Refines} {D : Defs}
    {vd : Nat} {ar : List Nat} {au : Bool} :
    ∀ {insts : List FieldPolyInst},
      WfRefineFieldInsts R D vd ar au insts = true → WfRefineFieldInsts (R ++ R') D vd ar au insts = true
  | [], _ => rfl
  | (_, _, _) :: _, h => by
    simp only [WfRefineFieldInsts, Bool.and_eq_true] at h ⊢
    exact ⟨⟨wfRefinePolyArgs_refinesExt h.1.1, wfRefineTyList_refinesExt h.1.2⟩,
      wfRefineFieldInsts_refinesExt h.2⟩

theorem wfRefineSig_refinesExt {R R' : Refines} {D : Defs} {vd : Nat} :
    ∀ {sig : List RecSig}, WfRefineSig R D vd sig = true → WfRefineSig (R ++ R') D vd sig = true
  | [], _ => rfl
  | (_, _, _) :: _, h => by
    simp only [WfRefineSig, Bool.and_eq_true] at h ⊢
    exact ⟨⟨wfRefineTyList_refinesExt h.1.1, wfRefineTy_refinesExt h.1.2⟩,
      wfRefineSig_refinesExt h.2⟩

private theorem checkSigWf_adtsExt {Δ Δ' : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig},
      checkSigWf Δ tvars ΓK ΓR sig = true → checkSigWf (Δ ++ Δ') tvars ΓK ΓR sig = true
  | [], _ => rfl
  | (pbs, ps, rt) :: rest, h => by
    unfold checkSigWf at h ⊢
    cases hep : enterPolyBinders tvars ΓK ΓR [] pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', _⟩
      dsimp only at h ⊢
      rw [hep] at h
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, wfTyList_adtsExt h.1.2.1, wfTy_adtsExt h.1.2.2⟩, checkSigWf_adtsExt h.2⟩

private theorem applyPolyArgs_adtsExt {Δ Δ' : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {args : List PolyArg} {u res : Ty},
      applyPolyArgs Δ tvars ΓK ΓR args u = some res →
      applyPolyArgs (Δ ++ Δ') tvars ΓK ΓR args u = some res
  | [], _, _, h => h
  | .ty argTy :: rest, u, _, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [applyPolyArgs, wfTy_adtsExt (Δ' := Δ') hc.1, hc.2, Bool.and_self, ↓reduceIte]
      exact applyPolyArgs_adtsExt h
    · cases h
  | .key k :: rest, u, _, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [applyPolyArgs, hc, ↓reduceIte]
      exact applyPolyArgs_adtsExt h
    · cases h
  | .row sch :: rest, u, _, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [applyPolyArgs, wfSchema_adtsExt (Δ' := Δ') hc.1.1, hc.1.2, hc.2, Bool.and_self, ↓reduceIte]
      exact applyPolyArgs_adtsExt h
    · cases h

private theorem checkFieldInstsWf_adtsExt {Δ Δ' : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {insts : List FieldPolyInst},
      checkFieldInstsWf Δ tvars ΓK ΓR insts = true →
      checkFieldInstsWf (Δ ++ Δ') tvars ΓK ΓR insts = true
  | [], _ => rfl
  | (_, _, _) :: _, h => by
    simp only [checkFieldInstsWf, Bool.and_eq_true] at h ⊢
    exact ⟨wfTyList_adtsExt h.1, checkFieldInstsWf_adtsExt h.2⟩

private theorem instOneFieldTy_adtsExt {Δ Δ' : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {pArgs : List PolyArg} {ps : List Ty} {ft res : Ty}
    (h : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft = some res) :
    instOneFieldTy (Δ ++ Δ') tvars ΓK ΓR pArgs ps ft = some res := by
  by_cases hm : ∃ s f, ft = .meth s f
  · rcases hm with ⟨selfTy, fnTy, rfl⟩
    dsimp only [instOneFieldTy] at h ⊢
    cases ha : applyPolyArgs Δ tvars ΓK ΓR pArgs fnTy with
    | none => rw [ha] at h; cases h
    | some t =>
      rw [ha] at h
      rw [applyPolyArgs_adtsExt (Δ' := Δ') ha]
      exact h
  · have hdef : ∀ (Δ0 : Adts),
        instOneFieldTy Δ0 tvars ΓK ΓR pArgs ps ft =
          if noSurfaceMeth ft then
            match applyPolyArgs Δ0 tvars ΓK ΓR pArgs ft with
            | some (.arrow ps' retTy) =>
              if tyEqList ps ps' then some (.arrow ps retTy) else none
            | _ => none
          else none := by
      intro Δ0
      cases ft <;> first | (exfalso; exact hm ⟨_, _, rfl⟩) | rfl
    rw [hdef Δ] at h
    rw [hdef (Δ ++ Δ')]
    by_cases hnm : noSurfaceMeth ft = true
    · simp only [hnm, ↓reduceIte] at h ⊢
      cases ha : applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
      | none => rw [ha] at h; cases h
      | some t =>
        rw [ha] at h
        rw [applyPolyArgs_adtsExt (Δ' := Δ') ha]
        exact h
    · simp [hnm] at h

private theorem applyInstFieldTys_adtsExt {Δ Δ' : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts →
      applyInstFieldTys (Δ ++ Δ') tvars ΓK ΓR insts fts = some outFts
  | [], _, h => h
  | (k, ft) :: rest, _, h => by
    dsimp only [applyInstFieldTys] at h ⊢
    cases hr : applyInstFieldTys Δ tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      rw [applyInstFieldTys_adtsExt (Δ' := Δ') hr]
      dsimp only at h ⊢
      cases hl : lookupFieldInst insts k with
      | none => rw [hl] at h; exact h
      | some pair =>
        rw [hl] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h ⊢
        cases hi : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          rw [instOneFieldTy_adtsExt (Δ' := Δ') hi]
          exact h

private theorem validGroundTag_adtsExt {Δ Δ' : Adts} {tag : GroundTag}
    (h : validGroundTag Δ tag = true) : validGroundTag (Δ ++ Δ') tag = true := by
  cases tag with
  | adt0 adtId =>
    simp only [validGroundTag] at h ⊢
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      rw [hadt] at h
      rw [getElem?_append_of_some hadt]
      exact h
  | _ => rfl

private theorem applyLetExitExcept_err :
    ∀ (k : Nat) (msg : String), applyLetExitExcept k (.error msg) = .error msg
  | 0, _ => rfl
  | k + 1, msg => applyLetExitExcept_err k msg

private theorem applyLetExitExcept_imp' {letExit : Nat} {x1 x2 : Except String Ty} {T : Ty}
    (himp : ∀ t0, x1 = .ok t0 → x2 = .ok t0)
    (hok : applyLetExitExcept letExit x1 = .ok T) :
    applyLetExitExcept letExit x2 = .ok T := by
  cases hx1 : x1 with
  | error err =>
    rw [hx1, applyLetExitExcept_err] at hok
    cases hok
  | ok t0 =>
    rw [hx1] at hok
    rw [himp t0 hx1]
    exact hok

private theorem except_bind_imp' {α β : Type} {m1 m2 : Except String α} {f1 f2 : α → Except String β} {b : β}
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

private theorem except_if_imp' {α : Type} {c1 c2 : Bool} {x1 x2 : Except String α} {msg : String} {b : α}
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

private theorem letExit_bind1' {α : Type} {letExit : Nat} {m1 m2 : Except String α}
    {f : α → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hok : applyLetExitExcept letExit (m1 >>= f) = .ok T) :
    applyLetExitExcept letExit (m2 >>= f) = .ok T :=
  applyLetExitExcept_imp' (fun _ => except_bind_imp' hm (fun _ _ h => h)) hok

private theorem letExit_bind2' {α β : Type} {letExit : Nat}
    {m1 m2 : Except String α} {n1 n2 : Except String β}
    {f : α → β → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hn : ∀ b, n1 = .ok b → n2 = .ok b)
    (hok : applyLetExitExcept letExit (do let a ← m1; let b ← n1; f a b) = .ok T) :
    applyLetExitExcept letExit (do let a ← m2; let b ← n2; f a b) = .ok T :=
  applyLetExitExcept_imp'
    (fun _ => except_bind_imp' hm (fun _ _ => except_bind_imp' hn (fun _ _ h => h))) hok

private theorem letExit_bind3' {α β γ : Type} {letExit : Nat}
    {m1 m2 : Except String α} {n1 n2 : Except String β} {p1 p2 : Except String γ}
    {f : α → β → γ → Except String Ty} {T : Ty}
    (hm : ∀ a, m1 = .ok a → m2 = .ok a)
    (hn : ∀ b, n1 = .ok b → n2 = .ok b)
    (hp : ∀ c, p1 = .ok c → p2 = .ok c)
    (hok : applyLetExitExcept letExit (do let a ← m1; let b ← n1; let c ← p1; f a b c) = .ok T) :
    applyLetExitExcept letExit (do let a ← m2; let b ← n2; let c ← p2; f a b c) = .ok T :=
  applyLetExitExcept_imp'
    (fun _ => except_bind_imp' hm (fun _ _ =>
      except_bind_imp' hn (fun _ _ => except_bind_imp' hp (fun _ _ h => h)))) hok

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
mutual
theorem synthExprTR_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      synthExprTR (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ letExit e = .ok T
  | _, _, _, _, _, .let_ _ _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine except_if_imp' (fun hc => ?_) (fun _ h1 => ?_) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨wfTy_adtsExt hc.1, wfRefineTy_refinesExt hc.2⟩
    · cases hs : synthExprTR Δ R D _ _ _ _ 0 _ with
      | error _ => rw [hs] at h1; cases h1
      | ok valTy =>
        rw [hs] at h1
        rw [synthExprTR_adtsRefinesExt hs]
        exact except_if_imp' id (fun _ => synthExprTR_adtsRefinesExt) h1
  | _, _, _, _, _, .seq _ _, _, h => by
    unfold synthExprTR at h ⊢
    cases hs : synthExprTR Δ R D _ _ _ _ 0 _ with
    | error _ => rw [hs] at h; cases h
    | ok _ =>
      rw [hs] at h
      rw [synthExprTR_adtsRefinesExt hs]
      exact synthExprTR_adtsRefinesExt h
  | _, _, _, _, _, .bvar _, _, h | _, _, _, _, _, .gvar _, _, h
  | _, _, _, _, _, .refVal _, _, h | _, _, _, _, _, .arrVal _, _, h => by
    unfold synthExprTR at h ⊢; exact h
  | _, _, _, _, _, .lit l, _, h => by
    cases l <;> (unfold synthExprTR at h ⊢; exact h)
  | _, _, _, _, _, .lam _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨wfTyList_adtsExt hc.1, wfRefineTyList_refinesExt hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | tvars, ΓK, ΓR, _, _, .recLam sig _ idx pArgs, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ h1 => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hc.1.1.1, checkSigWf_adtsExt hc.1.1.2⟩, wfRefineSig_refinesExt hc.1.2⟩,
        wfRefinePolyArgs_refinesExt hc.2⟩
    · cases hs : sig[idx]? with
      | none => rw [hs] at h1; cases h1
      | some triple =>
        rcases triple with ⟨pbs, ps, rt⟩
        rw [hs] at h1; dsimp only at h1 ⊢
        cases ha : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => rw [ha] at h1; cases h1
        | some resTy =>
          rw [ha] at h1
          rw [applyPolyArgs_adtsExt (Δ' := Δ') ha]
          dsimp only at h1 ⊢
          exact except_bind_imp' (fun _ => checkRecBodies_adtsRefinesExt) (fun _ _ h0 => h0) h1
  | _, _, _, _, _, .letrec _ _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, checkSigWf_adtsExt hc.1.2⟩, wfRefineSig_refinesExt hc.2⟩
    · exact except_bind_imp' (fun _ => checkRecBodies_adtsRefinesExt)
        (fun _ _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0))
  | _, _, _, _, _, .methVal _ _, _, h => by
    unfold synthExprTR at h ⊢; dsimp only at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨wfTy_adtsExt hc.1.1.1, wfRefineTy_refinesExt hc.1.1.2⟩, hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .tyLam _, _, h | _, _, _, _, _, .keyLam _ _, _, h
  | _, _, _, _, _, .rowLam _ _, _, h | _, _, _, _, _, .keyApp _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_if_imp' id (fun _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0))) h
  | _, _, _, _, _, .isAdt adtId _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ h1 => ?_) h
    by_cases hlt : adtId < Δ.length
    · have hlt' : adtId < (Δ ++ Δ').length := Nat.lt_of_lt_of_le hlt (by simp)
      simp only [hlt, hlt', ↓reduceIte] at h1 ⊢
      exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0) h1
    · simp only [hlt, ↓reduceIte] at h1; cases h1
  | _, _, _, _, _, .isVariant adtId varIdx _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some adt =>
      rw [hd] at h1
      rw [getElem?_append_of_some hd]
      dsimp only at h1 ⊢
      by_cases hlt : varIdx < adt.variants.length
      · simp only [hlt, ↓reduceIte] at h1 ⊢
        exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0) h1
      · simp only [hlt, ↓reduceIte] at h1; cases h1
  | _, _, _, _, _, .unfold _, _, h | _, _, _, _, _, .tupleGet _ _, _, h
  | _, _, _, _, _, .getField _ _, _, h | _, _, _, _, _, .getFieldDirect _ _, _, h
  | _, _, _, _, _, .rowColCount _, _, h | _, _, _, _, _, .tableEmptyFromRow _, _, h
  | _, _, _, _, _, .tableLen _, _, h | _, _, _, _, _, .tableColCount _, _, h
  | _, _, _, _, _, .tableEmpty _, _, h | _, _, _, _, _, .deref _, _, h
  | _, _, _, _, _, .rawArrayLen _, _, h | _, _, _, _, _, .raise _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind1' (fun _ => synthExprTR_adtsRefinesExt) h
  | _, _, _, _, _, .tyApp _ _, _, h | _, _, _, _, _, .tableEmpty1 _ _, _, h
  | _, _, _, _, _, .allocRef _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨wfTy_adtsExt hc.1.1, wfRefineTy_refinesExt hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .sub _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨wfTy_adtsExt hc.1, wfRefineTy_refinesExt hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .rowApp _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨wfSchema_adtsExt hc.1.1, wfRefineSchema_refinesExt hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .fold muTy _, _, h => by
    unfold synthExprTR at h ⊢
    cases muTy <;> try (rw [applyLetExitExcept_err] at h; cases h)
    dsimp only at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨wfTy_adtsExt hc.1, wfRefineTy_refinesExt hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .tuple _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind1' (fun _ => synthTupleList_adtsRefinesExt) h
  | _, _, _, _, _, .record _ _, _, h | _, _, _, _, _, .rowLit _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_if_imp' id (fun _ => except_bind_imp' (fun _ => synthFieldList_adtsRefinesExt) (fun _ _ h0 => h0))) h
  | _, _, _, _, _, .recExtend _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_if_imp' id (fun _ =>
        except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
          (fun _ _ => except_bind_imp' (fun _ => synthFieldList_adtsRefinesExt) (fun _ _ h0 => h0)))) h
  | tvars, ΓK, ΓR, _, _, .instFields _ insts, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨hc.1.1, checkFieldInstsWf_adtsExt hc.1.2⟩, wfRefineFieldInsts_refinesExt hc.2⟩
    · refine except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun eTy0 _ h1 => ?_)
      cases hu : unfoldRefineHead eTy0 <;> rw [hu] at h1 <;> try (cases h1; done)
      rename_i fts
      dsimp only at h1 ⊢
      refine except_if_imp' id (fun _ h2 => ?_) h1
      cases ha : applyInstFieldTys Δ tvars ΓK ΓR insts fts with
      | none => rw [ha] at h2; cases h2
      | some outFts =>
        rw [ha] at h2
        rw [applyInstFieldTys_adtsExt (Δ' := Δ') ha]
        exact h2
  | _, _, _, _, _, .asTag _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_if_imp' validGroundTag_adtsExt (fun _ =>
        except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
          (fun _ _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)))) h
  | _, _, _, _, _, .rowLit1 _ _, _, h | _, _, _, _, _, .rowGet _ _, _, h
  | _, _, _, _, _, .rowHas _ _, _, h | _, _, _, _, _, .rowColNameN _ _, _, h
  | _, _, _, _, _, .tableColNameN _ _, _, h | _, _, _, _, _, .tableRowN _ _, _, h
  | _, _, _, _, _, .tableAddRow _ _, _, h | _, _, _, _, _, .tableStack _ _, _, h
  | _, _, _, _, _, .tableHConcat _ _, _, h | _, _, _, _, _, .tableDrop _ _, _, h
  | _, _, _, _, _, .setRef _ _, _, h | _, _, _, _, _, .rawArrayGet _ _, _, h
  | _, _, _, _, _, .tryCatch _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind2' (fun _ => synthExprTR_adtsRefinesExt) (fun _ => synthExprTR_adtsRefinesExt) h
  | _, _, _, _, _, .tableLit _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hc.1.1.1, wfTyList_adtsExt hc.1.1.2⟩, wfRefineTyList_refinesExt hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => checkTableRows_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .allocUninit _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ h0 => h0)) h
    simp only [Bool.and_eq_true] at hc ⊢
    exact ⟨⟨wfTy_adtsExt hc.1.1, wfRefineTy_refinesExt hc.1.2⟩, hc.2⟩
  | _, _, _, _, _, .if_ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
        except_if_imp' id (fun _ =>
          except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
            (fun _ _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0))))) h
  | _, _, _, _, _, .tableCell _ _ _, _, h | _, _, _, _, _, .tableCellIndex _ _ _, _, h
  | _, _, _, _, _, .tableReplaceCol _ _ _, _, h | _, _, _, _, _, .tableRename _ _ _, _, h
  | _, _, _, _, _, .rawArraySet _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact letExit_bind3' (fun _ => synthExprTR_adtsRefinesExt)
      (fun _ => synthExprTR_adtsRefinesExt) (fun _ => synthExprTR_adtsRefinesExt) h
  | _, _, _, _, _, .tableRow _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun tblTy0 _ h1 => ?_)) h
    cases hu : unfoldRefineHead tblTy0 <;> rw [hu] at h1 <;> try (cases h1; done)
    rename_i s
    cases s with
    | mk es tl ord =>
      cases tl <;> cases ord <;> try (cases h1; done)
      dsimp only at h1 ⊢
      exact except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ h0 => h0) h1
  | _, _, _, _, _, .tableSelect _ _, _, h => by
    unfold synthExprTR at h ⊢
    exact applyLetExitExcept_imp' (fun _ =>
      except_if_imp' id (fun _ =>
        except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
          (fun _ _ => except_bind_imp' (fun _ => synthTupleList_adtsRefinesExt) (fun _ _ h0 => h0)))) h
  | _, _, _, _, _, .rawArrayLit _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨wfTy_adtsExt hc.1.1, wfRefineTy_refinesExt hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .rawArrayOf _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h
    · simp only [Bool.and_eq_true] at hc ⊢
      exact ⟨⟨wfTy_adtsExt hc.1.1, wfRefineTy_refinesExt hc.1.2⟩, hc.2⟩
    · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
        (fun _ _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0))
  | _, _, _, _, _, .adtCtor adtId varIdx _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some adt =>
      rw [hd] at h1
      rw [getElem?_append_of_some hd]
      dsimp only at h1 ⊢
      cases hv : adt.variants[varIdx]? with
      | none => rw [hv] at h1; cases h1
      | some _ =>
        rw [hv] at h1; dsimp only at h1 ⊢
        refine except_if_imp' id (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h1
        · simp only [Bool.and_eq_true] at hc ⊢
          exact ⟨⟨⟨wfTyList_adtsExt hc.1.1.1, wfRefineTyList_refinesExt hc.1.1.2⟩, hc.1.2⟩,
            wfRefineTyVars_refinesExt hc.2⟩
        · exact except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .cases_ adtId _ _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ h1 => ?_) h
    cases hd : Δ[adtId]? with
    | none => rw [hd] at h1; cases h1
    | some _ =>
      rw [hd] at h1
      rw [getElem?_append_of_some hd]
      dsimp only at h1 ⊢
      refine except_if_imp' id (fun _ => except_if_imp' (fun hc => ?_) (fun _ => ?_)) h1
      · simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨⟨⟨⟨⟨wfTyList_adtsExt hc.1.1.1.1.1, wfRefineTyList_refinesExt hc.1.1.1.1.2⟩, hc.1.1.1.2⟩,
          wfTy_adtsExt hc.1.1.2⟩, wfRefineTy_refinesExt hc.1.2⟩,
          wfRefineTyVars_refinesExt hc.2.1, hc.2.2⟩
      · exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
          (fun _ _ => except_if_imp' id (fun _ =>
            except_bind_imp' (fun _ => checkCasesBranches_adtsRefinesExt)
              (fun _ _ => except_bind_imp' (fun _ => checkCasesElse_adtsRefinesExt) (fun _ _ h0 => h0))))
  | _, _, _, _, _, .app _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun fnTy0 _ h1 => ?_)) h
    cases hu : unfoldRefineHead fnTy0 <;> rw [hu] at h1 <;> try (cases h1; done)
    dsimp only at h1 ⊢
    exact except_if_imp' id (fun _ =>
      except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ h0 => h0)) h1
  | _, _, _, _, _, .primApp p args, _, h => by
    unfold synthExprTR at h ⊢
    cases hp1 : isStructEq2Prim p with
    | some _ =>
      rw [hp1] at h; dsimp only at h ⊢
      cases args with
      | nil => rw [applyLetExitExcept_err] at h; cases h
      | cons _ es1 =>
        cases es1 with
        | nil => rw [applyLetExitExcept_err] at h; cases h
        | cons _ es2 =>
          cases es2 with
          | nil =>
            refine applyLetExitExcept_imp' (fun _ =>
              except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
                except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
                  except_if_imp' (fun hc => ?_) (fun _ h0 => h0)))) h
            simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
            exact ⟨⟨hc.1.1.imp noEqualsHook_adtsExt noEqualsHook_adtsExt, hc.1.2⟩, hc.2⟩
          | cons _ _ => rw [applyLetExitExcept_err] at h; cases h
    | none =>
      rw [hp1] at h; dsimp only at h ⊢
      cases hp2 : isStructWithin3Prim p with
      | some _ =>
        rw [hp2] at h; dsimp only at h ⊢
        cases args with
        | nil => rw [applyLetExitExcept_err] at h; cases h
        | cons _ es1 =>
          cases es1 with
          | nil => rw [applyLetExitExcept_err] at h; cases h
          | cons _ es2 =>
            cases es2 with
            | nil => rw [applyLetExitExcept_err] at h; cases h
            | cons _ es3 =>
              cases es3 with
              | nil =>
                refine applyLetExitExcept_imp' (fun _ =>
                  except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
                    except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
                      except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ =>
                        except_if_imp' (fun hc => ?_) (fun _ h0 => h0))))) h
                simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
                exact ⟨⟨⟨hc.1.1.1, hc.1.1.2.imp noEqualsHook_adtsExt noEqualsHook_adtsExt⟩, hc.1.2⟩, hc.2⟩
              | cons _ _ => rw [applyLetExitExcept_err] at h; cases h
      | none =>
        rw [hp2] at h; dsimp only at h ⊢
        exact letExit_bind1' (fun _ => checkArgList_adtsRefinesExt) h
  | _, _, _, _, _, .eqStep _ _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ => except_if_imp' isEqStepAdt_adtsExt (fun _ => ?_)) h
    exact except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ h0 => h0)
  | _, _, _, _, _, .checkedCast ty _ _ _, _, h
  | _, _, _, _, _, .skippedCast ty _ _ _, _, h => by
    unfold synthExprTR at h ⊢
    refine applyLetExitExcept_imp' (fun _ h1 => ?_) h
    cases ty with
    | refine rId _ _ _ =>
      dsimp only at h1 ⊢
      refine except_if_imp' (fun hc => ?_) (fun _ h2 => ?_) h1
      · simp only [Bool.and_eq_true] at hc ⊢
        exact ⟨wfTy_adtsExt hc.1, wfRefineTy_refinesExt hc.2⟩
      · cases hR : R[rId]? with
        | none => rw [hR] at h2; cases h2
        | some _ =>
          rw [hR] at h2
          rw [getElem?_append_of_some hR]
          dsimp only at h2 ⊢
          exact except_if_imp' id (fun _ =>
            except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
              (fun _ _ => except_if_imp' id (fun _ =>
                except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0)))) h2
    | _ => cases h1

theorem synthTupleList_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      synthTupleList (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ es = .ok ts
  | _, _, _, _, [], _, h => h
  | _, _, _, _, _ :: _, _, h => by
    unfold synthTupleList at h ⊢
    exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
      (fun _ _ => except_bind_imp' (fun _ => synthTupleList_adtsRefinesExt) (fun _ _ h0 => h0)) h

theorem synthFieldList_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      synthFieldList (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ fs = .ok fts
  | _, _, _, _, [], _, h => h
  | _, _, _, _, (_, _) :: _, _, h => by
    unfold synthFieldList at h ⊢
    exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
      (fun _ _ => except_bind_imp' (fun _ => synthFieldList_adtsRefinesExt) (fun _ _ h0 => h0)) h

theorem checkArgList_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty} {u : Unit},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok u →
      checkArgList (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ es ts = .ok u
  | _, _, _, _, [], [], _, h => h
  | _, _, _, _, [], _ :: _, _, h | _, _, _, _, _ :: _, [], _, h => by cases h
  | _, _, _, _, _ :: _, _ :: _, _, h => by
    unfold checkArgList at h ⊢
    exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
      (fun _ _ => except_if_imp' id (fun _ => checkArgList_adtsRefinesExt)) h

theorem checkTableRows_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rs : List (List Expr)} {colTys : List Ty} {u : Unit},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs colTys = .ok u →
      checkTableRows (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ rs colTys = .ok u
  | _, _, _, _, [], _, _, h => h
  | _, _, _, _, _ :: _, _, _, h => by
    unfold checkTableRows at h ⊢
    exact except_bind_imp' (fun _ => checkArgList_adtsRefinesExt) (fun _ _ => checkTableRows_adtsRefinesExt) h

theorem checkRecBodies_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr} {u : Unit},
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok u →
      checkRecBodies (Δ ++ Δ') (R ++ R') D k tvars ΓK ΓR Γ_rec ss bs = .ok u
  | _, _, _, _, _, [], [], _, h => h
  | _, _, _, _, _, _ :: _, [], _, h | _, _, _, _, _, [], _ :: _, _, h => by cases h
  | _, tvars, ΓK, ΓR, Γ_rec, (pbs, _, _) :: _, _ :: _, _, h => by
    unfold checkRecBodies at h ⊢; dsimp only at h ⊢
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      rw [hep] at h
      dsimp only at h ⊢
      exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
        (fun _ _ => except_if_imp' id (fun _ => checkRecBodies_adtsRefinesExt)) h

theorem checkCasesBranches_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty}
      {brs : List (Nat × Expr)} {u : Unit},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok u →
      checkCasesBranches (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok u
  | _, _, _, _, _, _, _, [], _, h => h
  | _, _, _, _, adt, _, _, (vIdx, _) :: _, _, h => by
    unfold checkCasesBranches at h ⊢
    cases hv : adt.variants[vIdx]? with
    | none => rw [hv] at h; cases h
    | some _ =>
      rw [hv] at h; dsimp only at h ⊢
      exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt)
        (fun _ _ => except_if_imp' id (fun _ => checkCasesBranches_adtsRefinesExt)) h

theorem checkCasesElse_adtsRefinesExt {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {numVars : Nat} {brs : List (Nat × Expr)}
      {retTy : Ty} {eb : Option Expr} {u : Unit},
      checkCasesElse Δ R D tvars ΓK ΓR Γ numVars brs retTy eb = .ok u →
      checkCasesElse (Δ ++ Δ') (R ++ R') D tvars ΓK ΓR Γ numVars brs retTy eb = .ok u
  | _, _, _, _, _, _, _, none, _, h => h
  | _, _, _, _, _, _, _, some _, _, h => by
    unfold checkCasesElse at h ⊢
    exact except_bind_imp' (fun _ => synthExprTR_adtsRefinesExt) (fun _ _ h0 => h0) h
end

theorem checkDefListWith_adtsRefinesExt {allowSkipped : Bool} {Δ Δ' : Adts} {R R' : Refines} {D : Defs} :
    ∀ {ds : List DefEntry},
      checkDefListWith allowSkipped Δ R D ds = .ok () →
      checkDefListWith allowSkipped (Δ ++ Δ') (R ++ R') D ds = .ok ()
  | [], _ => rfl
  | d :: _, h => by
    unfold checkDefListWith at h ⊢
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hc' : (isVal d.body && checkInputAllocsWith allowSkipped (Δ ++ Δ') d.body &&
          freeFrom 0 0 0 d.ty && WfTy (Δ ++ Δ') 0 [] [] d.ty &&
          WfRefineTy (R ++ R') D 0 [] true d.ty) = true := by
        simp [hc.1.1.1.1, checkInputAllocsWith_adtsExt hc.1.1.1.2, hc.1.1.2,
          wfTy_adtsExt hc.1.2, wfRefineTy_refinesExt hc.2]
      simp only [hc', ↓reduceIte]
      cases hb : synthExpr Δ R D 0 [] [] [] d.body with
      | error _ => rw [hb] at h; cases h
      | ok bTy =>
        rw [hb] at h
        have hb' : synthExpr (Δ ++ Δ') (R ++ R') D 0 [] [] [] d.body = .ok bTy :=
          synthExprTR_adtsRefinesExt hb
        rw [hb']
        dsimp only [Bind.bind, Except.bind] at h ⊢
        split at h
        · rename_i hsub
          simp only [hsub, ↓reduceIte]
          exact checkDefListWith_adtsRefinesExt h
        · cases h
    · cases h

theorem checkTopDeclsWith_adtsRefinesExt {allowSkipped : Bool} {Δ Δ' : Adts} {R R' : Refines} :
    ∀ {D_sig D_out : Defs} {decls : List TopDecl},
      checkTopDeclsWith allowSkipped Δ R D_sig decls = .ok D_out →
      checkTopDeclsWith allowSkipped (Δ ++ Δ') (R ++ R') D_sig decls = .ok D_out
  | _, _, [], h => h
  | _, _, .funGroup fg :: _, h => by
    unfold checkTopDeclsWith at h ⊢
    cases hd : checkDefListWith allowSkipped Δ R (_ ++ fg) fg with
    | error _ => rw [hd] at h; cases h
    | ok _ =>
      rw [hd] at h
      rw [checkDefListWith_adtsRefinesExt (Δ' := Δ') (R' := R') hd]
      dsimp only [Bind.bind, Except.bind] at h ⊢
      exact checkTopDeclsWith_adtsRefinesExt h
  | D_sig, _, .valDecl ty init :: _, h => by
    unfold checkTopDeclsWith at h ⊢
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hc' : (checkInputAllocsWith allowSkipped (Δ ++ Δ') init && freeFrom 0 0 0 ty &&
          WfTy (Δ ++ Δ') 0 [] [] ty && WfRefineTy (R ++ R') D_sig 0 [] true ty) = true := by
        simp [checkInputAllocsWith_adtsExt hc.1.1.1, hc.1.1.2, wfTy_adtsExt hc.1.2, wfRefineTy_refinesExt hc.2]
      simp only [hc', ↓reduceIte]
      cases hi : synthExpr Δ R D_sig 0 [] [] [] init with
      | error _ => rw [hi] at h; cases h
      | ok actTy =>
        rw [hi] at h
        have hi' : synthExpr (Δ ++ Δ') (R ++ R') D_sig 0 [] [] [] init = .ok actTy :=
          synthExprTR_adtsRefinesExt hi
        rw [hi']
        dsimp only [Bind.bind, Except.bind] at h ⊢
        split at h
        · rename_i hsub
          simp only [hsub, ↓reduceIte]
          exact checkTopDeclsWith_adtsRefinesExt h
        · cases h
    · cases h

private theorem applyLetExitOne_ok_ex' {x : Except String Ty} {T : Ty}
    (h : applyLetExitOne x = .ok T) : ∃ t0, x = .ok t0 := by
  cases x with
  | error _ => simp [applyLetExitOne] at h
  | ok t0 => exact ⟨t0, rfl⟩

private theorem applyLetExitExcept_ok_ex' :
    ∀ {n : Nat} {x : Except String Ty} {T : Ty},
      applyLetExitExcept n x = .ok T → ∃ t0, x = .ok t0
  | 0, _, T, h => ⟨T, h⟩
  | _ + 1, _, _, h => by
    unfold applyLetExitExcept at h
    obtain ⟨_, h1⟩ := applyLetExitExcept_ok_ex' h
    exact applyLetExitOne_ok_ex' h1

private theorem bind_ok_ex' {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
theorem synthExprTR_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      dynGvarsBelow D.length (eraseExpr e) = true
  | _, _, _, _, _, .bvar _, _, _ | _, _, _, _, _, .lit _, _, _
  | _, _, _, _, _, .refVal _, _, _ | _, _, _, _, _, .arrVal _, _, _
  | _, _, _, _, _, .allocUninit _, _, _ => rfl
  | _, _, _, _, _, .gvar i, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases hd : D[i]? with
    | none => simp [hd] at h0
    | some _ =>
      obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hd
      simp [eraseExpr, dynGvarsBelow, hlt]
  | _, _, _, _, _, .let_ _ v b, _, h => by
    unfold synthExprTR at h
    split at h
    · cases hv : synthExprTR Δ R D _ _ _ _ 0 v with
      | error _ => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h; dsimp only at h
        split at h
        · simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow hv, synthExprTR_dynGvarsBelow h]
        · cases h
    · cases h
  | _, _, _, _, _, .seq a b, _, h => by
    unfold synthExprTR at h
    cases ha : synthExprTR Δ R D _ _ _ _ 0 a with
    | error _ => rw [ha] at h; cases h
    | ok _ =>
      rw [ha] at h
      simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthExprTR_dynGvarsBelow h]
  | _, _, _, _, _, .lam _ b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
      simp only [eraseExpr, dynGvarsBelow]
      exact synthExprTR_dynGvarsBelow hb
    · cases h0
  | tvars, ΓK, ΓR, _, _, .recLam sig bs idx pArgs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · cases hsig : sig[idx]? with
      | none => simp [hsig] at h0
      | some triple =>
        rcases triple with ⟨pbs, ps, rt⟩
        simp only [hsig] at h0
        cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => simp [happ] at h0
        | some _ =>
          simp only [happ] at h0
          obtain ⟨_, hrec, _⟩ := bind_ok_ex' h0
          exact checkRecBodies_dynGvarsBelow hrec
    · cases h0
  | _, _, _, _, _, .letrec _ bs b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hrec, hrest⟩ := bind_ok_ex' h0
      obtain ⟨_, hb, _⟩ := bind_ok_ex' hrest
      simp [eraseExpr, dynGvarsBelow, checkRecBodies_dynGvarsBelow hrec, synthExprTR_dynGvarsBelow hb]
    · cases h0
  | _, _, _, _, _, .methVal _ b, _, h | _, _, _, _, _, .tyLam b, _, h
  | _, _, _, _, _, .keyLam _ b, _, h | _, _, _, _, _, .rowLam _ b, _, h
  | _, _, _, _, _, .tyApp b _, _, h | _, _, _, _, _, .keyApp b _, _, h
  | _, _, _, _, _, .rowApp b _, _, h | _, _, _, _, _, .instFields b _, _, h
  | _, _, _, _, _, .tableEmpty1 b _, _, h | _, _, _, _, _, .allocRef _ b, _, h
  | _, _, _, _, _, .isAdt _ b, _, h | _, _, _, _, _, .sub b _, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
      simp only [eraseExpr, dynGvarsBelow]
      exact synthExprTR_dynGvarsBelow hb
    · cases h0
  | _, _, _, _, _, .fold muTy b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases muTy with
    | mu _ =>
      dsimp only at h0
      split at h0
      · obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
        simp only [eraseExpr]
        exact synthExprTR_dynGvarsBelow hb
      · cases h0
    | _ => cases h0
  | _, _, _, _, _, .unfold b, _, h | _, _, _, _, _, .tupleGet b _, _, h
  | _, _, _, _, _, .getField b _, _, h | _, _, _, _, _, .getFieldDirect b _, _, h
  | _, _, _, _, _, .rowColCount b, _, h | _, _, _, _, _, .tableEmptyFromRow b, _, h
  | _, _, _, _, _, .tableLen b, _, h | _, _, _, _, _, .tableColCount b, _, h
  | _, _, _, _, _, .tableEmpty b, _, h | _, _, _, _, _, .deref b, _, h
  | _, _, _, _, _, .rawArrayLen b, _, h | _, _, _, _, _, .raise b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
    simp only [eraseExpr, dynGvarsBelow]
    exact synthExprTR_dynGvarsBelow hb
  | _, _, _, _, _, .isVariant adtId _ b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some _ =>
      simp only [hadt] at h0
      split at h0
      · obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
        simp only [eraseExpr, dynGvarsBelow]
        exact synthExprTR_dynGvarsBelow hb
      · cases h0
  | _, _, _, _, _, .tuple _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨_, hes, _⟩ := bind_ok_ex' h0
    exact synthTupleList_dynGvarsBelow hes
  | _, _, _, _, _, .record _ fs, _, h | _, _, _, _, _, .rowLit _ fs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hfs, _⟩ := bind_ok_ex' h0
      exact synthFieldList_dynGvarsBelow hfs
    · cases h0
  | _, _, _, _, _, .recExtend b u, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hb, h1⟩ := bind_ok_ex' h0
      obtain ⟨_, hu, _⟩ := bind_ok_ex' h1
      simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow hb, synthFieldList_dynGvarsBelow hu]
    · cases h0
  | _, _, _, _, _, .rowLit1 a b, _, h | _, _, _, _, _, .rowGet a b, _, h
  | _, _, _, _, _, .rowHas a b, _, h | _, _, _, _, _, .rowColNameN a b, _, h
  | _, _, _, _, _, .tableColNameN a b, _, h | _, _, _, _, _, .tableRowN a b, _, h
  | _, _, _, _, _, .tableAddRow a b, _, h | _, _, _, _, _, .tableStack a b, _, h
  | _, _, _, _, _, .tableHConcat a b, _, h | _, _, _, _, _, .tableDrop a b, _, h
  | _, _, _, _, _, .setRef a b, _, h | _, _, _, _, _, .rawArrayGet a b, _, h
  | _, _, _, _, _, .tryCatch a b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex' h0
    obtain ⟨_, hb, _⟩ := bind_ok_ex' h1
    simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthExprTR_dynGvarsBelow hb]
  | _, _, _, _, _, .rawArrayOf _ a b, _, h | _, _, _, _, _, .asTag _ a b, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, ha, h1⟩ := bind_ok_ex' h0
      obtain ⟨_, hb, _⟩ := bind_ok_ex' h1
      simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthExprTR_dynGvarsBelow hb]
    · cases h0
  | _, _, _, _, _, .tableCell a b c, _, h | _, _, _, _, _, .tableCellIndex a b c, _, h
  | _, _, _, _, _, .tableReplaceCol a b c, _, h | _, _, _, _, _, .tableRename a b c, _, h
  | _, _, _, _, _, .rawArraySet a b c, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex' h0
    obtain ⟨_, hb, h2⟩ := bind_ok_ex' h1
    obtain ⟨_, hc, _⟩ := bind_ok_ex' h2
    simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthExprTR_dynGvarsBelow hb, synthExprTR_dynGvarsBelow hc]
  | _, _, _, _, _, .if_ a b c, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨_, ha, h1⟩ := bind_ok_ex' h0
    split at h1
    · obtain ⟨_, hb, h2⟩ := bind_ok_ex' h1
      obtain ⟨_, hc, _⟩ := bind_ok_ex' h2
      simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthExprTR_dynGvarsBelow hb, synthExprTR_dynGvarsBelow hc]
    · cases h1
  | _, _, _, _, _, .tableLit _ _ _ rs, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hrs, _⟩ := bind_ok_ex' h0
      exact checkTableRows_dynGvarsBelow hrs
    · cases h0
  | _, _, _, _, _, .tableRow a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨tblTy0, ha, h1⟩ := bind_ok_ex' h0
    generalize unfoldRefineHead tblTy0 = uTy at h1
    cases uTy with
    | table s =>
      cases s with
      | mk _ tl ord =>
        cases tl <;> cases ord <;> try cases h1
        dsimp only at h1
        obtain ⟨_, hes, _⟩ := bind_ok_ex' h1
        simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, checkArgList_dynGvarsBelow hes]
    | _ => cases h1
  | _, _, _, _, _, .tableSelect a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, ha, h1⟩ := bind_ok_ex' h0
      obtain ⟨_, hes, _⟩ := bind_ok_ex' h1
      simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, synthTupleList_dynGvarsBelow hes]
    · cases h0
  | _, _, _, _, _, .rawArrayLit _ es, _, h | _, _, _, _, _, .eqStep _ _ _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    split at h0
    · obtain ⟨_, hes, _⟩ := bind_ok_ex' h0
      exact checkArgList_dynGvarsBelow hes
    · cases h0
  | _, _, _, _, _, .adtCtor adtId varIdx _ _ es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some adt =>
      simp only [hadt] at h0
      cases hvar : adt.variants[varIdx]? with
      | none => simp [hvar] at h0
      | some _ =>
        simp only [hvar] at h0
        split at h0
        · split at h0
          · obtain ⟨_, hes, _⟩ := bind_ok_ex' h0
            exact checkArgList_dynGvarsBelow hes
          · cases h0
        · cases h0
  | _, _, _, _, _, .cases_ adtId _ _ s brs eb, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h0
    | some _ =>
      simp only [hadt] at h0
      split at h0
      · split at h0
        · obtain ⟨_, hs, h1⟩ := bind_ok_ex' h0
          split at h1
          · obtain ⟨_, hbrs, h2⟩ := bind_ok_ex' h1
            obtain ⟨_, heb, _⟩ := bind_ok_ex' h2
            simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow hs,
              checkCasesBranches_dynGvarsBelow hbrs, checkCasesElse_dynGvarsBelow heb]
          · cases h1
        · cases h0
      · cases h0
  | _, _, _, _, _, .app a es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    obtain ⟨fnTy0, ha, h1⟩ := bind_ok_ex' h0
    generalize unfoldRefineHead fnTy0 = uTy at h1
    cases uTy with
    | arrow _ _ =>
      dsimp only at h1
      split at h1
      · obtain ⟨_, hes, _⟩ := bind_ok_ex' h1
        simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow ha, checkArgList_dynGvarsBelow hes]
      · cases h1
    | _ => cases h1
  | _, _, _, _, _, .primApp p es, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases hp2 : isStructEq2Prim p with
    | some _ =>
      simp only [hp2] at h0
      cases es with
      | nil => cases h0
      | cons e1 es1 =>
        cases es1 with
        | nil => cases h0
        | cons e2 es2 =>
          cases es2 with
          | nil =>
            obtain ⟨_, h1, hrest⟩ := bind_ok_ex' h0
            obtain ⟨_, h2, _⟩ := bind_ok_ex' hrest
            simp [eraseExpr, eraseExprList, dynGvarsBelow, dynGvarsBelowList,
              synthExprTR_dynGvarsBelow h1, synthExprTR_dynGvarsBelow h2]
          | cons _ _ => cases h0
    | none =>
      simp only [hp2] at h0
      cases hp3 : isStructWithin3Prim p with
      | some _ =>
        simp only [hp3] at h0
        cases es with
        | nil => cases h0
        | cons e0 es1 =>
          cases es1 with
          | nil => cases h0
          | cons e1 es2 =>
            cases es2 with
            | nil => cases h0
            | cons e2 es3 =>
              cases es3 with
              | nil =>
                obtain ⟨_, h1, hr1⟩ := bind_ok_ex' h0
                obtain ⟨_, h2, hr2⟩ := bind_ok_ex' hr1
                obtain ⟨_, h3, _⟩ := bind_ok_ex' hr2
                simp [eraseExpr, eraseExprList, dynGvarsBelow, dynGvarsBelowList,
                  synthExprTR_dynGvarsBelow h1, synthExprTR_dynGvarsBelow h2, synthExprTR_dynGvarsBelow h3]
              | cons _ _ => cases h0
      | none =>
        simp only [hp3] at h0
        obtain ⟨_, hes, _⟩ := bind_ok_ex' h0
        exact checkArgList_dynGvarsBelow hes
  | _, _, _, _, _, .checkedCast ty _ val cond, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases ty with
    | refine rId _ _ _ =>
      dsimp only at h0
      split at h0
      · cases hrd : R[rId]? with
        | none => simp [hrd] at h0
        | some _ =>
          simp only [hrd] at h0
          split at h0
          · obtain ⟨_, hv, h1⟩ := bind_ok_ex' h0
            split at h1
            · obtain ⟨_, hc, _⟩ := bind_ok_ex' h1
              simp [eraseExpr, dynGvarsBelow, synthExprTR_dynGvarsBelow hv, synthExprTR_dynGvarsBelow hc]
            · cases h1
          · cases h0
      · cases h0
    | _ => cases h0
  | _, _, _, _, _, .skippedCast ty _ val _, _, h => by
    unfold synthExprTR at h
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' h
    cases ty with
    | refine rId _ _ _ =>
      dsimp only at h0
      split at h0
      · cases hrd : R[rId]? with
        | none => simp [hrd] at h0
        | some _ =>
          simp only [hrd] at h0
          split at h0
          · obtain ⟨_, hv, _⟩ := bind_ok_ex' h0
            simp only [eraseExpr]
            exact synthExprTR_dynGvarsBelow hv
          · cases h0
      · cases h0
    | _ => cases h0

theorem synthTupleList_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      dynGvarsBelowList D.length (eraseExprList es) = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _ :: _, _, h => by
    unfold synthTupleList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex' h
    obtain ⟨_, hes, _⟩ := bind_ok_ex' h1
    simp [eraseExprList, dynGvarsBelowList, synthExprTR_dynGvarsBelow he, synthTupleList_dynGvarsBelow hes]

theorem synthFieldList_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      dynGvarsBelowFields D.length (eraseExprFields fs) = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, (_, _) :: _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex' h
    obtain ⟨_, hfs, _⟩ := bind_ok_ex' h1
    simp [eraseExprFields, dynGvarsBelowFields, synthExprTR_dynGvarsBelow he, synthFieldList_dynGvarsBelow hfs]

theorem checkArgList_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () →
      dynGvarsBelowList D.length (eraseExprList es) = true
  | _, _, _, _, [], [], _ => rfl
  | _, _, _, _, [], _ :: _, h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, [], h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, _ :: _, h => by
    unfold checkArgList at h
    obtain ⟨_, he, h1⟩ := bind_ok_ex' h
    split at h1
    · simp [eraseExprList, dynGvarsBelowList, synthExprTR_dynGvarsBelow he, checkArgList_dynGvarsBelow h1]
    · cases h1

theorem checkTableRows_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rs : List (List Expr)} {colTys : List Ty},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs colTys = .ok () →
      dynGvarsBelowRows D.length (eraseExprRows rs) = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _ :: _, _, h => by
    unfold checkTableRows at h
    obtain ⟨_, hr, hrs⟩ := bind_ok_ex' h
    simp [eraseExprRows, dynGvarsBelowRows, checkArgList_dynGvarsBelow hr, checkTableRows_dynGvarsBelow hrs]

theorem checkRecBodies_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr},
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok () →
      dynGvarsBelowList D.length (eraseExprList bs) = true
  | _, _, _, _, _, [], [], _ => rfl
  | _, _, _, _, _, _ :: _, [], _ => rfl
  | _, _, _, _, _, [], _ :: _, h => by simp [checkRecBodies] at h
  | _, _, _, _, _, (_, _, _) :: _, _ :: _, h => by
    unfold checkRecBodies at h
    obtain ⟨_, hb, h1⟩ := bind_ok_ex' h
    split at h1
    · simp [eraseExprList, dynGvarsBelowList, synthExprTR_dynGvarsBelow hb, checkRecBodies_dynGvarsBelow h1]
    · cases h1

theorem checkCasesBranches_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} {brs : List (Nat × Expr)},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok () →
      dynGvarsBelowBranches D.length (eraseExprBranches brs) = true
  | _, _, _, _, _, _, _, [], _ => rfl
  | _, _, _, _, adt, _, _, (vIdx, _) :: _, h => by
    unfold checkCasesBranches at h
    cases hvar : adt.variants[vIdx]? with
    | none => simp [hvar] at h
    | some _ =>
      simp only [hvar] at h
      obtain ⟨_, hb, h1⟩ := bind_ok_ex' h
      split at h1
      · simp [eraseExprBranches, dynGvarsBelowBranches, synthExprTR_dynGvarsBelow hb, checkCasesBranches_dynGvarsBelow h1]
      · cases h1

theorem checkCasesElse_dynGvarsBelow {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {numVars : Nat} {brs : List (Nat × Expr)} {retTy : Ty} {opt : Option Expr},
      checkCasesElse Δ R D tvars ΓK ΓR Γ numVars brs retTy opt = .ok () →
      dynGvarsBelowOpt D.length (eraseExprOpt opt) = true
  | _, _, _, _, _, _, _, none, _ => rfl
  | _, _, _, _, _, _, _, some _, h => by
    unfold checkCasesElse at h
    obtain ⟨_, he, _⟩ := bind_ok_ex' h
    exact synthExprTR_dynGvarsBelow he
end

theorem isValWrapper_of_isVal_and_synth {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      isVal e = true →
      checkInputAllocsWith true Δ e = true →
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      isValWrapper e = true
  | _, _, _, _, _, .lit _, _, _, _, _ | _, _, _, _, _, .lam _ _, _, _, _, _
  | _, _, _, _, _, .recLam _ _ _ _, _, _, _, _ | _, _, _, _, _, .methVal _ _, _, _, _, _ => rfl
  | _, _, _, _, _, .tyLam b, _, _, _, hsyn => by
    unfold synthExprTR at hsyn
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' hsyn
    split at h0
    · rename_i hc
      exact isValWrapper_of_isPolySafe hc
    · cases h0
  | _, _, _, _, _, .keyLam _ b, _, _, _, hsyn | _, _, _, _, _, .rowLam _ b, _, _, _, hsyn => by
    unfold synthExprTR at hsyn
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' hsyn
    split at h0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact isValWrapper_of_isPolySafe hc.1
    · cases h0
  | _, _, _, _, _, .fold muTy b, _, hv, ha, hsyn => by
    unfold synthExprTR at hsyn
    obtain ⟨_, h0⟩ := applyLetExitExcept_ok_ex' hsyn
    cases muTy with
    | mu _ =>
      dsimp only at h0
      split at h0
      · obtain ⟨_, hb, _⟩ := bind_ok_ex' h0
        simp only [isValWrapper]
        exact isValWrapper_of_isVal_and_synth hv ha hb
      · cases h0
    | _ => cases h0
  | _, _, _, _, _, .adtCtor _ _ _ (some _) args, _, _, ha, _ => by
    simp only [checkInputAllocsWith, Bool.and_eq_true] at ha
    have hemp : args = [] := List.isEmpty_iff.mp ha.1.2
    subst hemp
    rfl
  | _, _, _, _, _, .tuple (some _) _, _, _, ha, _
  | _, _, _, _, _, .record (some _) _, _, _, ha, _
  | _, _, _, _, _, .rowLit (some _) _, _, _, ha, _
  | _, _, _, _, _, .tableLit (some _) _ _ _, _, _, ha, _
  | _, _, _, _, _, .refVal _, _, _, ha, _
  | _, _, _, _, _, .arrVal _, _, _, ha, _ => by simp [checkInputAllocsWith] at ha
  | _, _, _, _, _, .bvar _, _, hv, _, _ | _, _, _, _, _, .gvar _, _, hv, _, _
  | _, _, _, _, _, .letrec _ _ _, _, hv, _, _ | _, _, _, _, _, .tyApp _ _, _, hv, _, _
  | _, _, _, _, _, .keyApp _ _, _, hv, _, _ | _, _, _, _, _, .rowApp _ _, _, hv, _, _
  | _, _, _, _, _, .unfold _, _, hv, _, _ | _, _, _, _, _, .tuple none _, _, hv, _, _
  | _, _, _, _, _, .tupleGet _ _, _, hv, _, _ | _, _, _, _, _, .record none _, _, hv, _, _
  | _, _, _, _, _, .recExtend _ _, _, hv, _, _ | _, _, _, _, _, .instFields _ _, _, hv, _, _
  | _, _, _, _, _, .getField _ _, _, hv, _, _ | _, _, _, _, _, .getFieldDirect _ _, _, hv, _, _
  | _, _, _, _, _, .rowLit none _, _, hv, _, _ | _, _, _, _, _, .rowLit1 _ _, _, hv, _, _
  | _, _, _, _, _, .rowGet _ _, _, hv, _, _ | _, _, _, _, _, .rowHas _ _, _, hv, _, _
  | _, _, _, _, _, .rowColCount _, _, hv, _, _ | _, _, _, _, _, .rowColNameN _ _, _, hv, _, _
  | _, _, _, _, _, .tableLit none _ _ _, _, hv, _, _ | _, _, _, _, _, .tableEmpty1 _ _, _, hv, _, _
  | _, _, _, _, _, .tableEmptyFromRow _, _, hv, _, _ | _, _, _, _, _, .tableLen _, _, hv, _, _
  | _, _, _, _, _, .tableColCount _, _, hv, _, _ | _, _, _, _, _, .tableColNameN _ _, _, hv, _, _
  | _, _, _, _, _, .tableRowN _ _, _, hv, _, _ | _, _, _, _, _, .tableCell _ _ _, _, hv, _, _
  | _, _, _, _, _, .tableCellIndex _ _ _, _, hv, _, _ | _, _, _, _, _, .tableRow _ _, _, hv, _, _
  | _, _, _, _, _, .tableEmpty _, _, hv, _, _ | _, _, _, _, _, .tableAddRow _ _, _, hv, _, _
  | _, _, _, _, _, .tableStack _ _, _, hv, _, _ | _, _, _, _, _, .tableHConcat _ _, _, hv, _, _
  | _, _, _, _, _, .tableReplaceCol _ _ _, _, hv, _, _ | _, _, _, _, _, .tableDrop _ _, _, hv, _, _
  | _, _, _, _, _, .tableRename _ _ _, _, hv, _, _ | _, _, _, _, _, .tableSelect _ _, _, hv, _, _
  | _, _, _, _, _, .allocRef _ _, _, hv, _, _ | _, _, _, _, _, .allocUninit _, _, hv, _, _
  | _, _, _, _, _, .deref _, _, hv, _, _ | _, _, _, _, _, .setRef _ _, _, hv, _, _
  | _, _, _, _, _, .rawArrayLit _ _, _, hv, _, _ | _, _, _, _, _, .rawArrayOf _ _ _, _, hv, _, _
  | _, _, _, _, _, .rawArrayGet _ _, _, hv, _, _ | _, _, _, _, _, .rawArraySet _ _ _, _, hv, _, _
  | _, _, _, _, _, .rawArrayLen _, _, hv, _, _ | _, _, _, _, _, .adtCtor _ _ _ none _, _, hv, _, _
  | _, _, _, _, _, .cases_ _ _ _ _ _ _, _, hv, _, _ | _, _, _, _, _, .isAdt _ _, _, hv, _, _
  | _, _, _, _, _, .isVariant _ _ _, _, hv, _, _ | _, _, _, _, _, .asTag _ _ _, _, hv, _, _
  | _, _, _, _, _, .app _ _, _, hv, _, _ | _, _, _, _, _, .primApp _ _, _, hv, _, _
  | _, _, _, _, _, .eqStep _ _ _ _, _, hv, _, _ | _, _, _, _, _, .let_ _ _ _, _, hv, _, _
  | _, _, _, _, _, .if_ _ _ _, _, hv, _, _ | _, _, _, _, _, .seq _ _, _, hv, _, _
  | _, _, _, _, _, .sub _ _, _, hv, _, _ | _, _, _, _, _, .tryCatch _ _, _, hv, _, _
  | _, _, _, _, _, .raise _, _, hv, _, _ | _, _, _, _, _, .checkedCast _ _ _ _, _, hv, _, _
  | _, _, _, _, _, .skippedCast _ _ _ _, _, hv, _, _ => by simp [isVal] at hv

theorem worldDefsWf_of_globalEnvRel {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {k : Nat} {w : World k}
    (hlen1 : (wBase w).defs1.length = D.length)
    (hlen2 : (wBase w).defs2.length = D.length)
    (hhooks : WfHooksAt Δ D)
    (hg : GlobalEnvRel Δ R D canonDefs k w)
    (hBridge : PureDefsBridge Δ D.length (wBase w).defs1 canonDefs (maxDynStoreFreePred canonDefs)) :
    WorldDefsWf Δ R k w := by
  refine ⟨hlen1.trans hlen2.symm, ?_, ?_, ?_, ?_⟩
  · intro i d1 hd1
    obtain ⟨hlt1, _⟩ := List.getElem?_eq_some_iff.mp hd1
    have hltD : i < D.length := hlen1 ▸ hlt1
    obtain ⟨v1, _, hv1_eq, _, hv1, _, _⟩ := hg.1 i (D[i]'hltD) (List.getElem?_eq_getElem hltD)
    rw [hd1] at hv1_eq
    rcases Option.some.inj hv1_eq with rfl
    exact hv1
  · intro i d2 hd2
    obtain ⟨hlt2, _⟩ := List.getElem?_eq_some_iff.mp hd2
    have hltD : i < D.length := hlen2 ▸ hlt2
    obtain ⟨_, v2, _, hv2_eq, _, hv2, _⟩ := hg.1 i (D[i]'hltD) (List.getElem?_eq_getElem hltD)
    rw [hd2] at hv2_eq
    rcases Option.some.inj hv2_eq with rfl
    exact hv2
  · intro adtId adt hk hadt hhook d1 hd1
    obtain ⟨hlt1, _⟩ := List.getElem?_eq_some_iff.mp hd1
    have hltD : hk.defIdx < D.length := hlen1 ▸ hlt1
    have hD : D[hk.defIdx]? = some (D[hk.defIdx]'hltD) := List.getElem?_eq_getElem hltD
    have hty := hhooks adtId adt hk (D[hk.defIdx]'hltD) hadt hhook hD
    obtain ⟨v1, v2, hv1_eq, hv2_eq, _, _, hint⟩ := hg.1 hk.defIdx (D[hk.defIdx]'hltD) hD
    rw [hd1] at hv1_eq
    rcases Option.some.inj hv1_eq with rfl
    rw [hty] at hint
    exact ⟨v2, hv2_eq, hint⟩
  · rw [hg.2.1, hlen1]
    exact hBridge

private theorem DynStepFnStarN.prefix_split {Δ : Adts} {D : DynDefs} :
    ∀ {n m : Nat} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr},
      m < n →
      DynStepFnStarN Δ D n σ0 a0 e0 σ1 a1 e1 →
      ∃ σm am em, DynStepFnStarN Δ D m σ0 a0 e0 σm am em ∧ isDynVal em = false
  | 0, _, _, _, _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, 0, σ0, _, a0, _, e0, _, _, h => by
    cases h with
    | head hnv _ _ => exact ⟨σ0, a0, e0, .refl σ0 a0 e0, hnv⟩
  | _ + 1, m + 1, _, _, _, _, _, _, hlt, h => by
    cases h with
    | head hnv hstep hrest =>
      obtain ⟨σm, am, em, hm, hnvm⟩ := DynStepFnStarN.prefix_split (Nat.lt_of_succ_lt_succ hlt) hrest
      exact ⟨σm, am, em, .head hnv hstep hm, hnvm⟩

private theorem DynStepFnStarN.evalDynStepsRem_prepend {Δ : Adts} {D : DynDefs} :
    ∀ {n fuel : Nat} {σ0 σ1 : DynStore} {a0 a1 : Nat} {e0 e1 : DynExpr},
      DynStepFnStarN Δ D n σ0 a0 e0 σ1 a1 e1 →
      n ≤ fuel →
      evalDynStepsRem fuel Δ D σ0 a0 e0 = evalDynStepsRem (fuel - n) Δ D σ1 a1 e1
  | 0, _, _, _, _, _, _, _, .refl _ _ _, _ => by simp
  | n + 1, fuel, _, _, _, _, _, _, .head hnv hstep hrest, hle => by
    cases fuel with
    | zero => omega
    | succ f =>
      have hf : n ≤ f := Nat.le_of_succ_le_succ hle
      have hsub : f + 1 - (n + 1) = f - n := by omega
      rw [hsub]
      simp [evalDynStepsRem, hnv, hstep, DynStepFnStarN.evalDynStepsRem_prepend hrest hf]

theorem stepSimWith_evalDynStepsRem
    {errRel : (m : Nat) → World m → DynExpr → DynExpr → Prop}
    {Δ : Adts} :
    ∀ {fuel2 k : Nat} {w : World k}
      {post : (j : Nat) → World j → DynExpr → DynExpr → Prop}
      {σ1 σ2 : DynStore} {a1 a2 : Nat} {e1 e2 : DynExpr},
      fuel2 < k →
      stepSimWith errRel Δ k w post σ1 σ2 a1 a2 e1 e2 →
      (evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 e2).1 ≠ .stuck ∧
      ((evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 e2).1 = .outOfFuel →
        ∀ f1, f1 ≤ fuel2 → (evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1).1 = .outOfFuel) ∧
      (∀ err, (evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 e2).1 = .dynErr err →
        ∃ s1, 1 ≤ s1 ∧
          (∀ f1, s1 ≤ f1 → (evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1).1 = .dynErr err) ∧
          (∀ f1, f1 < s1 → (evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1).1 = .outOfFuel)) ∧
      (∀ σ2' v2 rem2 a2',
        evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 e2 = (.val σ2' v2, rem2, a2') →
        ∃ s2, s2 ≤ fuel2 ∧ rem2 = fuel2 - s2 ∧
          ∃ s1, s2 ≤ s1 ∧
            ∃ (σ1' : DynStore) (a1' : Nat) (v1 : DynExpr) (w' : World (k - s2)),
              WExtKeepDefs (k - s2) (truncLe (Nat.sub_le k s2) w) w' ∧
              StoreSat (k - s2) w' σ1' σ2' ∧
              (wBase w').alloc1 ≤ a1' ∧
              (wBase w').alloc2 ≤ a2' ∧
              isDynVal v1 = true ∧
              isDynVal v2 = true ∧
              post (k - s2) w' v1 v2 ∧
              (∀ f1, s1 ≤ f1 → evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1 = (.val σ1' v1, f1 - s1, a1')) ∧
              (∀ f1, f1 < s1 → (evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1).1 = .outOfFuel)) := by
  intro fuel2
  induction fuel2 with
  | zero =>
    intro k w post σ1 σ2 a1 a2 e1 e2 hfuel hsim
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [stepSimWith] at hsim
      by_cases hv2 : isDynVal e2 = true
      · simp only [hv2, ↓reduceIte] at hsim
        obtain ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2', hpost⟩ := hsim
        obtain ⟨s1, hstarN⟩ := hstar.toStarN
        have hev2 : evalDynStepsRem 0 Δ (wBase w).defs2 σ2 a2 e2 = (.val σ2 e2, 0, a2) := by
          simp [evalDynStepsRem, hv2]
        refine ⟨(by rw [hev2]; intro hc; cases hc),
          (fun hc => by rw [hev2] at hc; cases hc),
          (fun _ hc => by rw [hev2] at hc; cases hc), ?_⟩
        intro σ2' v2 rem2 a2' heq
        rw [hev2] at heq
        simp only [Prod.mk.injEq, DynEvalResult.val.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨0, Nat.le_refl 0, rfl, s1, Nat.zero_le s1, σ1', a1', v1, w', ?_, hsat', ha1', ha2', hv1, hv2, hpost, ?_, ?_⟩
        · simpa only [Nat.sub_zero, truncLe_refl] using hkeep
        · intro f1 hf1; exact hstarN.to_evalDynStepsRem_val hv1 hf1
        · intro f1 hf1
          obtain ⟨_, _, _, hm, hnvm⟩ := hstarN.prefix_split hf1
          rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
      · have hnv2 : isDynVal e2 = false := Bool.eq_false_iff.mpr hv2
        simp only [hnv2, Bool.false_eq_true, ↓reduceIte] at hsim
        obtain ⟨⟨⟨σ2_1, a2_1, out2⟩, hs2⟩, hstep, herrBr⟩ := hsim
        have hnv1 : isDynVal e1 = false := by
          cases out2 with
          | step e2' =>
            obtain ⟨_, _, _, _, hplus, _⟩ := hstep σ2_1 a2_1 e2' hs2
            cases hplus with | head hnv _ _ => exact hnv
          | err err optV2 =>
            obtain ⟨_, _, _, _, _, _, _, hstar, hnvErr, _⟩ := herrBr σ2_1 a2_1 err optV2 hs2
            cases hstar with
            | refl => exact hnvErr
            | head hnv _ _ => exact hnv
        have hev2 : evalDynStepsRem 0 Δ (wBase w).defs2 σ2 a2 e2 = (.outOfFuel, 0, a2) := by
          simp [evalDynStepsRem, hnv2]
        refine ⟨(by rw [hev2]; intro hc; cases hc), ?_,
          (fun _ hc => by rw [hev2] at hc; cases hc),
          (fun _ _ _ _ hc => by rw [hev2] at hc; cases hc)⟩
        intro _ f1 hf1
        have hf0 : f1 = 0 := Nat.eq_zero_of_le_zero hf1
        subst hf0
        simp [evalDynStepsRem, hnv1]
  | succ f2 ih =>
    intro k w post σ1 σ2 a1 a2 e1 e2 hfuel hsim
    cases k with
    | zero => omega
    | succ k' =>
      have hfk : f2 < k' := Nat.lt_of_succ_lt_succ hfuel
      dsimp only [stepSimWith] at hsim
      by_cases hv2 : isDynVal e2 = true
      · simp only [hv2, ↓reduceIte] at hsim
        obtain ⟨σ1', a1', v1, w', hstar, hv1, hkeep, hsat', ha1', ha2', hpost⟩ := hsim
        obtain ⟨s1, hstarN⟩ := hstar.toStarN
        have hev2 : evalDynStepsRem (f2 + 1) Δ (wBase w).defs2 σ2 a2 e2 = (.val σ2 e2, f2 + 1, a2) := by
          simp [evalDynStepsRem, hv2]
        refine ⟨(by rw [hev2]; intro hc; cases hc),
          (fun hc => by rw [hev2] at hc; cases hc),
          (fun _ hc => by rw [hev2] at hc; cases hc), ?_⟩
        intro σ2' v2 rem2 a2' heq
        rw [hev2] at heq
        simp only [Prod.mk.injEq, DynEvalResult.val.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        refine ⟨0, Nat.zero_le _, rfl, s1, Nat.zero_le s1, σ1', a1', v1, w', ?_, hsat', ha1', ha2', hv1, hv2, hpost, ?_, ?_⟩
        · simpa only [Nat.sub_zero, truncLe_refl] using hkeep
        · intro f1 hf1; exact hstarN.to_evalDynStepsRem_val hv1 hf1
        · intro f1 hf1
          obtain ⟨_, _, _, hm, hnvm⟩ := hstarN.prefix_split hf1
          rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
      · have hnv2 : isDynVal e2 = false := Bool.eq_false_iff.mpr hv2
        simp only [hnv2, Bool.false_eq_true, ↓reduceIte] at hsim
        obtain ⟨⟨⟨σ2_1, a2_1, out2⟩, hs2⟩, hstep, herrBr⟩ := hsim
        cases out2 with
        | err err optV2 =>
          have hev2 : evalDynStepsRem (f2 + 1) Δ (wBase w).defs2 σ2 a2 e2 = (.dynErr err, f2, a2_1) := by
            simp [evalDynStepsRem, hnv2, hs2]
          obtain ⟨σ1_m, a1_m, e1_err, σ1', a1', optV1, _, hstar, hnvErr, hs1, _⟩ :=
            herrBr σ2_1 a2_1 err optV2 hs2
          obtain ⟨n1, hstarN⟩ := hstar.toStarN
          refine ⟨(by rw [hev2]; intro hc; cases hc),
            (fun hc => by rw [hev2] at hc; cases hc), ?_,
            (fun _ _ _ _ hc => by rw [hev2] at hc; cases hc)⟩
          intro err' heq
          rw [hev2] at heq
          dsimp only at heq
          rcases DynEvalResult.dynErr.inj heq with rfl
          refine ⟨n1 + 1, by omega, ?_, ?_⟩
          · intro f1 hf1
            rw [hstarN.to_evalDynStepsRem_err hnvErr hs1 hf1]
          · intro f1 hf1
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hf1) with hlt | rfl
            · obtain ⟨_, _, _, hm, hnvm⟩ := hstarN.prefix_split hlt
              rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
            · rw [hstarN.to_evalDynStepsRem_outOfFuel hnvErr]
        | step e2' =>
          have hev2 : evalDynStepsRem (f2 + 1) Δ (wBase w).defs2 σ2 a2 e2 =
              evalDynStepsRem f2 Δ (wBase w).defs2 σ2_1 a2_1 e2' := by
            simp [evalDynStepsRem, hnv2, hs2]
          obtain ⟨σ1_1, a1_1, e1', w1, hplus, hkeep1, hsat1, ha1_1, ha2_1, hcont⟩ :=
            hstep σ2_1 a2_1 e2' hs2
          have hd1 : (wBase w1).defs1 = (wBase w).defs1 := by
            simpa only [wBase_trunc1] using hkeep1.2.1
          have hd2 : (wBase w1).defs2 = (wBase w).defs2 := by
            simpa only [wBase_trunc1] using hkeep1.2.2
          obtain ⟨d1, hd1_pos, hstar1⟩ := hplus.toStarN
          obtain ⟨ihNs, ihOof, ihErr, ihVal⟩ := ih hfk hcont
          rw [hd1] at ihOof ihErr ihVal
          rw [hd2] at ihNs ihOof ihErr ihVal
          rw [hev2]
          refine ⟨ihNs, ?_, ?_, ?_⟩
          · intro hoof f1 hf1
            by_cases hlt : f1 < d1
            · obtain ⟨_, _, _, hm, hnvm⟩ := hstar1.prefix_split hlt
              rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
            · have hge : d1 ≤ f1 := Nat.le_of_not_lt hlt
              rw [hstar1.evalDynStepsRem_prepend hge]
              exact ihOof hoof (f1 - d1) (by omega)
          · intro err herr
            obtain ⟨s1', hs1'_pos, herr', hoof'⟩ := ihErr err herr
            refine ⟨d1 + s1', by omega, ?_, ?_⟩
            · intro f1 hf1
              rw [hstar1.evalDynStepsRem_prepend (by omega)]
              exact herr' (f1 - d1) (by omega)
            · intro f1 hf1
              by_cases hlt : f1 < d1
              · obtain ⟨_, _, _, hm, hnvm⟩ := hstar1.prefix_split hlt
                rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
              · have hge : d1 ≤ f1 := Nat.le_of_not_lt hlt
                rw [hstar1.evalDynStepsRem_prepend hge]
                exact hoof' (f1 - d1) (by omega)
          · intro σ2' v2 rem2 a2' hval
            obtain ⟨s2', hs2'_le, hrem2, s1', hs21', σ1', a1', v1, w', hkeep2, hsat', ha1', ha2',
              hv1, hv2', hpost, hval1, hoof1⟩ := ihVal σ2' v2 rem2 a2' hval
            suffices hgoal : ∀ (ks : Nat) (hle : ks ≤ k' + 1), ks = k' - s2' →
                ∃ (σ1'' : DynStore) (a1'' : Nat) (v1' : DynExpr) (w'' : World ks),
                  WExtKeepDefs ks (truncLe hle w) w'' ∧
                  StoreSat ks w'' σ1'' σ2' ∧
                  (wBase w'').alloc1 ≤ a1'' ∧
                  (wBase w'').alloc2 ≤ a2' ∧
                  isDynVal v1' = true ∧
                  isDynVal v2 = true ∧
                  post ks w'' v1' v2 ∧
                  (∀ f1, d1 + s1' ≤ f1 →
                    evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1 = (.val σ1'' v1', f1 - (d1 + s1'), a1'')) ∧
                  (∀ f1, f1 < d1 + s1' →
                    (evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 e1).1 = .outOfFuel) from
              ⟨s2' + 1, Nat.succ_le_succ hs2'_le, by omega, d1 + s1', by omega,
                hgoal (k' + 1 - (s2' + 1)) (Nat.sub_le (k' + 1) (s2' + 1)) (Nat.succ_sub_succ_eq_sub k' s2')⟩
            rintro _ hle rfl
            refine ⟨σ1', a1', v1, w', ?_, hsat', ha1', ha2', hv1, hv2', hpost, ?_, ?_⟩
            · have htrEq : truncLe hle w = truncLe (Nat.sub_le k' s2') (trunc1 w) := by
                rw [truncLe_proof_irrel hle (Nat.le_succ_of_le (Nat.sub_le k' s2')) w,
                  truncLe_succ_right (Nat.sub_le k' s2') w]
              rw [htrEq]
              exact (truncLe_mono_keepDefs (Nat.sub_le k' s2') hkeep1).trans hkeep2
            · intro f1 hf1
              rw [hstar1.evalDynStepsRem_prepend (by omega)]
              have hsubEq : f1 - d1 - s1' = f1 - (d1 + s1') := by omega
              rw [hval1 (f1 - d1) (by omega), hsubEq]
            · intro f1 hf1
              by_cases hlt : f1 < d1
              · obtain ⟨_, _, _, hm, hnvm⟩ := hstar1.prefix_split hlt
                rw [hm.to_evalDynStepsRem_outOfFuel hnvm]
              · have hge : d1 ≤ f1 := Nat.le_of_not_lt hlt
                rw [hstar1.evalDynStepsRem_prepend hge]
                exact hoof1 (f1 - d1) (by omega)

private def canonDefsOfTopDecl : TopDecl → DynDefs
  | .funGroup fds => eraseDefs fds
  | .valDecl _ init => [eraseExpr init]

private def canonDefsOfTopDecls (decls : List TopDecl) : DynDefs :=
  decls.foldl (fun acc d => acc ++ canonDefsOfTopDecl d) []

private theorem canonDefsOfTopDecls_foldl_init :
    ∀ (decls : List TopDecl) (init : DynDefs),
      decls.foldl (fun acc d => acc ++ canonDefsOfTopDecl d) init =
        init ++ canonDefsOfTopDecls decls
  | [], init => (List.append_nil init).symm
  | d :: rest, init => by
    unfold canonDefsOfTopDecls
    dsimp only [List.foldl]
    rw [canonDefsOfTopDecls_foldl_init rest (init ++ canonDefsOfTopDecl d),
      canonDefsOfTopDecls_foldl_init rest ([] ++ canonDefsOfTopDecl d)]
    simp [List.append_assoc]

private theorem canonDefsOfTopDecls_cons (d : TopDecl) (rest : List TopDecl) :
    canonDefsOfTopDecls (d :: rest) = canonDefsOfTopDecl d ++ canonDefsOfTopDecls rest := by
  conv => lhs; unfold canonDefsOfTopDecls
  dsimp only [List.foldl]
  rw [canonDefsOfTopDecls_foldl_init rest ([] ++ canonDefsOfTopDecl d), List.nil_append]

private theorem canonDefsOfTopDecls_append (ds1 ds2 : List TopDecl) :
    canonDefsOfTopDecls (ds1 ++ ds2) = canonDefsOfTopDecls ds1 ++ canonDefsOfTopDecls ds2 := by
  conv => lhs; unfold canonDefsOfTopDecls
  rw [List.foldl_append]
  exact canonDefsOfTopDecls_foldl_init ds2 (canonDefsOfTopDecls ds1)

private theorem eraseDefs_foldl_topDecls :
    ∀ (decls : List TopDecl) (init : Defs),
      eraseDefs (decls.foldl (fun acc d =>
        match d with
        | .funGroup fds => acc ++ fds
        | .valDecl ty initE => acc ++ [{ ty, body := initE }]) init) =
        eraseDefs init ++ canonDefsOfTopDecls decls
  | [], init => (List.append_nil _).symm
  | d :: rest, init => by
    dsimp only [List.foldl]
    rw [canonDefsOfTopDecls_cons, ← List.append_assoc]
    cases d with
    | funGroup fds =>
      have h1 : eraseDefs (init ++ fds) = eraseDefs init ++ canonDefsOfTopDecl (.funGroup fds) := by
        simp [eraseDefs, canonDefsOfTopDecl, List.map_append]
      rw [← h1]
      exact eraseDefs_foldl_topDecls rest (init ++ fds)
    | valDecl ty initE =>
      have h1 : eraseDefs (init ++ [{ ty, body := initE }]) =
          eraseDefs init ++ canonDefsOfTopDecl (.valDecl ty initE) := by
        simp [eraseDefs, canonDefsOfTopDecl, List.map_append]
      rw [← h1]
      exact eraseDefs_foldl_topDecls rest (init ++ [{ ty, body := initE }])

private theorem modulesCanonDefs_eq (mods : List Module) (leaf : Module) :
    modulesCanonDefs mods leaf =
      canonDefsOfTopDecls ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) := by
  unfold modulesCanonDefs collectModulesEnv
  have haux : ∀ (ms : List Module) (a0 : Adts) (r0 : Refines) (d0 : Defs) (accDecls : List TopDecl),
      eraseDefs d0 = canonDefsOfTopDecls accDecls →
      eraseDefs (ms.foldl (fun (a, r, d) u => appendModuleEnv u a r d) (a0, r0, d0)).2.2 =
        canonDefsOfTopDecls (ms.foldl (fun acc m => acc ++ m.decls) accDecls) := by
    intro ms
    induction ms with
    | nil => intro _ _ _ _ h; exact h
    | cons u rest ih =>
      intro a0 r0 d0 accDecls h
      dsimp only [List.foldl]
      apply ih
      exact (eraseDefs_foldl_topDecls u.decls d0).trans (by rw [h, canonDefsOfTopDecls_append])
  have h1 := haux (mods ++ [leaf]) [] [] [] [] rfl
  rw [List.foldl_append] at h1
  simpa only [List.foldl] using h1

private theorem VerifiedElisionTopDecls.append {Δ : Adts} {R : Refines} {canonDefs : DynDefs} :
    ∀ {D0 D1 D2 : Defs} {ds1 ds1' es1 es1' : List TopDecl},
      VerifiedElisionTopDecls Δ R canonDefs D0 ds1 ds1' D1 →
      VerifiedElisionTopDecls Δ R canonDefs D1 es1 es1' D2 →
      VerifiedElisionTopDecls Δ R canonDefs D0 (ds1 ++ es1) (ds1' ++ es1') D2
  | _, _, _, _, _, _, _, .nil, h2 => h2
  | _, _, _, _, _, _, _, .funGroup hfg hrest, h2 =>
    .funGroup hfg (VerifiedElisionTopDecls.append hrest h2)
  | _, _, _, _, _, _, _, .valDecl hu hrest, h2 =>
    .valDecl hu (VerifiedElisionTopDecls.append hrest h2)

private theorem VerifiedElisionTopDecls.out_eq {allow : Bool} {Δ' Δ : Adts} {R' R : Refines}
    {canonDefs : DynDefs} :
    ∀ {D_sig D_out1 D_out2 : Defs} {ds1 ds2 : List TopDecl},
      checkTopDeclsWith allow Δ' R' D_sig ds1 = .ok D_out1 →
      VerifiedElisionTopDecls Δ R canonDefs D_sig ds1 ds2 D_out2 →
      D_out1 = D_out2
  | _, _, _, _, _, hchk, .nil => by cases hchk; rfl
  | _, _, _, _, _, hchk, .funGroup _ hrest => by
    unfold checkTopDeclsWith at hchk
    obtain ⟨_, _, htl⟩ := bind_ok_ex' hchk
    exact VerifiedElisionTopDecls.out_eq htl hrest
  | _, _, _, _, _, hchk, .valDecl _ hrest => by
    unfold checkTopDeclsWith at hchk
    split at hchk
    · obtain ⟨_, _, htl⟩ := bind_ok_ex' hchk
      split at htl
      · exact VerifiedElisionTopDecls.out_eq htl hrest
      · cases htl
    · cases hchk

private theorem checkTopDeclsWith_append {allow : Bool} {Δ : Adts} {R : Refines} :
    ∀ {D0 D1 D2 : Defs} {ds1 ds2 : List TopDecl},
      checkTopDeclsWith allow Δ R D0 ds1 = .ok D1 →
      checkTopDeclsWith allow Δ R D1 ds2 = .ok D2 →
      checkTopDeclsWith allow Δ R D0 (ds1 ++ ds2) = .ok D2
  | _, _, _, [], _, h1, h2 => by cases h1; exact h2
  | _, _, _, .funGroup fg :: _, _, h1, h2 => by
    simp only [List.cons_append, checkTopDeclsWith] at h1 ⊢
    obtain ⟨_, hd, htl⟩ := bind_ok_ex' h1
    rw [hd]; dsimp only [Bind.bind, Except.bind]
    exact checkTopDeclsWith_append htl h2
  | _, _, _, .valDecl _ _ :: _, _, h1, h2 => by
    simp only [List.cons_append, checkTopDeclsWith] at h1 ⊢
    split at h1
    · rename_i hc
      simp only [hc, ↓reduceIte]
      obtain ⟨_, hi, htl⟩ := bind_ok_ex' h1
      rw [hi]; dsimp only [Bind.bind, Except.bind]
      split at htl
      · rename_i hsub
        simp only [hsub, ↓reduceIte]
        exact checkTopDeclsWith_append htl h2
      · cases htl
    · cases h1

private theorem checkTopDeclsWith_prefixDefTys {allow : Bool} {Δ : Adts} {R : Refines} :
    ∀ {D_sig D_out : Defs} {decls : List TopDecl},
      checkTopDeclsWith allow Δ R D_sig decls = .ok D_out →
      D_sig.map (·.ty) <+: D_out.map (·.ty)
  | _, _, [], h => by cases h; exact List.prefix_refl _
  | D_sig, _, .funGroup fg :: _, h => by
    unfold checkTopDeclsWith at h
    obtain ⟨_, _, htl⟩ := bind_ok_ex' h
    have hpre := checkTopDeclsWith_prefixDefTys htl
    exact List.IsPrefix.trans ⟨fg.map (·.ty), by simp [List.map_append]⟩ hpre
  | D_sig, _, .valDecl ty _ :: _, h => by
    unfold checkTopDeclsWith at h
    split at h
    · obtain ⟨_, _, htl⟩ := bind_ok_ex' h
      split at htl
      · have hpre := checkTopDeclsWith_prefixDefTys htl
        exact List.IsPrefix.trans ⟨[ty], by simp [List.map_append]⟩ hpre
      · cases htl
    · cases h

private theorem checkDefListWith_inv {allow : Bool} {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {ds : List DefEntry},
      checkDefListWith allow Δ R D ds = .ok () →
      ∀ d ∈ ds,
        isVal d.body = true ∧
        checkInputAllocsWith allow Δ d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        WfRefineTy R D 0 [] true d.ty = true ∧
        ∃ bTy, synthExpr Δ R D 0 [] [] [] d.body = .ok bTy ∧
          strictSubCheck subCheckFuel bTy d.ty = true
  | [], _, _, hm => by cases hm
  | d0 :: _, h, d, hm => by
    unfold checkDefListWith at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bTy, hb, hrest⟩ := bind_ok_ex' h
      split at hrest
      · rename_i hsub
        rcases List.mem_cons.mp hm with rfl | htl
        · exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2, bTy, hb, hsub⟩
        · exact checkDefListWith_inv hrest d htl
      · cases hrest
    · cases h

private theorem VerifiedElisionDefs.getElem?_pair {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {ds1 ds2 : List DefEntry} {idx : Nat} {d1 : DefEntry}
    (h : VerifiedElisionDefs Δ R D canonDefs ds1 ds2)
    (hget : ds1[idx]? = some d1) :
    ∃ d2, ds2[idx]? = some d2 ∧ d2.ty = d1.ty ∧
      VerifiedElision Δ R D canonDefs 0 [] [] [] [] d1.body d2.body := by
  induction h generalizing idx with
  | nil => simp at hget
  | cons hu _ ih =>
    cases idx with
    | zero =>
      rcases Option.some.inj hget with rfl
      exact ⟨_, rfl, rfl, hu⟩
    | succ idx' => exact ih hget

private theorem VerifiedElisionDefs.length_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {ds1 ds2 : List DefEntry} (h : VerifiedElisionDefs Δ R D canonDefs ds1 ds2) :
    ds2.length = ds1.length := by
  have hm := congrArg List.length h.map_ty
  simpa using hm.symm

private def evalDynDeclsAndMain (fuel : Nat) (Δ : Adts) (D_rt : DynDefs) (σ : DynStore) (alloc : Nat)
    (decls : List DynTopDecl) (optMain : Option DynExpr) : DynEvalResult :=
  match evalDynTopDecls fuel Δ D_rt σ alloc decls with
  | .error r => r
  | .ok (D_rt', σ', remFuel, alloc') =>
    match optMain with
    | some mainE => evalDynSteps remFuel Δ D_rt' σ' alloc' mainE
    | none => .val σ' (.lit .nothing)

private theorem evalDynModules_eq_declsAndMain (fuel : Nat) (mods : List Module) (leaf : Module) :
    evalDynModules fuel mods leaf =
      evalDynDeclsAndMain fuel
        ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [])
        [] [] 1
        ((mods ++ [leaf]).foldl (fun acc m => acc ++ eraseTopDecls m.decls) [])
        (leaf.main.map (fun p => eraseExpr p.1)) := by
  unfold evalDynModules evalDynDeclsAndMain
  dsimp only
  cases evalDynTopDecls fuel _ [] [] 1 _ with
  | error _ => rfl
  | ok quad =>
    rcases quad with ⟨D_rt, σ', remFuel, alloc'⟩
    cases leaf.main <;> rfl

private theorem foldl_eraseTopDecls :
    ∀ (ms : List Module) (acc : List TopDecl),
      ms.foldl (fun a m => a ++ eraseTopDecls m.decls) (eraseTopDecls acc) =
        eraseTopDecls (ms.foldl (fun a m => a ++ m.decls) acc)
  | [], _ => rfl
  | m :: ms, acc => by
    dsimp only [List.foldl]
    have heq : eraseTopDecls acc ++ eraseTopDecls m.decls = eraseTopDecls (acc ++ m.decls) := by
      simp [eraseTopDecls, List.map_append]
    rw [heq]
    exact foldl_eraseTopDecls ms (acc ++ m.decls)

private theorem globalEnvRel_extend_funGroup
    {Δ : Adts} {R : Refines} {D_sig fg1 fg2 D_full : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D_full = true)
    (hpreD : (D_sig ++ fg1).map (·.ty) <+: D_full.map (·.ty))
    (hwfD : ∀ d ∈ D_sig, WfSemTy Δ [] d.ty = true)
    (hnlD : ∀ d ∈ D_sig, noLocalValIdx d.ty = true)
    (hdefs : checkDefListWith false Δ R (D_sig ++ fg1) fg1 = .ok ())
    (hupg : VerifiedElisionDefs Δ R (D_sig ++ fg1) canonDefs fg1 fg2)
    {m : Nat} {w w' : World m}
    (hwext : WExt m w w')
    (hlen1 : (wBase w).defs1.length = D_sig.length)
    (hlen2 : (wBase w).defs2.length = D_sig.length)
    (hd1' : (wBase w').defs1 = (wBase w).defs1 ++ eraseDefs fg1)
    (hd2' : (wBase w').defs2 = (wBase w).defs2 ++ eraseDefs fg2)
    (hg : GlobalEnvRel Δ R D_sig canonDefs m w)
    (hBridge' : PureDefsBridge Δ (D_sig ++ fg1).length (wBase w').defs1 canonDefs (maxDynStoreFreePred canonDefs)) :
    (∀ d ∈ D_sig ++ fg1, WfSemTy Δ [] d.ty = true) ∧
    (∀ d ∈ D_sig ++ fg1, noLocalValIdx d.ty = true) ∧
    GlobalEnvRel Δ R (D_sig ++ fg1) canonDefs m w' := by
  have hwfF : WfAdtFieldsSem Δ = true := wfAdtFieldsSem_of_wfAdts_and_refines hwfΔ hwfRefFull
  have hinv := checkDefListWith_inv hdefs
  have hwfD' : ∀ d ∈ D_sig ++ fg1, WfSemTy Δ [] d.ty = true := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hwfD d h1
    · have hi := hinv d h2
      exact wfTy_wfRefineTy_to_wfSemTy hi.2.2.2.1 hi.2.2.2.2.1
  have hnlD' : ∀ d ∈ D_sig ++ fg1, noLocalValIdx d.ty = true := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hnlD d h1
    · exact wfRefineTy_zero_noLocalValIdx (hinv d h2).2.2.2.2.1
  refine ⟨hwfD', hnlD', ?_⟩
  have hStrong : ∀ (n : Nat) (hn : n ≤ m),
      GlobalEnvRel Δ R (D_sig ++ fg1) canonDefs n (truncLe hn w') := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      let wn := truncLe hn w'
      have hglt : GlobalEnvRelLt Δ R (D_sig ++ fg1) canonDefs n wn := by
        intro j hj
        have hjm : j ≤ m := Nat.le_trans (Nat.le_of_lt hj) hn
        have htr : truncLe (Nat.le_of_lt hj) wn = truncLe hjm w' :=
          truncLe_trans (Nat.le_of_lt hj) hn w'
        rw [htr]
        exact ih j hj hjm
      refine ⟨?_, ⟨by rw [wBase_truncLe]; exact hwext.base.canonDefsEq.symm.trans hg.2.1,
        (wBase w').defs1, by rw [wBase_truncLe]; exact List.prefix_refl _, hBridge'⟩⟩
      intro i d hd
      by_cases hlt : i < D_sig.length
      · rw [List.getElem?_append_left hlt] at hd
        have hg_wn : GlobalEnvRel Δ R D_sig canonDefs n wn :=
          (hg.mono hwext).antitone_le hn
        exact hg_wn.1 i d hd
      · have hge : D_sig.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hd
        obtain ⟨d2, hd2, _, huBody⟩ := hupg.getElem?_pair hd
        have hd_mem : d ∈ fg1 := List.mem_of_getElem? hd
        obtain ⟨hval, halloc, _, hwfTy, hrefTy, bTy, hsynB, hsubB⟩ := hinv d hd_mem
        have hallocT : checkInputAllocsWith true Δ d.body = true :=
          checkInputAllocsWith_allow_true halloc
        have hvw1 : isValWrapper d.body = true :=
          isValWrapper_of_isVal_and_synth hval hallocT hsynB
        have hvw2 : isValWrapper d2.body = true := by
          rw [huBody.isValWrapper_eq]; exact hvw1
        have hdv1 : isDynVal (eraseExpr d.body) = true := by
          simpa only [dynSubstList_nil] using isDynVal_of_isValWrapper (Δ := Δ) [] hvw1
        have hdv2 : isDynVal (eraseExpr d2.body) = true := by
          simpa only [dynSubstList_nil] using isDynVal_of_isValWrapper (Δ := Δ) [] hvw2
        have hfund := (VerifiedElision.fundamental hwfΔ hwfRefFull hpreD hwfD' hnlD' huBody
          (CtxWf.empty Δ) hallocT hsynB n [] [] [] [] [] wn rfl EnvApart.empty
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (LocalEnvRel.empty Δ R n [] [] [] wn) (fun _ h => nomatch h)).2.1 hglt hvw1
        rw [dynSubstList_nil, dynSubstList_nil] at hfund
        have hsubTyB : WfSubTy Δ [] [] bTy = true :=
          (synthExpr_wfAndSub hwfΔ hwfF hwfD' (CtxWf.empty Δ) hsynB).2
        have hsemD : WfSemTy Δ [] d.ty = true := wfTy_wfRefineTy_to_wfSemTy hwfTy hrefTy
        have hsubTyD : WfSubTy Δ [] [] d.ty = true := by
          simp [WfSubTy, wfTy_to_sepTy hwfTy, wfSemTy_to_wfExtraTy hsemD]
        have hint : interpSlice Δ R n [] [] [] [] [] d.ty wn (eraseExpr d.body) (eraseExpr d2.body) :=
          strictSubCheck_semSub hwfΔ rfl hsubTyB hsubTyD hsubB EnvApart.empty
            (fun _ h => nomatch h) (fun _ h => nomatch h) hfund
        have hdefs1_i : (wBase wn).defs1[i]? = some (eraseExpr d.body) := by
          rw [wBase_truncLe, hd1', List.getElem?_append_right (hlen1 ▸ hge), hlen1]
          simp [eraseDefs, List.getElem?_map, hd]
        have hdefs2_i : (wBase wn).defs2[i]? = some (eraseExpr d2.body) := by
          rw [wBase_truncLe, hd2', List.getElem?_append_right (hlen2 ▸ hge), hlen2]
          simp [eraseDefs, List.getElem?_map, hd2]
        exact ⟨eraseExpr d.body, eraseExpr d2.body, hdefs1_i, hdefs2_i, hdv1, hdv2, hint⟩
  simpa only [truncLe_refl] using hStrong m (Nat.le_refl m)

private def MainCheckHyp (Δ : Adts) (R : Refines) (D_full : Defs) : Option (Expr × Ty) → Prop
  | none => True
  | some (mainE1, mainTy) =>
    checkInputAllocsWith false Δ mainE1 = true ∧
    WfTy Δ 0 [] [] mainTy = true ∧
    WfRefineTy R D_full 0 [] true mainTy = true ∧
    ∃ mTy, synthExpr Δ R D_full 0 [] [] [] mainE1 = .ok mTy ∧
      strictSubCheck subCheckFuel mTy mainTy = true

private def MainValPost (Δ : Adts) (R : Refines) (k_post : Nat) (optMain : Option (Expr × Ty))
    (w : World k_post) (v1 v2 : DynExpr) : Prop :=
  match optMain with
  | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
  | some (_, mainTy) => interpSlice Δ R k_post [] [] [] [] [] mainTy w v1 v2

private theorem evalDynDeclsAndMain_sim
    {Δ : Adts} {R : Refines} {D_full : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D_full = true)
    (hhooksFull : WfHooksAt Δ D_full)
    (k_post : Nat) :
    ∀ {D_sig D_out : Defs} {decls1 decls2 : List TopDecl}
      {optMain1 optMain2 : Option (Expr × Ty)},
      VerifiedElisionTopDecls Δ R canonDefs D_sig decls1 decls2 D_out →
      D_out = D_full →
      checkTopDeclsWith false Δ R D_sig decls1 = .ok D_out →
      MainCheckHyp Δ R D_full optMain1 →
      VerifiedElisionMain Δ R D_full canonDefs optMain1 optMain2 →
      ∀ {canonPre : DynDefs},
      canonPre.length = D_sig.length →
      canonDefs = canonPre ++ canonDefsOfTopDecls decls1 →
      (∀ d ∈ D_sig, WfSemTy Δ [] d.ty = true) →
      (∀ d ∈ D_sig, noLocalValIdx d.ty = true) →
      ∀ {fuel2 k : Nat} {w : World k} {σ1 σ2 : DynStore} {a1 a2 : Nat},
      k_post + fuel2 < k →
      (wBase w).defs1.length = D_sig.length →
      (wBase w).defs2.length = D_sig.length →
      StoreSat k w σ1 σ2 →
      (wBase w).alloc1 ≤ a1 →
      (wBase w).alloc2 ≤ a2 →
      GlobalEnvRel Δ R D_sig canonDefs k w →
      PureDefsBridge Δ D_sig.length (wBase w).defs1 canonDefs (maxDynStoreFreePred canonDefs) →
      let res2 := evalDynDeclsAndMain fuel2 Δ (wBase w).defs2 σ2 a2
        (eraseTopDecls decls2) (optMain2.map (fun p => eraseExpr p.1))
      res2 ≠ .stuck ∧
      (res2 = .outOfFuel →
        ∀ f1, f1 ≤ fuel2 →
          evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
            (eraseTopDecls decls1) (optMain1.map (fun p => eraseExpr p.1)) = .outOfFuel) ∧
      (∀ err, res2 = .dynErr err →
        ∃ s1, 1 ≤ s1 ∧
          (∀ f1, s1 ≤ f1 →
            evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
              (eraseTopDecls decls1) (optMain1.map (fun p => eraseExpr p.1)) = .dynErr err) ∧
          (∀ f1, f1 < s1 →
            evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
              (eraseTopDecls decls1) (optMain1.map (fun p => eraseExpr p.1)) = .outOfFuel)) ∧
      (∀ σ2_f v2_f, res2 = .val σ2_f v2_f →
        ∃ s2, s2 ≤ fuel2 ∧
          ∃ s1, s2 ≤ s1 ∧
            ∃ (σ1_f : DynStore) (v1_f : DynExpr) (w_f : World k_post),
              StoreSat k_post w_f σ1_f σ2_f ∧
              isDynVal v1_f = true ∧
              isDynVal v2_f = true ∧
              ValShapeSim (wBase w_f).allocBij (wBase w_f).locBij v1_f v2_f ∧
              MainValPost Δ R k_post optMain1 w_f v1_f v2_f ∧
              (∀ f1, s1 ≤ f1 →
                evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
                  (eraseTopDecls decls1) (optMain1.map (fun p => eraseExpr p.1)) = .val σ1_f v1_f) ∧
              (∀ f1, f1 < s1 →
                evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
                  (eraseTopDecls decls1) (optMain1.map (fun p => eraseExpr p.1)) = .outOfFuel)) := by
  intro D_sig D_out decls1 decls2 optMain1 optMain2 hupgDecls
  induction hupgDecls with
  | @nil D_sig =>
    intro hdout hchkDecls hchkMain hupgMain canonPre _ _ hwfD hnlD fuel2 k w σ1 σ2 a1 a2
      hk hlen1 hlen2 hsat ha1 ha2 hg hBridge
    subst D_sig
    cases hchkDecls
    cases hupgMain with
    | none =>
      dsimp only [eraseTopDecls, List.map, Option.map, evalDynDeclsAndMain, evalDynTopDecls]
      have hle : k_post ≤ k := by omega
      let w_f := truncLe hle w
      refine ⟨(by intro hc; cases hc), (fun hc => by cases hc), (fun _ hc => by cases hc), ?_⟩
      intro σ2_f v2_f heq
      rcases DynEvalResult.val.inj heq with ⟨rfl, rfl⟩
      refine ⟨0, Nat.zero_le _, 0, Nat.le_refl 0, σ1, .lit .nothing, w_f,
        hsat.truncLe hle, rfl, rfl, .lit .nothing, ⟨rfl, rfl⟩,
        fun _ _ => rfl, fun _ hf => absurd hf (Nat.not_lt_zero _)⟩
    | @some mainE1 mainE2 mainTy huMain =>
      dsimp only [eraseTopDecls, List.map, Option.map, evalDynDeclsAndMain, evalDynTopDecls]
      rcases hchkMain with ⟨hallocM, hwfM, hrefM, mTy, hsynM, hsubM⟩
      have hwfF : WfAdtFieldsSem Δ = true := wfAdtFieldsSem_of_wfAdts_and_refines hwfΔ hwfRefFull
      have hallocMT : checkInputAllocsWith true Δ mainE1 = true :=
        checkInputAllocsWith_allow_true hallocM
      have hwdefs : WorldDefsWf Δ R k w :=
        worldDefsWf_of_globalEnvRel hlen1 hlen2 hhooksFull hg hBridge
      have hexpr := (VerifiedElision.fundamental hwfΔ hwfRefFull (List.prefix_refl _) hwfD hnlD huMain
        (CtxWf.empty Δ) hallocMT hsynM k [] [] [] [] [] w rfl EnvApart.empty
        (fun _ h => nomatch h) (fun _ h => nomatch h)
        (LocalEnvRel.empty Δ R k [] [] [] w) (fun _ h => nomatch h)).1 hg hwdefs
      rw [dynSubstList_nil, dynSubstList_nil] at hexpr
      have hsim := hexpr σ1 σ2 a1 a2 hsat ha1 ha2
      obtain ⟨hNs, hOof, hErr, hVal⟩ := stepSimWith_evalDynStepsRem (by omega : fuel2 < k) hsim
      rw [evalDynStepsRem_fst] at hNs hOof hErr
      refine ⟨hNs, ?_, ?_, ?_⟩
      · intro hoof f1 hf1
        rw [← evalDynStepsRem_fst]
        exact hOof hoof f1 hf1
      · intro err herr
        obtain ⟨s1, hs1, herr1, hoof1⟩ := hErr err herr
        refine ⟨s1, hs1, ?_, ?_⟩
        · intro f1 hf1; rw [← evalDynStepsRem_fst]; exact herr1 f1 hf1
        · intro f1 hf1; rw [← evalDynStepsRem_fst]; exact hoof1 f1 hf1
      · intro σ2_f v2_f hval
        rw [← evalDynStepsRem_fst] at hval
        cases hrem2 : evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 (eraseExpr mainE2) with
        | mk r2 pair2 =>
          rcases pair2 with ⟨rem2, a2'⟩
          rw [hrem2] at hval; dsimp only at hval; subst hval
          obtain ⟨s2, hs2_le, _, s1, hs21, σ1_f, a1', v1_f, w', _, hsat', _, _,
            hv1, hv2, hmRel, hval1, hoof1⟩ := hVal σ2_f v2_f rem2 a2' hrem2
          have hsubTyM : WfSubTy Δ [] [] mTy = true :=
            (synthExpr_wfAndSub hwfΔ hwfF hwfD (CtxWf.empty Δ) hsynM).2
          have hsemMain : WfSemTy Δ [] mainTy = true := wfTy_wfRefineTy_to_wfSemTy hwfM hrefM
          have hsubTyMain : WfSubTy Δ [] [] mainTy = true := by
            simp [WfSubTy, wfTy_to_sepTy hwfM, wfSemTy_to_wfExtraTy hsemMain]
          have hmainRel : interpSlice Δ R (k - s2) [] [] [] [] [] mainTy w' v1_f v2_f :=
            strictSubCheck_semSub hwfΔ rfl hsubTyM hsubTyMain hsubM EnvApart.empty
              (fun _ h => nomatch h) (fun _ h => nomatch h) hmRel
          have hkp : k_post ≤ k - s2 := by omega
          let w_f := truncLe hkp w'
          have hmainKp : interpSlice Δ R k_post [] [] [] [] [] mainTy w_f v1_f v2_f :=
            (interpFam Δ R [] [] [] [] [] mainTy).antiLe hkp hmainRel
          have hshape : ValShapeSim (wBase w_f).allocBij (wBase w_f).locBij v1_f v2_f :=
            rawInterp_shape (ρT := []) mainTy (fun _ _ _ _ h => False.elim h) hmainKp
          refine ⟨s2, hs2_le, s1, hs21, σ1_f, v1_f, w_f,
            hsat'.truncLe hkp, hv1, hv2, hshape, hmainKp, ?_, ?_⟩
          · intro f1 hf1
            rw [← evalDynStepsRem_fst, hval1 f1 hf1]
          · intro f1 hf1
            rw [← evalDynStepsRem_fst]
            exact hoof1 f1 hf1
  | @funGroup D_sig fg1 fg2 rest1 rest2 D_out hfg hrest ih =>
    intro hdout hchkDecls hchkMain hupgMain canonPre hCanLen hCanEq hwfD hnlD fuel2 k w σ1 σ2 a1 a2
      hk hlen1 hlen2 hsat ha1 ha2 hg hBridge
    subst D_out
    unfold checkTopDeclsWith at hchkDecls
    obtain ⟨_, hdefs, hchkRest⟩ := bind_ok_ex' hchkDecls
    have hpreD' : (D_sig ++ fg1).map (·.ty) <+: D_full.map (·.ty) :=
      checkTopDeclsWith_prefixDefTys hchkRest
    obtain ⟨w', hwext, hsat', ha1_eq, ha2_eq, hd1', hd2'⟩ :=
      stepExtendDefs (eraseDefs fg1) (eraseDefs fg2) hsat
    have hCanEq' : canonDefs = (canonPre ++ eraseDefs fg1) ++ canonDefsOfTopDecls rest1 := by
      rw [hCanEq, canonDefsOfTopDecls_cons, List.append_assoc]; rfl
    have hCanFg : ∀ idx < (eraseDefs fg1).length, canonDefs[D_sig.length + idx]? = (eraseDefs fg1)[idx]? := by
      intro idx hidx
      rw [hCanEq', ← hCanLen, List.append_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left hidx]
    have hFgGv : ∀ b ∈ eraseDefs fg1, dynGvarsBelow (D_sig.length + (eraseDefs fg1).length) b = true := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨d, hd_mem, rfl⟩
      obtain ⟨_, _, _, _, _, _, hsynB, _⟩ := checkDefListWith_inv hdefs d hd_mem
      have hgv := synthExprTR_dynGvarsBelow hsynB
      simpa [eraseDefs] using hgv
    have hBridge0 := pureDefs_extend_funGroup hBridge hCanFg hFgGv
    have hBridge' : PureDefsBridge Δ (D_sig ++ fg1).length (wBase w').defs1 canonDefs (maxDynStoreFreePred canonDefs) := by
      rw [hd1']
      simpa [eraseDefs] using hBridge0
    obtain ⟨hwfD', hnlD', hg'⟩ := globalEnvRel_extend_funGroup hwfΔ hwfRefFull hpreD' hwfD hnlD
      hdefs hfg hwext hlen1 hlen2 hd1' hd2' hg hBridge'
    have hlen1' : (wBase w').defs1.length = (D_sig ++ fg1).length := by
      simp [hd1', hlen1, eraseDefs]
    have hlen2' : (wBase w').defs2.length = (D_sig ++ fg1).length := by
      simp [hd2', hlen2, eraseDefs, hfg.length_eq]
    have hCanLen' : (canonPre ++ eraseDefs fg1).length = (D_sig ++ fg1).length := by
      simp [hCanLen, eraseDefs]
    have hStepEq2 : evalDynDeclsAndMain fuel2 Δ (wBase w).defs2 σ2 a2
        (eraseTopDecls (.funGroup fg2 :: rest2)) (optMain2.map (fun p => eraseExpr p.1)) =
      evalDynDeclsAndMain fuel2 Δ (wBase w').defs2 σ2 a2
        (eraseTopDecls rest2) (optMain2.map (fun p => eraseExpr p.1)) := by
      simp [eraseTopDecls, eraseTopDecl, evalDynDeclsAndMain, evalDynTopDecls, hd2']
    have hStepEq1 : ∀ f1, evalDynDeclsAndMain f1 Δ (wBase w).defs1 σ1 a1
        (eraseTopDecls (.funGroup fg1 :: rest1)) (optMain1.map (fun p => eraseExpr p.1)) =
      evalDynDeclsAndMain f1 Δ (wBase w').defs1 σ1 a1
        (eraseTopDecls rest1) (optMain1.map (fun p => eraseExpr p.1)) := by
      intro f1
      simp [eraseTopDecls, eraseTopDecl, evalDynDeclsAndMain, evalDynTopDecls, hd1']
    have hih := ih rfl hchkRest hchkMain hupgMain hCanLen' hCanEq' hwfD' hnlD' hk hlen1' hlen2' hsat'
      (ha1_eq ▸ ha1) (ha2_eq ▸ ha2) hg' hBridge'
    dsimp only at hih ⊢
    simpa only [hStepEq2, hStepEq1] using hih
  | @valDecl D_sig ty init1 init2 rest1 rest2 D_out huInit hrest ih =>
    intro hdout hchkDecls hchkMain hupgMain canonPre hCanLen hCanEq hwfD hnlD fuel2 k w σ1 σ2 a1 a2
      hk hlen1 hlen2 hsat ha1 ha2 hg hBridge
    subst D_out
    unfold checkTopDeclsWith at hchkDecls
    split at hchkDecls
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨hallocI, _⟩, hwfTy⟩, hrefTy⟩
      obtain ⟨actTy, hsynI, htl⟩ := bind_ok_ex' hchkDecls
      split at htl
      · rename_i hsubI
        have hwfF : WfAdtFieldsSem Δ = true := wfAdtFieldsSem_of_wfAdts_and_refines hwfΔ hwfRefFull
        have hpreD_next : (D_sig ++ [DefEntry.mk ty (.lit .nothing)]).map (·.ty) <+: D_full.map (·.ty) :=
          checkTopDeclsWith_prefixDefTys htl
        have hpreD : D_sig.map (·.ty) <+: D_full.map (·.ty) :=
          List.IsPrefix.trans ⟨[ty], by simp [List.map_append]⟩ hpreD_next
        have ⟨hTailTys, hTailEq⟩ := hpreD
        have hhooksSig : WfHooksAt Δ D_sig := wfHooksAt_of_prefixTys hhooksFull hTailEq
        have hwdefs : WorldDefsWf Δ R k w :=
          worldDefsWf_of_globalEnvRel hlen1 hlen2 hhooksSig hg hBridge
        have hallocIT : checkInputAllocsWith true Δ init1 = true :=
          checkInputAllocsWith_allow_true hallocI
        have hexpr := (VerifiedElision.fundamental hwfΔ hwfRefFull hpreD hwfD hnlD huInit
          (CtxWf.empty Δ) hallocIT hsynI k [] [] [] [] [] w rfl EnvApart.empty
          (fun _ h => nomatch h) (fun _ h => nomatch h)
          (LocalEnvRel.empty Δ R k [] [] [] w) (fun _ h => nomatch h)).1 hg hwdefs
        rw [dynSubstList_nil, dynSubstList_nil] at hexpr
        have hsimInit := hexpr σ1 σ2 a1 a2 hsat ha1 ha2
        obtain ⟨hNsI, hOofI, hErrI, hValI⟩ := stepSimWith_evalDynStepsRem (by omega : fuel2 < k) hsimInit
        dsimp only [eraseTopDecls, List.map, eraseTopDecl, evalDynDeclsAndMain, evalDynTopDecls]
        cases hrem2 : evalDynStepsRem fuel2 Δ (wBase w).defs2 σ2 a2 (eraseExpr init2) with
        | mk r2 pair2 =>
          rcases pair2 with ⟨rem2, a2'⟩
          cases r2 with
          | stuck =>
            rw [hrem2] at hNsI; exact False.elim (hNsI rfl)
          | outOfFuel =>
            rw [hrem2] at hOofI
            dsimp only at hOofI ⊢
            refine ⟨(by intro h; cases h), ?_, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
            intro _ f1 hf1
            have h1 := hOofI rfl f1 hf1
            cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
            | mk r1 pair1 =>
              rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
          | dynErr err =>
            rw [hrem2] at hErrI
            dsimp only at hErrI ⊢
            obtain ⟨s1, hs1, herr1, hoof1⟩ := hErrI err rfl
            refine ⟨(by intro h; cases h), (fun h => by cases h), ?_, (fun _ _ h => by cases h)⟩
            intro err' heq
            rcases DynEvalResult.dynErr.inj heq with rfl
            refine ⟨s1, hs1, ?_, ?_⟩
            · intro f1 hf1
              have h1 := herr1 f1 hf1
              cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
              | mk r1 pair1 =>
                rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
            · intro f1 hf1
              have h1 := hoof1 f1 hf1
              cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
              | mk r1 pair1 =>
                rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
          | val σ2' v2 =>
            dsimp only
            obtain ⟨s2_hd, hs2_le, hrem2_eq, s1_hd, hs21_hd, σ1', a1', v1, w1, hkeep1, hsat1,
              ha1', ha2', hv1, hv2, hpost1, hval1_hd, hoof1_hd⟩ := hValI σ2' v2 rem2 a2' hrem2
            have hsubTyAct : WfSubTy Δ [] [] actTy = true :=
              (synthExpr_wfAndSub hwfΔ hwfF hwfD (CtxWf.empty Δ) hsynI).2
            have hsemTy : WfSemTy Δ [] ty = true := wfTy_wfRefineTy_to_wfSemTy hwfTy hrefTy
            have hsubTy : WfSubTy Δ [] [] ty = true := by
              simp [WfSubTy, wfTy_to_sepTy hwfTy, wfSemTy_to_wfExtraTy hsemTy]
            have hvRel : interpSlice Δ R (k - s2_hd) [] [] [] [] [] ty w1 v1 v2 :=
              strictSubCheck_semSub hwfΔ rfl hsubTyAct hsubTy hsubI EnvApart.empty
                (fun _ h => nomatch h) (fun _ h => nomatch h) hpost1
            have hd1_w1 : (wBase w1).defs1 = (wBase w).defs1 := by
              simpa only [wBase_truncLe] using hkeep1.2.1
            have hd2_w1 : (wBase w1).defs2 = (wBase w).defs2 := by
              simpa only [wBase_truncLe] using hkeep1.2.2
            have hstar1 : DynStepFnStar Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) σ1' a1' v1 :=
              (evalDynStepsRem_val_inv (hval1_hd s1_hd (Nat.le_refl s1_hd))).2.2.toStar
            have hCanEq' : canonDefs = (canonPre ++ [eraseExpr init1]) ++ canonDefsOfTopDecls rest1 := by
              rw [hCanEq, canonDefsOfTopDecls_cons, List.append_assoc]; rfl
            have hCanInit : canonDefs[D_sig.length]? = some (eraseExpr init1) := by
              rw [hCanEq', ← hCanLen, List.append_assoc,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have hInitGv : dynGvarsBelow D_sig.length (eraseExpr init1) = true :=
              synthExprTR_dynGvarsBelow hsynI
            obtain ⟨w2, hwext2, hsat2, ha1_eq2, ha2_eq2, hd1_w2, hd2_w2⟩ :=
              stepExtendDefs [v1] [v2] hsat1
            have hBridge2 : PureDefsBridge Δ (D_sig ++ [DefEntry.mk ty (.lit .nothing)]).length
                (wBase w2).defs1 canonDefs (maxDynStoreFreePred canonDefs) := by
              rw [hd1_w2, hd1_w1]
              simpa using pureDefs_extend_valDecl hBridge hv1 hCanInit hInitGv hstar1
            have hg1 : GlobalEnvRel Δ R D_sig canonDefs (k - s2_hd) w1 :=
              (hg.antitone_le (Nat.sub_le k s2_hd)).mono hkeep1.1
            have hg2 : GlobalEnvRel Δ R (D_sig ++ [DefEntry.mk ty (.lit .nothing)]) canonDefs (k - s2_hd) w2 := by
              refine ⟨?_, ⟨hwext2.base.canonDefsEq.symm.trans hg1.2.1,
                (wBase w2).defs1, List.prefix_refl _, hBridge2⟩⟩
              intro i d hd
              by_cases hlt : i < D_sig.length
              · rw [List.getElem?_append_left hlt] at hd
                exact (hg1.mono hwext2).1 i d hd
              · have hge : D_sig.length ≤ i := Nat.le_of_not_lt hlt
                rw [List.getElem?_append_right hge] at hd
                cases hi0 : i - D_sig.length with
                | zero =>
                  rw [hi0] at hd
                  rcases Option.some.inj hd with rfl
                  have hiEq : i = D_sig.length := by omega
                  subst hiEq
                  have h1_i : (wBase w2).defs1[D_sig.length]? = some v1 := by
                    rw [hd1_w2, hd1_w1, List.getElem?_append_right (by rw [hlen1]; exact Nat.le_refl _),
                      hlen1, Nat.sub_self]
                    rfl
                  have h2_i : (wBase w2).defs2[D_sig.length]? = some v2 := by
                    rw [hd2_w2, hd2_w1, List.getElem?_append_right (by rw [hlen2]; exact Nat.le_refl _),
                      hlen2, Nat.sub_self]
                    rfl
                  exact ⟨v1, v2, h1_i, h2_i, hv1, hv2,
                    (interpFam Δ R [] [] [] [] [] ty).mono hwext2 hvRel⟩
                | succ n =>
                  rw [hi0] at hd; simp at hd
            have hwfD' : ∀ d ∈ D_sig ++ [DefEntry.mk ty (.lit .nothing)], WfSemTy Δ [] d.ty = true := by
              intro d hd
              rcases List.mem_append.mp hd with h1 | h2
              · exact hwfD d h1
              · simp only [List.mem_singleton] at h2; subst h2; exact hsemTy
            have hnlD' : ∀ d ∈ D_sig ++ [DefEntry.mk ty (.lit .nothing)], noLocalValIdx d.ty = true := by
              intro d hd
              rcases List.mem_append.mp hd with h1 | h2
              · exact hnlD d h1
              · simp only [List.mem_singleton] at h2; subst h2; exact wfRefineTy_zero_noLocalValIdx hrefTy
            have hCanLen' : (canonPre ++ [eraseExpr init1]).length =
                (D_sig ++ [DefEntry.mk ty (.lit .nothing)]).length := by
              simp [hCanLen]
            have hlen1' : (wBase w2).defs1.length =
                (D_sig ++ [DefEntry.mk ty (.lit .nothing)]).length := by
              simp [hd1_w2, hd1_w1, hlen1]
            have hlen2' : (wBase w2).defs2.length =
                (D_sig ++ [DefEntry.mk ty (.lit .nothing)]).length := by
              simp [hd2_w2, hd2_w1, hlen2]
            have hk' : k_post + rem2 < k - s2_hd := by omega
            have hih := ih rfl htl hchkMain hupgMain hCanLen' hCanEq' hwfD' hnlD' hk' hlen1' hlen2'
              hsat2 (ha1_eq2 ▸ ha1') (ha2_eq2 ▸ ha2') hg2 hBridge2
            dsimp only at hih
            rw [hd1_w2, hd1_w1, hd2_w2, hd2_w1] at hih
            obtain ⟨ihNs, ihOof, ihErr, ihVal⟩ := hih
            refine ⟨ihNs, ?_, ?_, ?_⟩
            · intro hoof f1 hf1
              by_cases hlt : f1 < s1_hd
              · have h1 := hoof1_hd f1 hlt
                cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
                | mk r1 pair1 => rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
              · have hge : s1_hd ≤ f1 := Nat.le_of_not_lt hlt
                rw [hval1_hd f1 hge]
                dsimp only
                exact ihOof hoof (f1 - s1_hd) (by omega)
            · intro err herr
              obtain ⟨s1_tl, hs1_tl_pos, herr_tl, hoof_tl⟩ := ihErr err herr
              refine ⟨s1_hd + s1_tl, by omega, ?_, ?_⟩
              · intro f1 hf1
                rw [hval1_hd f1 (by omega)]
                dsimp only
                exact herr_tl (f1 - s1_hd) (by omega)
              · intro f1 hf1
                by_cases hlt : f1 < s1_hd
                · have h1 := hoof1_hd f1 hlt
                  cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
                  | mk r1 pair1 => rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
                · have hge : s1_hd ≤ f1 := Nat.le_of_not_lt hlt
                  rw [hval1_hd f1 hge]
                  dsimp only
                  exact hoof_tl (f1 - s1_hd) (by omega)
            · intro σ2_f v2_f hval
              obtain ⟨s2_tl, hs2_tl_le, s1_tl, hs21_tl, σ1_f, v1_f, w_f,
                hsat_f, hv1_f, hv2_f, hshape_f, hmain_f, hval_tl, hoof_tl⟩ := ihVal σ2_f v2_f hval
              refine ⟨s2_hd + s2_tl, by omega, s1_hd + s1_tl, by omega, σ1_f, v1_f, w_f,
                hsat_f, hv1_f, hv2_f, hshape_f, hmain_f, ?_, ?_⟩
              · intro f1 hf1
                rw [hval1_hd f1 (by omega)]
                dsimp only
                exact hval_tl (f1 - s1_hd) (by omega)
              · intro f1 hf1
                by_cases hlt : f1 < s1_hd
                · have h1 := hoof1_hd f1 hlt
                  cases hrem1 : evalDynStepsRem f1 Δ (wBase w).defs1 σ1 a1 (eraseExpr init1) with
                  | mk r1 pair1 => rw [hrem1] at h1; dsimp only at h1; subst h1; rfl
                · have hge : s1_hd ≤ f1 := Nat.le_of_not_lt hlt
                  rw [hval1_hd f1 hge]
                  dsimp only
                  exact hoof_tl (f1 - s1_hd) (by omega)
      · cases htl
    · cases hchkDecls

private theorem foldl_adts_prefix' :
    ∀ (ms : List Module) (Δ0 : Adts),
      Δ0 <+: ms.foldl (fun acc m => acc ++ m.adts) Δ0
  | [], Δ0 => List.prefix_refl Δ0
  | m :: ms, Δ0 =>
    List.IsPrefix.trans ⟨m.adts, rfl⟩ (foldl_adts_prefix' ms (Δ0 ++ m.adts))

private theorem foldl_refines_prefix :
    ∀ (ms : List Module) (R0 : Refines),
      R0 <+: ms.foldl (fun acc m => acc ++ m.refines) R0
  | [], R0 => List.prefix_refl R0
  | m :: ms, R0 =>
    List.IsPrefix.trans ⟨m.refines, rfl⟩ (foldl_refines_prefix ms (R0 ++ m.refines))

private theorem checkModuleInEnvWith_extract {Δ : Adts} {R : Refines} {D_sig : Defs} {m : Module}
    {Δ_out : Adts} {R_out : Refines} {D_out : Defs}
    (h : checkModuleInEnvWith false Δ R D_sig m = .ok (Δ_out, R_out, D_out)) :
    Δ_out = Δ ++ m.adts ∧
    R_out = R ++ m.refines ∧
    WfAdts Δ_out ∧
    checkTopDeclsWith false Δ_out R_out D_sig m.decls = .ok D_out ∧
    checkWfRefinesFull Δ_out R_out D_out = true ∧
    WfHooksAt Δ_out D_out ∧
    (match m.main with
     | none => True
     | some (mainE, mainTy) =>
       checkInputAllocsWith false Δ_out mainE = true ∧
       WfTy Δ_out 0 [] [] mainTy = true ∧
       WfRefineTy R_out D_out 0 [] true mainTy = true ∧
       ∃ mTy, synthExpr Δ_out R_out D_out 0 [] [] [] mainE = .ok mTy ∧
         strictSubCheck subCheckFuel mTy mainTy = true) := by
  unfold checkModuleInEnvWith at h
  dsimp only at h
  split at h
  · split at h
    · rename_i hwfAR
      simp only [Bool.and_eq_true] at hwfAR
      obtain ⟨D_top, htop, hpost⟩ := bind_ok_ex' h
      split at hpost
      · rename_i hcPost
        simp only [Bool.and_eq_true] at hcPost
        cases hm : m.main with
        | none =>
          rw [hm] at hpost
          cases hpost
          exact ⟨rfl, rfl, hwfAR.1, htop, hcPost.1.1, checkHooksInDefs_sound hcPost.1.2, trivial⟩
        | some pair =>
          rcases pair with ⟨mainE, mainTy⟩
          rw [hm] at hpost
          dsimp only at hpost
          split at hpost
          · rename_i hmc
            simp only [Bool.and_eq_true] at hmc
            obtain ⟨mTy, hms, hsub⟩ := bind_ok_ex' hpost
            split at hsub
            · rename_i hsubOk
              cases hsub
              exact ⟨rfl, rfl, hwfAR.1, htop, hcPost.1.1, checkHooksInDefs_sound hcPost.1.2,
                hmc.1.1.1, hmc.1.2, hmc.2, mTy, hms, hsubOk⟩
            · cases hsub
          · cases hpost
      · cases hpost
    · cases h
  · cases h

private theorem flatten_moduleList_elision
    {Δ_all : Adts} {R_all : Refines} {canonDefs : DynDefs} :
    ∀ {ms1 ms2 : List Module} {Δ Δ_out : Adts} {R R_out : Refines}
      {D_sig D_out1 D_out2 : Defs} {acc1 acc2 : List TopDecl},
      ms1.foldl (fun a m => a ++ m.adts) Δ <+: Δ_all →
      ms1.foldl (fun a m => a ++ m.refines) R <+: R_all →
      checkTopDeclsWith false Δ_all R_all [] acc1 = .ok D_sig →
      VerifiedElisionTopDecls Δ_all R_all canonDefs [] acc1 acc2 D_sig →
      checkModuleListWith false Δ R D_sig ms1 = .ok (Δ_out, R_out, D_out1) →
      VerifiedElisionModuleList Δ_all R_all canonDefs D_sig ms1 ms2 D_out2 →
      Δ_out = ms1.foldl (fun a m => a ++ m.adts) Δ ∧
      R_out = ms1.foldl (fun a m => a ++ m.refines) R ∧
      ms2.foldl (fun a m => a ++ m.adts) Δ = ms1.foldl (fun a m => a ++ m.adts) Δ ∧
      D_out1 = D_out2 ∧
      checkTopDeclsWith false Δ_all R_all [] (ms1.foldl (fun a m => a ++ m.decls) acc1) = .ok D_out1 ∧
      VerifiedElisionTopDecls Δ_all R_all canonDefs []
        (ms1.foldl (fun a m => a ++ m.decls) acc1)
        (ms2.foldl (fun a m => a ++ m.decls) acc2)
        D_out1
  | _, _, _, _, _, _, _, _, _, _, _, _, _, hchkAcc, hupgAcc, hlist, .nil => by
    cases hlist
    exact ⟨rfl, rfl, rfl, rfl, hchkAcc, hupgAcc⟩
  | m1 :: ms1, m2 :: ms2, Δ, _, R, _, D_sig, _, _, acc1, acc2,
    hpreΔ, hpreR, hchkAcc, hupgAcc, hlist, .cons hm hms => by
    unfold checkModuleListWith at hlist
    obtain ⟨⟨Δ1, R1, D1⟩, hm1, hrest⟩ := bind_ok_ex' hlist
    obtain ⟨rfl, rfl, _, htop1, _, _, _⟩ := checkModuleInEnvWith_extract hm1
    have hEqD1 : D1 = _ := VerifiedElisionTopDecls.out_eq htop1 hm.decls_upg
    subst hEqD1
    have hΔ1Pre : Δ ++ m1.adts <+: Δ_all :=
      List.IsPrefix.trans (foldl_adts_prefix' ms1 (Δ ++ m1.adts)) hpreΔ
    have hR1Pre : R ++ m1.refines <+: R_all :=
      List.IsPrefix.trans (foldl_refines_prefix ms1 (R ++ m1.refines)) hpreR
    obtain ⟨Δ_tl, hΔEq⟩ := hΔ1Pre
    obtain ⟨R_tl, hREq⟩ := hR1Pre
    have htop1_all : checkTopDeclsWith false Δ_all R_all D_sig m1.decls = .ok D1 := by
      rw [← hΔEq, ← hREq]
      exact checkTopDeclsWith_adtsRefinesExt htop1
    have hchkAcc' := checkTopDeclsWith_append hchkAcc htop1_all
    have hupgAcc' := VerifiedElisionTopDecls.append hupgAcc hm.decls_upg
    dsimp only [List.foldl] at hpreΔ hpreR ⊢
    rw [hm.adts_eq]
    exact flatten_moduleList_elision hpreΔ hpreR hchkAcc' hupgAcc' hrest hms

private theorem evalDynModules_sim
    {mods mods' : List Module} {leaf leaf' : Module}
    (hchk : checkModules mods leaf = .ok ())
    (hupg : VerifiedElisionModules mods leaf mods' leaf')
    (k_post fuel2 : Nat) :
    evalDynModules fuel2 mods' leaf' ≠ .stuck ∧
    (evalDynModules fuel2 mods' leaf' = .outOfFuel →
      ∀ f1, f1 ≤ fuel2 → evalDynModules f1 mods leaf = .outOfFuel) ∧
    (∀ err, evalDynModules fuel2 mods' leaf' = .dynErr err →
      ∃ s1, 1 ≤ s1 ∧
        (∀ f1, s1 ≤ f1 → evalDynModules f1 mods leaf = .dynErr err) ∧
        (∀ f1, f1 < s1 → evalDynModules f1 mods leaf = .outOfFuel)) ∧
    (∀ σ2 v2, evalDynModules fuel2 mods' leaf' = .val σ2 v2 →
      ∃ s2, s2 ≤ fuel2 ∧
        ∃ s1, s2 ≤ s1 ∧
          ∃ (σ1 : DynStore) (v1 : DynExpr) (w : World k_post),
            StoreSat k_post w σ1 σ2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
            (match leaf.main with
             | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
             | some (_, mainTy) =>
               interpSlice (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) k_post [] [] [] [] [] mainTy w v1 v2) ∧
            (∀ f1, s1 ≤ f1 → evalDynModules f1 mods leaf = .val σ1 v1) ∧
            (∀ f1, f1 < s1 → evalDynModules f1 mods leaf = .outOfFuel)) := by
  let Δ_all := modulesAllAdts mods leaf
  let R_all := modulesAllRefines mods leaf
  let canonDefs := modulesCanonDefs mods leaf
  rcases hupg.mods_upg with ⟨D_mid, D_end, hmodsUpg, hleafUpg⟩
  have hchk0 := hchk
  unfold checkModules checkModulesWith at hchk0
  obtain ⟨⟨Δ_end, R_end, D_end1⟩, hlist, _⟩ := bind_ok_ex' hchk0
  have hsplit : checkModuleListWith false [] [] [] (mods ++ [leaf]) =
      (do let (Δ1, R1, D1) ← checkModuleListWith false [] [] [] mods
          checkModuleListWith false Δ1 R1 D1 [leaf]) := by
    clear hlist
    have haux : ∀ (ms1 ms2 : List Module) (a : Adts) (r : Refines) (d : Defs),
        checkModuleListWith false a r d (ms1 ++ ms2) =
          (do let (a1, r1, d1) ← checkModuleListWith false a r d ms1
              checkModuleListWith false a1 r1 d1 ms2) := by
      intro ms1
      induction ms1 with
      | nil => intros; rfl
      | cons m rest ih =>
        intro ms2 a r d
        simp only [List.cons_append, checkModuleListWith]
        cases checkModuleInEnvWith false a r d m with
        | error _ => rfl
        | ok t => exact ih ms2 t.1 t.2.1 t.2.2
    exact haux mods [leaf] [] [] []
  rw [hsplit] at hlist
  obtain ⟨⟨Δ_mid, R_mid, D_mid1⟩, hmods1, hleafList1⟩ := bind_ok_ex' hlist
  dsimp only [checkModuleListWith] at hleafList1
  obtain ⟨⟨Δ_l, R_l, D_l1⟩, hleaf1, hnil⟩ := bind_ok_ex' hleafList1
  dsimp only [checkModuleListWith] at hnil
  clear hnil
  have hpreModsΔ : mods.foldl (fun a m => a ++ m.adts) [] <+: Δ_all := by
    show mods.foldl (fun a m => a ++ m.adts) [] <+: (mods ++ [leaf]).foldl (fun a m => a ++ m.adts) []
    rw [List.foldl_append]; exact ⟨leaf.adts, rfl⟩
  have hpreModsR : mods.foldl (fun a m => a ++ m.refines) [] <+: R_all := by
    show mods.foldl (fun a m => a ++ m.refines) [] <+: (mods ++ [leaf]).foldl (fun a m => a ++ m.refines) []
    rw [List.foldl_append]; exact ⟨leaf.refines, rfl⟩
  obtain ⟨hΔmid, hRmid, hAdtsModsEq, hDmidEq, hchkMods, hupgModsDecls⟩ :=
    flatten_moduleList_elision hpreModsΔ hpreModsR (rfl : checkTopDeclsWith false Δ_all R_all [] [] = .ok [])
      .nil hmods1 hmodsUpg
  subst hDmidEq
  obtain ⟨hΔl, hRl, hwfΔ_l, htopLeaf, hwfRefFull, hhooksFull, hmainLeaf⟩ :=
    checkModuleInEnvWith_extract hleaf1
  have hΔl_eq : Δ_l = Δ_all := by
    rw [hΔl, hΔmid]
    show mods.foldl (fun a m => a ++ m.adts) [] ++ leaf.adts =
      (mods ++ [leaf]).foldl (fun a m => a ++ m.adts) []
    rw [List.foldl_append]; rfl
  have hRl_eq : R_l = R_all := by
    rw [hRl, hRmid]
    show mods.foldl (fun a m => a ++ m.refines) [] ++ leaf.refines =
      (mods ++ [leaf]).foldl (fun a m => a ++ m.refines) []
    rw [List.foldl_append]; rfl
  subst hΔl_eq; subst hRl_eq
  have hDendEq : D_l1 = D_end := VerifiedElisionTopDecls.out_eq htopLeaf hleafUpg.decls_upg
  subst hDendEq
  have hchkAllDecls : checkTopDeclsWith false (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) []
      ((mods ++ [leaf]).foldl (fun a m => a ++ m.decls) []) = .ok D_l1 := by
    rw [List.foldl_append]; dsimp only [List.foldl]
    exact checkTopDeclsWith_append hchkMods htopLeaf
  have hupgAllDecls : VerifiedElisionTopDecls (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) canonDefs []
      ((mods ++ [leaf]).foldl (fun a m => a ++ m.decls) [])
      ((mods' ++ [leaf']).foldl (fun a m => a ++ m.decls) [])
      D_l1 := by
    rw [List.foldl_append, List.foldl_append]; dsimp only [List.foldl]
    exact VerifiedElisionTopDecls.append hupgModsDecls hleafUpg.decls_upg
  have hAdtsAllEq : (mods' ++ [leaf']).foldl (fun a m => a ++ m.adts) [] = modulesAllAdts mods leaf := by
    show (mods' ++ [leaf']).foldl (fun a m => a ++ m.adts) [] =
      (mods ++ [leaf]).foldl (fun a m => a ++ m.adts) []
    rw [List.foldl_append, List.foldl_append]; dsimp only [List.foldl]
    rw [hAdtsModsEq, hleafUpg.adts_eq]
  let k0 := k_post + fuel2 + 1
  let w0 := initWorldCanon canonDefs k0
  have hBridge0 : PureDefsBridge (modulesAllAdts mods leaf) 0 (wBase w0).defs1 canonDefs
      (maxDynStoreFreePred canonDefs) := by
    rw [wBase_initWorldCanon]
    exact pureDefs_init _ (maxDynStoreFreePred_on canonDefs)
  have hg0 : GlobalEnvRel (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) [] canonDefs k0 w0 :=
    ⟨fun _ _ h => by simp at h,
     ⟨by rw [wBase_initWorldCanon]; rfl, (wBase w0).defs1, List.prefix_refl _, hBridge0⟩⟩
  have hCanEq0 : canonDefs = [] ++ canonDefsOfTopDecls ((mods ++ [leaf]).foldl (fun a m => a ++ m.decls) []) := by
    rw [List.nil_append]; exact modulesCanonDefs_eq mods leaf
  have hsim := evalDynDeclsAndMain_sim hwfΔ_l hwfRefFull hhooksFull k_post
    hupgAllDecls rfl hchkAllDecls hmainLeaf hleafUpg.main_upg
    (canonPre := []) rfl hCanEq0
    (fun _ h => nomatch h) (fun _ h => nomatch h)
    (w := w0) (σ1 := []) (σ2 := []) (a1 := 1) (a2 := 1)
    (Nat.lt_succ_self (k_post + fuel2))
    rfl rfl (StoreSat.initCanon canonDefs k0) (Nat.le_refl 1) (Nat.le_refl 1) hg0 hBridge0
  dsimp only at hsim
  have hEv2 : evalDynModules fuel2 mods' leaf' =
      evalDynDeclsAndMain fuel2 (modulesAllAdts mods leaf) (wBase w0).defs2 [] 1
        (eraseTopDecls ((mods' ++ [leaf']).foldl (fun a m => a ++ m.decls) []))
        (leaf'.main.map (fun p => eraseExpr p.1)) := by
    rw [evalDynModules_eq_declsAndMain, hAdtsAllEq, wBase_initWorldCanon,
      ← foldl_eraseTopDecls (mods' ++ [leaf']) []]
    rfl
  have hEv1 : ∀ f1, evalDynModules f1 mods leaf =
      evalDynDeclsAndMain f1 (modulesAllAdts mods leaf) (wBase w0).defs1 [] 1
        (eraseTopDecls ((mods ++ [leaf]).foldl (fun a m => a ++ m.decls) []))
        (leaf.main.map (fun p => eraseExpr p.1)) := by
    intro f1
    rw [evalDynModules_eq_declsAndMain, wBase_initWorldCanon, ← foldl_eraseTopDecls (mods ++ [leaf]) []]
    rfl
  have hmp : ∀ (w : World k_post) (v1 v2 : DynExpr),
      MainValPost Δ_all R_all k_post leaf.main w v1 v2 =
        (match leaf.main with
         | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
         | some (_, mainTy) =>
           interpSlice (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) k_post [] [] [] [] [] mainTy w v1 v2) := by
    cases leaf.main <;> intro _ _ _ <;> rfl
  simpa only [hEv2, hEv1, hmp] using hsim

abbrev ModulesValuesRelated
    (depModules : List Module) (mainModule : Module)
    (σ1 : DynStore) (v1 : DynExpr) (σ2 : DynStore) (v2 : DynExpr) : Prop :=
  isDynVal v1 = true ∧
  isDynVal v2 = true ∧
  (∀ isRepr : Bool,
    fmtVal (modulesAllAdts depModules mainModule) σ1 isRepr v1 =
      fmtVal (modulesAllAdts depModules mainModule) σ2 isRepr v2) ∧
  ∀ k : Nat,
    ∃ w : World k,
      StoreSat k w σ1 σ2 ∧
      ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
      match mainModule.main with
      | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
      | some (_, mainTy) =>
        interpSlice (modulesAllAdts depModules mainModule) (modulesAllRefines depModules mainModule) k [] [] [] [] [] mainTy w v1 v2

theorem ModulesValuesRelated.lit_eq
    {depModules : List Module} {mainModule : Module}
    {σ1 σ2 : DynStore} {l : Lit} {v2 : DynExpr}
    (h : ModulesValuesRelated depModules mainModule σ1 (.lit l) σ2 v2) :
    v2 = .lit l := by
  obtain ⟨_, _, hshape, _⟩ := h.2.2.2 0
  cases hshape
  rfl

abbrev ModulesEvalEquiv
    (depModules : List Module) (mainModule : Module)
    (depModules' : List Module) (mainModule' : Module) : Prop :=
  (∀ fuel : Nat, evalDynModules fuel depModules mainModule ≠ .stuck) ∧
  (∀ fuel : Nat, evalDynModules fuel depModules' mainModule' ≠ .stuck) ∧
  (∀ (fuel : Nat) (err : DynErr),
    evalDynModules fuel depModules mainModule = .dynErr err →
    evalDynModules fuel depModules' mainModule' = .dynErr err) ∧
  (∀ (fuel : Nat) (σ1 : DynStore) (v1 : DynExpr),
    evalDynModules fuel depModules mainModule = .val σ1 v1 →
    ∃ (σ2 : DynStore) (v2 : DynExpr),
      evalDynModules fuel depModules' mainModule' = .val σ2 v2 ∧
      ModulesValuesRelated depModules mainModule σ1 v1 σ2 v2) ∧
  (∀ (fuel2 : Nat) (err : DynErr),
    evalDynModules fuel2 depModules' mainModule' = .dynErr err →
    ∃ fuel1 : Nat, fuel2 ≤ fuel1 ∧ evalDynModules fuel1 depModules mainModule = .dynErr err) ∧
  (∀ (fuel2 : Nat) (σ2 : DynStore) (v2 : DynExpr),
    evalDynModules fuel2 depModules' mainModule' = .val σ2 v2 →
    ∃ (fuel1 : Nat) (σ1 : DynStore) (v1 : DynExpr),
      fuel2 ≤ fuel1 ∧
      evalDynModules fuel1 depModules mainModule = .val σ1 v1 ∧
      ModulesValuesRelated depModules mainModule σ1 v1 σ2 v2)

theorem evalDynModules_verifiedElision_equiv
    {depModules depModules' : List Module} {mainModule mainModule' : Module}
    (modulesTypeCheck : checkModules depModules mainModule = .ok ())
    (verifiedElisions : VerifiedElisionModules depModules mainModule depModules' mainModule') :
    checkElidedModules depModules' mainModule' = .ok () ∧
    ModulesEvalEquiv depModules mainModule depModules' mainModule' := by
  let mods := depModules
  let mods' := depModules'
  let leaf := mainModule
  let leaf' := mainModule'
  have hchk : checkModules mods leaf = .ok () := modulesTypeCheck
  have hupg : VerifiedElisionModules mods leaf mods' leaf' := verifiedElisions
  have hvalFwd : ∀ (fuel : Nat) (σ1 : DynStore) (v1 : DynExpr),
      evalDynModules fuel mods leaf = .val σ1 v1 →
      ∃ (σ2 : DynStore) (v2 : DynExpr),
        evalDynModules fuel mods' leaf' = .val σ2 v2 ∧
        isDynVal v1 = true ∧
        isDynVal v2 = true ∧
        (∀ isRepr : Bool,
          fmtVal (modulesAllAdts mods leaf) σ1 isRepr v1 =
            fmtVal (modulesAllAdts mods leaf) σ2 isRepr v2) ∧
        ∀ k : Nat,
          ∃ w : World k,
            StoreSat k w σ1 σ2 ∧
            ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
            match leaf.main with
            | none => v1 = .lit .nothing ∧ v2 = .lit .nothing
            | some (_, mainTy) =>
              interpSlice (modulesAllAdts mods leaf) (modulesAllRefines mods leaf) k [] [] [] [] [] mainTy w v1 v2 := by
    intro fuel σ1 v1 hev1
    obtain ⟨hNs0, hOof0, hErr0, hVal0⟩ := evalDynModules_sim hchk hupg 0 fuel
    cases hev2 : evalDynModules fuel mods' leaf' with
    | stuck => exact False.elim (hNs0 hev2)
    | outOfFuel =>
      have h1 := hOof0 hev2 fuel (Nat.le_refl fuel)
      rw [hev1] at h1; cases h1
    | dynErr err =>
      obtain ⟨s1, _, herr1, hoof1⟩ := hErr0 err hev2
      by_cases hlt : fuel < s1
      · have h1 := hoof1 fuel hlt; rw [hev1] at h1; cases h1
      · have h1 := herr1 fuel (Nat.le_of_not_lt hlt); rw [hev1] at h1; cases h1
    | val σ2 v2 =>
      obtain ⟨_, _, s1_0, _, σ1_0, v1_0, w0, hsat0, hv1, hv2, hshape0, _, hval1_0, hoof1_0⟩ :=
        hVal0 σ2 v2 hev2
      have hEq0 : σ1_0 = σ1 ∧ v1_0 = v1 := by
        by_cases hlt : fuel < s1_0
        · have h1 := hoof1_0 fuel hlt; rw [hev1] at h1; cases h1
        · have h1 := hval1_0 fuel (Nat.le_of_not_lt hlt)
          rw [hev1] at h1
          exact DynEvalResult.val.inj h1.symm
      rcases hEq0 with ⟨rfl, rfl⟩
      refine ⟨σ2, v2, rfl, hv1, hv2,
        fun isRepr => fmtVal_congr (modulesAllAdts mods leaf) hsat0.shape isRepr hshape0, ?_⟩
      intro k
      obtain ⟨_, _, _, hValK⟩ := evalDynModules_sim hchk hupg k fuel
      obtain ⟨_, _, s1_k, _, σ1_k, v1_k, wk, hsatK, _, _, hshapeK, hmainK, hval1_k, hoof1_k⟩ :=
        hValK σ2 v2 hev2
      have hEqK : σ1_k = σ1_0 ∧ v1_k = v1_0 := by
        by_cases hlt : fuel < s1_k
        · have h1 := hoof1_k fuel hlt; rw [hev1] at h1; cases h1
        · have h1 := hval1_k fuel (Nat.le_of_not_lt hlt)
          rw [hev1] at h1
          exact DynEvalResult.val.inj h1.symm
      rcases hEqK with ⟨rfl, rfl⟩
      exact ⟨wk, hsatK, hshapeK, hmainK⟩
  refine ⟨hupg.checkElidedModules_ok hchk, ?_, ?_, ?_, hvalFwd, ?_, ?_⟩
  · intro fuel
    obtain ⟨hNs, hOof, hErr, hVal⟩ := evalDynModules_sim hchk hupg 0 fuel
    cases hev2 : evalDynModules fuel mods' leaf' with
    | stuck => exact False.elim (hNs hev2)
    | outOfFuel =>
      rw [hOof hev2 fuel (Nat.le_refl fuel)]; intro h; cases h
    | dynErr err =>
      obtain ⟨s1, _, herr1, hoof1⟩ := hErr err hev2
      by_cases hlt : fuel < s1
      · rw [hoof1 fuel hlt]; intro h; cases h
      · rw [herr1 fuel (Nat.le_of_not_lt hlt)]; intro h; cases h
    | val σ2 v2 =>
      obtain ⟨_, _, s1, _, _, _, _, _, _, _, _, _, hval1, hoof1⟩ := hVal σ2 v2 hev2
      by_cases hlt : fuel < s1
      · rw [hoof1 fuel hlt]; intro h; cases h
      · rw [hval1 fuel (Nat.le_of_not_lt hlt)]; intro h; cases h
  · intro fuel
    exact (evalDynModules_sim hchk hupg 0 fuel).1
  · intro fuel err hev1
    obtain ⟨hNs, hOof, hErr, hVal⟩ := evalDynModules_sim hchk hupg 0 fuel
    cases hev2 : evalDynModules fuel mods' leaf' with
    | stuck => exact False.elim (hNs hev2)
    | outOfFuel =>
      have h1 := hOof hev2 fuel (Nat.le_refl fuel)
      rw [hev1] at h1; cases h1
    | dynErr err' =>
      obtain ⟨s1, _, herr1, hoof1⟩ := hErr err' hev2
      by_cases hlt : fuel < s1
      · have h1 := hoof1 fuel hlt; rw [hev1] at h1; cases h1
      · have h1 := herr1 fuel (Nat.le_of_not_lt hlt)
        rw [hev1] at h1
        exact congrArg DynEvalResult.dynErr (DynEvalResult.dynErr.inj h1).symm
    | val σ2 v2 =>
      obtain ⟨_, _, s1, _, _, _, _, _, _, _, _, _, hval1, hoof1⟩ := hVal σ2 v2 hev2
      by_cases hlt : fuel < s1
      · have h1 := hoof1 fuel hlt; rw [hev1] at h1; cases h1
      · have h1 := hval1 fuel (Nat.le_of_not_lt hlt); rw [hev1] at h1; cases h1
  · intro fuel2 err hev2
    obtain ⟨_, _, hErr, _⟩ := evalDynModules_sim hchk hupg 0 fuel2
    obtain ⟨s1, _, herr1, _⟩ := hErr err hev2
    exact ⟨Nat.max fuel2 s1, Nat.le_max_left _ _, herr1 _ (Nat.le_max_right _ _)⟩
  · intro fuel2 σ2 v2 hev2
    obtain ⟨_, _, _, hVal0⟩ := evalDynModules_sim hchk hupg 0 fuel2
    obtain ⟨_, _, s1_0, _, σ1, v1, _, _, hv1, hv2, _, _, hval1_0, _⟩ := hVal0 σ2 v2 hev2
    let fuel1 := Nat.max fuel2 s1_0
    have hev1 : evalDynModules fuel1 mods leaf = .val σ1 v1 :=
      hval1_0 fuel1 (Nat.le_max_right _ _)
    obtain ⟨σ2', v2', hev2', _, _, hfmt, hkAll⟩ := hvalFwd fuel1 σ1 v1 hev1
    have hValK0 := evalDynModules_sim hchk hupg 0 fuel1
    have hSame2 : σ2' = σ2 ∧ v2' = v2 := by
      have hle12 : fuel2 ≤ fuel1 := Nat.le_max_left _ _
      obtain ⟨_, _, s1_a, _, σ1_a, v1_a, _, _, _, _, _, _, hval1_a, _⟩ := hVal0 σ2 v2 hev2
      have hEq1 : σ1_a = σ1 ∧ v1_a = v1 :=
        DynEvalResult.val.inj ((hval1_a (Nat.max fuel1 s1_a) (Nat.le_max_right _ _)).symm.trans
          (hval1_0 (Nat.max fuel1 s1_a) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
      rcases hEq1 with ⟨rfl, rfl⟩
      obtain ⟨_, _, _, hValF1⟩ := hValK0
      obtain ⟨_, _, s1_b, _, σ1_b, v1_b, _, _, _, _, _, _, hval1_b, _⟩ := hValF1 σ2' v2' hev2'
      have hEqB : σ1_b = σ1_a ∧ v1_b = v1_a :=
        DynEvalResult.val.inj ((hval1_b (Nat.max fuel1 s1_b) (Nat.le_max_right _ _)).symm.trans
          (hval1_0 (Nat.max fuel1 s1_b) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
      rcases hEqB with ⟨rfl, rfl⟩
      have hdet : ∀ {fA fB : Nat} {sA sB : DynStore} {uA uB : DynExpr},
          evalDynModules fA mods' leaf' = .val sA uA →
          evalDynModules fB mods' leaf' = .val sB uB →
          sA = sB ∧ uA = uB := by
        have hstepDet : ∀ {fA fB : Nat} {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat} {e : DynExpr}
            {sA sB : DynStore} {rA rB aA aB : Nat} {uA uB : DynExpr},
            evalDynStepsRem fA Δ D σ a e = (.val sA uA, rA, aA) →
            evalDynStepsRem fB Δ D σ a e = (.val sB uB, rB, aB) →
            sA = sB ∧ aA = aB ∧ uA = uB := by
          intro fA
          induction fA with
          | zero =>
            intro fB _ _ _ _ e _ _ _ _ _ _ _ _ hA hB
            unfold evalDynStepsRem at hA
            by_cases hv : isDynVal e = true
            · simp only [hv, ↓reduceIte, Prod.mk.injEq, DynEvalResult.val.injEq] at hA
              rcases hA with ⟨⟨rfl, rfl⟩, _, rfl⟩
              cases fB <;> simp [evalDynStepsRem, hv] at hB <;> exact ⟨hB.1.1, hB.2.2, hB.1.2⟩
            · simp [hv] at hA
          | succ fA' ih =>
            intro fB Δ D σ a e sA sB rA rB aA aB uA uB hA hB
            unfold evalDynStepsRem at hA
            by_cases hv : isDynVal e = true
            · simp only [hv, ↓reduceIte, Prod.mk.injEq, DynEvalResult.val.injEq] at hA
              rcases hA with ⟨⟨rfl, rfl⟩, _, rfl⟩
              cases fB <;> simp [evalDynStepsRem, hv] at hB <;> exact ⟨hB.1.1, hB.2.2, hB.1.2⟩
            · have hnv : isDynVal e = false := Bool.eq_false_iff.mpr hv
              simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hA
              cases fB with
              | zero => simp [evalDynStepsRem, hnv] at hB
              | succ fB' =>
                unfold evalDynStepsRem at hB
                simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hB
                cases hs : dynStepFn Δ D σ a e with
                | none => simp [hs] at hA
                | some tr =>
                  rcases tr with ⟨σ1, a1, out⟩
                  rw [hs] at hA hB
                  cases out with
                  | err _ _ => simp at hA
                  | step e' => exact ih hA hB
        have htopDet : ∀ (ds : List DynTopDecl) {fA fB : Nat} {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat}
            {DA DB : DynDefs} {sA sB : DynStore} {rA rB aA aB : Nat},
            evalDynTopDecls fA Δ D σ a ds = .ok (DA, sA, rA, aA) →
            evalDynTopDecls fB Δ D σ a ds = .ok (DB, sB, rB, aB) →
            DA = DB ∧ sA = sB ∧ aA = aB := by
          intro ds
          induction ds with
          | nil =>
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA hB
            simp only [evalDynTopDecls, Except.ok.injEq, Prod.mk.injEq] at hA hB
            exact ⟨hA.1.symm.trans hB.1, hA.2.1.symm.trans hB.2.1, hA.2.2.2.symm.trans hB.2.2.2⟩
          | cons d rest ih =>
            intro fA fB Δ D σ a DA DB sA sB rA rB aA aB hA hB
            cases d with
            | funGroup fg =>
              exact ih hA hB
            | valDecl init =>
              dsimp only [evalDynTopDecls] at hA hB
              cases hrA : evalDynStepsRem fA Δ D σ a init with
              | mk resA pA =>
                rcases pA with ⟨remA, alA⟩
                rw [hrA] at hA
                cases resA <;> try (cases hA; done)
                cases hrB : evalDynStepsRem fB Δ D σ a init with
                | mk resB pB =>
                  rcases pB with ⟨remB, alB⟩
                  rw [hrB] at hB
                  cases resB <;> try (cases hB; done)
                  obtain ⟨rfl, rfl, rfl⟩ := hstepDet hrA hrB
                  exact ih hA hB
        intro fA fB sA sB uA uB hA hB
        unfold evalDynModules at hA hB
        dsimp only at hA hB
        cases htA : evalDynTopDecls fA _ [] [] 1 _ with
        | error rA =>
          rw [htA] at hA
          cases htB : evalDynTopDecls fB _ [] [] 1 _ with
          | error rB =>
            rw [htB] at hB
            dsimp only at hA hB
            subst hA; subst hB
            suffices haux : ∀ (ds : List DynTopDecl) {f1 f2 : Nat} {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat},
                evalDynTopDecls f1 Δ D σ a ds = .error (.val sA uA) →
                evalDynTopDecls f2 Δ D σ a ds = .error (.val sB uB) →
                sA = sB ∧ uA = uB from haux _ htA htB
            intro ds
            induction ds with
            | nil => intros _ _ _ _ _ _ h; cases h
            | cons d rest ih =>
              intro fA fB Δ D σ a eA eB
              cases d with
              | funGroup fg => exact ih eA eB
              | valDecl init =>
                dsimp only [evalDynTopDecls] at eA eB
                cases hrA : evalDynStepsRem fA Δ D σ a init with
                | mk resA pA =>
                  rcases pA with ⟨remA, alA⟩
                  rw [hrA] at eA
                  cases resA with
                  | val _ _ =>
                    cases hrB : evalDynStepsRem fB Δ D σ a init with
                    | mk resB pB =>
                      rcases pB with ⟨remB, alB⟩
                      rw [hrB] at eB
                      cases resB with
                      | val _ _ =>
                        obtain ⟨rfl, rfl, rfl⟩ := hstepDet hrA hrB
                        exact ih eA eB
                      | _ => cases eB
                  | _ => cases eA
          | ok qB =>
            rcases qB with ⟨DB, σB, rB, aB⟩
            dsimp only at hA
            subst hA
            suffices hno : ∀ (ds : List DynTopDecl) {f1 : Nat} {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat},
                evalDynTopDecls f1 Δ D σ a ds ≠ .error (.val sA uA) from False.elim (hno _ htA)
            intro ds
            induction ds with
            | nil => intros; intro h; cases h
            | cons d rest ih =>
              intro fA Δ D σ a h
              cases d with
              | funGroup _ => exact ih h
              | valDecl init =>
                dsimp only [evalDynTopDecls] at h
                cases hr : evalDynStepsRem fA Δ D σ a init with
                | mk res p =>
                  rw [hr] at h
                  cases res with
                  | val _ _ => exact ih h
                  | _ => cases h
        | ok qA =>
          rcases qA with ⟨DA, σA, rA, aA⟩
          rw [htA] at hA
          dsimp only at hA
          cases htB : evalDynTopDecls fB _ [] [] 1 _ with
          | error rB =>
            rw [htB] at hB
            dsimp only at hB
            subst hB
            suffices hno : ∀ (ds : List DynTopDecl) {f2 : Nat} {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat},
                evalDynTopDecls f2 Δ D σ a ds ≠ .error (.val sB uB) from False.elim (hno _ htB)
            intro ds
            induction ds with
            | nil => intros; intro h; cases h
            | cons d rest ih =>
              intro f2 Δ D σ a h
              cases d with
              | funGroup _ => exact ih h
              | valDecl init =>
                dsimp only [evalDynTopDecls] at h
                cases hr : evalDynStepsRem f2 Δ D σ a init with
                | mk res p =>
                  rw [hr] at h
                  cases res with
                  | val _ _ => exact ih h
                  | _ => cases h
          | ok qB =>
            rcases qB with ⟨DB, σB, rB, aB⟩
            rw [htB] at hB
            dsimp only at hB
            obtain ⟨rfl, rfl, rfl⟩ := htopDet _ htA htB
            cases hm' : leaf'.main with
            | none =>
              rw [hm'] at hA hB
              dsimp only at hA hB
              rcases DynEvalResult.val.inj hA with ⟨rfl, rfl⟩
              rcases DynEvalResult.val.inj hB with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
            | some pair =>
              rcases pair with ⟨mainE', mainTy'⟩
              rw [hm'] at hA hB
              dsimp only at hA hB
              rw [← evalDynStepsRem_fst] at hA hB
              cases hrA : evalDynStepsRem rA _ DA σA aA (eraseExpr mainE') with
              | mk resA pA =>
                rw [hrA] at hA; dsimp only at hA; subst hA
                cases hrB : evalDynStepsRem rB _ DA σA aA (eraseExpr mainE') with
                | mk resB pB =>
                  rw [hrB] at hB; dsimp only at hB; subst hB
                  obtain ⟨rfl, _, rfl⟩ := hstepDet hrA hrB
                  exact ⟨rfl, rfl⟩
      exact hdet hev2' hev2
    rcases hSame2 with ⟨rfl, rfl⟩
    exact ⟨fuel1, σ1, v1, Nat.le_max_left _ _, hev1, hv1, hv2, hfmt, hkAll⟩

theorem evalDynModules_type_sound
    {depModules : List Module} {mainModule : Module}
    (modulesTypeCheck : checkModules depModules mainModule = .ok ()) :
    (∀ fuel : Nat, evalDynModules fuel depModules mainModule ≠ .stuck) ∧
    (∀ (fuel : Nat) (σ : DynStore) (v : DynExpr),
      evalDynModules fuel depModules mainModule = .val σ v →
      isDynVal v = true ∧
      ∀ k : Nat,
        ∃ w : World k,
          StoreSat k w σ σ ∧
          (match mainModule.main with
           | none => v = .lit .nothing
           | some (_, mainTy) =>
             interpSlice (modulesAllAdts depModules mainModule) (modulesAllRefines depModules mainModule) k [] [] [] [] [] mainTy w v v) ∧
          (∀ (mainE : Expr) (rId : Nat) (args : List (Variance × Ty)) (valArgs : List ValIndex) (unfolded : Ty),
            mainModule.main = some (mainE, .refine rId args valArgs unfolded) →
            interpSlice (modulesAllAdts depModules mainModule) (modulesAllRefines depModules mainModule) k [] [] [] [] [] unfolded w v v ∧
            RefineSide1Holds (modulesAllAdts depModules mainModule) (modulesAllRefines depModules mainModule) rId valArgs [] [] (wBase w).defs1 v)) := by
  have heq := evalDynModules_verifiedElision_equiv modulesTypeCheck (VerifiedElisionModules.refl modulesTypeCheck)
  refine ⟨heq.2.1, ?_⟩
  intro fuel σ v hev
  obtain ⟨σ2, v2, hev2, hv, _, _, hkAll⟩ := heq.2.2.2.2.1 fuel σ v hev
  rw [hev] at hev2
  rcases DynEvalResult.val.inj hev2 with ⟨rfl, rfl⟩
  refine ⟨hv, fun k => ?_⟩
  obtain ⟨w, hsat, _, hmain⟩ := hkAll k
  refine ⟨w, hsat, ?_, ?_⟩
  · cases hm : mainModule.main with
    | none => rw [hm] at hmain; exact hmain.1
    | some pair => rw [hm] at hmain; exact hmain
  · intro mainE rId args valArgs unfolded hm
    rw [hm] at hmain
    dsimp only [interpSlice, interpFam] at hmain
    rwa [rawInterp_refine] at hmain

def progToModule (p : Program) : Module := {
  name := ""
  baseAdts := 0
  baseRefines := 0
  baseDefs := 0
  adts := p.adts
  refines := p.refines
  decls := [.funGroup p.defs]
  main := some (p.main, p.mainTy)
}

structure VerifiedElisionProgram (p1 p2 : Program) : Prop where
  adts_eq    : p2.adts = p1.adts
  refines_eq : p2.refines = p1.refines
  mainTy_eq  : p2.mainTy = p1.mainTy
  defs_upg   : VerifiedElisionDefs p1.adts p1.refines p1.defs (eraseDefs p1.defs) p1.defs p2.defs
  main_upg   : VerifiedElision p1.adts p1.refines p1.defs (eraseDefs p1.defs) 0 [] [] [] [] p1.main p2.main

private theorem checkProgramWith_iff_checkModulesWith (allowSkipped : Bool) (p : Program) :
    checkProgramWith allowSkipped p = .ok () ↔
      checkModulesWith allowSkipped [] (progToModule p) = .ok () := by
  unfold checkProgramWith checkModulesWith checkModuleListWith checkModuleInEnvWith progToModule
  dsimp only [List.nil_append, List.length_nil]
  have hoff : ((0 : Nat) == 0 && (0 : Nat) == 0 && (0 : Nat) == 0) = true := rfl
  simp only [hoff, ↓reduceIte]
  constructor
  · intro hp
    split at hp
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hwfA, hwfRF⟩, hhooks⟩, hrefD⟩, hallocM⟩, hfreeM⟩, hwfM⟩, hrefM⟩
      have hwfR : checkWfRefines p.adts p.refines = true := by
        simp only [checkWfRefinesFull, Bool.and_eq_true] at hwfRF; exact hwfRF.1
      have hc1 : (checkWfAdts p.adts && checkWfRefines p.adts p.refines) = true := by
        simp [hwfA, hwfR]
      simp only [hc1, ↓reduceIte, checkTopDeclsWith, List.nil_append]
      obtain ⟨_, hdefs, hrest⟩ := bind_ok_ex' hp
      rw [hdefs]
      dsimp only [Bind.bind, Except.bind, checkTopDeclsWith]
      have hc2 : (checkWfRefinesFull p.adts p.refines p.defs && checkHooksInDefs p.adts p.defs &&
          checkRefinesInDefs p.refines p.defs) = true := by
        simp [hwfRF, hhooks, hrefD]
      have hc3 : (checkInputAllocsWith allowSkipped p.adts p.main && freeFrom 0 0 0 p.mainTy &&
          WfTy p.adts 0 [] [] p.mainTy && WfRefineTy p.refines p.defs 0 [] true p.mainTy) = true := by
        simp [hallocM, hfreeM, hwfM, hrefM]
      simp only [hc2, hc3, ↓reduceIte]
      obtain ⟨mAct, hsynM, hsub⟩ := bind_ok_ex' hrest
      rw [hsynM]
      dsimp only [Bind.bind, Except.bind]
      split at hsub
      · rename_i hsOk
        simp [hsOk, checkModuleListWith]
      · cases hsub
    · cases hp
  · intro hd
    obtain ⟨_, hm, _⟩ := bind_ok_ex' hd
    obtain ⟨_, hm0, hnil⟩ := bind_ok_ex' hm
    cases hnil
    split at hm0
    · rename_i hc1
      simp only [Bool.and_eq_true] at hc1
      simp only [checkTopDeclsWith, List.nil_append] at hm0
      obtain ⟨D', htop, hpost⟩ := bind_ok_ex' hm0
      obtain ⟨_, hdefs, htopEnd⟩ := bind_ok_ex' htop
      cases htopEnd
      split at hpost
      · rename_i hc2
        simp only [Bool.and_eq_true] at hc2
        split at hpost
        · rename_i hc3
          simp only [Bool.and_eq_true] at hc3
          obtain ⟨mTy, hsynM, hsub⟩ := bind_ok_ex' hpost
          split at hsub
          · rename_i hsOk
            have hpc : (checkWfAdts p.adts && checkWfRefinesFull p.adts p.refines p.defs &&
                checkHooksInDefs p.adts p.defs && checkRefinesInDefs p.refines p.defs &&
                checkInputAllocsWith allowSkipped p.adts p.main && freeFrom 0 0 0 p.mainTy &&
                WfTy p.adts 0 [] [] p.mainTy && WfRefineTy p.refines p.defs 0 [] true p.mainTy) = true := by
              simp [hc1.1, hc2.1.1, hc2.1.2, hc2.2, hc3.1.1.1, hc3.1.1.2, hc3.1.2, hc3.2]
            simp only [hpc, ↓reduceIte]
            rw [hdefs]
            dsimp only [Bind.bind, Except.bind]
            rw [hsynM]
            dsimp only [Bind.bind, Except.bind]
            simp [hsOk]
          · cases hsub
        · cases hpost
      · cases hpost
    · cases hm0

private theorem VerifiedElisionProgram.toModules {p1 p2 : Program}
    (h : VerifiedElisionProgram p1 p2) :
    VerifiedElisionModules [] (progToModule p1) [] (progToModule p2) := by
  have hAdts : modulesAllAdts [] (progToModule p1) = p1.adts := by
    simp [modulesAllAdts, progToModule]
  have hRefs : modulesAllRefines [] (progToModule p1) = p1.refines := by
    simp [modulesAllRefines, progToModule]
  have hCan : modulesCanonDefs [] (progToModule p1) = eraseDefs p1.defs := by
    simp [modulesCanonDefs, collectModulesEnv, appendModuleEnv, progToModule]
  refine ⟨⟨[], p1.defs, .nil, ?_⟩⟩
  refine ⟨rfl, rfl, rfl, h.adts_eq, h.refines_eq, ?_, ?_⟩
  · rw [hAdts, hRefs, hCan]
    exact .funGroup (by simpa using h.defs_upg) .nil
  · rw [hAdts, hRefs, hCan]
    dsimp only [progToModule]
    rw [h.mainTy_eq]
    exact .some h.main_upg

abbrev ProgramValuesRelated
    (p1 : Program) (σ1 : DynStore) (v1 : DynExpr) (σ2 : DynStore) (v2 : DynExpr) : Prop :=
  isDynVal v1 = true ∧
  isDynVal v2 = true ∧
  (∀ isRepr : Bool, fmtVal p1.adts σ1 isRepr v1 = fmtVal p1.adts σ2 isRepr v2) ∧
  ∀ k : Nat,
    ∃ w : World k,
      StoreSat k w σ1 σ2 ∧
      ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
      interpSlice p1.adts p1.refines k [] [] [] [] [] p1.mainTy w v1 v2

abbrev ProgramEvalEquiv (p1 p2 : Program) : Prop :=
  (∀ fuel : Nat, evalDynProgram fuel p1 ≠ .stuck) ∧
  (∀ fuel : Nat, evalDynProgram fuel p2 ≠ .stuck) ∧
  (∀ (fuel : Nat) (err : DynErr),
    evalDynProgram fuel p1 = .dynErr err →
    evalDynProgram fuel p2 = .dynErr err) ∧
  (∀ (fuel : Nat) (σ1 : DynStore) (v1 : DynExpr),
    evalDynProgram fuel p1 = .val σ1 v1 →
    ∃ (σ2 : DynStore) (v2 : DynExpr),
      evalDynProgram fuel p2 = .val σ2 v2 ∧
      ProgramValuesRelated p1 σ1 v1 σ2 v2) ∧
  (∀ (fuel2 : Nat) (err : DynErr),
    evalDynProgram fuel2 p2 = .dynErr err →
    ∃ fuel1 : Nat, fuel2 ≤ fuel1 ∧ evalDynProgram fuel1 p1 = .dynErr err) ∧
  (∀ (fuel2 : Nat) (σ2 : DynStore) (v2 : DynExpr),
    evalDynProgram fuel2 p2 = .val σ2 v2 →
    ∃ (fuel1 : Nat) (σ1 : DynStore) (v1 : DynExpr),
      fuel2 ≤ fuel1 ∧
      evalDynProgram fuel1 p1 = .val σ1 v1 ∧
      ProgramValuesRelated p1 σ1 v1 σ2 v2)

theorem evalDynProgram_verifiedElision_equiv
    {p1 p2 : Program}
    (hchk : checkProgram p1 = .ok ())
    (hupg : VerifiedElisionProgram p1 p2) :
    checkElidedProgram p2 = .ok () ∧
    ProgramEvalEquiv p1 p2 := by
  have hdChk : checkModules [] (progToModule p1) = .ok () :=
    (checkProgramWith_iff_checkModulesWith false p1).mp hchk
  have hdEq := evalDynModules_verifiedElision_equiv hdChk hupg.toModules
  have hEv1 : ∀ f, evalDynModules f [] (progToModule p1) = evalDynProgram f p1 := fun _ => rfl
  have hEv2 : ∀ f, evalDynModules f [] (progToModule p2) = evalDynProgram f p2 := fun _ => rfl
  have hAdts : modulesAllAdts [] (progToModule p1) = p1.adts := by simp [modulesAllAdts, progToModule]
  have hRefs : modulesAllRefines [] (progToModule p1) = p1.refines := by simp [modulesAllRefines, progToModule]
  refine ⟨(checkProgramWith_iff_checkModulesWith true p2).mpr hdEq.1,
    by simpa only [hEv1] using hdEq.2.1,
    by simpa only [hEv2] using hdEq.2.2.1,
    by simpa only [hEv1, hEv2] using hdEq.2.2.2.1,
    ?_,
    by simpa only [hEv1, hEv2] using hdEq.2.2.2.2.2.1,
    ?_⟩
  · intro fuel σ1 v1 hev1
    obtain ⟨σ2, v2, hev2, hv1, hv2, hfmt, hk⟩ := hdEq.2.2.2.2.1 fuel σ1 v1 hev1
    rw [hEv2] at hev2
    simp only [hAdts, hRefs] at hfmt hk
    exact ⟨σ2, v2, hev2, hv1, hv2, hfmt, hk⟩
  · intro fuel2 σ2 v2 hev2
    obtain ⟨fuel1, σ1, v1, hle, hev1, hv1, hv2, hfmt, hk⟩ := hdEq.2.2.2.2.2.2 fuel2 σ2 v2 hev2
    rw [hEv1] at hev1
    simp only [hAdts, hRefs] at hfmt hk
    exact ⟨fuel1, σ1, v1, hle, hev1, hv1, hv2, hfmt, hk⟩

theorem evalDynProgram_type_sound
    {p : Program}
    (hchk : checkProgram p = .ok ()) :
    (∀ fuel : Nat, evalDynProgram fuel p ≠ .stuck) ∧
    (∀ (fuel : Nat) (σ : DynStore) (v : DynExpr),
      evalDynProgram fuel p = .val σ v →
      isDynVal v = true ∧
      ∀ k : Nat,
        ∃ w : World k,
          StoreSat k w σ σ ∧
          interpSlice p.adts p.refines k [] [] [] [] [] p.mainTy w v v ∧
          (∀ (rId : Nat) (args : List (Variance × Ty)) (valArgs : List ValIndex) (unfolded : Ty),
            p.mainTy = .refine rId args valArgs unfolded →
            interpSlice p.adts p.refines k [] [] [] [] [] unfolded w v v ∧
            RefineSide1Holds p.adts p.refines rId valArgs [] [] (wBase w).defs1 v)) := by
  have hdChk : checkModules [] (progToModule p) = .ok () :=
    (checkProgramWith_iff_checkModulesWith false p).mp hchk
  have hs := evalDynModules_type_sound hdChk
  have hAdts : modulesAllAdts [] (progToModule p) = p.adts := by simp [modulesAllAdts, progToModule]
  have hRefs : modulesAllRefines [] (progToModule p) = p.refines := by simp [modulesAllRefines, progToModule]
  refine ⟨hs.1, ?_⟩
  intro fuel σ v hev
  obtain ⟨hv, hk⟩ := hs.2 fuel σ v hev
  refine ⟨hv, fun k => ?_⟩
  obtain ⟨w, hsat, hmain, href⟩ := hk k
  rw [hAdts, hRefs] at hmain href
  dsimp only [progToModule] at hmain href
  refine ⟨w, hsat, hmain, ?_⟩
  intro rId args valArgs unfolded hmTy
  exact href p.main rId args valArgs unfolded (by rw [hmTy])

end StaticPyretVerify
