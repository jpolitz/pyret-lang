import StaticPyretVerify.LogicalRel

namespace StaticPyretVerify

open StaticPyret

mutual
def wfRecDistinct : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfRecDistinctList ps && wfRecDistinct r
  | .meth s fn => wfRecDistinct s && wfRecDistinct fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b => wfRecDistinct b
  | .tuple ts => wfRecDistinctList ts
  | .record fs => distinctStrings (fs.map Prod.fst) && wfRecDistinctFields fs
  | .openRec s | .table s | .row s => wfRecDistinctSchema s
  | .data _ args => wfRecDistinctVars args
  | .refine _ args _ u => wfRecDistinctVars args && wfRecDistinct u
  | .union a b => wfRecDistinct a && wfRecDistinct b

def wfRecDistinctRowTail : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfRecDistinct t

def wfRecDistinctSchema : Schema → Bool
  | .mk es tl _ => wfRecDistinctKeyFields es && wfRecDistinctRowTail tl

def wfRecDistinctKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfRecDistinct t && wfRecDistinctKeyFields rest

def wfRecDistinctList : List Ty → Bool
  | [] => true
  | t :: ts => wfRecDistinct t && wfRecDistinctList ts

def wfRecDistinctFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfRecDistinct t && wfRecDistinctFields rest

def wfRecDistinctVars : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfRecDistinct t && wfRecDistinctVars rest
end

def isWfArrowParamValIdx (ar : List Nat) : ValIndex → Bool
  | .param ad p =>
    match ar[ad]? with
    | some m => p < m
    | none => false
  | _ => true

mutual
def wfArrowParams (ar : List Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfArrowParamsList (ps.length :: ar) ps && wfArrowParams (ps.length :: ar) r
  | .meth s fn => wfArrowParams ar s && wfArrowParams ar fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .ref b | .rawArray b => wfArrowParams ar b
  | .mu b => wfArrowParams [] b
  | .tuple ts => wfArrowParamsList ar ts
  | .record fs => wfArrowParamsFields ar fs
  | .openRec s | .table s | .row s => wfArrowParamsSchema ar s
  | .data _ args => wfArrowParamsVars ar args
  | .refine _ args vas u =>
    vas.all (isWfArrowParamValIdx ar) && wfArrowParamsVars ar args && wfArrowParams ar u
  | .union a b => wfArrowParams ar a && wfArrowParams ar b

def wfArrowParamsRowTail (ar : List Nat) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfArrowParams ar t

def wfArrowParamsSchema (ar : List Nat) : Schema → Bool
  | .mk es tl _ => wfArrowParamsKeyFields ar es && wfArrowParamsRowTail ar tl

def wfArrowParamsKeyFields (ar : List Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfArrowParams ar t && wfArrowParamsKeyFields ar rest

def wfArrowParamsList (ar : List Nat) : List Ty → Bool
  | [] => true
  | t :: ts => wfArrowParams ar t && wfArrowParamsList ar ts

def wfArrowParamsFields (ar : List Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfArrowParams ar t && wfArrowParamsFields ar rest

def wfArrowParamsVars (ar : List Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfArrowParams ar t && wfArrowParamsVars ar rest
end

def WfSemPreTy (Δ : Adts) (ar : List Nat) (t : Ty) : Bool :=
  WfExtraTy Δ t && wfRecDistinct t && wfArrowParams ar t

def WfSemPreSchema (Δ : Adts) (ar : List Nat) (s : Schema) : Bool :=
  WfExtraSchema Δ s && wfRecDistinctSchema s && wfArrowParamsSchema ar s

def WfSemPreKeyFields (Δ : Adts) (ar : List Nat) (es : List (ColKey × Ty)) : Bool :=
  WfExtraKeyFields Δ es && wfRecDistinctKeyFields es && wfArrowParamsKeyFields ar es

def WfSemPreList (Δ : Adts) (ar : List Nat) (ts : List Ty) : Bool :=
  WfExtraList Δ ts && wfRecDistinctList ts && wfArrowParamsList ar ts

def WfSemPreFields (Δ : Adts) (ar : List Nat) (fs : List (PString × Ty)) : Bool :=
  WfExtraFields Δ fs && wfRecDistinctFields fs && wfArrowParamsFields ar fs

def WfSemPreVars (Δ : Adts) (ar : List Nat) (vs : List (Variance × Ty)) : Bool :=
  WfExtraVars Δ vs && wfRecDistinctVars vs && wfArrowParamsVars ar vs

def WfSemTy (Δ : Adts) (ar : List Nat) (t : Ty) : Bool :=
  WfSemPreTy Δ ar t && wfMuValClosed t

def WfSemSchema (Δ : Adts) (ar : List Nat) (s : Schema) : Bool :=
  WfSemPreSchema Δ ar s && wfMuValClosedSchema s

def WfSemKeyFields (Δ : Adts) (ar : List Nat) (es : List (ColKey × Ty)) : Bool :=
  WfSemPreKeyFields Δ ar es && wfMuValClosedKeyFields es

def WfSemList (Δ : Adts) (ar : List Nat) (ts : List Ty) : Bool :=
  WfSemPreList Δ ar ts && wfMuValClosedList ts

def WfSemFields (Δ : Adts) (ar : List Nat) (fs : List (PString × Ty)) : Bool :=
  WfSemPreFields Δ ar fs && wfMuValClosedFields fs

def WfSemVars (Δ : Adts) (ar : List Nat) (vs : List (Variance × Ty)) : Bool :=
  WfSemPreVars Δ ar vs && wfMuValClosedVars vs

theorem wfSemList_cons (Δ : Adts) (ar : List Nat) (t : Ty) (ts : List Ty) :
    WfSemList Δ ar (t :: ts) = (WfSemTy Δ ar t && WfSemList Δ ar ts) := by
  simp only [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
    wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, WfSemTy, WfSemPreTy, WfExtraTy]
  cases wfDataArities Δ t <;> cases wfDataAritiesList Δ ts <;>
  cases wfMuClosed t <;> cases wfMuClosedList ts <;>
  cases wfRecDistinct t <;> cases wfRecDistinctList ts <;>
  cases wfArrowParams ar t <;> cases wfArrowParamsList ar ts <;>
  cases wfMuValClosed t <;> cases wfMuValClosedList ts <;> rfl

theorem wfSemFields_cons (Δ : Adts) (ar : List Nat) (k : PString) (t : Ty) (fs : List (PString × Ty)) :
    WfSemFields Δ ar ((k, t) :: fs) = (WfSemTy Δ ar t && WfSemFields Δ ar fs) := by
  simp only [WfSemFields, WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields,
    wfRecDistinctFields, wfArrowParamsFields, wfMuValClosedFields, WfSemTy, WfSemPreTy, WfExtraTy]
  cases wfDataArities Δ t <;> cases wfDataAritiesFields Δ fs <;>
  cases wfMuClosed t <;> cases wfMuClosedFields fs <;>
  cases wfRecDistinct t <;> cases wfRecDistinctFields fs <;>
  cases wfArrowParams ar t <;> cases wfArrowParamsFields ar fs <;>
  cases wfMuValClosed t <;> cases wfMuValClosedFields fs <;> rfl

theorem wfSemKeyFields_cons (Δ : Adts) (ar : List Nat) (ck : ColKey) (t : Ty) (es : List (ColKey × Ty)) :
    WfSemKeyFields Δ ar ((ck, t) :: es) = (WfSemTy Δ ar t && WfSemKeyFields Δ ar es) := by
  simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields,
    wfRecDistinctKeyFields, wfArrowParamsKeyFields, wfMuValClosedKeyFields, WfSemTy, WfSemPreTy, WfExtraTy]
  cases wfDataArities Δ t <;> cases wfDataAritiesKeyFields Δ es <;>
  cases wfMuClosed t <;> cases wfMuClosedKeyFields es <;>
  cases wfRecDistinct t <;> cases wfRecDistinctKeyFields es <;>
  cases wfArrowParams ar t <;> cases wfArrowParamsKeyFields ar es <;>
  cases wfMuValClosed t <;> cases wfMuValClosedKeyFields es <;> rfl

theorem wfSemVars_cons (Δ : Adts) (ar : List Nat) (v : Variance) (t : Ty) (vs : List (Variance × Ty)) :
    WfSemVars Δ ar ((v, t) :: vs) = (WfSemTy Δ ar t && WfSemVars Δ ar vs) := by
  simp only [WfSemVars, WfSemPreVars, WfExtraVars, wfDataAritiesVars, wfMuClosedVars,
    wfRecDistinctVars, wfArrowParamsVars, wfMuValClosedVars, WfSemTy, WfSemPreTy, WfExtraTy]
  cases wfDataArities Δ t <;> cases wfDataAritiesVars Δ vs <;>
  cases wfMuClosed t <;> cases wfMuClosedVars vs <;>
  cases wfRecDistinct t <;> cases wfRecDistinctVars vs <;>
  cases wfArrowParams ar t <;> cases wfArrowParamsVars ar vs <;>
  cases wfMuValClosed t <;> cases wfMuValClosedVars vs <;> rfl

mutual
theorem wfTy_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → wfRecDistinct t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .singStr _, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .tvar _, _ => rfl
  | _, _, _, .arrow ps r, h => by
    simp [WfTy] at h
    simp [wfRecDistinct, wfTyList_to_wfRecDistinct (ts := ps) h.1, wfTy_to_wfRecDistinct (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfTy] at h
    simp [wfRecDistinct, wfTy_to_wfRecDistinct (t := s) h.1.1, wfTy_to_wfRecDistinct (t := fn) h.1.2]
  | _, _, _, .forall_ b, h => by simp [WfTy] at h; exact wfTy_to_wfRecDistinct (t := b) h
  | _, _, _, .forallKey _ b, h | _, _, _, .forallRow _ b, h => by
    simp [WfTy] at h; exact wfTy_to_wfRecDistinct (t := b) h.2
  | _, _, _, .mu b, h | _, _, _, .ref b, h | _, _, _, .rawArray b, h => by
    simp [WfTy] at h; exact wfTy_to_wfRecDistinct (t := b) h.1
  | _, _, _, .tuple ts, h => by simp [WfTy] at h; exact wfTyList_to_wfRecDistinct (ts := ts) h
  | _, _, _, .record fs, h => by
    simp [WfTy] at h
    simp [wfRecDistinct, h.1, wfTyFields_to_wfRecDistinct (fs := fs) h.2]
  | _, _, _, .openRec s, h => by simp [WfTy] at h; exact wfSchema_to_wfRecDistinct (s := s) h.1.1
  | _, _, _, .table s, h => by simp [WfTy] at h; exact wfSchema_to_wfRecDistinct (s := s) h
  | _, _, _, .row s, h => by simp [WfTy] at h; exact wfSchema_to_wfRecDistinct (s := s) h.1
  | _, _, _, .data _ args, h => by simp [WfTy] at h; exact wfTyVars_to_wfRecDistinct (vs := args) h.2
  | _, _, _, .refine _ args _ u, h => by
    simp [WfTy] at h
    simp [wfRecDistinct, wfTyVars_to_wfRecDistinct (vs := args) h.1, wfTy_to_wfRecDistinct (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfTy] at h
    simp [wfRecDistinct, wfTy_to_wfRecDistinct (t := a) h.1, wfTy_to_wfRecDistinct (t := b) h.2]
termination_by _ _ _ t _ => sizeOf t

theorem wfSchema_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → wfRecDistinctSchema s = true
  | _, _, _, .mk es .closed _, h => by
    simp [WfSchema] at h
    simp [wfRecDistinctSchema, wfRecDistinctRowTail, wfKeyFields_to_wfRecDistinct (es := es) h.2]
  | _, _, _, .mk es (.rvar _) _, h => by
    simp [WfSchema] at h
    simp [wfRecDistinctSchema, wfRecDistinctRowTail, wfKeyFields_to_wfRecDistinct (es := es) h.1.2]
  | _, _, _, .mk es (.slush ut) _, h => by
    simp [WfSchema] at h
    simp [wfRecDistinctSchema, wfRecDistinctRowTail,
      wfKeyFields_to_wfRecDistinct (es := es) h.1.2,
      wfTy_to_wfRecDistinct (t := ut) h.2.1.2]
termination_by _ _ _ s _ => sizeOf s

theorem wfKeyFields_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → wfRecDistinctKeyFields es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfKeyFields] at h
    simp [wfRecDistinctKeyFields, wfTy_to_wfRecDistinct (t := t) h.1.2,
      wfKeyFields_to_wfRecDistinct (es := rest) h.2]
termination_by _ _ _ es _ => sizeOf es

theorem wfTyList_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true → wfRecDistinctList ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfTyList] at h
    simp [wfRecDistinctList, wfTy_to_wfRecDistinct (t := t) h.1, wfTyList_to_wfRecDistinct (ts := ts) h.2]
termination_by _ _ _ ts _ => sizeOf ts

theorem wfTyFields_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true → wfRecDistinctFields fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyFields] at h
    simp [wfRecDistinctFields, wfTy_to_wfRecDistinct (t := t) h.1, wfTyFields_to_wfRecDistinct (fs := rest) h.2]
termination_by _ _ _ fs _ => sizeOf fs

theorem wfTyVars_to_wfRecDistinct {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true → wfRecDistinctVars vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyVars] at h
    simp [wfRecDistinctVars, wfTy_to_wfRecDistinct (t := t) h.1, wfTyVars_to_wfRecDistinct (vs := rest) h.2]
termination_by _ _ _ vs _ => sizeOf vs
end

private theorem wfRefineValIndex_to_closedMu {D : Defs} {ar : List Nat} {vi : ValIndex}
    (h : WfRefineValIndex D 0 ar false vi = true) : isClosedMuValIdx ar vi = true := by
  cases vi with
  | global _ b => cases b <;> simp [WfRefineValIndex, isClosedMuValIdx] at h ⊢
  | «local» _ => simp [WfRefineValIndex] at h
  | param _ _ => exact h
  | unres => simp [WfRefineValIndex] at h

private theorem wfRefineValIndex_to_arrowParam {D : Defs} {vd : Nat} {ar : List Nat} {au : Bool} {vi : ValIndex}
    (h : WfRefineValIndex D vd ar au vi = true) : isWfArrowParamValIdx ar vi = true := by
  cases vi with
  | param _ _ => exact h
  | _ => rfl

mutual
theorem wfTy_wfRefineTy_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true →
      WfRefineTy R D 0 ar false t = true →
      wfClosedMuBody ar t = true
  | _, _, _, _, .num, _, _ | _, _, _, _, .str, _, _ | _, _, _, _, .singStr _, _, _
  | _, _, _, _, .bool, _, _ | _, _, _, _, .nothing, _, _ | _, _, _, _, .top, _, _
  | _, _, _, _, .bot, _, _ | _, _, _, _, .tvar _, _, _ => rfl
  | _, _, _, _, .arrow ps r, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfClosedMuBody,
      wfTyList_wfRefineTyList_to_wfClosedMuBody (ts := ps) hw.1 hr.1,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := r) hw.2 hr.2]
  | _, _, _, _, .meth s fn, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfClosedMuBody,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := s) hw.1.1 hr.1,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := fn) hw.1.2 hr.2]
  | _, _, _, _, .forall_ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfClosedMuBody (t := b) hw hr
  | _, _, _, _, .forallKey _ b, hw, hr | _, _, _, _, .forallRow _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfClosedMuBody (t := b) hw.2 hr
  | _, _, _, _, .mu b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfClosedMuBody (ar := []) (t := b) hw.1 hr
  | _, _, _, _, .tuple ts, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyList_wfRefineTyList_to_wfClosedMuBody (ts := ts) hw hr
  | _, _, _, _, .record fs, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyFields_wfRefineTyFields_to_wfClosedMuBody (fs := fs) hw.2 hr
  | _, _, _, _, .openRec s, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw
    simp [WfRefineTy] at hr
    simp [wfClosedMuBody, hw.1.2, hw.2, wfSchema_wfRefineSchema_to_wfClosedMuBody (s := s) hw.1.1 hr]
  | _, _, _, _, .table s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfSchema_wfRefineSchema_to_wfClosedMuBody (s := s) hw hr
  | _, _, _, _, .row s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfSchema_wfRefineSchema_to_wfClosedMuBody (s := s) hw.1 hr
  | _, _, _, _, .ref b, hw, hr | _, _, _, _, .rawArray b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfClosedMuBody (t := b) hw.1 hr
  | _, _, _, _, .data _ args, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyVars_wfRefineTyVars_to_wfClosedMuBody (vs := args) hw.2 hr
  | _, _, _, ar, .refine rId args vas u, hw, hr => by
    simp [WfTy] at hw
    simp only [WfRefineTy, Bool.and_eq_true] at hr
    have hvas : vas.all (isClosedMuValIdx ar) = true := by
      cases hR : R[rId]? with
      | none => simp [hR] at hr
      | some rd =>
        have h0 := hr.1.1; simp only [hR, Bool.and_eq_true] at h0
        exact List.all_eq_true.mpr (fun vi hvi =>
          wfRefineValIndex_to_closedMu (List.all_eq_true.mp h0.1.2 vi hvi))
    simp [wfClosedMuBody, hvas,
      wfTyVars_wfRefineTyVars_to_wfClosedMuBody (vs := args) hw.1 hr.1.2,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := u) hw.2 hr.2]
  | _, _, _, _, .union a b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfClosedMuBody,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := a) hw.1 hr.1,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := b) hw.2 hr.2]
termination_by _ _ _ _ t _ _ => sizeOf t

theorem wfSchema_wfRefineSchema_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true →
      WfRefineSchema R D 0 ar false s = true →
      wfClosedMuBodySchema ar s = true
  | _, _, _, _, .mk es tl _, hw, hr => by
    simp [WfRefineSchema] at hr
    cases tl with
    | closed =>
      simp [WfSchema] at hw
      simp [wfClosedMuBodySchema, wfClosedMuBodyRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfClosedMuBody (es := es) hw.2 hr.1]
    | rvar _ =>
      simp [WfSchema] at hw
      simp [wfClosedMuBodySchema, wfClosedMuBodyRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfClosedMuBody (es := es) hw.1.2 hr.1]
    | slush ut =>
      simp [WfSchema] at hw
      simp [WfRefineRowTail] at hr
      simp [wfClosedMuBodySchema, wfClosedMuBodyRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfClosedMuBody (es := es) hw.1.2 hr.1,
        wfTy_wfRefineTy_to_wfClosedMuBody (t := ut) hw.2.1.2 hr.2]
termination_by _ _ _ _ s _ _ => sizeOf s

theorem wfKeyFields_wfRefineKeyFields_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true →
      WfRefineKeyFields R D 0 ar false es = true →
      wfClosedMuBodyKeyFields ar es = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfKeyFields] at hw; simp [WfRefineKeyFields] at hr
    simp [wfClosedMuBodyKeyFields,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := t) hw.1.2 hr.1,
      wfKeyFields_wfRefineKeyFields_to_wfClosedMuBody (es := rest) hw.2 hr.2]
termination_by _ _ _ _ es _ _ => sizeOf es

theorem wfTyList_wfRefineTyList_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true →
      WfRefineTyList R D 0 ar false ts = true →
      wfClosedMuBodyList ar ts = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, t :: ts, hw, hr => by
    simp [WfTyList] at hw; simp [WfRefineTyList] at hr
    simp [wfClosedMuBodyList,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := t) hw.1 hr.1,
      wfTyList_wfRefineTyList_to_wfClosedMuBody (ts := ts) hw.2 hr.2]
termination_by _ _ _ _ ts _ _ => sizeOf ts

theorem wfTyFields_wfRefineTyFields_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true →
      WfRefineTyFields R D 0 ar false fs = true →
      wfClosedMuBodyFields ar fs = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyFields] at hw; simp [WfRefineTyFields] at hr
    simp [wfClosedMuBodyFields,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := t) hw.1 hr.1,
      wfTyFields_wfRefineTyFields_to_wfClosedMuBody (fs := rest) hw.2 hr.2]
termination_by _ _ _ _ fs _ _ => sizeOf fs

theorem wfTyVars_wfRefineTyVars_to_wfClosedMuBody {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true →
      WfRefineTyVars R D 0 ar false vs = true →
      wfClosedMuBodyVars ar vs = true
  | _, _, _, _, [], _, _ => rfl
  | _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyVars] at hw; simp [WfRefineTyVars] at hr
    simp [wfClosedMuBodyVars,
      wfTy_wfRefineTy_to_wfClosedMuBody (t := t) hw.1 hr.1,
      wfTyVars_wfRefineTyVars_to_wfClosedMuBody (vs := rest) hw.2 hr.2]
termination_by _ _ _ _ vs _ _ => sizeOf vs
end

mutual
theorem wfTy_wfRefineTy_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true →
      WfRefineTy R D vd ar au t = true →
      wfMuValClosed t = true
  | _, _, _, _, _, _, .num, _, _ | _, _, _, _, _, _, .str, _, _ | _, _, _, _, _, _, .singStr _, _, _
  | _, _, _, _, _, _, .bool, _, _ | _, _, _, _, _, _, .nothing, _, _ | _, _, _, _, _, _, .top, _, _
  | _, _, _, _, _, _, .bot, _, _ | _, _, _, _, _, _, .tvar _, _, _ => rfl
  | _, _, _, _, _, _, .arrow ps r, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfMuValClosed,
      wfTyList_wfRefineTyList_to_wfMuValClosed (ts := ps) hw.1 hr.1,
      wfTy_wfRefineTy_to_wfMuValClosed (t := r) hw.2 hr.2]
  | _, _, _, _, _, _, .meth s fn, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfMuValClosed,
      wfTy_wfRefineTy_to_wfMuValClosed (t := s) hw.1.1 hr.1,
      wfTy_wfRefineTy_to_wfMuValClosed (t := fn) hw.1.2 hr.2]
  | _, _, _, _, _, _, .forall_ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfMuValClosed (t := b) hw hr
  | _, _, _, _, _, _, .forallKey _ b, hw, hr | _, _, _, _, _, _, .forallRow _ b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfMuValClosed (t := b) hw.2 hr
  | _, _, _, _, _, _, .mu b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfClosedMuBody (ar := []) (t := b) hw.1 hr
  | _, _, _, _, _, _, .tuple ts, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyList_wfRefineTyList_to_wfMuValClosed (ts := ts) hw hr
  | _, _, _, _, _, _, .record fs, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyFields_wfRefineTyFields_to_wfMuValClosed (fs := fs) hw.2 hr
  | _, _, _, _, _, _, .openRec s, hw, hr => by
    simp only [WfTy, Bool.and_eq_true] at hw
    simp [WfRefineTy] at hr
    simp [wfMuValClosed, hw.1.2, hw.2, wfSchema_wfRefineSchema_to_wfMuValClosed (s := s) hw.1.1 hr]
  | _, _, _, _, _, _, .table s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfSchema_wfRefineSchema_to_wfMuValClosed (s := s) hw hr
  | _, _, _, _, _, _, .row s, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfSchema_wfRefineSchema_to_wfMuValClosed (s := s) hw.1 hr
  | _, _, _, _, _, _, .ref b, hw, hr | _, _, _, _, _, _, .rawArray b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTy_wfRefineTy_to_wfMuValClosed (t := b) hw.1 hr
  | _, _, _, _, _, _, .data _ args, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    exact wfTyVars_wfRefineTyVars_to_wfMuValClosed (vs := args) hw.2 hr
  | _, _, _, _, _, _, .refine _ args _ u, hw, hr => by
    simp [WfTy] at hw; simp only [WfRefineTy, Bool.and_eq_true] at hr
    simp [wfMuValClosed,
      wfTyVars_wfRefineTyVars_to_wfMuValClosed (vs := args) hw.1 hr.1.2,
      wfTy_wfRefineTy_to_wfMuValClosed (t := u) hw.2 hr.2]
  | _, _, _, _, _, _, .union a b, hw, hr => by
    simp [WfTy] at hw; simp [WfRefineTy] at hr
    simp [wfMuValClosed,
      wfTy_wfRefineTy_to_wfMuValClosed (t := a) hw.1 hr.1,
      wfTy_wfRefineTy_to_wfMuValClosed (t := b) hw.2 hr.2]
termination_by _ _ _ _ _ _ t _ _ => sizeOf t

theorem wfSchema_wfRefineSchema_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true →
      WfRefineSchema R D vd ar au s = true →
      wfMuValClosedSchema s = true
  | _, _, _, _, _, _, .mk es tl _, hw, hr => by
    simp [WfRefineSchema] at hr
    cases tl with
    | closed =>
      simp [WfSchema] at hw
      simp [wfMuValClosedSchema, wfMuValClosedRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfMuValClosed (es := es) hw.2 hr.1]
    | rvar _ =>
      simp [WfSchema] at hw
      simp [wfMuValClosedSchema, wfMuValClosedRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfMuValClosed (es := es) hw.1.2 hr.1]
    | slush ut =>
      simp [WfSchema] at hw; simp [WfRefineRowTail] at hr
      simp [wfMuValClosedSchema, wfMuValClosedRowTail,
        wfKeyFields_wfRefineKeyFields_to_wfMuValClosed (es := es) hw.1.2 hr.1,
        wfTy_wfRefineTy_to_wfMuValClosed (t := ut) hw.2.1.2 hr.2]
termination_by _ _ _ _ _ _ s _ _ => sizeOf s

theorem wfKeyFields_wfRefineKeyFields_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true →
      WfRefineKeyFields R D vd ar au es = true →
      wfMuValClosedKeyFields es = true
  | _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfKeyFields] at hw; simp [WfRefineKeyFields] at hr
    simp [wfMuValClosedKeyFields,
      wfTy_wfRefineTy_to_wfMuValClosed (t := t) hw.1.2 hr.1,
      wfKeyFields_wfRefineKeyFields_to_wfMuValClosed (es := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ es _ _ => sizeOf es

theorem wfTyList_wfRefineTyList_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true →
      WfRefineTyList R D vd ar au ts = true →
      wfMuValClosedList ts = true
  | _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, t :: ts, hw, hr => by
    simp [WfTyList] at hw; simp [WfRefineTyList] at hr
    simp [wfMuValClosedList,
      wfTy_wfRefineTy_to_wfMuValClosed (t := t) hw.1 hr.1,
      wfTyList_wfRefineTyList_to_wfMuValClosed (ts := ts) hw.2 hr.2]
termination_by _ _ _ _ _ _ ts _ _ => sizeOf ts

theorem wfTyFields_wfRefineTyFields_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true →
      WfRefineTyFields R D vd ar au fs = true →
      wfMuValClosedFields fs = true
  | _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyFields] at hw; simp [WfRefineTyFields] at hr
    simp [wfMuValClosedFields,
      wfTy_wfRefineTy_to_wfMuValClosed (t := t) hw.1 hr.1,
      wfTyFields_wfRefineTyFields_to_wfMuValClosed (fs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ fs _ _ => sizeOf fs

theorem wfTyVars_wfRefineTyVars_to_wfMuValClosed {Δ : Adts} {R : Refines} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true →
      WfRefineTyVars R D vd ar au vs = true →
      wfMuValClosedVars vs = true
  | _, _, _, _, _, _, [], _, _ => rfl
  | _, _, _, _, _, _, (_, t) :: rest, hw, hr => by
    simp [WfTyVars] at hw; simp [WfRefineTyVars] at hr
    simp [wfMuValClosedVars,
      wfTy_wfRefineTy_to_wfMuValClosed (t := t) hw.1 hr.1,
      wfTyVars_wfRefineTyVars_to_wfMuValClosed (vs := rest) hw.2 hr.2]
termination_by _ _ _ _ _ _ vs _ _ => sizeOf vs
end

mutual
theorem wfRefineTy_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty},
      WfRefineTy R D vd ar au t = true → wfArrowParams ar t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .singStr _, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .tvar _, _ => rfl
  | _, _, _, .arrow ps r, h => by
    simp [WfRefineTy] at h
    simp [wfArrowParams, wfRefineTyList_to_wfArrowParams (ts := ps) h.1, wfRefineTy_to_wfArrowParams (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfRefineTy] at h
    simp [wfArrowParams, wfRefineTy_to_wfArrowParams (t := s) h.1, wfRefineTy_to_wfArrowParams (t := fn) h.2]
  | _, _, _, .forall_ b, h | _, _, _, .forallKey _ b, h | _, _, _, .forallRow _ b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_to_wfArrowParams (t := b) h
  | _, _, _, .mu b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_to_wfArrowParams (ar := []) (t := b) h
  | _, _, _, .tuple ts, h => by
    simp [WfRefineTy] at h; exact wfRefineTyList_to_wfArrowParams (ts := ts) h
  | _, _, _, .record fs, h => by
    simp [WfRefineTy] at h; exact wfRefineTyFields_to_wfArrowParams (fs := fs) h
  | _, _, _, .openRec s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_to_wfArrowParams (au := false) (s := s) h
  | _, _, _, .table s, h | _, _, _, .row s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_to_wfArrowParams (s := s) h
  | _, _, _, .ref b, h | _, _, _, .rawArray b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_to_wfArrowParams (au := false) (t := b) h
  | _, _, _, .data _ args, h => by
    simp [WfRefineTy] at h; exact wfRefineTyVars_to_wfArrowParams (vs := args) h
  | _, ar, _, .refine rId args vas u, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h
    have hvas : vas.all (isWfArrowParamValIdx ar) = true := by
      cases hR : R[rId]? with
      | none => simp [hR] at h
      | some rd =>
        have h0 := h.1.1; simp only [hR, Bool.and_eq_true] at h0
        exact List.all_eq_true.mpr (fun vi hvi =>
          wfRefineValIndex_to_arrowParam (List.all_eq_true.mp h0.1.2 vi hvi))
    simp [wfArrowParams, hvas,
      wfRefineTyVars_to_wfArrowParams (vs := args) h.1.2,
      wfRefineTy_to_wfArrowParams (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfRefineTy] at h
    simp [wfArrowParams, wfRefineTy_to_wfArrowParams (t := a) h.1, wfRefineTy_to_wfArrowParams (t := b) h.2]
termination_by _ _ _ t _ => sizeOf t

theorem wfRefineSchema_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema},
      WfRefineSchema R D vd ar au s = true → wfArrowParamsSchema ar s = true
  | _, _, _, .mk es tl _, h => by
    simp [WfRefineSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [wfArrowParamsSchema, wfArrowParamsRowTail, wfRefineKeyFields_to_wfArrowParams (es := es) h.1]
    | slush ut =>
      simp [WfRefineRowTail] at h
      simp [wfArrowParamsSchema, wfArrowParamsRowTail,
        wfRefineKeyFields_to_wfArrowParams (es := es) h.1,
        wfRefineTy_to_wfArrowParams (t := ut) h.2]
termination_by _ _ _ s _ => sizeOf s

theorem wfRefineKeyFields_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfRefineKeyFields R D vd ar au es = true → wfArrowParamsKeyFields ar es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineKeyFields] at h
    simp [wfArrowParamsKeyFields, wfRefineTy_to_wfArrowParams (t := t) h.1,
      wfRefineKeyFields_to_wfArrowParams (es := rest) h.2]
termination_by _ _ _ es _ => sizeOf es

theorem wfRefineTyList_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty},
      WfRefineTyList R D vd ar au ts = true → wfArrowParamsList ar ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfRefineTyList] at h
    simp [wfArrowParamsList, wfRefineTy_to_wfArrowParams (t := t) h.1,
      wfRefineTyList_to_wfArrowParams (ts := ts) h.2]
termination_by _ _ _ ts _ => sizeOf ts

theorem wfRefineTyFields_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfRefineTyFields R D vd ar au fs = true → wfArrowParamsFields ar fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineTyFields] at h
    simp [wfArrowParamsFields, wfRefineTy_to_wfArrowParams (t := t) h.1,
      wfRefineTyFields_to_wfArrowParams (fs := rest) h.2]
termination_by _ _ _ fs _ => sizeOf fs

theorem wfRefineTyVars_to_wfArrowParams {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfRefineTyVars R D vd ar au vs = true → wfArrowParamsVars ar vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineTyVars] at h
    simp [wfArrowParamsVars, wfRefineTy_to_wfArrowParams (t := t) h.1,
      wfRefineTyVars_to_wfArrowParams (vs := rest) h.2]
termination_by _ _ _ vs _ => sizeOf vs
end

theorem wfTy_wfRefineTy_to_wfSemTy {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty}
    (hw : WfTy Δ tvars ΓK ΓR t = true) (hr : WfRefineTy R D vd ar au t = true) :
    WfSemTy Δ ar t = true := by
  simp [WfSemTy, WfSemPreTy, WfExtraTy, wfTy_wfDataArities hw, wfRefineTy_wfMuClosed hr,
    wfTy_to_wfRecDistinct hw, wfRefineTy_to_wfArrowParams hr, wfTy_wfRefineTy_to_wfMuValClosed hw hr]

theorem wfSchema_wfRefineSchema_to_wfSemSchema {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema}
    (hw : WfSchema Δ tvars ΓK ΓR s = true) (hr : WfRefineSchema R D vd ar au s = true) :
    WfSemSchema Δ ar s = true := by
  simp [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfSchema_wfDataArities hw, wfRefineSchema_wfMuClosed hr,
    wfSchema_to_wfRecDistinct hw, wfRefineSchema_to_wfArrowParams hr, wfSchema_wfRefineSchema_to_wfMuValClosed hw hr]

theorem wfTyList_wfRefineTyList_to_wfSemList {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty}
    (hw : WfTyList Δ tvars ΓK ΓR ts = true) (hr : WfRefineTyList R D vd ar au ts = true) :
    WfSemList Δ ar ts = true := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp [WfTyList] at hw; simp [WfRefineTyList] at hr
    have ht := wfTy_wfRefineTy_to_wfSemTy hw.1 hr.1
    have hrest := ih hw.2 hr.2
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, WfSemList, WfSemPreList, WfExtraList, Bool.and_eq_true] at ht hrest
    simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList, wfRecDistinctList,
      wfArrowParamsList, wfMuValClosedList, ht, hrest]

theorem wfSemTy_to_wfExtra {Δ : Adts} {ar : List Nat} {t : Ty} (h : WfSemTy Δ ar t = true) :
    WfExtraTy Δ t = true := by
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h
  exact h.1.1.1

theorem wfSemSchema_to_wfExtra {Δ : Adts} {ar : List Nat} {s : Schema} (h : WfSemSchema Δ ar s = true) :
    WfExtraSchema Δ s = true := by
  simp only [WfSemSchema, WfSemPreSchema, Bool.and_eq_true] at h
  exact h.1.1.1

theorem wfSemFields_to_wfExtra {Δ : Adts} {ar : List Nat} {fs : List (PString × Ty)}
    (h : WfSemFields Δ ar fs = true) : WfExtraFields Δ fs = true := by
  simp only [WfSemFields, WfSemPreFields, Bool.and_eq_true] at h
  exact h.1.1.1

theorem wfSemTy_to_wfSubTy {Δ : Adts} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {t : Ty}
    (hsep : SepTy ΓK ΓR t = true) (hsem : WfSemTy Δ ar t = true) :
    WfSubTy Δ ΓK ΓR t = true := by
  simp [WfSubTy, hsep, wfSemTy_to_wfExtra hsem]

theorem wfSemSchema_to_wfSubSchema {Δ : Adts} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {s : Schema}
    (hsep : SepSchema ΓK ΓR s = true) (hsem : WfSemSchema Δ ar s = true) :
    WfSubSchema Δ ΓK ΓR s = true := by
  simp [WfSubSchema, hsep, wfSemSchema_to_wfExtra hsem]

mutual
theorem wfClosedMuBody_noLocalValIdx :
    ∀ {ar : List Nat} {t : Ty}, wfClosedMuBody ar t = true → noLocalValIdx t = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [wfClosedMuBody] at h
    simp [noLocalValIdx, wfClosedMuBodyList_noLocalValIdx (ts := ps) h.1, wfClosedMuBody_noLocalValIdx (t := r) h.2]
  | _, .meth s fn, h => by
    simp [wfClosedMuBody] at h
    simp [noLocalValIdx, wfClosedMuBody_noLocalValIdx (t := s) h.1, wfClosedMuBody_noLocalValIdx (t := fn) h.2]
  | _, .forall_ b, h | _, .forallKey _ b, h | _, .forallRow _ b, h | _, .ref b, h | _, .rawArray b, h => by
    simp [wfClosedMuBody] at h; exact wfClosedMuBody_noLocalValIdx (t := b) h
  | _, .mu b, h => by
    simp [wfClosedMuBody] at h; exact wfClosedMuBody_noLocalValIdx (ar := []) (t := b) h
  | _, .tuple ts, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyList_noLocalValIdx (ts := ts) h
  | _, .record fs, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyFields_noLocalValIdx (fs := fs) h
  | _, .openRec s, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    exact wfClosedMuBodySchema_noLocalValIdx (s := s) h.2
  | _, .table s, h | _, .row s, h => by
    simp [wfClosedMuBody] at h; exact wfClosedMuBodySchema_noLocalValIdx (s := s) h
  | _, .data _ args, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyVars_noLocalValIdx (vs := args) h
  | _, .refine _ args vas u, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    have hnl : vas.all (fun | .local _ => false | _ => true) = true :=
      List.all_eq_true.mpr (fun vi hvi => by
        have hc := List.all_eq_true.mp h.1.1 vi hvi
        cases vi <;> simp [isClosedMuValIdx] at hc ⊢)
    simp only [noLocalValIdx, Bool.and_eq_true]
    exact ⟨⟨hnl, wfClosedMuBodyVars_noLocalValIdx (vs := args) h.1.2⟩,
      wfClosedMuBody_noLocalValIdx (t := u) h.2⟩
  | _, .union a b, h => by
    simp [wfClosedMuBody] at h
    simp [noLocalValIdx, wfClosedMuBody_noLocalValIdx (t := a) h.1, wfClosedMuBody_noLocalValIdx (t := b) h.2]
termination_by _ t _ => sizeOf t

theorem wfClosedMuBodySchema_noLocalValIdx :
    ∀ {ar : List Nat} {s : Schema}, wfClosedMuBodySchema ar s = true → noLocalValIdxSchema s = true
  | _, .mk es tl _, h => by
    simp [wfClosedMuBodySchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [noLocalValIdxSchema, noLocalValIdxRowTail, wfClosedMuBodyKeyFields_noLocalValIdx (es := es) h.1]
    | slush ut =>
      simp [wfClosedMuBodyRowTail] at h
      simp [noLocalValIdxSchema, noLocalValIdxRowTail,
        wfClosedMuBodyKeyFields_noLocalValIdx (es := es) h.1,
        wfClosedMuBody_noLocalValIdx (t := ut) h.2]
termination_by _ s _ => sizeOf s

theorem wfClosedMuBodyKeyFields_noLocalValIdx :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar es = true → noLocalValIdxKeyFields es = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyKeyFields] at h
    simp [noLocalValIdxKeyFields, wfClosedMuBody_noLocalValIdx (t := t) h.1,
      wfClosedMuBodyKeyFields_noLocalValIdx (es := rest) h.2]
termination_by _ es _ => sizeOf es

theorem wfClosedMuBodyList_noLocalValIdx :
    ∀ {ar : List Nat} {ts : List Ty}, wfClosedMuBodyList ar ts = true → noLocalValIdxList ts = true
  | _, [], _ => rfl
  | _, t :: ts, h => by
    simp [wfClosedMuBodyList] at h
    simp [noLocalValIdxList, wfClosedMuBody_noLocalValIdx (t := t) h.1, wfClosedMuBodyList_noLocalValIdx (ts := ts) h.2]
termination_by _ ts _ => sizeOf ts

theorem wfClosedMuBodyFields_noLocalValIdx :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfClosedMuBodyFields ar fs = true → noLocalValIdxFields fs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyFields] at h
    simp [noLocalValIdxFields, wfClosedMuBody_noLocalValIdx (t := t) h.1,
      wfClosedMuBodyFields_noLocalValIdx (fs := rest) h.2]
termination_by _ fs _ => sizeOf fs

theorem wfClosedMuBodyVars_noLocalValIdx :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfClosedMuBodyVars ar vs = true → noLocalValIdxVars vs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyVars] at h
    simp [noLocalValIdxVars, wfClosedMuBody_noLocalValIdx (t := t) h.1,
      wfClosedMuBodyVars_noLocalValIdx (vs := rest) h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfClosedMuBody_to_wfMuValClosed :
    ∀ {ar : List Nat} {t : Ty}, wfClosedMuBody ar t = true → wfMuValClosed t = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [wfClosedMuBody] at h
    simp [wfMuValClosed, wfClosedMuBodyList_to_wfMuValClosed (ts := ps) h.1,
      wfClosedMuBody_to_wfMuValClosed (t := r) h.2]
  | _, .meth s fn, h => by
    simp [wfClosedMuBody] at h
    simp [wfMuValClosed, wfClosedMuBody_to_wfMuValClosed (t := s) h.1,
      wfClosedMuBody_to_wfMuValClosed (t := fn) h.2]
  | _, .forall_ b, h | _, .forallKey _ b, h | _, .forallRow _ b, h | _, .ref b, h | _, .rawArray b, h => by
    simp [wfClosedMuBody] at h; exact wfClosedMuBody_to_wfMuValClosed (t := b) h
  | _, .mu _, h => h
  | _, .tuple ts, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyList_to_wfMuValClosed (ts := ts) h
  | _, .record fs, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyFields_to_wfMuValClosed (fs := fs) h
  | _, .openRec s, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [wfMuValClosed, h.1.1, h.1.2, wfClosedMuBodySchema_to_wfMuValClosed (s := s) h.2]
  | _, .table s, h | _, .row s, h => by
    simp [wfClosedMuBody] at h; exact wfClosedMuBodySchema_to_wfMuValClosed (s := s) h
  | _, .data _ args, h => by simp [wfClosedMuBody] at h; exact wfClosedMuBodyVars_to_wfMuValClosed (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [wfMuValClosed, wfClosedMuBodyVars_to_wfMuValClosed (vs := args) h.1.2,
      wfClosedMuBody_to_wfMuValClosed (t := u) h.2]
  | _, .union a b, h => by
    simp [wfClosedMuBody] at h
    simp [wfMuValClosed, wfClosedMuBody_to_wfMuValClosed (t := a) h.1,
      wfClosedMuBody_to_wfMuValClosed (t := b) h.2]
termination_by _ t _ => sizeOf t

theorem wfClosedMuBodySchema_to_wfMuValClosed :
    ∀ {ar : List Nat} {s : Schema}, wfClosedMuBodySchema ar s = true → wfMuValClosedSchema s = true
  | _, .mk es tl _, h => by
    simp [wfClosedMuBodySchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [wfMuValClosedSchema, wfMuValClosedRowTail, wfClosedMuBodyKeyFields_to_wfMuValClosed (es := es) h.1]
    | slush ut =>
      simp [wfClosedMuBodyRowTail] at h
      simp [wfMuValClosedSchema, wfMuValClosedRowTail,
        wfClosedMuBodyKeyFields_to_wfMuValClosed (es := es) h.1,
        wfClosedMuBody_to_wfMuValClosed (t := ut) h.2]
termination_by _ s _ => sizeOf s

theorem wfClosedMuBodyKeyFields_to_wfMuValClosed :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar es = true → wfMuValClosedKeyFields es = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyKeyFields] at h
    simp [wfMuValClosedKeyFields, wfClosedMuBody_to_wfMuValClosed (t := t) h.1,
      wfClosedMuBodyKeyFields_to_wfMuValClosed (es := rest) h.2]
termination_by _ es _ => sizeOf es

theorem wfClosedMuBodyList_to_wfMuValClosed :
    ∀ {ar : List Nat} {ts : List Ty}, wfClosedMuBodyList ar ts = true → wfMuValClosedList ts = true
  | _, [], _ => rfl
  | _, t :: ts, h => by
    simp [wfClosedMuBodyList] at h
    simp [wfMuValClosedList, wfClosedMuBody_to_wfMuValClosed (t := t) h.1,
      wfClosedMuBodyList_to_wfMuValClosed (ts := ts) h.2]
termination_by _ ts _ => sizeOf ts

theorem wfClosedMuBodyFields_to_wfMuValClosed :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfClosedMuBodyFields ar fs = true → wfMuValClosedFields fs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyFields] at h
    simp [wfMuValClosedFields, wfClosedMuBody_to_wfMuValClosed (t := t) h.1,
      wfClosedMuBodyFields_to_wfMuValClosed (fs := rest) h.2]
termination_by _ fs _ => sizeOf fs

theorem wfClosedMuBodyVars_to_wfMuValClosed :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfClosedMuBodyVars ar vs = true → wfMuValClosedVars vs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyVars] at h
    simp [wfMuValClosedVars, wfClosedMuBody_to_wfMuValClosed (t := t) h.1,
      wfClosedMuBodyVars_to_wfMuValClosed (vs := rest) h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfSemTy_to_wfValMapTy_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {t : Ty}, WfSemTy Δ ar t = true → wfValMapTy Δ none d t = true
  | _, _, .num, _ | _, _, .str, _ | _, _, .singStr _, _ | _, _, .bool, _
  | _, _, .nothing, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .tvar _, _ => rfl
  | ar, d, .arrow ps r, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have hps : WfSemList Δ (ps.length :: ar) ps = true := by
      simp [WfSemList, WfSemPreList, WfExtraList, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hr : WfSemTy Δ (ps.length :: ar) r = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapTy, wfSemList_to_wfValMapList_none (d + 1) hps, wfSemTy_to_wfValMapTy_none (d + 1) hr]
  | ar, d, .meth s fn, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have hs : WfSemTy Δ ar s = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hfn : WfSemTy Δ ar fn = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapTy, wfSemTy_to_wfValMapTy_none d hs, wfSemTy_to_wfValMapTy_none d hfn]
  | _, d, .forall_ b, h | _, d, .forallKey _ b, h | _, d, .forallRow _ b, h
  | _, d, .ref b, h | _, d, .rawArray b, h =>
    wfSemTy_to_wfValMapTy_none d (t := b) h
  | _, _, .mu b, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfMuValClosed, Bool.and_eq_true] at h
    simp [wfValMapTy, h.1.1.1.1.1, h.1.1.1.1.2, wfClosedMuBody_noLocalValIdx h.2, h.1.1.1.2.1]
  | _, d, .tuple ts, h => wfSemList_to_wfValMapList_none d (ts := ts) h
  | ar, d, .record fs, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have hfs : WfSemFields Δ ar fs = true := by
      simp [WfSemFields, WfSemPreFields, WfExtraFields, h.1.1.1.1, h.1.1.1.2, h.1.1.2.2, h.1.2, h.2]
    simp [wfValMapTy, h.1.1.2.1, wfSemFields_to_wfValMapFields_none d hfs]
  | ar, d, .openRec s, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have hs : WfSemSchema Δ ar s = true := by
      simp [WfSemSchema, WfSemPreSchema, WfExtraSchema, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2.2]
    simp [wfValMapTy, h.2.1.1, h.2.1.2, wfSemSchema_to_wfValMapSchema_none d hs]
  | _, d, .table s, h | _, d, .row s, h => wfSemSchema_to_wfValMapSchema_none d (s := s) h
  | ar, d, .data _ args, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have ha : WfSemVars Δ ar args = true := by
      simp [WfSemVars, WfSemPreVars, WfExtraVars, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
    simp [wfValMapTy, h.1.1.1.1.1, wfSemVars_to_wfValMapVars_none d ha]
  | ar, d, .refine _ args _ u, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have ha : WfSemVars Δ ar args = true := by
      simp [WfSemVars, WfSemPreVars, WfExtraVars, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1.2, h.2.1]
    have hu : WfSemTy Δ ar u = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapTy, wfSemVars_to_wfValMapVars_none d ha, wfSemTy_to_wfValMapTy_none d hu]
  | ar, d, .union a b, h => by
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      wfMuValClosed, Bool.and_eq_true] at h
    have ha : WfSemTy Δ ar a = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hb : WfSemTy Δ ar b = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapTy, wfSemTy_to_wfValMapTy_none d ha, wfSemTy_to_wfValMapTy_none d hb]
termination_by _ _ t _ => sizeOf t

theorem wfSemSchema_to_wfValMapSchema_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {s : Schema}, WfSemSchema Δ ar s = true → wfValMapSchema Δ none d s = true
  | ar, d, .mk es tl _, h => by
    simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
      wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at h
    have hes : WfSemKeyFields Δ ar es = true := by
      simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    cases tl with
    | closed | rvar _ =>
      simp [wfValMapSchema, wfValMapRowTail, wfSemKeyFields_to_wfValMapKeyFields_none d hes]
    | slush ut =>
      simp only [wfDataAritiesRowTail, wfMuClosedRowTail, wfRecDistinctRowTail, wfArrowParamsRowTail,
        wfMuValClosedRowTail] at h
      have hut : WfSemTy Δ ar ut = true := by
        simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
      simp [wfValMapSchema, wfValMapRowTail, wfSemKeyFields_to_wfValMapKeyFields_none d hes,
        wfSemTy_to_wfValMapTy_none d hut]
termination_by _ _ s _ => sizeOf s

theorem wfSemKeyFields_to_wfValMapKeyFields_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {es : List (ColKey × Ty)},
      WfSemKeyFields Δ ar es = true → wfValMapKeyFields Δ none d es = true
  | _, _, [], _ => rfl
  | ar, d, (_, t) :: rest, h => by
    simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields,
      wfRecDistinctKeyFields, wfArrowParamsKeyFields, wfMuValClosedKeyFields, Bool.and_eq_true] at h
    have ht : WfSemTy Δ ar t = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hrest : WfSemKeyFields Δ ar rest = true := by
      simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapKeyFields, wfSemTy_to_wfValMapTy_none d ht, wfSemKeyFields_to_wfValMapKeyFields_none d hrest]
termination_by _ _ es _ => sizeOf es

theorem wfSemList_to_wfValMapList_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {ts : List Ty}, WfSemList Δ ar ts = true → wfValMapList Δ none d ts = true
  | _, _, [], _ => rfl
  | ar, d, t :: rest, h => by
    simp only [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList, wfRecDistinctList,
      wfArrowParamsList, wfMuValClosedList, Bool.and_eq_true] at h
    have ht : WfSemTy Δ ar t = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hrest : WfSemList Δ ar rest = true := by
      simp [WfSemList, WfSemPreList, WfExtraList, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapList, wfSemTy_to_wfValMapTy_none d ht, wfSemList_to_wfValMapList_none d hrest]
termination_by _ _ ts _ => sizeOf ts

theorem wfSemFields_to_wfValMapFields_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {fs : List (PString × Ty)},
      WfSemFields Δ ar fs = true → wfValMapFields Δ none d fs = true
  | _, _, [], _ => rfl
  | ar, d, (_, t) :: rest, h => by
    simp only [WfSemFields, WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields, wfRecDistinctFields,
      wfArrowParamsFields, wfMuValClosedFields, Bool.and_eq_true] at h
    have ht : WfSemTy Δ ar t = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hrest : WfSemFields Δ ar rest = true := by
      simp [WfSemFields, WfSemPreFields, WfExtraFields, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapFields, wfSemTy_to_wfValMapTy_none d ht, wfSemFields_to_wfValMapFields_none d hrest]
termination_by _ _ fs _ => sizeOf fs

theorem wfSemVars_to_wfValMapVars_none {Δ : Adts} :
    ∀ {ar : List Nat} (d : Nat) {vs : List (Variance × Ty)},
      WfSemVars Δ ar vs = true → wfValMapVars Δ none d vs = true
  | _, _, [], _ => rfl
  | ar, d, (_, t) :: rest, h => by
    simp only [WfSemVars, WfSemPreVars, WfExtraVars, wfDataAritiesVars, wfMuClosedVars, wfRecDistinctVars,
      wfArrowParamsVars, wfMuValClosedVars, Bool.and_eq_true] at h
    have ht : WfSemTy Δ ar t = true := by
      simp [WfSemTy, WfSemPreTy, WfExtraTy, h.1.1.1.1.1, h.1.1.1.2.1, h.1.1.2.1, h.1.2.1, h.2.1]
    have hrest : WfSemVars Δ ar rest = true := by
      simp [WfSemVars, WfSemPreVars, WfExtraVars, h.1.1.1.1.2, h.1.1.1.2.2, h.1.1.2.2, h.1.2.2, h.2.2]
    simp [wfValMapVars, wfSemTy_to_wfValMapTy_none d ht, wfSemVars_to_wfValMapVars_none d hrest]
termination_by _ _ vs _ => sizeOf vs
end

mutual
private theorem wfValMapTy_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {t : Ty},
      wfValMapTy Δ none ar_pre.length t = true →
      wfArrowParams (ar_pre ++ m :: ar) t = true →
      wfValMapTy Δ (some m) ar_pre.length t = true
  | _, _, .num, _, _ | _, _, .str, _, _ | _, _, .singStr _, _, _ | _, _, .bool, _, _
  | _, _, .nothing, _, _ | _, _, .top, _, _ | _, _, .bot, _, _ | _, _, .tvar _, _, _ => rfl
  | _, _, .mu _, h1, _ => h1
  | ar_pre, ar, .arrow ps r, h1, h2 => by
    simp [wfValMapTy] at h1; simp [wfArrowParams] at h2
    have hps := wfValMapList_some_of_none_and_arrow (ps.length :: ar_pre) ar h1.1 h2.1
    have hr := wfValMapTy_some_of_none_and_arrow (ps.length :: ar_pre) ar h1.2 h2.2
    simp only [List.length_cons] at hps hr
    simp [wfValMapTy, hps, hr]
  | ar_pre, ar, .meth s fn, h1, h2 => by
    simp [wfValMapTy] at h1; simp [wfArrowParams] at h2
    simp [wfValMapTy, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapTy_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
  | ar_pre, ar, .forall_ b, h1, h2 | ar_pre, ar, .forallKey _ b, h1, h2
  | ar_pre, ar, .forallRow _ b, h1, h2 | ar_pre, ar, .ref b, h1, h2 | ar_pre, ar, .rawArray b, h1, h2 =>
    wfValMapTy_some_of_none_and_arrow ar_pre ar (t := b) h1 h2
  | ar_pre, ar, .tuple ts, h1, h2 => wfValMapList_some_of_none_and_arrow ar_pre ar (ts := ts) h1 h2
  | ar_pre, ar, .record fs, h1, h2 => by
    simp [wfValMapTy] at h1; simp [wfArrowParams] at h2
    simp [wfValMapTy, h1.1, wfValMapFields_some_of_none_and_arrow ar_pre ar h1.2 h2]
  | ar_pre, ar, .openRec s, h1, h2 => by
    simp only [wfValMapTy, Bool.and_eq_true] at h1; simp [wfArrowParams] at h2
    simp [wfValMapTy, h1.1.1, h1.1.2, wfValMapSchema_some_of_none_and_arrow ar_pre ar h1.2 h2]
  | ar_pre, ar, .table s, h1, h2 | ar_pre, ar, .row s, h1, h2 =>
    wfValMapSchema_some_of_none_and_arrow ar_pre ar (s := s) h1 h2
  | ar_pre, ar, .data _ args, h1, h2 => by
    simp [wfValMapTy] at h1; simp [wfArrowParams] at h2
    simp [wfValMapTy, h1.1, wfValMapVars_some_of_none_and_arrow ar_pre ar h1.2 h2]
  | ar_pre, ar, .refine _ args vas u, h1, h2 => by
    simp only [wfValMapTy, Bool.true_and, Bool.and_eq_true] at h1
    simp only [wfArrowParams, Bool.and_eq_true] at h2
    have hvas : vas.all (fun | .param ad p => if ad == ar_pre.length then decide (p < m) else true | _ => true) = true :=
      List.all_eq_true.mpr (fun vi hvi => by
        have hc := List.all_eq_true.mp h2.1.1 vi hvi
        cases vi with
        | param ad p =>
          dsimp only [isWfArrowParamValIdx] at hc ⊢
          by_cases heq : (ad == ar_pre.length) = true
          · have hadeq : ad = ar_pre.length := LawfulBEq.eq_of_beq heq
            subst hadeq
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at hc
            exact hc
          · simp [heq]
        | _ => rfl)
    simp only [wfValMapTy, Bool.and_eq_true]
    exact ⟨⟨hvas, wfValMapVars_some_of_none_and_arrow ar_pre ar h1.1 h2.1.2⟩,
      wfValMapTy_some_of_none_and_arrow ar_pre ar h1.2 h2.2⟩
  | ar_pre, ar, .union a b, h1, h2 => by
    simp [wfValMapTy] at h1; simp [wfArrowParams] at h2
    simp [wfValMapTy, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapTy_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ t _ _ => sizeOf t

private theorem wfValMapSchema_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {s : Schema},
      wfValMapSchema Δ none ar_pre.length s = true →
      wfArrowParamsSchema (ar_pre ++ m :: ar) s = true →
      wfValMapSchema Δ (some m) ar_pre.length s = true
  | ar_pre, ar, .mk es tl _, h1, h2 => by
    simp [wfValMapSchema] at h1; simp [wfArrowParamsSchema] at h2
    cases tl with
    | closed | rvar _ =>
      simp [wfValMapSchema, wfValMapRowTail, wfValMapKeyFields_some_of_none_and_arrow ar_pre ar h1.1 h2.1]
    | slush ut =>
      simp [wfValMapRowTail] at h1; simp [wfArrowParamsRowTail] at h2
      simp [wfValMapSchema, wfValMapRowTail, wfValMapKeyFields_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
        wfValMapTy_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ s _ _ => sizeOf s

private theorem wfValMapKeyFields_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {es : List (ColKey × Ty)},
      wfValMapKeyFields Δ none ar_pre.length es = true →
      wfArrowParamsKeyFields (ar_pre ++ m :: ar) es = true →
      wfValMapKeyFields Δ (some m) ar_pre.length es = true
  | _, _, [], _, _ => rfl
  | ar_pre, ar, (_, t) :: rest, h1, h2 => by
    simp [wfValMapKeyFields] at h1; simp [wfArrowParamsKeyFields] at h2
    simp [wfValMapKeyFields, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapKeyFields_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ es _ _ => sizeOf es

private theorem wfValMapList_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {ts : List Ty},
      wfValMapList Δ none ar_pre.length ts = true →
      wfArrowParamsList (ar_pre ++ m :: ar) ts = true →
      wfValMapList Δ (some m) ar_pre.length ts = true
  | _, _, [], _, _ => rfl
  | ar_pre, ar, t :: rest, h1, h2 => by
    simp [wfValMapList] at h1; simp [wfArrowParamsList] at h2
    simp [wfValMapList, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapList_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ ts _ _ => sizeOf ts

private theorem wfValMapFields_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {fs : List (PString × Ty)},
      wfValMapFields Δ none ar_pre.length fs = true →
      wfArrowParamsFields (ar_pre ++ m :: ar) fs = true →
      wfValMapFields Δ (some m) ar_pre.length fs = true
  | _, _, [], _, _ => rfl
  | ar_pre, ar, (_, t) :: rest, h1, h2 => by
    simp [wfValMapFields] at h1; simp [wfArrowParamsFields] at h2
    simp [wfValMapFields, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapFields_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ fs _ _ => sizeOf fs

private theorem wfValMapVars_some_of_none_and_arrow {Δ : Adts} {m : Nat} :
    ∀ (ar_pre ar : List Nat) {vs : List (Variance × Ty)},
      wfValMapVars Δ none ar_pre.length vs = true →
      wfArrowParamsVars (ar_pre ++ m :: ar) vs = true →
      wfValMapVars Δ (some m) ar_pre.length vs = true
  | _, _, [], _, _ => rfl
  | ar_pre, ar, (_, t) :: rest, h1, h2 => by
    simp [wfValMapVars] at h1; simp [wfArrowParamsVars] at h2
    simp [wfValMapVars, wfValMapTy_some_of_none_and_arrow ar_pre ar h1.1 h2.1,
      wfValMapVars_some_of_none_and_arrow ar_pre ar h1.2 h2.2]
termination_by _ _ vs _ _ => sizeOf vs
end

theorem wfSemTy_to_wfValMapTy_some {Δ : Adts} {m : Nat} {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ (m :: ar) t = true) :
    wfValMapTy Δ (some m) 0 t = true := by
  have h1 := wfSemTy_to_wfValMapTy_none 0 h
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h
  exact wfValMapTy_some_of_none_and_arrow [] ar h1 h.1.2

mutual
theorem wfArrowParams_noFreeArrowParam :
    ∀ {ar : List Nat} {t : Ty}, wfArrowParams ar t = true → noFreeArrowParam ar.length t = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [wfArrowParams] at h
    have hps := wfArrowParamsList_noFreeArrowParam (ts := ps) h.1
    have hr := wfArrowParams_noFreeArrowParam (t := r) h.2
    simp only [List.length_cons] at hps hr
    simp [noFreeArrowParam, hps, hr]
  | _, .meth s fn, h => by
    simp [wfArrowParams] at h
    simp [noFreeArrowParam, wfArrowParams_noFreeArrowParam (t := s) h.1, wfArrowParams_noFreeArrowParam (t := fn) h.2]
  | _, .forall_ b, h | _, .forallKey _ b, h | _, .forallRow _ b, h | _, .ref b, h | _, .rawArray b, h =>
    wfArrowParams_noFreeArrowParam (t := b) h
  | _, .mu b, h => wfArrowParams_noFreeArrowParam (ar := []) (t := b) h
  | _, .tuple ts, h => wfArrowParamsList_noFreeArrowParam (ts := ts) h
  | _, .record fs, h => wfArrowParamsFields_noFreeArrowParam (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h => wfArrowParamsSchema_noFreeArrowParam (s := s) h
  | _, .data _ args, h => wfArrowParamsVars_noFreeArrowParam (vs := args) h
  | ar, .refine _ args vas u, h => by
    simp only [wfArrowParams, Bool.and_eq_true] at h
    have hvas : vas.all (fun | .param ad _ => decide (ad < ar.length) | _ => true) = true :=
      List.all_eq_true.mpr (fun vi hvi => by
        have hc := List.all_eq_true.mp h.1.1 vi hvi
        cases vi with
        | param ad p =>
          dsimp only [isWfArrowParamValIdx] at hc
          cases hg : ar[ad]? with
          | none => rw [hg] at hc; cases hc
          | some _ =>
            exact decide_eq_true (Nat.lt_of_not_le (fun hge => by
              rw [List.getElem?_eq_none hge] at hg; cases hg))
        | _ => rfl)
    simp only [noFreeArrowParam, Bool.and_eq_true]
    exact ⟨⟨hvas, wfArrowParamsVars_noFreeArrowParam (vs := args) h.1.2⟩,
      wfArrowParams_noFreeArrowParam (t := u) h.2⟩
  | _, .union a b, h => by
    simp [wfArrowParams] at h
    simp [noFreeArrowParam, wfArrowParams_noFreeArrowParam (t := a) h.1, wfArrowParams_noFreeArrowParam (t := b) h.2]
termination_by _ t _ => sizeOf t

theorem wfArrowParamsSchema_noFreeArrowParam :
    ∀ {ar : List Nat} {s : Schema}, wfArrowParamsSchema ar s = true → noFreeArrowParamSchema ar.length s = true
  | _, .mk es tl _, h => by
    simp [wfArrowParamsSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [noFreeArrowParamSchema, noFreeArrowParamRowTail, wfArrowParamsKeyFields_noFreeArrowParam (es := es) h.1]
    | slush ut =>
      simp [wfArrowParamsRowTail] at h
      simp [noFreeArrowParamSchema, noFreeArrowParamRowTail,
        wfArrowParamsKeyFields_noFreeArrowParam (es := es) h.1,
        wfArrowParams_noFreeArrowParam (t := ut) h.2]
termination_by _ s _ => sizeOf s

theorem wfArrowParamsKeyFields_noFreeArrowParam :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfArrowParamsKeyFields ar es = true → noFreeArrowParamKeyFields ar.length es = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsKeyFields] at h
    simp [noFreeArrowParamKeyFields, wfArrowParams_noFreeArrowParam (t := t) h.1,
      wfArrowParamsKeyFields_noFreeArrowParam (es := rest) h.2]
termination_by _ es _ => sizeOf es

theorem wfArrowParamsList_noFreeArrowParam :
    ∀ {ar : List Nat} {ts : List Ty}, wfArrowParamsList ar ts = true → noFreeArrowParamList ar.length ts = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfArrowParamsList] at h
    simp [noFreeArrowParamList, wfArrowParams_noFreeArrowParam (t := t) h.1,
      wfArrowParamsList_noFreeArrowParam (ts := rest) h.2]
termination_by _ ts _ => sizeOf ts

theorem wfArrowParamsFields_noFreeArrowParam :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfArrowParamsFields ar fs = true → noFreeArrowParamFields ar.length fs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsFields] at h
    simp [noFreeArrowParamFields, wfArrowParams_noFreeArrowParam (t := t) h.1,
      wfArrowParamsFields_noFreeArrowParam (fs := rest) h.2]
termination_by _ fs _ => sizeOf fs

theorem wfArrowParamsVars_noFreeArrowParam :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfArrowParamsVars ar vs = true → noFreeArrowParamVars ar.length vs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsVars] at h
    simp [noFreeArrowParamVars, wfArrowParams_noFreeArrowParam (t := t) h.1,
      wfArrowParamsVars_noFreeArrowParam (vs := rest) h.2]
termination_by _ vs _ => sizeOf vs
end

theorem wfSemTy_nil_noFreeArrowParam {Δ : Adts} {t : Ty} (h : WfSemTy Δ [] t = true) :
    noFreeArrowParam 0 t = true := by
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h
  exact wfArrowParams_noFreeArrowParam (ar := []) h.1.2

theorem wfSemSchema_nil_noFreeArrowParamSchema {Δ : Adts} {s : Schema} (h : WfSemSchema Δ [] s = true) :
    noFreeArrowParamSchema 0 s = true := by
  simp only [WfSemSchema, WfSemPreSchema, Bool.and_eq_true] at h
  exact wfArrowParamsSchema_noFreeArrowParam (ar := []) h.1.2

private theorem renameAllFields_fst (fT fK fR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)), (renameAllFields fT fK fR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (renameAllFields_fst fT fK fR fs)

private theorem substAllFields_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Ty)), (substAllFields σT σK σR fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (substAllFields_fst σT σK σR fs)

private theorem genValIdxMapList_length (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (ts : List Ty), (genValIdxMapList drop remap d pol ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (genValIdxMapList_length drop remap d pol ts)

private theorem genValIdxMapFields_fst (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (fs : List (PString × Ty)), (genValIdxMapFields drop remap d pol fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: fs => congrArg (k :: ·) (genValIdxMapFields_fst drop remap d pol fs)

mutual
theorem wfRecDistinct_renameAll (fT fK fR : Nat → Nat) :
    ∀ {t : Ty}, wfRecDistinct t = true → wfRecDistinct (renameAll fT fK fR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ | .tvar _, _ => rfl
  | .arrow ps r, h => by
    simp [wfRecDistinct] at h
    simp [renameAll, wfRecDistinct, wfRecDistinctList_renameAll fT fK fR h.1, wfRecDistinct_renameAll fT fK fR h.2]
  | .meth s fn, h => by
    simp [wfRecDistinct] at h
    simp [renameAll, wfRecDistinct, wfRecDistinct_renameAll fT fK fR h.1, wfRecDistinct_renameAll fT fK fR h.2]
  | .forall_ b, h | .mu b, h => wfRecDistinct_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | .forallKey _ b, h => wfRecDistinct_renameAll fT (liftTyRen 1 fK) fR (t := b) h
  | .forallRow _ b, h => wfRecDistinct_renameAll fT fK (liftTyRen 1 fR) (t := b) h
  | .ref b, h | .rawArray b, h => wfRecDistinct_renameAll fT fK fR (t := b) h
  | .tuple ts, h => wfRecDistinctList_renameAll fT fK fR (ts := ts) h
  | .record fs, h => by
    simp [wfRecDistinct] at h
    simp [renameAll, wfRecDistinct, renameAllFields_fst, h.1, wfRecDistinctFields_renameAll fT fK fR h.2]
  | .openRec s, h | .table s, h | .row s, h => wfRecDistinctSchema_renameAll fT fK fR (s := s) h
  | .data _ args, h => wfRecDistinctVars_renameAll fT fK fR (vs := args) h
  | .refine _ args _ u, h => by
    simp [wfRecDistinct] at h
    simp [renameAll, wfRecDistinct, wfRecDistinctVars_renameAll fT fK fR h.1, wfRecDistinct_renameAll fT fK fR h.2]
  | .union a b, h => by
    simp [wfRecDistinct] at h
    simp [renameAll, wfRecDistinct, wfRecDistinct_renameAll fT fK fR h.1, wfRecDistinct_renameAll fT fK fR h.2]
termination_by t _ => sizeOf t

theorem wfRecDistinctSchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ {s : Schema}, wfRecDistinctSchema s = true → wfRecDistinctSchema (renameAllSchema fT fK fR s) = true
  | .mk es tl _, h => by
    simp [wfRecDistinctSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [renameAllSchema, renameAllRowTail, wfRecDistinctSchema, wfRecDistinctRowTail,
        wfRecDistinctKeyFields_renameAll fT fK fR h.1]
    | slush ut =>
      simp [wfRecDistinctRowTail] at h
      simp [renameAllSchema, renameAllRowTail, wfRecDistinctSchema, wfRecDistinctRowTail,
        wfRecDistinctKeyFields_renameAll fT fK fR h.1, wfRecDistinct_renameAll fT fK fR h.2]
termination_by s _ => sizeOf s

theorem wfRecDistinctKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {es : List (ColKey × Ty)},
      wfRecDistinctKeyFields es = true → wfRecDistinctKeyFields (renameAllKeyFields fT fK fR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctKeyFields] at h
    simp [renameAllKeyFields, wfRecDistinctKeyFields, wfRecDistinct_renameAll fT fK fR h.1,
      wfRecDistinctKeyFields_renameAll fT fK fR h.2]
termination_by es _ => sizeOf es

theorem wfRecDistinctList_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ts : List Ty}, wfRecDistinctList ts = true → wfRecDistinctList (renameAllList fT fK fR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [wfRecDistinctList] at h
    simp [renameAllList, wfRecDistinctList, wfRecDistinct_renameAll fT fK fR h.1,
      wfRecDistinctList_renameAll fT fK fR h.2]
termination_by ts _ => sizeOf ts

theorem wfRecDistinctFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {fs : List (PString × Ty)},
      wfRecDistinctFields fs = true → wfRecDistinctFields (renameAllFields fT fK fR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctFields] at h
    simp [renameAllFields, wfRecDistinctFields, wfRecDistinct_renameAll fT fK fR h.1,
      wfRecDistinctFields_renameAll fT fK fR h.2]
termination_by fs _ => sizeOf fs

theorem wfRecDistinctVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ {vs : List (Variance × Ty)},
      wfRecDistinctVars vs = true → wfRecDistinctVars (renameAllVarList fT fK fR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctVars] at h
    simp [renameAllVarList, wfRecDistinctVars, wfRecDistinct_renameAll fT fK fR h.1,
      wfRecDistinctVars_renameAll fT fK fR h.2]
termination_by vs _ => sizeOf vs
end

private theorem wfRecDistinctKeyFields_append :
    ∀ {es1 es2 : List (ColKey × Ty)},
      wfRecDistinctKeyFields es1 = true → wfRecDistinctKeyFields es2 = true →
      wfRecDistinctKeyFields (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: _, _, h1, h2 => by
    simp [wfRecDistinctKeyFields] at h1 ⊢
    exact ⟨h1.1, wfRecDistinctKeyFields_append h1.2 h2⟩

mutual
theorem wfRecDistinct_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {t : Ty}, wfRecDistinct t = true → wfRecDistinct (substAll σT σK σR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ => rfl
  | .tvar i, _ => hT i
  | .arrow ps r, h => by
    simp [wfRecDistinct] at h
    simp [substAll, wfRecDistinct, wfRecDistinctList_substAll (σK := σK) hT hR h.1,
      wfRecDistinct_substAll (σK := σK) hT hR h.2]
  | .meth s fn, h => by
    simp [wfRecDistinct] at h
    simp [substAll, wfRecDistinct, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinct_substAll (σK := σK) hT hR h.2]
  | .forall_ b, h | .mu b, h =>
    wfRecDistinct_substAll (σK := σK)
      (fun | 0 => rfl | i + 1 => wfRecDistinct_renameAll (· + 1) (· + 0) (· + 0) (hT i))
      (fun r => wfRecDistinctSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r)) (t := b) h
  | .forallKey _ b, h =>
    wfRecDistinct_substAll (σK := liftKeySubstAll 1 σK)
      (fun i => wfRecDistinct_renameAll (· + 0) (· + 1) (· + 0) (hT i))
      (fun r => wfRecDistinctSchema_renameAll (· + 0) (· + 1) (· + 0) (hR r)) (t := b) h
  | .forallRow _ b, h =>
    wfRecDistinct_substAll (σK := σK)
      (fun i => wfRecDistinct_renameAll (· + 0) (· + 0) (· + 1) (hT i))
      (fun | 0 => rfl | r + 1 => wfRecDistinctSchema_renameAll (· + 0) (· + 0) (· + 1) (hR r)) (t := b) h
  | .ref b, h | .rawArray b, h => wfRecDistinct_substAll (σK := σK) hT hR (t := b) h
  | .tuple ts, h => wfRecDistinctList_substAll (σK := σK) hT hR (ts := ts) h
  | .record fs, h => by
    simp [wfRecDistinct] at h
    simp [substAll, wfRecDistinct, substAllFields_fst, h.1, wfRecDistinctFields_substAll (σK := σK) hT hR h.2]
  | .openRec s, h | .table s, h | .row s, h => wfRecDistinctSchema_substAll (σK := σK) hT hR (s := s) h
  | .data _ args, h => wfRecDistinctVars_substAll (σK := σK) hT hR (vs := args) h
  | .refine _ args _ u, h => by
    simp [wfRecDistinct] at h
    simp [substAll, wfRecDistinct, wfRecDistinctVars_substAll (σK := σK) hT hR h.1,
      wfRecDistinct_substAll (σK := σK) hT hR h.2]
  | .union a b, h => by
    simp [wfRecDistinct] at h
    simp [substAll, wfRecDistinct, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinct_substAll (σK := σK) hT hR h.2]
termination_by t _ => sizeOf t

theorem wfRecDistinctSchema_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {s : Schema}, wfRecDistinctSchema s = true → wfRecDistinctSchema (substAllSchema σT σK σR s) = true
  | .mk es tl _, h => by
    simp [wfRecDistinctSchema] at h
    have hes := wfRecDistinctKeyFields_substAll (σK := σK) hT hR h.1
    cases tl with
    | closed =>
      simp [substAllSchema, wfRecDistinctSchema, wfRecDistinctRowTail, hes]
    | slush ut =>
      simp [wfRecDistinctRowTail] at h
      simp [substAllSchema, wfRecDistinctSchema, wfRecDistinctRowTail, hes,
        wfRecDistinct_substAll (σK := σK) hT hR h.2]
    | rvar r =>
      have hr0 := hR r
      cases hsr : σR r with
      | mk rEs rTl _ =>
        rw [hsr] at hr0
        simp [wfRecDistinctSchema] at hr0
        simp [substAllSchema, hsr, wfRecDistinctSchema, wfRecDistinctKeyFields_append hes hr0.1, hr0.2]
termination_by s _ => sizeOf s

theorem wfRecDistinctKeyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {es : List (ColKey × Ty)},
      wfRecDistinctKeyFields es = true → wfRecDistinctKeyFields (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctKeyFields] at h
    simp [substAllKeyFields, wfRecDistinctKeyFields, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinctKeyFields_substAll (σK := σK) hT hR h.2]
termination_by es _ => sizeOf es

theorem wfRecDistinctList_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {ts : List Ty}, wfRecDistinctList ts = true → wfRecDistinctList (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [wfRecDistinctList] at h
    simp [substAllList, wfRecDistinctList, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinctList_substAll (σK := σK) hT hR h.2]
termination_by ts _ => sizeOf ts

theorem wfRecDistinctFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {fs : List (PString × Ty)},
      wfRecDistinctFields fs = true → wfRecDistinctFields (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctFields] at h
    simp [substAllFields, wfRecDistinctFields, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinctFields_substAll (σK := σK) hT hR h.2]
termination_by fs _ => sizeOf fs

theorem wfRecDistinctVars_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfRecDistinct (σT i) = true)
    (hR : ∀ r, wfRecDistinctSchema (σR r) = true) :
    ∀ {vs : List (Variance × Ty)},
      wfRecDistinctVars vs = true → wfRecDistinctVars (substAllVarList σT σK σR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfRecDistinctVars] at h
    simp [substAllVarList, wfRecDistinctVars, wfRecDistinct_substAll (σK := σK) hT hR h.1,
      wfRecDistinctVars_substAll (σK := σK) hT hR h.2]
termination_by vs _ => sizeOf vs
end

mutual
theorem wfRecDistinct_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {t : Ty},
      wfRecDistinct t = true → wfRecDistinct (genValIdxMap drop remap d pol t) = true
  | _, _, .num, _ | _, _, .str, _ | _, _, .singStr _, _ | _, _, .bool, _
  | _, _, .nothing, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .tvar _, _ => rfl
  | _, _, .mu _, h => h
  | d, pol, .arrow ps r, h => by
    simp [wfRecDistinct] at h
    simp [genValIdxMap, wfRecDistinct,
      wfRecDistinctList_genValIdxMap drop remap (d + 1) (flipEscapePol pol) h.1,
      wfRecDistinct_genValIdxMap drop remap (d + 1) pol h.2]
  | d, pol, .meth s fn, h => by
    simp [wfRecDistinct] at h
    simp [genValIdxMap, wfRecDistinct,
      wfRecDistinct_genValIdxMap drop remap d (flipEscapePol pol) h.1,
      wfRecDistinct_genValIdxMap drop remap d pol h.2]
  | d, pol, .forall_ b, h | d, pol, .forallKey _ b, h | d, pol, .forallRow _ b, h =>
    wfRecDistinct_genValIdxMap drop remap d pol (t := b) h
  | d, _, .ref b, h | d, _, .rawArray b, h =>
    wfRecDistinct_genValIdxMap drop remap d .inv (t := b) h
  | d, pol, .tuple ts, h => wfRecDistinctList_genValIdxMap drop remap d pol (ts := ts) h
  | d, pol, .record fs, h => by
    simp [wfRecDistinct] at h
    simp [genValIdxMap, h.1, wfRecDistinct, genValIdxMapFields_fst,
      wfRecDistinctFields_genValIdxMap drop remap d pol h.2]
  | d, _, .openRec s, h => by
    dsimp only [genValIdxMap]
    split
    · exact wfRecDistinctSchema_genValIdxMap drop remap d .inv (s := s) h
    · exact h
  | d, pol, .table s, h | d, pol, .row s, h => wfRecDistinctSchema_genValIdxMap drop remap d pol (s := s) h
  | d, pol, .data _ args, h => wfRecDistinctVars_genValIdxMap drop remap d pol (vs := args) h
  | d, pol, .refine _ args _ u, h => by
    simp [wfRecDistinct] at h
    dsimp only [genValIdxMap]
    split
    · exact wfRecDistinct_genValIdxMap drop remap d pol h.2
    · simp [wfRecDistinct, wfRecDistinctVars_genValIdxMap drop remap d pol h.1,
        wfRecDistinct_genValIdxMap drop remap d pol h.2]
  | d, pol, .union a b, h => by
    simp [wfRecDistinct] at h
    simp [genValIdxMap, wfRecDistinct, wfRecDistinct_genValIdxMap drop remap d pol h.1,
      wfRecDistinct_genValIdxMap drop remap d pol h.2]
termination_by _ _ t _ => sizeOf t

theorem wfRecDistinctSchema_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {s : Schema},
      wfRecDistinctSchema s = true → wfRecDistinctSchema (genValIdxMapSchema drop remap d pol s) = true
  | d, pol, .mk es tl _, h => by
    simp [wfRecDistinctSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfRecDistinctSchema, wfRecDistinctRowTail,
        wfRecDistinctKeyFields_genValIdxMap drop remap d pol h.1]
    | slush ut =>
      simp [wfRecDistinctRowTail] at h
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfRecDistinctSchema, wfRecDistinctRowTail,
        wfRecDistinctKeyFields_genValIdxMap drop remap d pol h.1,
        wfRecDistinct_genValIdxMap drop remap d pol h.2]
termination_by _ _ s _ => sizeOf s

theorem wfRecDistinctKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      wfRecDistinctKeyFields es = true → wfRecDistinctKeyFields (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp [wfRecDistinctKeyFields] at h
    simp [genValIdxMapKeyFields, wfRecDistinctKeyFields, wfRecDistinct_genValIdxMap drop remap d pol h.1,
      wfRecDistinctKeyFields_genValIdxMap drop remap d pol h.2]
termination_by _ _ es _ => sizeOf es

theorem wfRecDistinctList_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {ts : List Ty},
      wfRecDistinctList ts = true → wfRecDistinctList (genValIdxMapList drop remap d pol ts) = true
  | _, _, [], _ => rfl
  | d, pol, t :: rest, h => by
    simp [wfRecDistinctList] at h
    simp [genValIdxMapList, wfRecDistinctList, wfRecDistinct_genValIdxMap drop remap d pol h.1,
      wfRecDistinctList_genValIdxMap drop remap d pol h.2]
termination_by _ _ ts _ => sizeOf ts

theorem wfRecDistinctFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      wfRecDistinctFields fs = true → wfRecDistinctFields (genValIdxMapFields drop remap d pol fs) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp [wfRecDistinctFields] at h
    simp [genValIdxMapFields, wfRecDistinctFields, wfRecDistinct_genValIdxMap drop remap d pol h.1,
      wfRecDistinctFields_genValIdxMap drop remap d pol h.2]
termination_by _ _ fs _ => sizeOf fs

theorem wfRecDistinctVars_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      wfRecDistinctVars vs = true → wfRecDistinctVars (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, [], _ => rfl
  | d, pol, (v, t) :: rest, h => by
    simp [wfRecDistinctVars] at h
    simp [genValIdxMapVarList, wfRecDistinctVars,
      wfRecDistinct_genValIdxMap drop remap d (combineEscapePol pol v) h.1,
      wfRecDistinctVars_genValIdxMap drop remap d pol h.2]
termination_by _ _ vs _ => sizeOf vs
end

private theorem isWfArrowParamValIdx_append {ar1 ar2 : List Nat} {vi : ValIndex}
    (h : isWfArrowParamValIdx ar1 vi = true) : isWfArrowParamValIdx (ar1 ++ ar2) vi = true := by
  cases vi with
  | param ad p =>
    dsimp only [isWfArrowParamValIdx] at h ⊢
    cases hg : ar1[ad]? with
    | none => rw [hg] at h; cases h
    | some m =>
      rw [hg] at h
      have hlt : ad < ar1.length := Nat.lt_of_not_le (fun hge => by
        rw [List.getElem?_eq_none hge] at hg; cases hg)
      rw [List.getElem?_append_left hlt, hg]
      exact h
  | _ => rfl

private theorem isClosedMuValIdx_append {ar1 ar2 : List Nat} {vi : ValIndex}
    (h : isClosedMuValIdx ar1 vi = true) : isClosedMuValIdx (ar1 ++ ar2) vi = true := by
  cases vi with
  | param ad p =>
    dsimp only [isClosedMuValIdx] at h ⊢
    cases hg : ar1[ad]? with
    | none => rw [hg] at h; cases h
    | some m =>
      rw [hg] at h
      have hlt : ad < ar1.length := Nat.lt_of_not_le (fun hge => by
        rw [List.getElem?_eq_none hge] at hg; cases hg)
      rw [List.getElem?_append_left hlt, hg]
      exact h
  | global _ b => cases b <;> exact h
  | «local» _ => cases h
  | unres => cases h

mutual
theorem wfArrowParams_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {t : Ty}, wfArrowParams ar1 t = true → wfArrowParams (ar1 ++ ar2) t = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .mu b, h => h
  | ar1, .arrow ps r, h => by
    simp [wfArrowParams] at h
    have hps := wfArrowParamsList_append_ar ar2 (ar1 := ps.length :: ar1) h.1
    have hr := wfArrowParams_append_ar ar2 (ar1 := ps.length :: ar1) h.2
    simp only [List.cons_append] at hps hr
    simp [wfArrowParams, hps, hr]
  | _, .meth s fn, h => by
    simp [wfArrowParams] at h
    simp [wfArrowParams, wfArrowParams_append_ar ar2 h.1, wfArrowParams_append_ar ar2 h.2]
  | _, .forall_ b, h | _, .forallKey _ b, h | _, .forallRow _ b, h | _, .ref b, h | _, .rawArray b, h =>
    wfArrowParams_append_ar ar2 (t := b) h
  | _, .tuple ts, h => wfArrowParamsList_append_ar ar2 (ts := ts) h
  | _, .record fs, h => wfArrowParamsFields_append_ar ar2 (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h => wfArrowParamsSchema_append_ar ar2 (s := s) h
  | _, .data _ args, h => wfArrowParamsVars_append_ar ar2 (vs := args) h
  | ar1, .refine _ args vas u, h => by
    simp only [wfArrowParams, Bool.and_eq_true] at h
    have hvas : vas.all (isWfArrowParamValIdx (ar1 ++ ar2)) = true :=
      List.all_eq_true.mpr (fun vi hvi =>
        isWfArrowParamValIdx_append (ar2 := ar2) (List.all_eq_true.mp h.1.1 vi hvi))
    simp only [wfArrowParams, Bool.and_eq_true]
    exact ⟨⟨hvas, wfArrowParamsVars_append_ar ar2 h.1.2⟩, wfArrowParams_append_ar ar2 h.2⟩
  | _, .union a b, h => by
    simp [wfArrowParams] at h
    simp [wfArrowParams, wfArrowParams_append_ar ar2 h.1, wfArrowParams_append_ar ar2 h.2]
termination_by _ t _ => sizeOf t

theorem wfArrowParamsSchema_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {s : Schema}, wfArrowParamsSchema ar1 s = true → wfArrowParamsSchema (ar1 ++ ar2) s = true
  | _, .mk es tl _, h => by
    simp [wfArrowParamsSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [wfArrowParamsSchema, wfArrowParamsRowTail, wfArrowParamsKeyFields_append_ar ar2 h.1]
    | slush ut =>
      simp [wfArrowParamsRowTail] at h
      simp [wfArrowParamsSchema, wfArrowParamsRowTail, wfArrowParamsKeyFields_append_ar ar2 h.1,
        wfArrowParams_append_ar ar2 h.2]
termination_by _ s _ => sizeOf s

theorem wfArrowParamsKeyFields_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {es : List (ColKey × Ty)},
      wfArrowParamsKeyFields ar1 es = true → wfArrowParamsKeyFields (ar1 ++ ar2) es = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsKeyFields] at h
    simp [wfArrowParamsKeyFields, wfArrowParams_append_ar ar2 h.1, wfArrowParamsKeyFields_append_ar ar2 h.2]
termination_by _ es _ => sizeOf es

theorem wfArrowParamsList_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {ts : List Ty}, wfArrowParamsList ar1 ts = true → wfArrowParamsList (ar1 ++ ar2) ts = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfArrowParamsList] at h
    simp [wfArrowParamsList, wfArrowParams_append_ar ar2 h.1, wfArrowParamsList_append_ar ar2 h.2]
termination_by _ ts _ => sizeOf ts

theorem wfArrowParamsFields_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {fs : List (PString × Ty)},
      wfArrowParamsFields ar1 fs = true → wfArrowParamsFields (ar1 ++ ar2) fs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsFields] at h
    simp [wfArrowParamsFields, wfArrowParams_append_ar ar2 h.1, wfArrowParamsFields_append_ar ar2 h.2]
termination_by _ fs _ => sizeOf fs

theorem wfArrowParamsVars_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {vs : List (Variance × Ty)},
      wfArrowParamsVars ar1 vs = true → wfArrowParamsVars (ar1 ++ ar2) vs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsVars] at h
    simp [wfArrowParamsVars, wfArrowParams_append_ar ar2 h.1, wfArrowParamsVars_append_ar ar2 h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfArrowParams_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {t : Ty}, wfArrowParams ar t = true → wfArrowParams ar (renameAll fT fK fR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [wfArrowParams] at h
    simp [renameAll, wfArrowParams, renameAllList_length,
      wfArrowParamsList_renameAll fT fK fR h.1, wfArrowParams_renameAll fT fK fR h.2]
  | _, .meth s fn, h => by
    simp [wfArrowParams] at h
    simp [renameAll, wfArrowParams, wfArrowParams_renameAll fT fK fR h.1, wfArrowParams_renameAll fT fK fR h.2]
  | _, .forall_ b, h => wfArrowParams_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | _, .mu b, h => wfArrowParams_renameAll (liftTyRen 1 fT) fK fR (ar := []) (t := b) h
  | _, .forallKey _ b, h => wfArrowParams_renameAll fT (liftTyRen 1 fK) fR (t := b) h
  | _, .forallRow _ b, h => wfArrowParams_renameAll fT fK (liftTyRen 1 fR) (t := b) h
  | _, .ref b, h | _, .rawArray b, h => wfArrowParams_renameAll fT fK fR (t := b) h
  | _, .tuple ts, h => wfArrowParamsList_renameAll fT fK fR (ts := ts) h
  | _, .record fs, h => wfArrowParamsFields_renameAll fT fK fR (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h => wfArrowParamsSchema_renameAll fT fK fR (s := s) h
  | _, .data _ args, h => wfArrowParamsVars_renameAll fT fK fR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [wfArrowParams, Bool.and_eq_true] at h
    simp [renameAll, wfArrowParams, h.1.1, wfArrowParamsVars_renameAll fT fK fR h.1.2,
      wfArrowParams_renameAll fT fK fR h.2]
  | _, .union a b, h => by
    simp [wfArrowParams] at h
    simp [renameAll, wfArrowParams, wfArrowParams_renameAll fT fK fR h.1, wfArrowParams_renameAll fT fK fR h.2]
termination_by _ t _ => sizeOf t

theorem wfArrowParamsSchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {s : Schema},
      wfArrowParamsSchema ar s = true → wfArrowParamsSchema ar (renameAllSchema fT fK fR s) = true
  | _, .mk es tl _, h => by
    simp [wfArrowParamsSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [renameAllSchema, renameAllRowTail, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfArrowParamsKeyFields_renameAll fT fK fR h.1]
    | slush ut =>
      simp [wfArrowParamsRowTail] at h
      simp [renameAllSchema, renameAllRowTail, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfArrowParamsKeyFields_renameAll fT fK fR h.1, wfArrowParams_renameAll fT fK fR h.2]
termination_by _ s _ => sizeOf s

theorem wfArrowParamsKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfArrowParamsKeyFields ar es = true → wfArrowParamsKeyFields ar (renameAllKeyFields fT fK fR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsKeyFields] at h
    simp [renameAllKeyFields, wfArrowParamsKeyFields, wfArrowParams_renameAll fT fK fR h.1,
      wfArrowParamsKeyFields_renameAll fT fK fR h.2]
termination_by _ es _ => sizeOf es

theorem wfArrowParamsList_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {ts : List Ty},
      wfArrowParamsList ar ts = true → wfArrowParamsList ar (renameAllList fT fK fR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfArrowParamsList] at h
    simp [renameAllList, wfArrowParamsList, wfArrowParams_renameAll fT fK fR h.1,
      wfArrowParamsList_renameAll fT fK fR h.2]
termination_by _ ts _ => sizeOf ts

theorem wfArrowParamsFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfArrowParamsFields ar fs = true → wfArrowParamsFields ar (renameAllFields fT fK fR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsFields] at h
    simp [renameAllFields, wfArrowParamsFields, wfArrowParams_renameAll fT fK fR h.1,
      wfArrowParamsFields_renameAll fT fK fR h.2]
termination_by _ fs _ => sizeOf fs

theorem wfArrowParamsVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfArrowParamsVars ar vs = true → wfArrowParamsVars ar (renameAllVarList fT fK fR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsVars] at h
    simp [renameAllVarList, wfArrowParamsVars, wfArrowParams_renameAll fT fK fR h.1,
      wfArrowParamsVars_renameAll fT fK fR h.2]
termination_by _ vs _ => sizeOf vs
end

private theorem wfArrowParamsKeyFields_append {ar : List Nat} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      wfArrowParamsKeyFields ar es1 = true → wfArrowParamsKeyFields ar es2 = true →
      wfArrowParamsKeyFields ar (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: _, _, h1, h2 => by
    simp [wfArrowParamsKeyFields] at h1 ⊢
    exact ⟨h1.1, wfArrowParamsKeyFields_append h1.2 h2⟩

mutual
theorem wfArrowParams_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {t : Ty}, wfArrowParams ar t = true → wfArrowParams ar (substAll σT σK σR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ => rfl
  | ar, .tvar i, _ => wfArrowParams_append_ar ar (ar1 := []) (hT i)
  | _, .arrow ps r, h => by
    simp [wfArrowParams] at h
    simp [substAll, wfArrowParams, substAllList_length,
      wfArrowParamsList_substAll (σK := σK) hT hR h.1,
      wfArrowParams_substAll (σK := σK) hT hR h.2]
  | _, .meth s fn, h => by
    simp [wfArrowParams] at h
    simp [substAll, wfArrowParams, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParams_substAll (σK := σK) hT hR h.2]
  | _, .forall_ b, h =>
    wfArrowParams_substAll (σK := σK)
      (fun | 0 => rfl | i + 1 => wfArrowParams_renameAll (· + 1) (· + 0) (· + 0) (hT i))
      (fun r => wfArrowParamsSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r)) (t := b) h
  | _, .mu b, h =>
    wfArrowParams_substAll (σK := σK)
      (fun | 0 => rfl | i + 1 => wfArrowParams_renameAll (· + 1) (· + 0) (· + 0) (hT i))
      (fun r => wfArrowParamsSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r)) (ar := []) (t := b) h
  | _, .forallKey _ b, h =>
    wfArrowParams_substAll (σK := liftKeySubstAll 1 σK)
      (fun i => wfArrowParams_renameAll (· + 0) (· + 1) (· + 0) (hT i))
      (fun r => wfArrowParamsSchema_renameAll (· + 0) (· + 1) (· + 0) (hR r)) (t := b) h
  | _, .forallRow _ b, h =>
    wfArrowParams_substAll (σK := σK)
      (fun i => wfArrowParams_renameAll (· + 0) (· + 0) (· + 1) (hT i))
      (fun | 0 => rfl | r + 1 => wfArrowParamsSchema_renameAll (· + 0) (· + 0) (· + 1) (hR r)) (t := b) h
  | _, .ref b, h | _, .rawArray b, h => wfArrowParams_substAll (σK := σK) hT hR (t := b) h
  | _, .tuple ts, h => wfArrowParamsList_substAll (σK := σK) hT hR (ts := ts) h
  | _, .record fs, h => wfArrowParamsFields_substAll (σK := σK) hT hR (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h => wfArrowParamsSchema_substAll (σK := σK) hT hR (s := s) h
  | _, .data _ args, h => wfArrowParamsVars_substAll (σK := σK) hT hR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [wfArrowParams, Bool.and_eq_true] at h
    simp [substAll, wfArrowParams, h.1.1, wfArrowParamsVars_substAll (σK := σK) hT hR h.1.2,
      wfArrowParams_substAll (σK := σK) hT hR h.2]
  | _, .union a b, h => by
    simp [wfArrowParams] at h
    simp [substAll, wfArrowParams, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParams_substAll (σK := σK) hT hR h.2]
termination_by _ t _ => sizeOf t

theorem wfArrowParamsSchema_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {s : Schema},
      wfArrowParamsSchema ar s = true → wfArrowParamsSchema ar (substAllSchema σT σK σR s) = true
  | ar, .mk es tl _, h => by
    simp [wfArrowParamsSchema] at h
    have hes := wfArrowParamsKeyFields_substAll (σK := σK) hT hR h.1
    cases tl with
    | closed =>
      simp [substAllSchema, wfArrowParamsSchema, wfArrowParamsRowTail, hes]
    | slush ut =>
      simp [wfArrowParamsRowTail] at h
      simp [substAllSchema, wfArrowParamsSchema, wfArrowParamsRowTail, hes,
        wfArrowParams_substAll (σK := σK) hT hR h.2]
    | rvar r =>
      have hr0 := wfArrowParamsSchema_append_ar ar (ar1 := []) (hR r)
      cases hsr : σR r with
      | mk rEs rTl _ =>
        rw [hsr] at hr0
        simp [wfArrowParamsSchema] at hr0
        simp [substAllSchema, hsr, wfArrowParamsSchema, wfArrowParamsKeyFields_append hes hr0.1, hr0.2]
termination_by _ s _ => sizeOf s

theorem wfArrowParamsKeyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfArrowParamsKeyFields ar es = true → wfArrowParamsKeyFields ar (substAllKeyFields σT σK σR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsKeyFields] at h
    simp [substAllKeyFields, wfArrowParamsKeyFields, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParamsKeyFields_substAll (σK := σK) hT hR h.2]
termination_by _ es _ => sizeOf es

theorem wfArrowParamsList_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {ts : List Ty},
      wfArrowParamsList ar ts = true → wfArrowParamsList ar (substAllList σT σK σR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfArrowParamsList] at h
    simp [substAllList, wfArrowParamsList, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParamsList_substAll (σK := σK) hT hR h.2]
termination_by _ ts _ => sizeOf ts

theorem wfArrowParamsFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfArrowParamsFields ar fs = true → wfArrowParamsFields ar (substAllFields σT σK σR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsFields] at h
    simp [substAllFields, wfArrowParamsFields, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParamsFields_substAll (σK := σK) hT hR h.2]
termination_by _ fs _ => sizeOf fs

theorem wfArrowParamsVars_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfArrowParams [] (σT i) = true)
    (hR : ∀ r, wfArrowParamsSchema [] (σR r) = true) :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfArrowParamsVars ar vs = true → wfArrowParamsVars ar (substAllVarList σT σK σR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfArrowParamsVars] at h
    simp [substAllVarList, wfArrowParamsVars, wfArrowParams_substAll (σK := σK) hT hR h.1,
      wfArrowParamsVars_substAll (σK := σK) hT hR h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfClosedMuBody_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {t : Ty}, wfClosedMuBody ar1 t = true → wfClosedMuBody (ar1 ++ ar2) t = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .mu _, h => h
  | ar1, .arrow ps r, h => by
    simp [wfClosedMuBody] at h
    have hps := wfClosedMuBodyList_append_ar ar2 (ar1 := ps.length :: ar1) h.1
    have hr := wfClosedMuBody_append_ar ar2 (ar1 := ps.length :: ar1) h.2
    simp only [List.cons_append] at hps hr
    simp [wfClosedMuBody, hps, hr]
  | _, .meth s fn, h => by
    simp [wfClosedMuBody] at h
    simp [wfClosedMuBody, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBody_append_ar ar2 h.2]
  | _, .forall_ b, h | _, .forallKey _ b, h | _, .forallRow _ b, h | _, .ref b, h | _, .rawArray b, h =>
    wfClosedMuBody_append_ar ar2 (t := b) h
  | _, .tuple ts, h => wfClosedMuBodyList_append_ar ar2 (ts := ts) h
  | _, .record fs, h => wfClosedMuBodyFields_append_ar ar2 (fs := fs) h
  | _, .openRec s, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [wfClosedMuBody, h.1.1, h.1.2, wfClosedMuBodySchema_append_ar ar2 h.2]
  | _, .table s, h | _, .row s, h => wfClosedMuBodySchema_append_ar ar2 (s := s) h
  | _, .data _ args, h => wfClosedMuBodyVars_append_ar ar2 (vs := args) h
  | ar1, .refine _ args vas u, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    have hvas : vas.all (isClosedMuValIdx (ar1 ++ ar2)) = true :=
      List.all_eq_true.mpr (fun vi hvi =>
        isClosedMuValIdx_append (ar2 := ar2) (List.all_eq_true.mp h.1.1 vi hvi))
    simp only [wfClosedMuBody, Bool.and_eq_true]
    exact ⟨⟨hvas, wfClosedMuBodyVars_append_ar ar2 h.1.2⟩, wfClosedMuBody_append_ar ar2 h.2⟩
  | _, .union a b, h => by
    simp [wfClosedMuBody] at h
    simp [wfClosedMuBody, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBody_append_ar ar2 h.2]
termination_by _ t _ => sizeOf t

theorem wfClosedMuBodySchema_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {s : Schema}, wfClosedMuBodySchema ar1 s = true → wfClosedMuBodySchema (ar1 ++ ar2) s = true
  | _, .mk es tl _, h => by
    simp [wfClosedMuBodySchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [wfClosedMuBodySchema, wfClosedMuBodyRowTail, wfClosedMuBodyKeyFields_append_ar ar2 h.1]
    | slush ut =>
      simp [wfClosedMuBodyRowTail] at h
      simp [wfClosedMuBodySchema, wfClosedMuBodyRowTail, wfClosedMuBodyKeyFields_append_ar ar2 h.1,
        wfClosedMuBody_append_ar ar2 h.2]
termination_by _ s _ => sizeOf s

theorem wfClosedMuBodyKeyFields_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {es : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar1 es = true → wfClosedMuBodyKeyFields (ar1 ++ ar2) es = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyKeyFields] at h
    simp [wfClosedMuBodyKeyFields, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBodyKeyFields_append_ar ar2 h.2]
termination_by _ es _ => sizeOf es

theorem wfClosedMuBodyList_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {ts : List Ty}, wfClosedMuBodyList ar1 ts = true → wfClosedMuBodyList (ar1 ++ ar2) ts = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfClosedMuBodyList] at h
    simp [wfClosedMuBodyList, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBodyList_append_ar ar2 h.2]
termination_by _ ts _ => sizeOf ts

theorem wfClosedMuBodyFields_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {fs : List (PString × Ty)},
      wfClosedMuBodyFields ar1 fs = true → wfClosedMuBodyFields (ar1 ++ ar2) fs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyFields] at h
    simp [wfClosedMuBodyFields, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBodyFields_append_ar ar2 h.2]
termination_by _ fs _ => sizeOf fs

theorem wfClosedMuBodyVars_append_ar (ar2 : List Nat) :
    ∀ {ar1 : List Nat} {vs : List (Variance × Ty)},
      wfClosedMuBodyVars ar1 vs = true → wfClosedMuBodyVars (ar1 ++ ar2) vs = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyVars] at h
    simp [wfClosedMuBodyVars, wfClosedMuBody_append_ar ar2 h.1, wfClosedMuBodyVars_append_ar ar2 h.2]
termination_by _ vs _ => sizeOf vs
end

private theorem renameAllSchema_ordered (fT fK fR : Nat → Nat) (s : Schema) :
    (renameAllSchema fT fK fR s).ordered = s.ordered := by
  cases s; rfl

private theorem renameAllSchema_isSlushTail (fT fK fR : Nat → Nat) (s : Schema) :
    isSlushTail (renameAllSchema fT fK fR s).tail = isSlushTail s.tail := by
  cases s with
  | mk _ tl _ => cases tl <;> rfl

mutual
theorem wfClosedMuBody_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {t : Ty}, wfClosedMuBody ar t = true → wfClosedMuBody ar (renameAll fT fK fR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [wfClosedMuBody] at h
    simp [renameAll, wfClosedMuBody, renameAllList_length,
      wfClosedMuBodyList_renameAll fT fK fR h.1, wfClosedMuBody_renameAll fT fK fR h.2]
  | _, .meth s fn, h => by
    simp [wfClosedMuBody] at h
    simp [renameAll, wfClosedMuBody, wfClosedMuBody_renameAll fT fK fR h.1, wfClosedMuBody_renameAll fT fK fR h.2]
  | _, .forall_ b, h => wfClosedMuBody_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | _, .mu b, h => wfClosedMuBody_renameAll (liftTyRen 1 fT) fK fR (ar := []) (t := b) h
  | _, .forallKey _ b, h => wfClosedMuBody_renameAll fT (liftTyRen 1 fK) fR (t := b) h
  | _, .forallRow _ b, h => wfClosedMuBody_renameAll fT fK (liftTyRen 1 fR) (t := b) h
  | _, .ref b, h | _, .rawArray b, h => wfClosedMuBody_renameAll fT fK fR (t := b) h
  | _, .tuple ts, h => wfClosedMuBodyList_renameAll fT fK fR (ts := ts) h
  | _, .record fs, h => wfClosedMuBodyFields_renameAll fT fK fR (fs := fs) h
  | _, .openRec s, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [renameAll, wfClosedMuBody, renameAllSchema_ordered, renameAllSchema_isSlushTail,
      h.1.1, h.1.2, wfClosedMuBodySchema_renameAll fT fK fR h.2]
  | _, .table s, h | _, .row s, h => wfClosedMuBodySchema_renameAll fT fK fR (s := s) h
  | _, .data _ args, h => wfClosedMuBodyVars_renameAll fT fK fR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [renameAll, wfClosedMuBody, h.1.1, wfClosedMuBodyVars_renameAll fT fK fR h.1.2,
      wfClosedMuBody_renameAll fT fK fR h.2]
  | _, .union a b, h => by
    simp [wfClosedMuBody] at h
    simp [renameAll, wfClosedMuBody, wfClosedMuBody_renameAll fT fK fR h.1, wfClosedMuBody_renameAll fT fK fR h.2]
termination_by _ t _ => sizeOf t

theorem wfClosedMuBodySchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {s : Schema},
      wfClosedMuBodySchema ar s = true → wfClosedMuBodySchema ar (renameAllSchema fT fK fR s) = true
  | _, .mk es tl _, h => by
    simp [wfClosedMuBodySchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [renameAllSchema, renameAllRowTail, wfClosedMuBodySchema, wfClosedMuBodyRowTail,
        wfClosedMuBodyKeyFields_renameAll fT fK fR h.1]
    | slush ut =>
      simp [wfClosedMuBodyRowTail] at h
      simp [renameAllSchema, renameAllRowTail, wfClosedMuBodySchema, wfClosedMuBodyRowTail,
        wfClosedMuBodyKeyFields_renameAll fT fK fR h.1, wfClosedMuBody_renameAll fT fK fR h.2]
termination_by _ s _ => sizeOf s

theorem wfClosedMuBodyKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar es = true → wfClosedMuBodyKeyFields ar (renameAllKeyFields fT fK fR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyKeyFields] at h
    simp [renameAllKeyFields, wfClosedMuBodyKeyFields, wfClosedMuBody_renameAll fT fK fR h.1,
      wfClosedMuBodyKeyFields_renameAll fT fK fR h.2]
termination_by _ es _ => sizeOf es

theorem wfClosedMuBodyList_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {ts : List Ty},
      wfClosedMuBodyList ar ts = true → wfClosedMuBodyList ar (renameAllList fT fK fR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfClosedMuBodyList] at h
    simp [renameAllList, wfClosedMuBodyList, wfClosedMuBody_renameAll fT fK fR h.1,
      wfClosedMuBodyList_renameAll fT fK fR h.2]
termination_by _ ts _ => sizeOf ts

theorem wfClosedMuBodyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfClosedMuBodyFields ar fs = true → wfClosedMuBodyFields ar (renameAllFields fT fK fR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyFields] at h
    simp [renameAllFields, wfClosedMuBodyFields, wfClosedMuBody_renameAll fT fK fR h.1,
      wfClosedMuBodyFields_renameAll fT fK fR h.2]
termination_by _ fs _ => sizeOf fs

theorem wfClosedMuBodyVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfClosedMuBodyVars ar vs = true → wfClosedMuBodyVars ar (renameAllVarList fT fK fR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyVars] at h
    simp [renameAllVarList, wfClosedMuBodyVars, wfClosedMuBody_renameAll fT fK fR h.1,
      wfClosedMuBodyVars_renameAll fT fK fR h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfMuValClosed_renameAll (fT fK fR : Nat → Nat) :
    ∀ {t : Ty}, wfMuValClosed t = true → wfMuValClosed (renameAll fT fK fR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ | .tvar _, _ => rfl
  | .arrow ps r, h => by
    simp [wfMuValClosed] at h
    simp [renameAll, wfMuValClosed, wfMuValClosedList_renameAll fT fK fR h.1, wfMuValClosed_renameAll fT fK fR h.2]
  | .meth s fn, h => by
    simp [wfMuValClosed] at h
    simp [renameAll, wfMuValClosed, wfMuValClosed_renameAll fT fK fR h.1, wfMuValClosed_renameAll fT fK fR h.2]
  | .forall_ b, h => wfMuValClosed_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | .mu b, h => wfClosedMuBody_renameAll (liftTyRen 1 fT) fK fR (ar := []) (t := b) h
  | .forallKey _ b, h => wfMuValClosed_renameAll fT (liftTyRen 1 fK) fR (t := b) h
  | .forallRow _ b, h => wfMuValClosed_renameAll fT fK (liftTyRen 1 fR) (t := b) h
  | .ref b, h | .rawArray b, h => wfMuValClosed_renameAll fT fK fR (t := b) h
  | .tuple ts, h => wfMuValClosedList_renameAll fT fK fR (ts := ts) h
  | .record fs, h => wfMuValClosedFields_renameAll fT fK fR (fs := fs) h
  | .openRec s, h => by
    simp only [wfMuValClosed, Bool.and_eq_true] at h
    simp [renameAll, wfMuValClosed, renameAllSchema_ordered, renameAllSchema_isSlushTail,
      h.1.1, h.1.2, wfMuValClosedSchema_renameAll fT fK fR h.2]
  | .table s, h | .row s, h => wfMuValClosedSchema_renameAll fT fK fR (s := s) h
  | .data _ args, h => wfMuValClosedVars_renameAll fT fK fR (vs := args) h
  | .refine _ args _ u, h => by
    simp [wfMuValClosed] at h
    simp [renameAll, wfMuValClosed, wfMuValClosedVars_renameAll fT fK fR h.1, wfMuValClosed_renameAll fT fK fR h.2]
  | .union a b, h => by
    simp [wfMuValClosed] at h
    simp [renameAll, wfMuValClosed, wfMuValClosed_renameAll fT fK fR h.1, wfMuValClosed_renameAll fT fK fR h.2]
termination_by t _ => sizeOf t

theorem wfMuValClosedSchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ {s : Schema}, wfMuValClosedSchema s = true → wfMuValClosedSchema (renameAllSchema fT fK fR s) = true
  | .mk es tl _, h => by
    simp [wfMuValClosedSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [renameAllSchema, renameAllRowTail, wfMuValClosedSchema, wfMuValClosedRowTail,
        wfMuValClosedKeyFields_renameAll fT fK fR h.1]
    | slush ut =>
      simp [wfMuValClosedRowTail] at h
      simp [renameAllSchema, renameAllRowTail, wfMuValClosedSchema, wfMuValClosedRowTail,
        wfMuValClosedKeyFields_renameAll fT fK fR h.1, wfMuValClosed_renameAll fT fK fR h.2]
termination_by s _ => sizeOf s

theorem wfMuValClosedKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {es : List (ColKey × Ty)},
      wfMuValClosedKeyFields es = true → wfMuValClosedKeyFields (renameAllKeyFields fT fK fR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedKeyFields] at h
    simp [renameAllKeyFields, wfMuValClosedKeyFields, wfMuValClosed_renameAll fT fK fR h.1,
      wfMuValClosedKeyFields_renameAll fT fK fR h.2]
termination_by es _ => sizeOf es

theorem wfMuValClosedList_renameAll (fT fK fR : Nat → Nat) :
    ∀ {ts : List Ty}, wfMuValClosedList ts = true → wfMuValClosedList (renameAllList fT fK fR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [wfMuValClosedList] at h
    simp [renameAllList, wfMuValClosedList, wfMuValClosed_renameAll fT fK fR h.1,
      wfMuValClosedList_renameAll fT fK fR h.2]
termination_by ts _ => sizeOf ts

theorem wfMuValClosedFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {fs : List (PString × Ty)},
      wfMuValClosedFields fs = true → wfMuValClosedFields (renameAllFields fT fK fR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedFields] at h
    simp [renameAllFields, wfMuValClosedFields, wfMuValClosed_renameAll fT fK fR h.1,
      wfMuValClosedFields_renameAll fT fK fR h.2]
termination_by fs _ => sizeOf fs

theorem wfMuValClosedVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ {vs : List (Variance × Ty)},
      wfMuValClosedVars vs = true → wfMuValClosedVars (renameAllVarList fT fK fR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedVars] at h
    simp [renameAllVarList, wfMuValClosedVars, wfMuValClosed_renameAll fT fK fR h.1,
      wfMuValClosedVars_renameAll fT fK fR h.2]
termination_by vs _ => sizeOf vs
end

private theorem wfClosedMuBodyKeyFields_append {ar : List Nat} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar es1 = true → wfClosedMuBodyKeyFields ar es2 = true →
      wfClosedMuBodyKeyFields ar (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: _, _, h1, h2 => by
    simp [wfClosedMuBodyKeyFields] at h1 ⊢
    exact ⟨h1.1, wfClosedMuBodyKeyFields_append h1.2 h2⟩

private theorem wfMuValClosedKeyFields_append :
    ∀ {es1 es2 : List (ColKey × Ty)},
      wfMuValClosedKeyFields es1 = true → wfMuValClosedKeyFields es2 = true →
      wfMuValClosedKeyFields (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: _, _, h1, h2 => by
    simp [wfMuValClosedKeyFields] at h1 ⊢
    exact ⟨h1.1, wfMuValClosedKeyFields_append h1.2 h2⟩

mutual
theorem wfClosedMuBody_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {t : Ty}, wfClosedMuBody ar t = true → wfClosedMuBody ar (substAll σT σK σR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ => rfl
  | ar, .tvar i, _ => wfClosedMuBody_append_ar ar (ar1 := []) (hT i)
  | _, .arrow ps r, h => by
    simp [wfClosedMuBody] at h
    simp [substAll, wfClosedMuBody, substAllList_length,
      wfClosedMuBodyList_substAll (σK := σK) hT hR h.1,
      wfClosedMuBody_substAll (σK := σK) hT hR h.2]
  | _, .meth s fn, h => by
    simp [wfClosedMuBody] at h
    simp [substAll, wfClosedMuBody, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBody_substAll (σK := σK) hT hR h.2]
  | _, .forall_ b, h =>
    wfClosedMuBody_substAll (σK := σK)
      (fun | 0 => rfl | i + 1 => wfClosedMuBody_renameAll (· + 1) (· + 0) (· + 0) (hT i))
      (fun r => ⟨wfClosedMuBodySchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).1, by
        rw [renameAllSchema_ordered, renameAllSchema_isSlushTail]
        exact (hR r).2⟩)
      (t := b) h
  | _, .mu b, h =>
    wfClosedMuBody_substAll (σK := σK)
      (fun | 0 => rfl | i + 1 => wfClosedMuBody_renameAll (· + 1) (· + 0) (· + 0) (hT i))
      (fun r => ⟨wfClosedMuBodySchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).1, by
        rw [renameAllSchema_ordered, renameAllSchema_isSlushTail]
        exact (hR r).2⟩)
      (ar := []) (t := b) h
  | _, .forallKey _ b, h =>
    wfClosedMuBody_substAll (σK := liftKeySubstAll 1 σK)
      (fun i => wfClosedMuBody_renameAll (· + 0) (· + 1) (· + 0) (hT i))
      (fun r => ⟨wfClosedMuBodySchema_renameAll (· + 0) (· + 1) (· + 0) (hR r).1, by
        rw [renameAllSchema_ordered, renameAllSchema_isSlushTail]
        exact (hR r).2⟩)
      (t := b) h
  | _, .forallRow _ b, h =>
    wfClosedMuBody_substAll (σK := σK)
      (fun i => wfClosedMuBody_renameAll (· + 0) (· + 0) (· + 1) (hT i))
      (fun | 0 => ⟨rfl, rfl⟩ | r + 1 => ⟨wfClosedMuBodySchema_renameAll (· + 0) (· + 0) (· + 1) (hR r).1, by
        have hnl : ¬ (r + 1 < 1) := by omega
        simp only [liftRowSubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, shiftSchemaAll,
          renameAllSchema_ordered, renameAllSchema_isSlushTail]
        exact (hR r).2⟩)
      (t := b) h
  | _, .ref b, h | _, .rawArray b, h => wfClosedMuBody_substAll (σK := σK) hT hR (t := b) h
  | _, .tuple ts, h => wfClosedMuBodyList_substAll (σK := σK) hT hR (ts := ts) h
  | _, .record fs, h => wfClosedMuBodyFields_substAll (σK := σK) hT hR (fs := fs) h
  | ar, .openRec (.mk es tl ord), h => by
    simp only [wfClosedMuBody, Schema.ordered, Schema.tail, Bool.and_eq_true] at h
    have hordF : ord = false := by cases ord <;> simp at h ⊢
    subst hordF
    have hsch := wfClosedMuBodySchema_substAll (σK := σK) hT hR (ar := ar) (s := .mk es tl false) h.2
    cases tl with
    | closed =>
      simp [substAll, substAllSchema, wfClosedMuBody, Schema.ordered, Schema.tail, isSlushTail] at hsch ⊢
      exact hsch
    | slush _ => simp [isSlushTail] at h
    | rvar r =>
      have hr2 := (hR r).2
      cases hsr : σR r with
      | mk rEs rTl rOrd =>
        rw [hsr] at hr2
        simp only [Schema.ordered, Schema.tail, Bool.and_eq_true] at hr2
        simp [substAll, substAllSchema, hsr, wfClosedMuBody, Schema.ordered, Schema.tail, hr2.2] at hsch ⊢
        exact hsch
  | _, .table s, h | _, .row s, h => wfClosedMuBodySchema_substAll (σK := σK) hT hR (s := s) h
  | _, .data _ args, h => wfClosedMuBodyVars_substAll (σK := σK) hT hR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [wfClosedMuBody, Bool.and_eq_true] at h
    simp [substAll, wfClosedMuBody, h.1.1, wfClosedMuBodyVars_substAll (σK := σK) hT hR h.1.2,
      wfClosedMuBody_substAll (σK := σK) hT hR h.2]
  | _, .union a b, h => by
    simp [wfClosedMuBody] at h
    simp [substAll, wfClosedMuBody, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBody_substAll (σK := σK) hT hR h.2]
termination_by _ t _ => sizeOf t

theorem wfClosedMuBodySchema_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {s : Schema},
      wfClosedMuBodySchema ar s = true → wfClosedMuBodySchema ar (substAllSchema σT σK σR s) = true
  | ar, .mk es tl _, h => by
    simp [wfClosedMuBodySchema] at h
    have hes := wfClosedMuBodyKeyFields_substAll (σK := σK) hT hR h.1
    cases tl with
    | closed =>
      simp [substAllSchema, wfClosedMuBodySchema, wfClosedMuBodyRowTail, hes]
    | slush ut =>
      simp [wfClosedMuBodyRowTail] at h
      simp [substAllSchema, wfClosedMuBodySchema, wfClosedMuBodyRowTail, hes,
        wfClosedMuBody_substAll (σK := σK) hT hR h.2]
    | rvar r =>
      have hr0 := wfClosedMuBodySchema_append_ar ar (ar1 := []) (hR r).1
      cases hsr : σR r with
      | mk rEs rTl _ =>
        rw [hsr] at hr0
        simp [wfClosedMuBodySchema] at hr0
        simp [substAllSchema, hsr, wfClosedMuBodySchema, wfClosedMuBodyKeyFields_append hes hr0.1, hr0.2]
termination_by _ s _ => sizeOf s

theorem wfClosedMuBodyKeyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {es : List (ColKey × Ty)},
      wfClosedMuBodyKeyFields ar es = true → wfClosedMuBodyKeyFields ar (substAllKeyFields σT σK σR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyKeyFields] at h
    simp [substAllKeyFields, wfClosedMuBodyKeyFields, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBodyKeyFields_substAll (σK := σK) hT hR h.2]
termination_by _ es _ => sizeOf es

theorem wfClosedMuBodyList_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {ts : List Ty},
      wfClosedMuBodyList ar ts = true → wfClosedMuBodyList ar (substAllList σT σK σR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [wfClosedMuBodyList] at h
    simp [substAllList, wfClosedMuBodyList, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBodyList_substAll (σK := σK) hT hR h.2]
termination_by _ ts _ => sizeOf ts

theorem wfClosedMuBodyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {fs : List (PString × Ty)},
      wfClosedMuBodyFields ar fs = true → wfClosedMuBodyFields ar (substAllFields σT σK σR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyFields] at h
    simp [substAllFields, wfClosedMuBodyFields, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBodyFields_substAll (σK := σK) hT hR h.2]
termination_by _ fs _ => sizeOf fs

theorem wfClosedMuBodyVars_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, wfClosedMuBody [] (σT i) = true)
    (hR : ∀ r, wfClosedMuBodySchema [] (σR r) = true ∧ (!(σR r).ordered && !isSlushTail (σR r).tail) = true) :
    ∀ {ar : List Nat} {vs : List (Variance × Ty)},
      wfClosedMuBodyVars ar vs = true → wfClosedMuBodyVars ar (substAllVarList σT σK σR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [wfClosedMuBodyVars] at h
    simp [substAllVarList, wfClosedMuBodyVars, wfClosedMuBody_substAll (σK := σK) hT hR h.1,
      wfClosedMuBodyVars_substAll (σK := σK) hT hR h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem wfMuValClosed_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {t : Ty}, wfMuValClosed t = true → wfMuValClosed (substAll σT σK σR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ => rfl
  | .tvar i, _ => by dsimp only [substAll]; rw [hT i]; rfl
  | .arrow ps r, h => by
    simp [wfMuValClosed] at h
    simp [substAll, wfMuValClosed, wfMuValClosedList_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosed_substKeyOnly (σK := σK) hT hR h.2]
  | .meth s fn, h => by
    simp [wfMuValClosed] at h
    simp [substAll, wfMuValClosed, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosed_substKeyOnly (σK := σK) hT hR h.2]
  | .forall_ b, h => by
    dsimp only [substAll, wfMuValClosed] at h ⊢
    refine wfMuValClosed_substKeyOnly (σT := liftTySubstAll 1 0 0 σT) (σK := σK) (σR := liftRowSubstAll 1 0 0 σR)
      ?_ ?_ (t := b) h
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        have hnl : ¬ (i + 1 < 1) := by omega
        simp only [liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, hT i, shiftAll]
        rfl
    · intro r
      change shiftSchemaAll 1 0 0 (σR r) = .mk [] (.rvar r) false
      rw [hR r]; rfl
  | .mu b, h => by
    dsimp only [substAll, wfMuValClosed] at h ⊢
    refine wfClosedMuBody_substAll (σT := liftTySubstAll 1 0 0 σT) (σK := σK) (σR := liftRowSubstAll 1 0 0 σR)
      ?_ ?_ (ar := []) (t := b) h
    · intro i
      cases i with
      | zero => rfl
      | succ i =>
        have hnl : ¬ (i + 1 < 1) := by omega
        simp only [liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, hT i, shiftAll]
        rfl
    · intro r
      change wfClosedMuBodySchema [] (shiftSchemaAll 1 0 0 (σR r)) = true ∧
        (!(shiftSchemaAll 1 0 0 (σR r)).ordered && !isSlushTail (shiftSchemaAll 1 0 0 (σR r)).tail) = true
      rw [hR r]; exact ⟨rfl, rfl⟩
  | .forallKey _ b, h => by
    dsimp only [substAll, wfMuValClosed] at h ⊢
    refine wfMuValClosed_substKeyOnly (σT := liftTySubstAll 0 1 0 σT) (σK := liftKeySubstAll 1 σK) (σR := liftRowSubstAll 0 1 0 σR)
      ?_ ?_ (t := b) h
    · intro i
      change shiftAll 0 1 0 (σT i) = .tvar i
      rw [hT i]; rfl
    · intro r
      change shiftSchemaAll 0 1 0 (σR r) = .mk [] (.rvar r) false
      rw [hR r]; rfl
  | .forallRow _ b, h => by
    dsimp only [substAll, wfMuValClosed] at h ⊢
    refine wfMuValClosed_substKeyOnly (σT := liftTySubstAll 0 0 1 σT) (σK := σK) (σR := liftRowSubstAll 0 0 1 σR)
      ?_ ?_ (t := b) h
    · intro i
      change shiftAll 0 0 1 (σT i) = .tvar i
      rw [hT i]; rfl
    · intro r
      cases r with
      | zero => rfl
      | succ r =>
        have hnl : ¬ (r + 1 < 1) := by omega
        simp only [liftRowSubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, hR r, shiftSchemaAll]
        rfl
  | .ref b, h | .rawArray b, h => wfMuValClosed_substKeyOnly (σK := σK) hT hR (t := b) h
  | .tuple ts, h => wfMuValClosedList_substKeyOnly (σK := σK) hT hR (ts := ts) h
  | .record fs, h => wfMuValClosedFields_substKeyOnly (σK := σK) hT hR (fs := fs) h
  | .openRec (.mk es tl ord), h => by
    simp only [wfMuValClosed, Schema.ordered, Schema.tail, Bool.and_eq_true] at h
    have hordF : ord = false := by cases ord <;> simp at h ⊢
    subst hordF
    have hsch := wfMuValClosedSchema_substKeyOnly (σK := σK) hT hR (s := .mk es tl false) h.2
    cases tl with
    | closed =>
      simp [substAll, substAllSchema, wfMuValClosed, Schema.ordered, Schema.tail, isSlushTail] at hsch ⊢
      exact hsch
    | slush _ => simp [isSlushTail] at h
    | rvar r =>
      simp [substAll, substAllSchema, hR r, wfMuValClosed, Schema.ordered, Schema.tail, isSlushTail] at hsch ⊢
      exact hsch
  | .table s, h | .row s, h => wfMuValClosedSchema_substKeyOnly (σK := σK) hT hR (s := s) h
  | .data _ args, h => wfMuValClosedVars_substKeyOnly (σK := σK) hT hR (vs := args) h
  | .refine _ args _ u, h => by
    simp [wfMuValClosed] at h
    simp [substAll, wfMuValClosed, wfMuValClosedVars_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosed_substKeyOnly (σK := σK) hT hR h.2]
  | .union a b, h => by
    simp [wfMuValClosed] at h
    simp [substAll, wfMuValClosed, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosed_substKeyOnly (σK := σK) hT hR h.2]
termination_by t _ => sizeOf t

theorem wfMuValClosedSchema_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {s : Schema}, wfMuValClosedSchema s = true → wfMuValClosedSchema (substAllSchema σT σK σR s) = true
  | .mk es tl _, h => by
    simp [wfMuValClosedSchema] at h
    have hes := wfMuValClosedKeyFields_substKeyOnly (σK := σK) hT hR h.1
    cases tl with
    | closed =>
      simp [substAllSchema, wfMuValClosedSchema, wfMuValClosedRowTail, hes]
    | slush ut =>
      simp [wfMuValClosedRowTail] at h
      simp [substAllSchema, wfMuValClosedSchema, wfMuValClosedRowTail, hes,
        wfMuValClosed_substKeyOnly (σK := σK) hT hR h.2]
    | rvar r =>
      simp [substAllSchema, hR r, wfMuValClosedSchema, wfMuValClosedRowTail, hes]
termination_by s _ => sizeOf s

theorem wfMuValClosedKeyFields_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {es : List (ColKey × Ty)},
      wfMuValClosedKeyFields es = true → wfMuValClosedKeyFields (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedKeyFields] at h
    simp [substAllKeyFields, wfMuValClosedKeyFields, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosedKeyFields_substKeyOnly (σK := σK) hT hR h.2]
termination_by es _ => sizeOf es

theorem wfMuValClosedList_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {ts : List Ty}, wfMuValClosedList ts = true → wfMuValClosedList (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [wfMuValClosedList] at h
    simp [substAllList, wfMuValClosedList, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosedList_substKeyOnly (σK := σK) hT hR h.2]
termination_by ts _ => sizeOf ts

theorem wfMuValClosedFields_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {fs : List (PString × Ty)},
      wfMuValClosedFields fs = true → wfMuValClosedFields (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedFields] at h
    simp [substAllFields, wfMuValClosedFields, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosedFields_substKeyOnly (σK := σK) hT hR h.2]
termination_by fs _ => sizeOf fs

theorem wfMuValClosedVars_substKeyOnly {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, σT i = .tvar i)
    (hR : ∀ r, σR r = .mk [] (.rvar r) false) :
    ∀ {vs : List (Variance × Ty)},
      wfMuValClosedVars vs = true → wfMuValClosedVars (substAllVarList σT σK σR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [wfMuValClosedVars] at h
    simp [substAllVarList, wfMuValClosedVars, wfMuValClosed_substKeyOnly (σK := σK) hT hR h.1,
      wfMuValClosedVars_substKeyOnly (σK := σK) hT hR h.2]
termination_by vs _ => sizeOf vs
end

private theorem genValIdxMapSchema_ordered (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) (s : Schema) :
    (genValIdxMapSchema drop remap d pol s).ordered = s.ordered := by
  cases s; rfl

private theorem genValIdxMapSchema_isSlushTail (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) (s : Schema) :
    isSlushTail (genValIdxMapSchema drop remap d pol s).tail = isSlushTail s.tail := by
  cases s with
  | mk _ tl _ => cases tl <;> rfl

mutual
theorem wfMuValClosed_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {t : Ty},
      wfMuValClosed t = true → wfMuValClosed (genValIdxMap drop remap d pol t) = true
  | _, _, .num, _ | _, _, .str, _ | _, _, .singStr _, _ | _, _, .bool, _
  | _, _, .nothing, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .tvar _, _ => rfl
  | _, _, .mu _, h => h
  | d, pol, .arrow ps r, h => by
    simp [wfMuValClosed] at h
    simp [genValIdxMap, wfMuValClosed,
      wfMuValClosedList_genValIdxMap drop remap (d + 1) (flipEscapePol pol) h.1,
      wfMuValClosed_genValIdxMap drop remap (d + 1) pol h.2]
  | d, pol, .meth s fn, h => by
    simp [wfMuValClosed] at h
    simp [genValIdxMap, wfMuValClosed,
      wfMuValClosed_genValIdxMap drop remap d (flipEscapePol pol) h.1,
      wfMuValClosed_genValIdxMap drop remap d pol h.2]
  | d, pol, .forall_ b, h | d, pol, .forallKey _ b, h | d, pol, .forallRow _ b, h =>
    wfMuValClosed_genValIdxMap drop remap d pol (t := b) h
  | d, _, .ref b, h | d, _, .rawArray b, h =>
    wfMuValClosed_genValIdxMap drop remap d .inv (t := b) h
  | d, pol, .tuple ts, h => wfMuValClosedList_genValIdxMap drop remap d pol (ts := ts) h
  | d, pol, .record fs, h => by
    dsimp only [genValIdxMap]
    split
    · exact wfMuValClosedFields_genValIdxMap drop remap d pol (fs := fs) h
    · exact h
  | d, _, .openRec s, h => by
    simp only [wfMuValClosed, Bool.and_eq_true] at h
    simp [genValIdxMap, h.1.1, h.1.2, wfMuValClosed, genValIdxMapSchema_ordered, genValIdxMapSchema_isSlushTail,
      wfMuValClosedSchema_genValIdxMap drop remap d .inv h.2]
  | d, pol, .table s, h | d, pol, .row s, h => wfMuValClosedSchema_genValIdxMap drop remap d pol (s := s) h
  | d, pol, .data _ args, h => wfMuValClosedVars_genValIdxMap drop remap d pol (vs := args) h
  | d, pol, .refine _ args _ u, h => by
    simp [wfMuValClosed] at h
    dsimp only [genValIdxMap]
    split
    · exact wfMuValClosed_genValIdxMap drop remap d pol h.2
    · simp [wfMuValClosed, wfMuValClosedVars_genValIdxMap drop remap d pol h.1,
        wfMuValClosed_genValIdxMap drop remap d pol h.2]
  | d, pol, .union a b, h => by
    simp [wfMuValClosed] at h
    simp [genValIdxMap, wfMuValClosed, wfMuValClosed_genValIdxMap drop remap d pol h.1,
      wfMuValClosed_genValIdxMap drop remap d pol h.2]
termination_by _ _ t _ => sizeOf t

theorem wfMuValClosedSchema_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {s : Schema},
      wfMuValClosedSchema s = true → wfMuValClosedSchema (genValIdxMapSchema drop remap d pol s) = true
  | d, pol, .mk es tl _, h => by
    simp [wfMuValClosedSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfMuValClosedSchema, wfMuValClosedRowTail,
        wfMuValClosedKeyFields_genValIdxMap drop remap d pol h.1]
    | slush ut =>
      simp [wfMuValClosedRowTail] at h
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfMuValClosedSchema, wfMuValClosedRowTail,
        wfMuValClosedKeyFields_genValIdxMap drop remap d pol h.1,
        wfMuValClosed_genValIdxMap drop remap d pol h.2]
termination_by _ _ s _ => sizeOf s

theorem wfMuValClosedKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      wfMuValClosedKeyFields es = true → wfMuValClosedKeyFields (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp [wfMuValClosedKeyFields] at h
    simp [genValIdxMapKeyFields, wfMuValClosedKeyFields, wfMuValClosed_genValIdxMap drop remap d pol h.1,
      wfMuValClosedKeyFields_genValIdxMap drop remap d pol h.2]
termination_by _ _ es _ => sizeOf es

theorem wfMuValClosedList_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {ts : List Ty},
      wfMuValClosedList ts = true → wfMuValClosedList (genValIdxMapList drop remap d pol ts) = true
  | _, _, [], _ => rfl
  | d, pol, t :: rest, h => by
    simp [wfMuValClosedList] at h
    simp [genValIdxMapList, wfMuValClosedList, wfMuValClosed_genValIdxMap drop remap d pol h.1,
      wfMuValClosedList_genValIdxMap drop remap d pol h.2]
termination_by _ _ ts _ => sizeOf ts

theorem wfMuValClosedFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      wfMuValClosedFields fs = true → wfMuValClosedFields (genValIdxMapFields drop remap d pol fs) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp [wfMuValClosedFields] at h
    simp [genValIdxMapFields, wfMuValClosedFields, wfMuValClosed_genValIdxMap drop remap d pol h.1,
      wfMuValClosedFields_genValIdxMap drop remap d pol h.2]
termination_by _ _ fs _ => sizeOf fs

theorem wfMuValClosedVars_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      wfMuValClosedVars vs = true → wfMuValClosedVars (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, [], _ => rfl
  | d, pol, (v, t) :: rest, h => by
    simp [wfMuValClosedVars] at h
    simp [genValIdxMapVarList, wfMuValClosedVars,
      wfMuValClosed_genValIdxMap drop remap d (combineEscapePol pol v) h.1,
      wfMuValClosedVars_genValIdxMap drop remap d pol h.2]
termination_by _ _ vs _ => sizeOf vs
end

mutual
theorem wfArrowParams_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {t : Ty},
      wfRecDistinct t = true →
      wfMuValClosed t = true →
      wfArrowParams (ar_pre ++ ar1) t = true →
      wfArrowParams (ar_pre ++ ar2) (genValIdxMap drop remap ar_pre.length pol t) = true
  | _, _, .num, _, _, _ | _, _, .str, _, _, _ | _, _, .singStr _, _, _, _ | _, _, .bool, _, _, _
  | _, _, .nothing, _, _, _ | _, _, .top, _, _, _ | _, _, .bot, _, _, _ | _, _, .tvar _, _, _, _ => rfl
  | _, _, .mu _, _, _, h => h
  | ar_pre, pol, .arrow ps r, hrd, hmc, h => by
    simp [wfRecDistinct] at hrd; simp [wfMuValClosed] at hmc; simp [wfArrowParams] at h
    have hps := wfArrowParamsList_genValIdxMap drop remap ar1 ar2 hremap (ps.length :: ar_pre) (flipEscapePol pol)
      hrd.1 hmc.1 h.1
    have hr := wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap (ps.length :: ar_pre) pol
      hrd.2 hmc.2 h.2
    simp only [List.length_cons, List.cons_append] at hps hr
    simp [genValIdxMap, wfArrowParams, genValIdxMapList_length, hps, hr]
  | ar_pre, pol, .meth s fn, hrd, hmc, h => by
    simp [wfRecDistinct] at hrd; simp [wfMuValClosed] at hmc; simp [wfArrowParams] at h
    simp [genValIdxMap, wfArrowParams,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre (flipEscapePol pol) hrd.1 hmc.1 h.1,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
  | ar_pre, pol, .forall_ b, hrd, hmc, h | ar_pre, pol, .forallKey _ b, hrd, hmc, h
  | ar_pre, pol, .forallRow _ b, hrd, hmc, h =>
    wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol (t := b) hrd hmc h
  | ar_pre, _, .ref b, hrd, hmc, h | ar_pre, _, .rawArray b, hrd, hmc, h =>
    wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre .inv (t := b) hrd hmc h
  | ar_pre, pol, .tuple ts, hrd, hmc, h =>
    wfArrowParamsList_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol (ts := ts) hrd hmc h
  | ar_pre, pol, .record fs, hrd, hmc, h => by
    simp [wfRecDistinct] at hrd
    simp [genValIdxMap, hrd.1, wfArrowParams,
      wfArrowParamsFields_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc h]
  | ar_pre, _, .openRec s, hrd, hmc, h => by
    simp only [wfMuValClosed, Bool.and_eq_true] at hmc
    simp [genValIdxMap, hmc.1.1, hmc.1.2, wfArrowParams,
      wfArrowParamsSchema_genValIdxMap drop remap ar1 ar2 hremap ar_pre .inv hrd hmc.2 h]
  | ar_pre, pol, .table s, hrd, hmc, h | ar_pre, pol, .row s, hrd, hmc, h =>
    wfArrowParamsSchema_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol (s := s) hrd hmc h
  | ar_pre, pol, .data _ args, hrd, hmc, h =>
    wfArrowParamsVars_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol (vs := args) hrd hmc h
  | ar_pre, pol, .refine _ args vas u, hrd, hmc, h => by
    simp [wfRecDistinct] at hrd; simp [wfMuValClosed] at hmc
    simp only [wfArrowParams, Bool.and_eq_true] at h
    dsimp only [genValIdxMap]
    split
    · exact wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2
    · have hvas : (vas.map (remap ar_pre.length)).all (isWfArrowParamValIdx (ar_pre ++ ar2)) = true :=
        List.all_eq_true.mpr (fun vi' hvi' => by
          rcases List.mem_map.mp hvi' with ⟨vi, hvi, rfl⟩
          exact hremap ar_pre vi (List.all_eq_true.mp h.1.1 vi hvi))
      simp [wfArrowParams, hvas,
        wfArrowParamsVars_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1.2,
        wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
  | ar_pre, pol, .union a b, hrd, hmc, h => by
    simp [wfRecDistinct] at hrd; simp [wfMuValClosed] at hmc; simp [wfArrowParams] at h
    simp [genValIdxMap, wfArrowParams,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ t _ _ _ => sizeOf t

theorem wfArrowParamsSchema_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {s : Schema},
      wfRecDistinctSchema s = true →
      wfMuValClosedSchema s = true →
      wfArrowParamsSchema (ar_pre ++ ar1) s = true →
      wfArrowParamsSchema (ar_pre ++ ar2) (genValIdxMapSchema drop remap ar_pre.length pol s) = true
  | ar_pre, pol, .mk es tl _, hrd, hmc, h => by
    simp [wfRecDistinctSchema] at hrd; simp [wfMuValClosedSchema] at hmc; simp [wfArrowParamsSchema] at h
    cases tl with
    | closed | rvar _ =>
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfArrowParamsKeyFields_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1]
    | slush ut =>
      simp [wfRecDistinctRowTail] at hrd; simp [wfMuValClosedRowTail] at hmc; simp [wfArrowParamsRowTail] at h
      simp [genValIdxMapSchema, genValIdxMapRowTail, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfArrowParamsKeyFields_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1,
        wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ s _ _ _ => sizeOf s

theorem wfArrowParamsKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      wfRecDistinctKeyFields es = true →
      wfMuValClosedKeyFields es = true →
      wfArrowParamsKeyFields (ar_pre ++ ar1) es = true →
      wfArrowParamsKeyFields (ar_pre ++ ar2) (genValIdxMapKeyFields drop remap ar_pre.length pol es) = true
  | _, _, [], _, _, _ => rfl
  | ar_pre, pol, (_, t) :: rest, hrd, hmc, h => by
    simp [wfRecDistinctKeyFields] at hrd; simp [wfMuValClosedKeyFields] at hmc; simp [wfArrowParamsKeyFields] at h
    simp [genValIdxMapKeyFields, wfArrowParamsKeyFields,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1,
      wfArrowParamsKeyFields_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ es _ _ _ => sizeOf es

theorem wfArrowParamsList_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {ts : List Ty},
      wfRecDistinctList ts = true →
      wfMuValClosedList ts = true →
      wfArrowParamsList (ar_pre ++ ar1) ts = true →
      wfArrowParamsList (ar_pre ++ ar2) (genValIdxMapList drop remap ar_pre.length pol ts) = true
  | _, _, [], _, _, _ => rfl
  | ar_pre, pol, t :: rest, hrd, hmc, h => by
    simp [wfRecDistinctList] at hrd; simp [wfMuValClosedList] at hmc; simp [wfArrowParamsList] at h
    simp [genValIdxMapList, wfArrowParamsList,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1,
      wfArrowParamsList_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ ts _ _ _ => sizeOf ts

theorem wfArrowParamsFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      wfRecDistinctFields fs = true →
      wfMuValClosedFields fs = true →
      wfArrowParamsFields (ar_pre ++ ar1) fs = true →
      wfArrowParamsFields (ar_pre ++ ar2) (genValIdxMapFields drop remap ar_pre.length pol fs) = true
  | _, _, [], _, _, _ => rfl
  | ar_pre, pol, (_, t) :: rest, hrd, hmc, h => by
    simp [wfRecDistinctFields] at hrd; simp [wfMuValClosedFields] at hmc; simp [wfArrowParamsFields] at h
    simp [genValIdxMapFields, wfArrowParamsFields,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.1 hmc.1 h.1,
      wfArrowParamsFields_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ fs _ _ _ => sizeOf fs

theorem wfArrowParamsVars_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true) :
    ∀ (ar_pre : List Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      wfRecDistinctVars vs = true →
      wfMuValClosedVars vs = true →
      wfArrowParamsVars (ar_pre ++ ar1) vs = true →
      wfArrowParamsVars (ar_pre ++ ar2) (genValIdxMapVarList drop remap ar_pre.length pol vs) = true
  | _, _, [], _, _, _ => rfl
  | ar_pre, pol, (v, t) :: rest, hrd, hmc, h => by
    simp [wfRecDistinctVars] at hrd; simp [wfMuValClosedVars] at hmc; simp [wfArrowParamsVars] at h
    simp [genValIdxMapVarList, wfArrowParamsVars,
      wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap ar_pre (combineEscapePol pol v) hrd.1 hmc.1 h.1,
      wfArrowParamsVars_genValIdxMap drop remap ar1 ar2 hremap ar_pre pol hrd.2 hmc.2 h.2]
termination_by _ _ vs _ _ _ => sizeOf vs
end

theorem wfSemTy_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (ar1 ar2 : List Nat)
    (hremap : ∀ (ar_pre : List Nat) (vi : ValIndex),
      isWfArrowParamValIdx (ar_pre ++ ar1) vi = true →
      isWfArrowParamValIdx (ar_pre ++ ar2) (remap ar_pre.length vi) = true)
    (pol : EscapePol) {t : Ty} (h : WfSemTy Δ ar1 t = true) :
    WfSemTy Δ ar2 (genValIdxMap drop remap 0 pol t) = true := by
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨wfExtra_genValIdxMap drop remap 0 pol h.1.1.1,
    wfRecDistinct_genValIdxMap drop remap 0 pol h.1.1.2⟩,
    wfArrowParams_genValIdxMap drop remap ar1 ar2 hremap [] pol h.1.1.2 h.2 h.1.2⟩,
    wfMuValClosed_genValIdxMap drop remap 0 pol h.2⟩

theorem wfSemTy_shiftValTy {Δ : Adts} (n : Nat) {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ ar t = true) : WfSemTy Δ ar (shiftValTy n t) = true := by
  dsimp only [shiftValTy]
  split
  · exact h
  · rw [mapValIdxInTy_eq_genVal]
    refine wfSemTy_genValIdxMap (fun _ _ => false) (fun _ => shiftValIdx n) ar ar ?_ .inv h
    intro _ vi hvi
    cases vi <;> exact hvi

theorem wfSemList_map_shiftValTy {Δ : Adts} (n : Nat) {ar : List Nat} :
    ∀ {ts : List Ty}, WfSemList Δ ar ts = true → WfSemList Δ ar (ts.map (shiftValTy n)) = true
  | [], _ => rfl
  | t :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, wfSemList_cons, Bool.and_eq_true]
    exact ⟨wfSemTy_shiftValTy n h.1, wfSemList_map_shiftValTy n h.2⟩

theorem wfSemTy_exitValBinders {Δ : Adts} (k : Nat) (pol : EscapePol) {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ ar t = true) : WfSemTy Δ ar (exitValBindersInTy k pol t) = true := by
  rw [exitValBindersInTy_eq_genVal k 0 pol t]
  refine wfSemTy_genValIdxMap (exitDropValFn k) (exitRemapValFn k) ar ar ?_ pol h
  intro _ vi hvi
  cases vi with
  | «local» i =>
    dsimp only [exitRemapValFn]
    split <;> rfl
  | _ => exact hvi

theorem wfSemTy_openArrowTy {Δ : Adts} (m : Nat) {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ (m :: ar) t = true) : WfSemTy Δ ar (openArrowTy m 0 t) = true := by
  dsimp only [openArrowTy]
  rw [mapValIdxInTy_eq_genVal]
  refine wfSemTy_genValIdxMap (fun _ _ => false) (openArrowValIdx m 0) (m :: ar) ar ?_ .inv h
  intro ar_pre vi hvi
  cases vi with
  | param ad p =>
    dsimp only [openArrowValIdx, isWfArrowParamValIdx] at hvi ⊢
    rw [Nat.zero_add]
    by_cases hlt : ad < ar_pre.length
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hvi ⊢; exact hvi
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (ad == ar_pre.length) = true
      · simp only [heq, ↓reduceIte]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : ad ≠ ar_pre.length := fun hc => heq (by simp [hc])
        have hgt : ar_pre.length < ad := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
        have hge1 : ar_pre.length ≤ ad - 1 := by omega
        have hge0 : ar_pre.length ≤ ad := Nat.le_of_lt hgt
        rw [List.getElem?_append_right hge1]
        rw [List.getElem?_append_right hge0] at hvi
        have hsub : ad - ar_pre.length = (ad - 1 - ar_pre.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hvi
        exact hvi
  | _ => rfl

theorem wfSemList_map_openArrowTy {Δ : Adts} (m : Nat) {ar : List Nat} :
    ∀ {ts : List Ty}, WfSemList Δ (m :: ar) ts = true → WfSemList Δ ar (ts.map (openArrowTy m 0)) = true
  | [], _ => rfl
  | t :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, wfSemList_cons, Bool.and_eq_true]
    exact ⟨wfSemTy_openArrowTy m h.1, wfSemList_map_openArrowTy m h.2⟩

theorem wfSemTy_closeArrowTy {Δ : Adts} (m : Nat) {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ ar t = true) : WfSemTy Δ (m :: ar) (closeArrowTy m 0 t) = true := by
  dsimp only [closeArrowTy]
  rw [mapValIdxInTy_eq_genVal]
  refine wfSemTy_genValIdxMap (fun _ _ => false) (closeArrowValIdx m 0) ar (m :: ar) ?_ .inv h
  intro ar_pre vi hvi
  cases vi with
  | «local» i =>
    dsimp only [closeArrowValIdx]
    rw [Nat.zero_add]
    by_cases hlt : i < m
    · simp only [hlt, ↓reduceIte]; dsimp only [isWfArrowParamValIdx]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
      exact decide_eq_true hlt
    · simp [hlt, isWfArrowParamValIdx]
  | param ad p =>
    dsimp only [closeArrowValIdx, isWfArrowParamValIdx] at hvi ⊢
    rw [Nat.zero_add]
    by_cases hlt : ad < ar_pre.length
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hvi ⊢; exact hvi
    · simp only [hlt, ↓reduceIte]
      have hge0 : ar_pre.length ≤ ad := Nat.le_of_not_lt hlt
      have hge1 : ar_pre.length ≤ ad + 1 := Nat.le_succ_of_le hge0
      rw [List.getElem?_append_right hge1]
      rw [List.getElem?_append_right hge0] at hvi
      have hsub : ad + 1 - ar_pre.length = (ad - ar_pre.length) + 1 := by omega
      rw [hsub, List.getElem?_cons_succ]
      exact hvi
  | _ => rfl

theorem wfSemTy_substArrowParams {Δ : Adts} {actuals : List (Option ValIndex)} {m : Nat} {ar : List Nat}
    (hact : ∀ (p : Nat) (repl : ValIndex), actuals[p]? = some (some repl) → isWfArrowParamValIdx ar repl = true)
    (pol : EscapePol) {t : Ty}
    (h : WfSemTy Δ (m :: ar) t = true) :
    WfSemTy Δ ar (substArrowParamsInTy actuals 0 pol t) = true := by
  rw [substArrowParamsInTy_eq_genVal actuals 0 pol t]
  refine wfSemTy_genValIdxMap (substParamDropValFn actuals) (substParamRemapValFn actuals) (m :: ar) ar ?_ pol h
  intro ar_pre vi hvi
  cases vi with
  | param ad p =>
    dsimp only [substParamRemapValFn, isWfArrowParamValIdx] at hvi ⊢
    by_cases hlt : ad < ar_pre.length
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem?_append_left hlt] at hvi ⊢; exact hvi
    · simp only [hlt, ↓reduceIte]
      by_cases heq : (ad == ar_pre.length) = true
      · simp only [heq, ↓reduceIte]
        cases ha : actuals[p]? with
        | none => rfl
        | some optR =>
          cases optR with
          | none => rfl
          | some repl =>
            have hr := hact p repl ha
            cases repl with
            | param outerAd outerP =>
              dsimp only [isWfArrowParamValIdx] at hr ⊢
              have hadd : outerAd + ar_pre.length = ar_pre.length + outerAd := Nat.add_comm _ _
              rw [hadd, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              exact hr
            | _ => rfl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        have hne : ad ≠ ar_pre.length := fun hc => heq (by simp [hc])
        have hgt : ar_pre.length < ad := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
        have hge1 : ar_pre.length ≤ ad - 1 := by omega
        have hge0 : ar_pre.length ≤ ad := Nat.le_of_lt hgt
        rw [List.getElem?_append_right hge1]
        rw [List.getElem?_append_right hge0] at hvi
        have hsub : ad - ar_pre.length = (ad - 1 - ar_pre.length) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ] at hvi
        exact hvi
  | _ => rfl

theorem wfSemList_substArrowParams {Δ : Adts} {actuals : List (Option ValIndex)} {m : Nat} {ar : List Nat}
    (hact : ∀ (p : Nat) (repl : ValIndex), actuals[p]? = some (some repl) → isWfArrowParamValIdx ar repl = true)
    (pol : EscapePol) :
    ∀ {ts : List Ty}, WfSemList Δ (m :: ar) ts = true →
      WfSemList Δ ar (substArrowParamsInTyList actuals 0 pol ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [substArrowParamsInTyList]
    rw [wfSemList_cons, Bool.and_eq_true]
    exact ⟨wfSemTy_substArrowParams hact pol h.1, wfSemList_substArrowParams hact pol h.2⟩

theorem wfSemTy_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ ar t = true) : WfSemTy Δ ar (renameAll fT fK fR t) = true := by
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨wfExtra_renameAll fT fK fR h.1.1.1, wfRecDistinct_renameAll fT fK fR h.1.1.2⟩,
    wfArrowParams_renameAll fT fK fR h.1.2⟩, wfMuValClosed_renameAll fT fK fR h.2⟩

theorem wfSemList_map_shiftAll {Δ : Adts} (dt dk dr : Nat) {ar : List Nat} :
    ∀ {ts : List Ty}, WfSemList Δ ar ts = true → WfSemList Δ ar (ts.map (shiftAll dt dk dr)) = true
  | [], _ => rfl
  | t :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, shiftAll, wfSemList_cons, Bool.and_eq_true]
    exact ⟨wfSemTy_renameAll (· + dt) (· + dk) (· + dr) h.1, wfSemList_map_shiftAll dt dk dr h.2⟩

theorem wfSemPreTy_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfSemPreTy Δ [] (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfSemPreSchema Δ [] (σR r) = true ∧ noOrderedRvarSchema (σR r) = true)
    {ar : List Nat} {t : Ty} (h : WfSemPreTy Δ ar t = true) :
    WfSemPreTy Δ ar (substAll σT σK σR t) = true := by
  simp only [WfSemPreTy, Bool.and_eq_true] at h ⊢
  have hTe : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true :=
    fun i => by
      have hi := (hT i).1; simp only [WfSemPreTy, Bool.and_eq_true] at hi
      exact ⟨hi.1.1, wfArrowParams_noFreeArrowParam (ar := []) hi.2, (hT i).2⟩
  have hRe : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true :=
    fun r => by
      have hr := (hR r).1; simp only [WfSemPreSchema, Bool.and_eq_true] at hr
      exact ⟨hr.1.1, wfArrowParamsSchema_noFreeArrowParam (ar := []) hr.2, (hR r).2⟩
  have hTd : ∀ i, wfRecDistinct (σT i) = true := fun i => by
    have hi := (hT i).1; simp only [WfSemPreTy, Bool.and_eq_true] at hi; exact hi.1.2
  have hRd : ∀ r, wfRecDistinctSchema (σR r) = true := fun r => by
    have hr := (hR r).1; simp only [WfSemPreSchema, Bool.and_eq_true] at hr; exact hr.1.2
  have hTa : ∀ i, wfArrowParams [] (σT i) = true := fun i => by
    have hi := (hT i).1; simp only [WfSemPreTy, Bool.and_eq_true] at hi; exact hi.2
  have hRa : ∀ r, wfArrowParamsSchema [] (σR r) = true := fun r => by
    have hr := (hR r).1; simp only [WfSemPreSchema, Bool.and_eq_true] at hr; exact hr.2
  exact ⟨⟨wfExtra_substAll hTe hRe h.1.1, wfRecDistinct_substAll hTd hRd h.1.2⟩,
    wfArrowParams_substAll hTa hRa h.2⟩

theorem wfSemPreTy_substTy0 {Δ : Adts} {u t : Ty} {ar : List Nat}
    (hu : WfSemPreTy Δ [] u = true) (hord : noOrderedRvar u = true)
    (ht : WfSemPreTy Δ ar t = true) :
    WfSemPreTy Δ ar (substTy0 u t) = true := by
  dsimp only [substTy0, substTyList, substTy]
  refine wfSemPreTy_substAll (fun | 0 => ⟨hu, hord⟩ | _ + 1 => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) ht

theorem wfSemPreTy_substTyList {Δ : Adts} {ts : List Ty} {t : Ty} {ar : List Nat}
    (hts : ∀ x ∈ ts, WfSemPreTy Δ [] x = true ∧ noOrderedRvar x = true)
    (ht : WfSemPreTy Δ ar t = true) :
    WfSemPreTy Δ ar (substTyList ts t) = true := by
  dsimp only [substTyList, substTy]
  refine wfSemPreTy_substAll (fun i => ?_) (fun _ => ⟨rfl, rfl⟩) ht
  cases hg : ts[i]? with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact hts x (List.mem_of_getElem? hg)

theorem wfSemTy_substKey0 {Δ : Adts} (k : ColKey) {ar : List Nat} {t : Ty}
    (ht : WfSemTy Δ ar t = true) :
    WfSemTy Δ ar (substKey0 k t) = true := by
  simp only [WfSemTy, Bool.and_eq_true] at ht ⊢
  exact ⟨wfSemPreTy_substAll (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) ht.1,
    wfMuValClosed_substKeyOnly (fun _ => rfl) (fun _ => rfl) ht.2⟩

theorem wfSemPreTy_substRow0 {Δ : Adts} {sch : Schema} {t : Ty} {ar : List Nat}
    (hsch : WfSemPreSchema Δ [] sch = true) (hord : noOrderedRvarSchema sch = true)
    (ht : WfSemPreTy Δ ar t = true) :
    WfSemPreTy Δ ar (substRow0 sch t) = true := by
  dsimp only [substRow0]
  refine wfSemPreTy_substAll (fun _ => ⟨rfl, rfl⟩)
    (fun | 0 => ?_ | _ + 1 => ⟨rfl, rfl⟩) ht
  cases sch with
  | mk es tl ord =>
    dsimp only [substRowEnv0, Schema.withOrdered]
    refine ⟨hsch, ?_⟩
    cases tl <;> simp_all [noOrderedRvarSchema]

theorem wfSemTy_mu_unfold {Δ : Adts} {ΓK ΓR : List (List ColKey)} {ar : List Nat} {body : Ty}
    (hsep : SepTy ΓK ΓR (.mu body) = true)
    (hsem : WfSemTy Δ ar (.mu body) = true) :
    WfSemTy Δ ar (substTy0 (.mu body) body) = true := by
  have hsem0 : WfSemPreTy Δ [] (.mu body) = true := by
    simp only [WfSemTy, WfSemPreTy, wfArrowParams, Bool.and_eq_true] at hsem ⊢
    exact hsem.1
  have hbodyPre : WfSemPreTy Δ ar body = true := by
    have h1 := hsem
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      Bool.and_eq_true] at h1
    have hba : wfArrowParams ar body = true := wfArrowParams_append_ar ar (ar1 := []) h1.1.2
    simp only [WfSemPreTy, WfExtraTy, Bool.and_eq_true]
    exact ⟨⟨⟨h1.1.1.1.1.1, h1.1.1.1.2.2⟩, h1.1.1.2⟩, hba⟩
  have hpre := wfSemPreTy_substTy0 hsem0 (sepTy_noOrderedRvar (.mu body) hsep) hbodyPre
  have hmcBody : wfClosedMuBody [] body = true := by
    simp only [WfSemTy, wfMuValClosed, Bool.and_eq_true] at hsem; exact hsem.2
  have hmcUnf : wfClosedMuBody [] (substTy0 (.mu body) body) = true := by
    dsimp only [substTy0, substTyList, substTy]
    exact wfClosedMuBody_substAll (fun | 0 => hmcBody | _ + 1 => rfl) (fun _ => ⟨rfl, rfl⟩) hmcBody
  simp [WfSemTy, hpre, wfClosedMuBody_to_wfMuValClosed hmcUnf]

theorem wfSemTy_unfoldRefineHead {Δ : Adts} {ar : List Nat} :
    ∀ {t : Ty}, WfSemTy Δ ar t = true → WfSemTy Δ ar (unfoldRefineHead t) = true
  | .refine _ _ _ u, h => by
    have hu : WfSemTy Δ ar u = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        wfMuValClosed, Bool.and_eq_true] at h ⊢
      exact ⟨⟨⟨⟨h.1.1.1.1.2, h.1.1.1.2.2⟩, h.1.1.2.2⟩, h.1.2.2⟩, h.2.2⟩
    exact wfSemTy_unfoldRefineHead (t := u) hu
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h | .tvar _, h
  | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h | .mu _, h
  | .tuple _, h | .record _, h | .openRec _, h | .table _, h | .row _, h | .ref _, h | .rawArray _, h
  | .data _ _, h | .union _ _, h => h

theorem wfSemList_append {Δ : Adts} {ar : List Nat} :
    ∀ {ts1 ts2 : List Ty}, WfSemList Δ ar ts1 = true → WfSemList Δ ar ts2 = true →
      WfSemList Δ ar (ts1 ++ ts2) = true
  | [], _, _, h2 => h2
  | t :: rest, _, h1, h2 => by
    rw [wfSemList_cons] at h1
    simp only [Bool.and_eq_true] at h1
    simp only [List.cons_append, wfSemList_cons, Bool.and_eq_true]
    exact ⟨h1.1, wfSemList_append h1.2 h2⟩

theorem wfSemKeyFields_append {Δ : Adts} {ar : List Nat} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      WfSemKeyFields Δ ar es1 = true → WfSemKeyFields Δ ar es2 = true →
      WfSemKeyFields Δ ar (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: rest, _, h1, h2 => by
    rw [wfSemKeyFields_cons] at h1
    simp only [Bool.and_eq_true] at h1
    simp only [List.cons_append, wfSemKeyFields_cons, Bool.and_eq_true]
    exact ⟨h1.1, wfSemKeyFields_append h1.2 h2⟩

theorem wfSemTy_of_getElem {Δ : Adts} {ar : List Nat} :
    ∀ {ts : List Ty} {i : Nat} {t : Ty}, WfSemList Δ ar ts = true → ts[i]? = some t → WfSemTy Δ ar t = true
  | [], _, _, _, hg => by simp at hg
  | t0 :: rest, i, t, h, hg => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simp at hg; subst hg; exact h.1
    | succ j => exact wfSemTy_of_getElem h.2 hg

theorem wfSemTy_lookupField {Δ : Adts} {ar : List Nat} :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      WfSemFields Δ ar fs = true → lookupField fs k = some t → WfSemTy Δ ar t = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t0) :: rest, k, _, h, hlk => by
    rw [wfSemFields_cons] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [lookupField] at hlk
    split at hlk
    · cases hlk; exact h.1
    · exact wfSemTy_lookupField h.2 hlk

theorem wfSemTy_lookupColKey {Δ : Adts} {ar : List Nat} :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      WfSemKeyFields Δ ar es = true → lookupColKey es k = some t → WfSemTy Δ ar t = true
  | [], _, _, _, hlk => by cases hlk
  | (ck0, t0) :: rest, k, _, h, hlk => by
    rw [wfSemKeyFields_cons] at h
    simp only [Bool.and_eq_true] at h
    dsimp only [lookupColKey] at hlk
    split at hlk
    · cases hlk; exact h.1
    · exact wfSemTy_lookupColKey h.2 hlk

theorem wfSemTy_joinTyList {Δ : Adts} {ar : List Nat} :
    ∀ {ts : List Ty}, WfSemList Δ ar ts = true → WfSemTy Δ ar (joinTyList ts) = true
  | [], _ => rfl
  | [t], h => wfSemTy_of_getElem (i := 0) h rfl
  | t :: b :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    have ht := h.1
    have hr := wfSemTy_joinTyList h.2
    dsimp only [joinTyList]
    split
    · exact hr
    · split
      · exact ht
      · simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at ht hr
        simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
          wfMuValClosed, ht, hr]

theorem wfSemList_of_keyFields {Δ : Adts} {ar : List Nat} :
    ∀ {es : List (ColKey × Ty)}, WfSemKeyFields Δ ar es = true → WfSemList Δ ar (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    rw [wfSemKeyFields_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, wfSemList_cons, Bool.and_eq_true]
    exact ⟨h.1, wfSemList_of_keyFields h.2⟩

theorem wfSemTy_schemaSlushRetTy {Δ : Adts} {ar : List Nat} {s : Schema} {u : Ty}
    (hs : WfSemSchema Δ ar s = true) (hu : WfSemTy Δ ar u = true) :
    WfSemTy Δ ar (schemaSlushRetTy s u) = true := by
  cases s with
  | mk es tl ord =>
    have hes0 : WfSemKeyFields Δ ar es = true := by
      simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
      simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hs.1.1.1.1.1, hs.1.1.1.2.1⟩, hs.1.1.2.1⟩, hs.1.2.1⟩, hs.2.1⟩
    have hlist : WfSemList Δ ar (u :: es.map Prod.snd) = true := by
      rw [wfSemList_cons, Bool.and_eq_true]
      exact ⟨hu, wfSemList_of_keyFields hes0⟩
    exact wfSemTy_joinTyList hlist

theorem wfSemTy_schemaTailColsTy {Δ : Adts} {ar : List Nat} {s : Schema}
    (hs : WfSemSchema Δ ar s = true) :
    WfSemTy Δ ar (schemaTailColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | closed | rvar _ => rfl
    | slush u =>
      simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, wfRecDistinctSchema, wfRecDistinctRowTail, wfArrowParamsSchema,
        wfArrowParamsRowTail, wfMuValClosedSchema, wfMuValClosedRowTail, Bool.and_eq_true] at hs
      simp [schemaTailColsTy, Schema.tail, WfSemTy, WfSemPreTy, WfExtraTy,
        hs.1.1.1.1.2, hs.1.1.1.2.2, hs.1.1.2.2, hs.1.2.2, hs.2.2]

theorem wfSemTy_schemaAllColsTy {Δ : Adts} {ar : List Nat} {s : Schema}
    (hs : WfSemSchema Δ ar s = true) :
    WfSemTy Δ ar (schemaAllColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | rvar _ => rfl
    | closed =>
      have hes0 : WfSemKeyFields Δ ar es = true := by
        simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
          wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
        simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true]
        exact ⟨⟨⟨⟨hs.1.1.1.1.1, hs.1.1.1.2.1⟩, hs.1.1.2.1⟩, hs.1.2.1⟩, hs.2.1⟩
      exact wfSemTy_joinTyList (wfSemList_of_keyFields hes0)
    | slush u =>
      exact wfSemTy_schemaSlushRetTy hs (wfSemTy_schemaTailColsTy hs)

theorem wfSemSchema_withOrdered {Δ : Adts} {ar : List Nat} {s : Schema} (ord : Bool)
    (hs : WfSemSchema Δ ar s = true) :
    WfSemSchema Δ ar (s.withOrdered ord) = true := by
  cases s; exact hs

theorem wfSemFields_append {Δ : Adts} {ar : List Nat} :
    ∀ {fs1 fs2 : List (PString × Ty)},
      WfSemFields Δ ar fs1 = true → WfSemFields Δ ar fs2 = true →
      WfSemFields Δ ar (fs1 ++ fs2) = true
  | [], _, _, h2 => h2
  | (_, _) :: rest, _, h1, h2 => by
    rw [wfSemFields_cons] at h1
    simp only [Bool.and_eq_true] at h1
    simp only [List.cons_append, wfSemFields_cons, Bool.and_eq_true]
    exact ⟨h1.1, wfSemFields_append h1.2 h2⟩

private theorem replaceRecordFields_fst (updTys : List (PString × Ty)) :
    ∀ (baseFs : List (PString × Ty)), (replaceRecordFields updTys baseFs).map Prod.fst = baseFs.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => by
    dsimp only [replaceRecordFields]
    cases lookupField updTys k <;> exact congrArg (k :: ·) (replaceRecordFields_fst updTys rest)

private theorem wfSemFields_replaceRecordFields {Δ : Adts} {ar : List Nat} {updTys : List (PString × Ty)}
    (hupd : WfSemFields Δ ar updTys = true) :
    ∀ {baseFs : List (PString × Ty)},
      WfSemFields Δ ar baseFs = true → WfSemFields Δ ar (replaceRecordFields updTys baseFs) = true
  | [], _ => rfl
  | (k, t) :: rest, hbase => by
    rw [wfSemFields_cons] at hbase
    simp only [Bool.and_eq_true] at hbase
    have hr := wfSemFields_replaceRecordFields hupd hbase.2
    dsimp only [replaceRecordFields]
    cases hlk : lookupField updTys k with
    | none =>
      rw [wfSemFields_cons, Bool.and_eq_true]
      exact ⟨hbase.1, hr⟩
    | some u =>
      rw [wfSemFields_cons, Bool.and_eq_true]
      exact ⟨wfSemTy_lookupField hupd hlk, hr⟩

private theorem wfSemFields_appendNewRecordFields {Δ : Adts} {ar : List Nat} (baseFs : List (PString × Ty)) :
    ∀ {updTys : List (PString × Ty)},
      WfSemFields Δ ar updTys = true → WfSemFields Δ ar (appendNewRecordFields baseFs updTys) = true
  | [], _ => rfl
  | (k, u) :: rest, hupd => by
    rw [wfSemFields_cons] at hupd
    simp only [Bool.and_eq_true] at hupd
    have hr := wfSemFields_appendNewRecordFields baseFs hupd.2
    dsimp only [appendNewRecordFields]
    cases lookupField baseFs k with
    | some _ => exact hr
    | none =>
      rw [wfSemFields_cons, Bool.and_eq_true]
      exact ⟨hupd.1, hr⟩

private theorem lookupField_isSome_of_mem_fst :
    ∀ {fs : List (PString × Ty)} {k : PString}, k ∈ fs.map Prod.fst → (lookupField fs k).isSome = true
  | [], _, hm => by cases hm
  | (k', _) :: rest, k, hm => by
    dsimp only [lookupField]
    by_cases heq : (k' == k) = true
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_map.mp hm with ⟨⟨k0, _⟩, hmem, rfl⟩
      rcases List.mem_cons.mp hmem with heq0 | hrest
      · rcases Prod.mk.inj heq0 with ⟨rfl, _⟩; simp at heq
      · exact lookupField_isSome_of_mem_fst (List.mem_map.mpr ⟨_, hrest, rfl⟩)

private theorem appendNewRecordFields_fst_sub (baseFs : List (PString × Ty)) :
    ∀ {updTys : List (PString × Ty)} {k : PString},
      k ∈ (appendNewRecordFields baseFs updTys).map Prod.fst →
      k ∈ updTys.map Prod.fst ∧ lookupField baseFs k = none
  | [], _, hm => by cases hm
  | (k0, _) :: rest, k, hm => by
    dsimp only [appendNewRecordFields] at hm
    cases hlk : lookupField baseFs k0 with
    | some _ =>
      rw [hlk] at hm
      obtain ⟨h1, h2⟩ := appendNewRecordFields_fst_sub baseFs hm
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    | none =>
      rw [hlk] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨List.mem_cons_self, hlk⟩
      · obtain ⟨h1, h2⟩ := appendNewRecordFields_fst_sub baseFs hrest
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

private theorem contains_false_of_not_mem :
    ∀ {xs : List PString} {k : PString}, k ∉ xs → xs.contains k = false
  | [], _, _ => rfl
  | x :: rest, k, hnm => by
    have hne : (k == x) = false := by
      cases h0 : (k == x) with
      | false => rfl
      | true => exact False.elim (hnm (LawfulBEq.eq_of_beq h0 ▸ List.mem_cons_self))
    have hr := contains_false_of_not_mem (fun hm => hnm (List.mem_cons_of_mem _ hm))
    dsimp only [List.contains, List.elem]
    rw [hne]
    exact hr

private theorem not_mem_of_contains_false :
    ∀ {xs : List PString} {k : PString}, xs.contains k = false → k ∉ xs
  | [], _, _, hm => by cases hm
  | x :: rest, k, hc, hm => by
    dsimp only [List.contains, List.elem] at hc
    rcases List.mem_cons.mp hm with rfl | hrest
    · simp at hc
    · cases h0 : (k == x) with
      | true => rw [h0] at hc; cases hc
      | false => rw [h0] at hc; exact not_mem_of_contains_false hc hrest

private theorem distinctStrings_appendNewRecordFields (baseFs : List (PString × Ty)) :
    ∀ {updTys : List (PString × Ty)},
      distinctStrings (updTys.map Prod.fst) = true →
      distinctStrings ((appendNewRecordFields baseFs updTys).map Prod.fst) = true
  | [], _ => rfl
  | (k0, _) :: rest, hd => by
    simp only [List.map_cons, distinctStrings, Bool.not_eq_true', Bool.and_eq_true] at hd
    have hr := distinctStrings_appendNewRecordFields baseFs hd.2
    dsimp only [appendNewRecordFields]
    cases lookupField baseFs k0 with
    | some _ => exact hr
    | none =>
      have hnm0 : k0 ∉ rest.map Prod.fst := not_mem_of_contains_false hd.1
      have hnm1 : k0 ∉ (appendNewRecordFields baseFs rest).map Prod.fst :=
        fun hm => hnm0 (appendNewRecordFields_fst_sub baseFs hm).1
      simp only [List.map_cons, distinctStrings, contains_false_of_not_mem hnm1,
        Bool.not_false, Bool.true_and]
      exact hr

private theorem distinctStrings_append :
    ∀ {xs ys : List PString},
      distinctStrings xs = true → distinctStrings ys = true →
      (∀ x ∈ xs, x ∉ ys) → distinctStrings (xs ++ ys) = true
  | [], _, _, hy, _ => hy
  | x :: rest, ys, hx, hy, hdisj => by
    simp only [distinctStrings, Bool.not_eq_true', Bool.and_eq_true] at hx
    have hnmRest : x ∉ rest := not_mem_of_contains_false hx.1
    have hnmYs : x ∉ ys := hdisj x List.mem_cons_self
    have hnmApp : x ∉ rest ++ ys := fun hm => by
      rcases List.mem_append.mp hm with h1 | h2
      · exact hnmRest h1
      · exact hnmYs h2
    simp only [List.cons_append, distinctStrings, contains_false_of_not_mem hnmApp,
      Bool.not_false, Bool.true_and]
    exact distinctStrings_append hx.2 hy (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))

theorem wfSemTy_recExtend {Δ : Adts} {ar : List Nat} {baseFs updTys : List (PString × Ty)}
    (hbase : WfSemTy Δ ar (.record baseFs) = true)
    (hdistUpd : distinctStrings (updTys.map Prod.fst) = true)
    (hupd : WfSemFields Δ ar updTys = true) :
    WfSemTy Δ ar (.record (recExtendFields baseFs updTys)) = true := by
  have hbase0 := hbase
  simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
    wfMuValClosed, Bool.and_eq_true] at hbase0
  have hbaseFs : WfSemFields Δ ar baseFs = true := by
    simp [WfSemFields, WfSemPreFields, WfExtraFields,
      hbase0.1.1.1.1, hbase0.1.1.1.2, hbase0.1.1.2.2, hbase0.1.2, hbase0.2]
  have hsemExt : WfSemFields Δ ar (recExtendFields baseFs updTys) = true :=
    wfSemFields_append (wfSemFields_replaceRecordFields hupd hbaseFs)
      (wfSemFields_appendNewRecordFields baseFs hupd)
  have hdistExt : distinctStrings ((recExtendFields baseFs updTys).map Prod.fst) = true := by
    dsimp only [recExtendFields]
    rw [List.map_append, replaceRecordFields_fst]
    refine distinctStrings_append hbase0.1.1.2.1 (distinctStrings_appendNewRecordFields baseFs hdistUpd) ?_
    intro x hx hm
    have hnone := (appendNewRecordFields_fst_sub baseFs hm).2
    have hsome := lookupField_isSome_of_mem_fst hx
    rw [hnone] at hsome; cases hsome
  simp only [WfSemFields, WfSemPreFields, WfExtraFields, Bool.and_eq_true] at hsemExt
  simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
    wfMuValClosed, hdistExt, hsemExt]

theorem wfSemKeyFields_replaceColEntries {Δ : Adts} {ar : List Nat} (k : ColKey) {vTy : Ty}
    (hv : WfSemTy Δ ar vTy = true) :
    ∀ {es : List (ColKey × Ty)}, WfSemKeyFields Δ ar es = true →
      WfSemKeyFields Δ ar (replaceColEntries k vTy es) = true
  | [], _ => rfl
  | (ek, et) :: rest, hes => by
    rw [wfSemKeyFields_cons] at hes
    simp only [Bool.and_eq_true] at hes
    have hr := wfSemKeyFields_replaceColEntries k hv hes.2
    dsimp only [replaceColEntries]
    split
    · rw [wfSemKeyFields_cons, Bool.and_eq_true]; exact ⟨hv, hr⟩
    · rw [wfSemKeyFields_cons, Bool.and_eq_true]; exact ⟨hes.1, hr⟩

theorem wfSemKeyFields_dropColEntries {Δ : Adts} {ar : List Nat} (k : ColKey) :
    ∀ {es : List (ColKey × Ty)}, WfSemKeyFields Δ ar es = true →
      WfSemKeyFields Δ ar (dropColEntries k es) = true
  | [], _ => rfl
  | (ek, et) :: rest, hes => by
    rw [wfSemKeyFields_cons] at hes
    simp only [Bool.and_eq_true] at hes
    have hr := wfSemKeyFields_dropColEntries k hes.2
    dsimp only [dropColEntries]
    split
    · exact hr
    · rw [wfSemKeyFields_cons, Bool.and_eq_true]; exact ⟨hes.1, hr⟩

theorem wfSemKeyFields_renameColEntries {Δ : Adts} {ar : List Nat} (kOld kNew : ColKey) :
    ∀ {es : List (ColKey × Ty)}, WfSemKeyFields Δ ar es = true →
      WfSemKeyFields Δ ar (renameColEntries kOld kNew es) = true
  | [], _ => rfl
  | (ek, et) :: rest, hes => by
    rw [wfSemKeyFields_cons] at hes
    simp only [Bool.and_eq_true] at hes
    have hr := wfSemKeyFields_renameColEntries kOld kNew hes.2
    dsimp only [renameColEntries]
    split <;> (rw [wfSemKeyFields_cons, Bool.and_eq_true]; exact ⟨hes.1, hr⟩)

theorem wfSemKeyFields_selectLookupCols {Δ : Adts} {ar : List Nat} {es : List (ColKey × Ty)}
    (hes : WfSemKeyFields Δ ar es = true) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols es ks = some outEs → WfSemKeyFields Δ ar outEs = true
  | [], _, h => by simp [selectLookupCols] at h; subst h; rfl
  | k :: ks, _, h => by
    dsimp only [selectLookupCols] at h
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at h
    | some t =>
      cases hrest : selectLookupCols es ks with
      | none => simp [hlk, hrest] at h
      | some restEs =>
        simp [hlk, hrest] at h; subst h
        rw [wfSemKeyFields_cons, Bool.and_eq_true]
        exact ⟨wfSemTy_lookupColKey hes hlk, wfSemKeyFields_selectLookupCols hes hrest⟩

theorem wfSemKeyFields_map_lit {Δ : Adts} {ar : List Nat} :
    ∀ {fts : List (PString × Ty)},
      WfSemFields Δ ar fts = true →
      WfSemKeyFields Δ ar (fts.map (fun (k, t) => (ColKey.lit k, t))) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    rw [wfSemFields_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, wfSemKeyFields_cons, Bool.and_eq_true]
    exact ⟨h.1, wfSemKeyFields_map_lit h.2⟩

theorem wfSemKeyFields_zip_lit {Δ : Adts} {ar : List Nat} :
    ∀ (cols : List PString) {ts : List Ty},
      WfSemList Δ ar ts = true →
      WfSemKeyFields Δ ar ((cols.zip ts).map (fun (c, t) => (ColKey.lit c, t))) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cols, _ :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.map_cons, wfSemKeyFields_cons, Bool.and_eq_true]
    exact ⟨h.1, wfSemKeyFields_zip_lit cols h.2⟩

theorem wfSemVars_zip {Δ : Adts} {ar : List Nat} :
    ∀ (vars : List Variance) {ts : List Ty},
      WfSemList Δ ar ts = true → WfSemVars Δ ar (vars.zip ts) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: vars, _ :: rest, h => by
    rw [wfSemList_cons] at h
    simp only [Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, wfSemVars_cons, Bool.and_eq_true]
    exact ⟨h.1, wfSemVars_zip vars h.2⟩

theorem wfSemTy_wrapPolyBinders {Δ : Adts} {ar : List Nat} :
    ∀ (pbs : List PolyBinder) {t : Ty},
      WfSemTy Δ ar t = true → WfSemTy Δ ar (wrapPolyBinders pbs t) = true
  | [], _, h => h
  | .ty :: bs, _, h | .key _ :: bs, _, h | .row _ :: bs, _, h =>
    wfSemTy_wrapPolyBinders bs h

theorem wfSemList_enterPolyBinders {Δ : Adts} {ar : List Nat} :
    ∀ (pbs : List PolyBinder) (tv : Nat) (ΓK ΓR : List (List ColKey)) {Γ : List Ty},
      WfSemList Δ ar Γ = true →
      WfSemList Δ ar (enterPolyBinders tv ΓK ΓR Γ pbs).2.2.2 = true
  | [], _, _, _, _, h => h
  | .ty :: bs, tv, ΓK, ΓR, _, h =>
    wfSemList_enterPolyBinders bs (tv + 1) ΓK ΓR (wfSemList_map_shiftAll 1 0 0 h)
  | .key av :: bs, tv, ΓK, ΓR, _, h =>
    wfSemList_enterPolyBinders bs tv ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (wfSemList_map_shiftAll 0 1 0 h)
  | .row av :: bs, tv, ΓK, ΓR, _, h =>
    wfSemList_enterPolyBinders bs tv ΓK (av :: ΓR) (wfSemList_map_shiftAll 0 0 1 h)

theorem wfSemList_sigRecTys {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} :
    ∀ {sig : List RecSig},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      WfRefineSig R D vd sig = true →
      WfSemList Δ [] (sigRecTys sig) = true ∧
      ∀ pbs ps rt, (pbs, ps, rt) ∈ sig →
        WfSemList Δ [ps.length] ps = true ∧ WfSemTy Δ [ps.length] rt = true
  | [], _, _ => ⟨rfl, fun _ _ _ hm => by cases hm⟩
  | (pbs, ps, rt) :: rest, hsw, hrs => by
    simp only [checkSigWf, Bool.and_eq_true] at hsw
    simp only [WfRefineSig, Bool.and_eq_true] at hrs
    have hps := wfTyList_wfRefineTyList_to_wfSemList hsw.1.2.1 hrs.1.1
    have hrt := wfTy_wfRefineTy_to_wfSemTy hsw.1.2.2 hrs.1.2
    have harr : WfSemTy Δ [] (.arrow ps rt) = true := by
      simp only [WfSemList, WfSemPreList, WfExtraList, WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hps hrt
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        wfMuValClosed, hps, hrt]
    have hwrap := wfSemTy_wrapPolyBinders pbs harr
    obtain ⟨hrestL, hrestM⟩ := wfSemList_sigRecTys hsw.2 hrs.2
    refine ⟨?_, ?_⟩
    · simp only [sigRecTys, List.map_cons, wfSemList_cons, Bool.and_eq_true]
      exact ⟨hwrap, hrestL⟩
    · intro pbs0 ps0 rt0 hm
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with h1 h2; injection h2 with h3 h4; subst h1 h3 h4; exact ⟨hps, hrt⟩
      · exact hrestM pbs0 ps0 rt0 hmem

theorem wfSemPreTy_applyPolyArgs {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {au : Bool} :
    ∀ {pArgs : List PolyArg} {u res : Ty},
      WfRefinePolyArgs R D vd [] au pArgs = true →
      WfSemPreTy Δ [] u = true →
      applyPolyArgs Δ tvars ΓK ΓR pArgs u = some res →
      WfSemPreTy Δ [] res = true
  | [], _, _, _, hu, h => by simp [applyPolyArgs] at h; subst h; exact hu
  | .ty argTy :: rest, u, _, hrp, hu, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    rename_i b
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at hrp
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hargSem := wfTy_wfRefineTy_to_wfSemTy hc.1 hrp.1
      simp only [WfSemTy, Bool.and_eq_true] at hargSem
      have hord := sepTy_noOrderedRvar argTy (wfTy_to_sepTy hc.1)
      have hb : WfSemPreTy Δ [] b = true := hu
      exact wfSemPreTy_applyPolyArgs hrp.2 (wfSemPreTy_substTy0 hargSem.1 hord hb) h
    · cases h
  | .key k :: rest, u, _, hrp, hu, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    rename_i av b
    simp only [WfRefinePolyArgs] at hrp
    split at h
    · have hb : WfSemPreTy Δ [] b = true := hu
      have hsub : WfSemPreTy Δ [] (substKey0 k b) = true :=
        wfSemPreTy_substAll (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hb
      exact wfSemPreTy_applyPolyArgs hrp hsub h
    · cases h
  | .row sch :: rest, u, _, hrp, hu, h => by
    cases u <;> simp only [applyPolyArgs] at h <;> try cases h
    rename_i av b
    simp only [WfRefinePolyArgs, Bool.and_eq_true] at hrp
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      have hschSem := wfSchema_wfRefineSchema_to_wfSemSchema hc.1.1 hrp.1
      simp only [WfSemSchema, Bool.and_eq_true] at hschSem
      have hord := sepSchema_noOrderedRvar sch (wfSchema_to_sepSchema hc.1.1)
      have hb : WfSemPreTy Δ [] b = true := hu
      exact wfSemPreTy_applyPolyArgs hrp.2 (wfSemPreTy_substRow0 hschSem.1 hord hb) h
    · cases h

private theorem wfSemPreTy_instOneFieldTy {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {au : Bool}
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (hrp : WfRefinePolyArgs R D vd [] au pArgs = true)
    (hps : WfSemPreList Δ [ps.length] ps = true)
    (hft : WfSemPreTy Δ [] ft = true)
    (h : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft = some ft') :
    WfSemPreTy Δ [] ft' = true := by
  by_cases hm : ∃ s fn, ft = .meth s fn
  · rcases hm with ⟨selfTy, fnTy, rfl⟩
    simp only [WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
      Bool.and_eq_true] at hft
    have hself : WfSemPreTy Δ [] selfTy = true := by
      simp [WfSemPreTy, WfExtraTy, hft.1.1.1.1, hft.1.1.2.1, hft.1.2.1, hft.2.1]
    have hfn : WfSemPreTy Δ [] fnTy = true := by
      simp [WfSemPreTy, WfExtraTy, hft.1.1.1.2, hft.1.1.2.2, hft.1.2.2, hft.2.2]
    dsimp only [instOneFieldTy] at h
    cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs fnTy with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      cases res <;> simp at h
      rename_i ps' retTy
      rcases h with ⟨heqL, rfl⟩
      have heqPs : ps = ps' := tyEqList_sound heqL
      subst heqPs
      have hres := wfSemPreTy_applyPolyArgs hrp hfn happ
      simp only [WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        WfSemPreList, WfExtraList, Bool.and_eq_true] at hres hps hself
      simp [WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        hself, hps, hres]
  · have hnm : noSurfaceMeth ft = true := by
      cases hnm0 : noSurfaceMeth ft with
      | true => rfl
      | false =>
        cases ft <;> try exact False.elim (hm ⟨_, _, rfl⟩)
        all_goals (simp [instOneFieldTy, hnm0] at h)
    rw [instOneFieldTy_of_noSurfaceMeth Δ tvars ΓK ΓR pArgs ps hnm] at h
    cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      cases res <;> simp at h
      rename_i ps' retTy
      rcases h with ⟨heqL, rfl⟩
      have heqPs : ps = ps' := tyEqList_sound heqL
      subst heqPs
      have hres := wfSemPreTy_applyPolyArgs hrp hft happ
      simp only [WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        WfSemPreList, WfExtraList, Bool.and_eq_true] at hres hps
      simp [WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams, hps, hres]

private theorem lookupFieldInst_wf {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {au : Bool} :
    ∀ {insts : List FieldPolyInst} {k : PString} {pArgs : List PolyArg} {ps : List Ty},
      checkFieldInstsWf Δ tvars ΓK ΓR insts = true →
      WfRefineFieldInsts R D vd [] au insts = true →
      lookupFieldInst insts k = some (pArgs, ps) →
      WfRefinePolyArgs R D vd [] au pArgs = true ∧ WfSemPreList Δ [ps.length] ps = true
  | [], _, _, _, _, _, hlk => by cases hlk
  | (k0, pas0, ps0) :: rest, k, pArgs, ps, hcw, hrf, hlk => by
    simp only [checkFieldInstsWf, Bool.and_eq_true] at hcw
    simp only [WfRefineFieldInsts, Bool.and_eq_true] at hrf
    dsimp only [lookupFieldInst] at hlk
    split at hlk
    · injection hlk with hp; injection hp with h1 h2; subst h1 h2
      have hsem := wfTyList_wfRefineTyList_to_wfSemList hcw.1 hrf.1.2
      simp only [WfSemList, WfSemPreList, Bool.and_eq_true] at hsem
      refine ⟨hrf.1.1, ?_⟩
      simp only [WfSemPreList, Bool.and_eq_true]
      exact ⟨hsem.1.1, wfArrowParamsList_append_ar [ps0.length] (ar1 := []) hsem.1.2⟩
    · exact lookupFieldInst_wf hcw.2 hrf.2 hlk

theorem wfSemPreFields_applyInstFieldTys {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {au : Bool}
    {insts : List FieldPolyInst}
    (hcw : checkFieldInstsWf Δ tvars ΓK ΓR insts = true)
    (hrf : WfRefineFieldInsts R D vd [] au insts = true) :
    ∀ {fts outFts : List (PString × Ty)},
      WfSemPreFields Δ [] fts = true →
      applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts →
      WfSemPreFields Δ [] outFts = true ∧ outFts.map Prod.fst = fts.map Prod.fst
  | [], _, _, h => by simp [applyInstFieldTys] at h; subst h; exact ⟨rfl, rfl⟩
  | (k, ft) :: rest, _, hfts, h => by
    simp only [WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields,
      wfRecDistinctFields, wfArrowParamsFields, Bool.and_eq_true] at hfts
    have hft : WfSemPreTy Δ [] ft = true := by
      simp [WfSemPreTy, WfExtraTy, hfts.1.1.1.1, hfts.1.1.2.1, hfts.1.2.1, hfts.2.1]
    have hrestPre : WfSemPreFields Δ [] rest = true := by
      simp [WfSemPreFields, WfExtraFields, hfts.1.1.1.2, hfts.1.1.2.2, hfts.1.2.2, hfts.2.2]
    dsimp only [applyInstFieldTys] at h
    cases hr : applyInstFieldTys Δ tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      obtain ⟨hsemR, hfstR⟩ := wfSemPreFields_applyInstFieldTys hcw hrf hrestPre hr
      simp only [WfSemPreFields, WfExtraFields, Bool.and_eq_true] at hsemR
      cases hlk : lookupFieldInst insts k with
      | none =>
        rw [hlk] at h; injection h with heq; subst heq
        exact ⟨by simp [WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields,
          wfRecDistinctFields, wfArrowParamsFields, hfts, hsemR], congrArg (k :: ·) hfstR⟩
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h
        cases hi : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h; injection h with heq; subst heq
          obtain ⟨hrp, hps⟩ := lookupFieldInst_wf hcw hrf hlk
          have hft' := wfSemPreTy_instOneFieldTy hrp hps hft hi
          simp only [WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hft'
          exact ⟨by simp [WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields,
            wfRecDistinctFields, wfArrowParamsFields, hft', hsemR], congrArg (k :: ·) hfstR⟩

def WfAdtFieldsSem (Δ : Adts) : Bool :=
  Δ.all (fun adt => adt.variants.all (fun vd => vd.fields.all (fun (_, ft) =>
    WfSemPreTy Δ [] ft)))

theorem wfAdtFieldsSem_of_wfAdts_and_refines {Δ : Adts} {R : Refines} {D : Defs}
    (hwfΔ : WfAdts Δ) (hwfRefFull : checkWfRefinesFull Δ R D = true) :
    WfAdtFieldsSem Δ = true := by
  simp only [checkWfRefinesFull, Bool.and_eq_true] at hwfRefFull
  refine List.all_eq_true.mpr (fun adt hadt => List.all_eq_true.mpr (fun vd hvd =>
    List.all_eq_true.mpr (fun p hp => ?_)))
  have hadtW := List.all_eq_true.mp hwfΔ adt hadt
  simp only [checkAdtWf, Bool.and_eq_true] at hadtW
  have hvdW := List.all_eq_true.mp hadtW.1.2 vd hvd
  simp only [checkVariantWf, Bool.and_eq_true] at hvdW
  have hpW := List.all_eq_true.mp hvdW.2 p hp
  simp only [Bool.and_eq_true] at hpW
  have hpR := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hwfRefFull.2.2 adt hadt) vd hvd) p hp
  have hsem := wfTy_wfRefineTy_to_wfSemTy hpW.1.1 hpR
  simp only [WfSemTy, Bool.and_eq_true] at hsem
  exact hsem.1

theorem wfSemList_instantiateVariantFields {Δ : Adts} {adtId : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hadt : Δ[adtId]? = some adt)
    (hvar : vdecl ∈ adt.variants)
    (hargs : ∀ x ∈ tyArgs, WfSemPreTy Δ [] x = true ∧ noOrderedRvar x = true)
    (hmc : wfMuValClosedList (instantiateVariantFields vdecl tyArgs) = true) :
    WfSemList Δ [] (instantiateVariantFields vdecl tyArgs) = true := by
  have hadtF := List.all_eq_true.mp hwfF adt (List.mem_of_getElem? hadt)
  have hvdF := List.all_eq_true.mp hadtF vdecl hvar
  dsimp only [instantiateVariantFields] at hmc ⊢
  suffices ∀ (fs : List (PString × Ty)),
      fs.all (fun (_, ft) => WfSemPreTy Δ [] ft) = true →
      wfMuValClosedList (fs.map (fun (_, ft) => substTyList tyArgs ft)) = true →
      WfSemList Δ [] (fs.map (fun (_, ft) => substTyList tyArgs ft)) = true from
    this vdecl.fields hvdF hmc
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons p rest ih =>
    intro hfs hmcFs
    simp only [List.all_cons, Bool.and_eq_true] at hfs
    simp only [List.map_cons, wfMuValClosedList, Bool.and_eq_true] at hmcFs
    have h1 := wfSemPreTy_substTyList hargs hfs.1
    have hrest := ih hfs.2 hmcFs.2
    simp only [WfSemPreTy, WfExtraTy, WfSemList, WfSemPreList, WfExtraList, Bool.and_eq_true] at h1 hrest
    simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList, wfRecDistinctList,
      wfArrowParamsList, wfMuValClosedList, h1, hmcFs.1, hrest]

theorem wfSemPreList_instantiateVariantFields {Δ : Adts} {adtId : Nat} {adt : AdtDecl} {vdecl : VariantDecl}
    {tyArgs : List Ty}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hadt : Δ[adtId]? = some adt)
    (hvar : vdecl ∈ adt.variants)
    (hargs : ∀ x ∈ tyArgs, WfSemPreTy Δ [] x = true ∧ noOrderedRvar x = true) :
    WfSemPreList Δ [] (instantiateVariantFields vdecl tyArgs) = true := by
  have hadtF := List.all_eq_true.mp hwfF adt (List.mem_of_getElem? hadt)
  have hvdF := List.all_eq_true.mp hadtF vdecl hvar
  dsimp only [instantiateVariantFields]
  suffices ∀ (fs : List (PString × Ty)),
      fs.all (fun (_, ft) => WfSemPreTy Δ [] ft) = true →
      WfSemPreList Δ [] (fs.map (fun (_, ft) => substTyList tyArgs ft)) = true from
    this vdecl.fields hvdF
  intro fs
  induction fs with
  | nil => intros; rfl
  | cons p rest ih =>
    intro hfs
    simp only [List.all_cons, Bool.and_eq_true] at hfs
    have h1 := wfSemPreTy_substTyList hargs hfs.1
    have hrest := ih hfs.2
    simp only [WfSemPreTy, WfExtraTy, WfSemPreList, WfExtraList, Bool.and_eq_true] at h1 hrest
    simp [WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList, wfRecDistinctList,
      wfArrowParamsList, h1, hrest]

theorem wfSemTy_validGroundTag {Δ : Adts} {tag : GroundTag} (h : validGroundTag Δ tag = true) :
    WfSemTy Δ [] tag.toTy = true := by
  cases tag with
  | num | str | bool | nothing => rfl
  | adt0 adtId =>
    dsimp only [validGroundTag, GroundTag.toTy] at h ⊢
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at h; cases h
    | some adt =>
      rw [hadt] at h
      have hemp : adt.variances = [] := List.isEmpty_iff.mp h
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesVars, wfMuClosed, wfMuClosedVars,
        wfRecDistinct, wfRecDistinctVars, wfArrowParams, wfArrowParamsVars, wfMuValClosed,
        wfMuValClosedVars, hadt, hemp]

theorem wfSemTy_eqStepAdt {Δ : Adts} {sId rId mId : Nat} (h : isEqStepAdt Δ sId rId mId = true) :
    WfSemTy Δ [] (.data sId []) = true := by
  simp only [isEqStepAdt, Bool.and_eq_true] at h
  cases hadt : Δ[sId]? with
  | none => rw [hadt] at h; simp at h
  | some adt =>
    have h2 := h.2; rw [hadt] at h2
    simp only [Bool.and_eq_true] at h2
    have hemp : adt.variances = [] := List.isEmpty_iff.mp h2.1.1
    simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesVars, wfMuClosed, wfMuClosedVars,
      wfRecDistinct, wfRecDistinctVars, wfArrowParams, wfArrowParamsVars, wfMuValClosed,
      wfMuValClosedVars, hadt, hemp]

theorem wfSemTy_delta_ret (Δ : Adts) (p : Prim) : WfSemTy Δ [] (δ_ty p).2 = true := by
  cases p <;> rfl

theorem wfSemList_delta_args (Δ : Adts) (p : Prim) : WfSemList Δ [] (δ_ty p).1 = true := by
  cases p <;> rfl

private theorem extractArgValIdx_not_param (e : Expr) (repl : ValIndex)
    (h : extractArgValIdx e = some repl) : isWfArrowParamValIdx [] repl = true := by
  dsimp only [extractArgValIdx] at h
  split at h <;> simp at h <;> subst h <;> rfl

private theorem applyLetExitExcept_wfSemTy {Δ : Adts} :
    ∀ (k : Nat) {x : Except String Ty} {T : Ty},
      (∀ t0, x = .ok t0 → WfSemTy Δ [] t0 = true) →
      applyLetExitExcept k x = .ok T →
      WfSemTy Δ [] T = true
  | 0, _, _, hx, h => hx _ h
  | k + 1, x, T, hx, h => by
    refine applyLetExitExcept_wfSemTy k (fun t1 ht1 => ?_) h
    cases x with
    | error err => cases ht1
    | ok t0 =>
      dsimp only [applyLetExitOne] at ht1
      split at ht1
      · injection ht1 with heq; subst heq
        exact wfSemTy_exitValBinders 1 .cov (hx t0 rfl)
      · cases ht1

theorem List.getElem?_map_some_inv {α β : Type} {f : α → β} {xs : List α} {i : Nat} {y : β}
    (h : (xs.map f)[i]? = some y) : ∃ x, xs[i]? = some x ∧ f x = y := by
  rw [List.getElem?_map] at h
  cases hx : xs[i]? with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; simp only [Option.map_some, Option.some.injEq] at h; exact ⟨x, rfl, h⟩

private theorem bind_ok_inv' {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
theorem synthExprTR_wfSemTy {Δ : Adts} {R : Refines} {D : Defs}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {letExit : Nat} {e : Expr} {T : Ty},
      WfSemList Δ [] Γ = true →
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e = .ok T →
      WfSemTy Δ [] T = true
  | tvars, ΓK, ΓR, Γ, letExit, .let_ ty val body, T, hsemΓ, h => by
    unfold synthExprTR at h
    split at h
    · rename_i hwfTy
      simp only [Bool.and_eq_true] at hwfTy
      cases hval : synthExprTR Δ R D tvars ΓK ΓR Γ 0 val with
      | error err => rw [hval] at h; cases h
      | ok valTy =>
        rw [hval] at h; dsimp only at h
        split at h
        · have hty := wfSemTy_shiftValTy 1 (wfTy_wfRefineTy_to_wfSemTy hwfTy.1 hwfTy.2)
          have hΓ1 := wfSemList_map_shiftValTy 1 hsemΓ
          have hΓin : WfSemList Δ [] (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) = true := by
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, WfSemList, WfSemPreList, WfExtraList, Bool.and_eq_true] at hty hΓ1
            simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
              wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, hty, hΓ1]
          exact synthExprTR_wfSemTy hwfF hwfD hΓin h
        · cases h
    · cases h
  | tvars, ΓK, ΓR, Γ, letExit, .seq e1 e2, T, hsemΓ, h => by
    unfold synthExprTR at h
    cases h1 : synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1 with
    | error err => rw [h1] at h; cases h
    | ok _ => rw [h1] at h; exact synthExprTR_wfSemTy hwfF hwfD hsemΓ h
  | _, _, _, Γ, letExit, .bvar i, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hg : Γ[i]? with
    | none => rw [hg] at ht0; cases ht0
    | some t => rw [hg] at ht0; injection ht0 with heq; subst heq; exact wfSemTy_of_getElem hsemΓ hg
  | _, _, _, _, letExit, .gvar i, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hg : D[i]? with
    | none => rw [hg] at ht0; cases ht0
    | some d =>
      rw [hg] at ht0; dsimp only at ht0
      split at ht0
      · injection ht0 with heq; subst heq; exact hwfD d (List.mem_of_getElem? hg)
      · cases ht0
  | _, _, _, _, letExit, .lit l, T, _, h => by
    cases l <;> unfold synthExprTR at h <;>
      exact applyLetExitExcept_wfSemTy letExit (fun _ ht0 => by injection ht0 with heq; subst heq; rfl) h
  | tvars, ΓK, ΓR, Γ, letExit, .lam paramTys body, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hwfP
      simp only [Bool.and_eq_true] at hwfP
      obtain ⟨retInner, hbody, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      have hps := wfTyList_wfRefineTyList_to_wfSemList hwfP.1 hwfP.2
      have hΓin := wfSemList_append (wfSemList_map_openArrowTy paramTys.length hps)
        (wfSemList_map_shiftValTy paramTys.length hsemΓ)
      have hretIn := synthExprTR_wfSemTy hwfF hwfD hΓin hbody
      have hretCl := wfSemTy_closeArrowTy paramTys.length hretIn
      simp only [WfSemList, WfSemPreList, WfExtraList, WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hps hretCl
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        wfMuValClosed, hps, hretCl]
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .recLam sig bodies idx pArgs, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases hsig : sig[idx]? with
      | none => rw [hsig] at ht0; cases ht0
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        rw [hsig] at ht0; try dsimp only at ht0
        cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => rw [happ] at ht0; cases ht0
        | some resTy =>
          rw [happ] at ht0; try dsimp only at ht0
          obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
          try dsimp only at hok
          split at hok
          · rename_i hmc
            simp only [Bool.and_eq_true] at hmc
            injection hok with heq; subst heq
            obtain ⟨_, hmemSig⟩ := wfSemList_sigRecTys hc.1.1.2 hc.1.2
            obtain ⟨hps, hrt⟩ := hmemSig pbs ps rt (List.mem_of_getElem? hsig)
            have harr : WfSemTy Δ [] (.arrow ps rt) = true := by
              simp only [WfSemList, WfSemPreList, WfExtraList, WfSemTy, WfSemPreTy, WfExtraTy,
                Bool.and_eq_true] at hps hrt
              simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
                wfArrowParams, wfMuValClosed, hps, hrt]
            have hwrap := wfSemTy_wrapPolyBinders pbs harr
            simp only [WfSemTy, Bool.and_eq_true] at hwrap
            have hpre := wfSemPreTy_applyPolyArgs hc.2 hwrap.1 happ
            simp [WfSemTy, hpre, hmc.2]
          · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .letrec sig bodies body, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      try dsimp only at ht0
      obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
      try dsimp only at hrest
      obtain ⟨bodyInner, hbody, hok⟩ := bind_ok_inv' hrest
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        obtain ⟨hsigL, _⟩ := wfSemList_sigRecTys hc.1.2 hc.2
        have hΓrec := wfSemList_append (wfSemList_map_shiftValTy sig.length hsigL)
          (wfSemList_map_shiftValTy sig.length hsemΓ)
        exact wfSemTy_exitValBinders sig.length .cov (synthExprTR_wfSemTy hwfF hwfD hΓrec hbody)
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .methVal selfTy fnBody, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨fnInner, hfn, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        have hself := wfTy_wfRefineTy_to_wfSemTy hc.1.1.1 hc.1.1.2
        have hself1 := wfSemTy_shiftValTy 1 hself
        have hΓ1 := wfSemList_map_shiftValTy 1 hsemΓ
        have hΓin : WfSemList Δ [] (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) = true := by
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, WfSemList, WfSemPreList, WfExtraList,
            Bool.and_eq_true] at hself1 hΓ1
          simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
            wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, hself1, hΓ1]
        have hfnOut := wfSemTy_exitValBinders 1 .cov (synthExprTR_wfSemTy hwfF hwfD hΓin hfn)
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hself hfnOut
        simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
          wfMuValClosed, hself, hfnOut]
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .tyLam body, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨bTy, hb, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      change WfSemTy Δ [] bTy = true
      exact synthExprTR_wfSemTy hwfF hwfD (wfSemList_map_shiftAll 1 0 0 hsemΓ) hb
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .tyApp e argTy, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨fnTy0, hfn, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      have hfnU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hfn)
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hok hfnU <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i bodyTy
      split at hok
      · rename_i hmc
        simp only [Bool.and_eq_true] at hmc
        injection hok with heq; subst heq
        have harg := wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
        simp only [WfSemTy, Bool.and_eq_true] at harg hfnU
        have hbodyPre : WfSemPreTy Δ [] bodyTy = true := hfnU.1
        have hpre := wfSemPreTy_substTy0 harg.1 (sepTy_noOrderedRvar argTy (wfTy_to_sepTy hc.1.1)) hbodyPre
        simp [WfSemTy, hpre, hmc.2]
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .keyLam avoid body, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨bTy, hb, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      change WfSemTy Δ [] bTy = true
      exact synthExprTR_wfSemTy hwfF hwfD (wfSemList_map_shiftAll 0 1 0 hsemΓ) hb
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .keyApp e k, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨fnTy0, hfn, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      have hfnU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hfn)
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hok hfnU <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i av bodyTy
      split at hok
      · injection hok with heq; subst heq
        exact wfSemTy_substKey0 k (by exact hfnU)
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .rowLam avoid body, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨bTy, hb, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      change WfSemTy Δ [] bTy = true
      exact synthExprTR_wfSemTy hwfF hwfD (wfSemList_map_shiftAll 0 0 1 hsemΓ) hb
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .rowApp e sch, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨fnTy0, hfn, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      have hfnU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hfn)
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hok hfnU <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i av bodyTy
      split at hok
      · split at hok
        · rename_i hmc
          simp only [Bool.and_eq_true] at hmc
          injection hok with heq; subst heq
          have hsch := wfSchema_wfRefineSchema_to_wfSemSchema hc.1.1 hc.1.2
          simp only [WfSemSchema, WfSemTy, Bool.and_eq_true] at hsch hfnU
          have hbodyPre : WfSemPreTy Δ [] bodyTy = true := hfnU.1
          have hpre := wfSemPreTy_substRow0 hsch.1 (sepSchema_noOrderedRvar sch (wfSchema_to_sepSchema hc.1.1)) hbodyPre
          simp [WfSemTy, hpre, hmc.2]
        · cases hok
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .fold muTy e, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases muTy <;> try dsimp only at ht0 <;> try (cases ht0; done)
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq; exact wfTy_wfRefineTy_to_wfSemTy hc.1 hc.2
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .unfold e, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i body
    injection hok with heq; subst heq
    have hsem0 : WfSemPreTy Δ [] (.mu body) = true := by
      simp only [WfSemTy, Bool.and_eq_true] at heU; exact heU.1
    have hord : noOrderedRvar (.mu body) = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, Bool.and_eq_true] at heU
      exact heU.1.1.1.1.2
    have hbodyPre : WfSemPreTy Δ [] body = true := by
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        Bool.and_eq_true] at heU
      simp [WfSemPreTy, WfExtraTy, heU.1.1.1.1.1, heU.1.1.1.2.2, heU.1.1.2, heU.1.2]
    have hpre := wfSemPreTy_substTy0 hsem0 hord hbodyPre
    have hmcBody : wfClosedMuBody [] body = true := by
      simp only [WfSemTy, wfMuValClosed, Bool.and_eq_true] at heU; exact heU.2
    have hmcUnf : wfClosedMuBody [] (substTy0 (.mu body) body) = true := by
      dsimp only [substTy0, substTyList, substTy]
      exact wfClosedMuBody_substAll (fun | 0 => hmcBody | _ + 1 => rfl) (fun _ => ⟨rfl, rfl⟩) hmcBody
    simp [WfSemTy, hpre, wfClosedMuBody_to_wfMuValClosed hmcUnf]
  | tvars, ΓK, ΓR, Γ, letExit, .tuple _ es, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨ts, hts, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    injection hok with heq; subst heq
    change WfSemList Δ [] ts = true
    exact synthTupleList_wfSemList hwfF hwfD hsemΓ hts
  | tvars, ΓK, ΓR, Γ, letExit, .tupleGet e idx, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i ts
    cases hg : ts[idx]? with
    | none => rw [hg] at hok; cases hok
    | some t =>
      rw [hg] at hok; try dsimp only at hok
      injection hok with heq; subst heq
      exact wfSemTy_of_getElem (by exact heU) hg
  | tvars, ΓK, ΓR, Γ, letExit, .record _ fs, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hdist
      obtain ⟨fts, hfts, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      obtain ⟨hsemF, hfst⟩ := synthFieldList_wfSemFields hwfF hwfD hsemΓ hfts
      simp only [WfSemFields, WfSemPreFields, WfExtraFields, Bool.and_eq_true] at hsemF
      rw [← hfst] at hdist
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct, wfArrowParams,
        wfMuValClosed, hdist, hsemF]
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .recExtend base updates, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hdistU
      obtain ⟨baseTy0, hbase, hrest⟩ := bind_ok_inv' ht0
      try dsimp only at hrest
      obtain ⟨updTys, hupd, hok⟩ := bind_ok_inv' hrest
      try dsimp only at hok
      have hbU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hbase)
      obtain ⟨hsemU, hfstU⟩ := synthFieldList_wfSemFields hwfF hwfD hsemΓ hupd
      rw [← hfstU] at hdistU
      cases hunf : unfoldRefineHead baseTy0 <;> rw [hunf] at hok hbU <;> try dsimp only at hok <;>
        try (cases hok; done)
      · injection hok with heq; subst heq
        exact wfSemTy_recExtend hbU hdistU hsemU
      · rename_i s
        split at hok
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          injection hok with heq; subst heq
          cases s with
          | mk es tl ord =>
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
              wfArrowParams, wfMuValClosed, Schema.withOrdered, Schema.ordered, Schema.tail,
              Bool.and_eq_true] at hbU ⊢
            exact ⟨hbU.1, ⟨⟨rfl, hbU.2.1.2⟩, hbU.2.2⟩⟩
        · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .instFields e insts, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
      cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i fts
      split at hok
      · rename_i hdF
        cases happ : applyInstFieldTys Δ tvars ΓK ΓR insts fts with
        | none => rw [happ] at hok; cases hok
        | some outFts =>
          rw [happ] at hok; try dsimp only at hok
          split at hok
          · rename_i hmc
            simp only [Bool.and_eq_true] at hmc
            injection hok with heq; subst heq
            have hftsPre : WfSemPreFields Δ [] fts = true := by
              simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
                wfArrowParams, Bool.and_eq_true] at heU
              simp [WfSemPreFields, WfExtraFields, heU.1.1.1.1, heU.1.1.1.2, heU.1.1.2.2, heU.1.2]
            obtain ⟨houtPre, hfstOut⟩ := wfSemPreFields_applyInstFieldTys hc.1.2 hc.2 hftsPre happ
            have hdistFts : distinctStrings (fts.map Prod.fst) = true := by
              simp only [WfSemTy, WfSemPreTy, wfRecDistinct, Bool.and_eq_true] at heU
              exact heU.1.1.2.1
            simp only [WfSemPreFields, WfExtraFields, Bool.and_eq_true] at houtPre
            simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
              wfArrowParams, wfMuValClosed, hfstOut, hdistFts, houtPre, hmc.2]
          · cases hok
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .getField e k, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
      try (cases hok; done)
    · rename_i fts
      have hfts : WfSemFields Δ [] fts = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
          wfArrowParams, wfMuValClosed, Bool.and_eq_true] at heU
        simp [WfSemFields, WfSemPreFields, WfExtraFields, heU.1.1.1.1, heU.1.1.1.2, heU.1.1.2.2, heU.1.2, heU.2]
      cases hlk : lookupField fts k with
      | none => rw [hlk] at hok; cases hok
      | some ft =>
        rw [hlk] at hok; try dsimp only at hok
        have hft := wfSemTy_lookupField hfts hlk
        split at hok
        · injection hok with heq; subst heq; exact hft
        · cases ft <;> try dsimp only at hok <;> try (cases hok; done)
          split at hok
          · injection hok with heq; subst heq
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
              wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hft
            simp [WfSemTy, WfSemPreTy, WfExtraTy, hft.1.1.1.1.2, hft.1.1.1.2.2, hft.1.1.2.2, hft.1.2.2, hft.2.2]
          · cases hok
    · rename_i s
      cases s with
      | mk es tl ord =>
        have hes : WfSemKeyFields Δ [] es = true := by
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfMuClosed,
            wfMuClosedSchema, wfRecDistinct, wfRecDistinctSchema, wfArrowParams, wfArrowParamsSchema,
            wfMuValClosed, wfMuValClosedSchema, Bool.and_eq_true] at heU
          simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
            heU.1.1.1.1.1, heU.1.1.1.2.1, heU.1.1.2.1, heU.1.2.1, heU.2.2.1]
        cases hlk : lookupColKey es (.lit k) with
        | none => simp [Schema.entries, hlk] at hok
        | some ft =>
          simp only [Schema.entries, hlk] at hok
          split at hok
          · injection hok with heq; subst heq; exact wfSemTy_lookupColKey hes hlk
          · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .getFieldDirect e k, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
      try (cases hok; done)
    · rename_i fts
      have hfts : WfSemFields Δ [] fts = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
          wfArrowParams, wfMuValClosed, Bool.and_eq_true] at heU
        simp [WfSemFields, WfSemPreFields, WfExtraFields, heU.1.1.1.1, heU.1.1.1.2, heU.1.1.2.2, heU.1.2, heU.2]
      cases hlk : lookupField fts k with
      | none => rw [hlk] at hok; cases hok
      | some ft =>
        rw [hlk] at hok; try dsimp only at hok
        split at hok
        · injection hok with heq; subst heq; exact wfSemTy_lookupField hfts hlk
        · cases hok
    · rename_i s
      cases s with
      | mk es tl ord =>
        have hes : WfSemKeyFields Δ [] es = true := by
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfMuClosed,
            wfMuClosedSchema, wfRecDistinct, wfRecDistinctSchema, wfArrowParams, wfArrowParamsSchema,
            wfMuValClosed, wfMuValClosedSchema, Bool.and_eq_true] at heU
          simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
            heU.1.1.1.1.1, heU.1.1.1.2.1, heU.1.1.2.1, heU.1.2.1, heU.2.2.1]
        cases hlk : lookupColKey es (.lit k) with
        | none => simp [Schema.entries, hlk] at hok
        | some ft =>
          simp only [Schema.entries, hlk] at hok
          split at hok
          · injection hok with heq; subst heq; exact wfSemTy_lookupColKey hes hlk
          · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rowLit _ fs, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨fts, hfts, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        have hes := wfSemKeyFields_map_lit (synthFieldList_wfSemFields hwfF hwfD hsemΓ hfts).1
        simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hes
        simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesRowTail,
          wfMuClosed, wfMuClosedSchema, wfMuClosedRowTail, wfRecDistinct, wfRecDistinctSchema,
          wfRecDistinctRowTail, wfArrowParams, wfArrowParamsSchema, wfArrowParamsRowTail,
          wfMuValClosed, wfMuValClosedSchema, wfMuValClosedRowTail, hes]
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .rowLit1 col val, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨colTy, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨valTy, hval, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have hv := synthExprTR_wfSemTy hwfF hwfD hsemΓ hval
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hv
    split at hok
    · cases colTy <;> try dsimp only at hok <;> try (
        split at hok
        · injection hok with heq; subst heq
          simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
            wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
            wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
            wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
            wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hv]
        · cases hok)
      injection hok with heq; subst heq
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
        wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
        wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
        wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hv]
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rowGet row col, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨colTy, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have hrU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hrow)
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hok hrU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    have hs : WfSemSchema Δ [] s = true := hrU
    split at hok
    · rename_i t hst
      injection hok with heq; subst heq
      cases colTy <;> simp at hst
      cases s with
      | mk es tl ord =>
        simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
          wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
        exact wfSemTy_lookupColKey (by
          simp [Schema.entries, WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
            hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1]) hst
    · cases hsl : slushApartTy ΓK ΓR colTy s with
      | some u =>
        rw [hsl] at hok; try dsimp only at hok
        injection hok with heq; subst heq
        obtain ⟨_, _, htl, _⟩ := slushApartTy_some hsl
        have htail := wfSemTy_schemaTailColsTy hs
        simpa [schemaTailColsTy, htl] using htail
      | none =>
        rw [hsl] at hok; try dsimp only at hok
        split at hok
        · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
            try (cases hok; done)
          rename_i u
          injection hok with heq; subst heq
          have hu : WfSemTy Δ [] u = true := by
            have htail := wfSemTy_schemaTailColsTy hs
            simpa [schemaTailColsTy, htl] using htail
          exact wfSemTy_schemaSlushRetTy hs hu
        · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rowHas row col, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rowTy0, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; rfl
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rowColCount row, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rowTy0, _, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; rfl
  | tvars, ΓK, ΓR, Γ, letExit, .rowColNameN row idx, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rowTy0, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; rfl
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableLit _ cols hintTys rows, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      have hts := wfTyList_wfRefineTyList_to_wfSemList hc.1.1.2 hc.1.2
      have hes := wfSemKeyFields_zip_lit cols hts
      simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hes
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosed, wfMuClosedSchema, wfMuClosedRowTail, wfRecDistinct, wfRecDistinctSchema,
        wfRecDistinctRowTail, wfArrowParams, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedRowTail, hes]
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .tableEmpty1 col valTy, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨colTy, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      have hv := wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hv
      cases colTy <;> try dsimp only at hok <;> try (
        split at hok
        · injection hok with heq; subst heq
          simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
            wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
            wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
            wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
            wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hv]
        · cases hok)
      injection hok with heq; subst heq
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
        wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
        wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
        wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hv]
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .tableEmptyFromRow row, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rowTy0, hrow, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have hrU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hrow)
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hok hrU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    injection hok with heq; subst heq
    change WfSemSchema Δ [] (s.withOrdered false) = true
    exact wfSemSchema_withOrdered false hrU
  | tvars, ΓK, ΓR, Γ, letExit, .tableLen tbl, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, _, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; rfl
  | tvars, ΓK, ΓR, Γ, letExit, .tableColCount tbl, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, _, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; rfl
  | tvars, ΓK, ΓR, Γ, letExit, .tableColNameN tbl idx, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; rfl
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableRowN tbl idx, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    split at hok
    · injection hok with heq; subst heq
      change WfSemSchema Δ [] (s.withOrdered false) = true
      exact wfSemSchema_withOrdered false htU
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableCell tbl rowIdx col, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest1⟩ := bind_ok_inv' ht0
    try dsimp only at hrest1
    obtain ⟨_, _, hrest2⟩ := bind_ok_inv' hrest1
    try dsimp only at hrest2
    obtain ⟨colTy, _, hok⟩ := bind_ok_inv' hrest2
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    have hs : WfSemSchema Δ [] s = true := htU
    split at hok
    · split at hok
      · rename_i t hst
        injection hok with heq; subst heq
        cases colTy <;> simp at hst
        cases s with
        | mk es tl ord =>
          simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
            wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
          exact wfSemTy_lookupColKey (by
            simp [Schema.entries, WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
              hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1]) hst
      · cases hsl : slushApartTy ΓK ΓR colTy s with
        | some u =>
          rw [hsl] at hok; try dsimp only at hok
          injection hok with heq; subst heq
          obtain ⟨_, _, htl, _⟩ := slushApartTy_some hsl
          have htail := wfSemTy_schemaTailColsTy hs
          simpa [schemaTailColsTy, htl] using htail
        | none =>
          rw [hsl] at hok; try dsimp only at hok
          split at hok
          · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
              try (cases hok; done)
            rename_i u
            injection hok with heq; subst heq
            have hu : WfSemTy Δ [] u = true := by
              have htail := wfSemTy_schemaTailColsTy hs
              simpa [schemaTailColsTy, htl] using htail
            exact wfSemTy_schemaSlushRetTy hs hu
          · cases hok
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableCellIndex tbl rowIdx colIdx, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest1⟩ := bind_ok_inv' ht0
    try dsimp only at hrest1
    obtain ⟨_, _, hrest2⟩ := bind_ok_inv' hrest1
    try dsimp only at hrest2
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest2
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; exact wfSemTy_schemaAllColsTy (by exact htU)
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableRow tbl args, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    cases s with
    | mk es tl ord =>
      cases tl <;> cases ord <;> try dsimp only at hok <;> try (cases hok; done)
      obtain ⟨_, _, hok2⟩ := bind_ok_inv' hok
      try dsimp only at hok2
      injection hok2 with heq; subst heq
      exact htU
  | tvars, ΓK, ΓR, Γ, letExit, .tableEmpty tbl, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; exact htU
  | tvars, ΓK, ΓR, Γ, letExit, .tableAddRow tbl row, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; exact htU
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableStack t1 t2, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨ty1_0, ht1, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨ty2_0, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have h1U := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ ht1)
    cases hunf1 : unfoldRefineHead ty1_0 <;> rw [hunf1] at hok h1U <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s1
    cases hunf2 : unfoldRefineHead ty2_0 <;> rw [hunf2] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; exact h1U
    · split at hok
      · injection hok with heq; subst heq
        change WfSemSchema Δ [] (s1.withOrdered false) = true
        exact wfSemSchema_withOrdered false h1U
      · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableHConcat t1 t2, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨ty1_0, ht1, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨ty2_0, ht2, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have h1U := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ ht1)
    have h2U := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ ht2)
    cases hunf1 : unfoldRefineHead ty1_0 <;> rw [hunf1] at hok h1U <;> try dsimp only at hok <;>
      try (cases hok; done)
    cases hunf2 : unfoldRefineHead ty2_0 <;> rw [hunf2] at hok h2U <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s1 s2
    have hs1 : WfSemSchema Δ [] s1 = true := h1U
    have hs2 : WfSemSchema Δ [] s2 = true := h2U
    have hslushJoin : WfSemTy Δ [] (joinTyList [schemaTailColsTy s1, schemaAllColsTy s2]) = true := by
      have hc1 := wfSemTy_schemaTailColsTy hs1
      have hc2 := wfSemTy_schemaAllColsTy hs2
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hc1 hc2
      exact wfSemTy_joinTyList (Δ := Δ) (ar := []) (by
        simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
          wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, hc1, hc2])
    have hes1 : WfSemKeyFields Δ [] s1.entries = true := by
      cases s1 with
      | mk es1 tl1 ord1 =>
        simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
          wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs1
        simp [Schema.entries, WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
          hs1.1.1.1.1.1, hs1.1.1.1.2.1, hs1.1.1.2.1, hs1.1.2.1, hs1.2.1]
    have hslushOut : WfSemTy Δ [] (.table (.mk s1.entries (.slush (joinTyList [schemaTailColsTy s1, schemaAllColsTy s2])) false)) = true := by
      simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, WfSemTy, WfSemPreTy, WfExtraTy,
        Bool.and_eq_true] at hes1 hslushJoin
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosed, wfMuClosedSchema, wfMuClosedRowTail, wfRecDistinct, wfRecDistinctSchema,
        wfRecDistinctRowTail, wfArrowParams, wfArrowParamsSchema, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedRowTail, hes1, hslushJoin]
    cases s2 with
    | mk es2 tl2 ord2 =>
      cases tl2 with
      | closed =>
        try dsimp only at hok
        split at hok
        · injection hok with heq; subst heq
          cases s1 with
          | mk es1 tl1 ord1 =>
            have hes2 : WfSemKeyFields Δ [] es2 = true := by
              simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
                wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs2
              simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
                hs2.1.1.1.1.1, hs2.1.1.1.2.1, hs2.1.1.2.1, hs2.1.2.1, hs2.2.1]
            have happ := wfSemKeyFields_append hes1 hes2
            dsimp only [Schema.entries] at happ
            simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, WfSemSchema, WfSemPreSchema,
              WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema, wfRecDistinctSchema, wfArrowParamsSchema,
              wfMuValClosedSchema, Bool.and_eq_true] at happ hs1
            simp [Schema.entries, Schema.tail, WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities,
              wfDataAritiesSchema, wfMuClosed, wfMuClosedSchema, wfRecDistinct, wfRecDistinctSchema,
              wfArrowParams, wfArrowParamsSchema, wfMuValClosed, wfMuValClosedSchema, happ, hs1]
        · split at hok
          · injection hok with heq; subst heq; exact hslushOut
          · cases hok
      | slush _ | rvar _ =>
        try dsimp only at hok
        split at hok
        · injection hok with heq; subst heq; exact hslushOut
        · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .tableReplaceCol tbl col valsTbl, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest1⟩ := bind_ok_inv' ht0
    try dsimp only at hrest1
    obtain ⟨colTy, _, hrest2⟩ := bind_ok_inv' hrest1
    try dsimp only at hrest2
    obtain ⟨valsTy0, hvals, hok⟩ := bind_ok_inv' hrest2
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    have hvU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hvals)
    cases hunf1 : unfoldRefineHead tblTy0 <;> rw [hunf1] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    cases hunf2 : unfoldRefineHead valsTy0 <;> rw [hunf2] at hok hvU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s sv
    have hs : WfSemSchema Δ [] s = true := htU
    have hsv : WfSemSchema Δ [] sv = true := hvU
    have hdynCase : ∀ u, s.tail = .slush u →
        WfSemTy Δ [] (.table (.mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false)) = true := by
      intro u htl
      have hu : WfSemTy Δ [] u = true := by simpa [schemaTailColsTy, htl] using wfSemTy_schemaTailColsTy hs
      have ha1 := wfSemTy_schemaAllColsTy hs
      have ha2 := wfSemTy_schemaAllColsTy hsv
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hu ha1 ha2
      have hj := wfSemTy_joinTyList (Δ := Δ) (ar := []) (ts := [u, schemaAllColsTy s, schemaAllColsTy sv]) (by
        simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
          wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, hu, ha1, ha2])
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hj
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
        wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
        wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
        wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hj]
    by_cases hstat : ∃ k kv vTy ordv, colTy = .singStr k ∧ sv = .mk [(kv, vTy)] .closed ordv
    · rcases hstat with ⟨k, kv, vTy, ordv, rfl, rfl⟩
      try dsimp only at hok
      have hvTy : WfSemTy Δ [] vTy = true := by
        simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfDataAritiesKeyFields,
          wfMuClosedSchema, wfMuClosedKeyFields, wfRecDistinctSchema, wfRecDistinctKeyFields,
          wfArrowParamsSchema, wfArrowParamsKeyFields, wfMuValClosedSchema, wfMuValClosedKeyFields,
          Bool.and_eq_true] at hsv
        simp [WfSemTy, WfSemPreTy, WfExtraTy,
          hsv.1.1.1.1.1, hsv.1.1.1.2.1, hsv.1.1.2.1, hsv.1.2.1, hsv.2.1]
      split at hok
      · injection hok with heq; subst heq
        cases s with
        | mk es tl ord =>
          simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
            wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
          have hrep := wfSemKeyFields_replaceColEntries (Δ := Δ) (ar := []) k hvTy (es := es) (by
            simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
              hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1])
          simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hrep
          simp [Schema.entries, Schema.tail, WfSemTy, WfSemPreTy, WfExtraTy,
            wfDataArities, wfDataAritiesSchema, wfMuClosed, wfMuClosedSchema, wfRecDistinct,
            wfRecDistinctSchema, wfArrowParams, wfArrowParamsSchema, wfMuValClosed,
            wfMuValClosedSchema, hrep, hs]
      · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
          try (cases hok; done)
        rename_i u
        injection hok with heq; subst heq
        have hsvF : WfSemSchema Δ [] (.mk [(kv, vTy)] .closed false) = true := wfSemSchema_withOrdered false hsv
        have hu : WfSemTy Δ [] u = true := by simpa [schemaTailColsTy, htl] using wfSemTy_schemaTailColsTy hs
        have ha1 := wfSemTy_schemaAllColsTy hs
        have ha2 := wfSemTy_schemaAllColsTy hsvF
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hu ha1 ha2
        have hj := wfSemTy_joinTyList (Δ := Δ) (ar := [])
          (ts := [u, schemaAllColsTy s, schemaAllColsTy (.mk [(kv, vTy)] .closed false)]) (by
          simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList,
            wfRecDistinctList, wfArrowParamsList, wfMuValClosedList, hu, ha1, ha2])
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hj
        simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
          wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
          wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
          wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
          wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hj]
    · have hfall : (if strictSubCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv]
            Except.ok (Ty.table (.mk [] (.slush slushTy) false))
          | _ => Except.error "table-replace-col dynamic requires slush table"
        else Except.error "table-replace-col invalid column or vals table") = .ok t0 := by
        cases colTy with
        | singStr k =>
          cases sv with
          | mk esv tlv ordv =>
            cases esv with
            | nil => exact hok
            | cons hd tl =>
              cases tl with
              | cons _ _ => exact hok
              | nil =>
                cases tlv with
                | closed => exact False.elim (hstat ⟨k, hd.1, hd.2, ordv, rfl, rfl⟩)
                | slush _ | rvar _ => exact hok
        | _ => try dsimp only at hok; exact hok
      split at hfall
      · cases htl : s.tail <;> rw [htl] at hfall <;> try dsimp only at hfall <;>
          try (cases hfall; done)
        rename_i u
        injection hfall with heq; subst heq
        exact hdynCase u htl
      · cases hfall
  | tvars, ΓK, ΓR, Γ, letExit, .tableDrop tbl col, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨colTy, _hcol, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    have hs : WfSemSchema Δ [] s = true := htU
    have hslush : ∀ u, s.tail = .slush u →
        WfSemTy Δ [] (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
      intro u htl
      have hu : WfSemTy Δ [] u = true := by simpa [schemaTailColsTy, htl] using wfSemTy_schemaTailColsTy hs
      have hsr := wfSemTy_schemaSlushRetTy hs hu
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hsr
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
        wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
        wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
        wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hsr]
    cases colTy <;> try dsimp only at hok <;> try (
      split at hok
      · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
          try (cases hok; done)
        rename_i u; injection hok with heq; subst heq; exact hslush u htl
      · cases hok)
    rename_i k
    split at hok
    · injection hok with heq; subst heq
      cases s with
      | mk es tl ord =>
        simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
          wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
        have hdrop := wfSemKeyFields_dropColEntries (Δ := Δ) (ar := []) k (es := es) (by
          simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
            hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1])
        simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hdrop
        simp [Schema.entries, Schema.tail, WfSemTy, WfSemPreTy, WfExtraTy,
          wfDataArities, wfDataAritiesSchema, wfMuClosed, wfMuClosedSchema, wfRecDistinct,
          wfRecDistinctSchema, wfArrowParams, wfArrowParamsSchema, wfMuValClosed,
          wfMuValClosedSchema, hdrop, hs]
    · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i u; injection hok with heq; subst heq; exact hslush u htl
  | tvars, ΓK, ΓR, Γ, letExit, .tableRename tbl oldCol newCol, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨tblTy0, htbl, hrest1⟩ := bind_ok_inv' ht0
    try dsimp only at hrest1
    obtain ⟨oldTy, _, hrest2⟩ := bind_ok_inv' hrest1
    try dsimp only at hrest2
    obtain ⟨newTy, _, hok⟩ := bind_ok_inv' hrest2
    try dsimp only at hok
    have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i s
    have hs : WfSemSchema Δ [] s = true := htU
    have hslush : ∀ u, s.tail = .slush u →
        WfSemTy Δ [] (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
      intro u htl
      have hu : WfSemTy Δ [] u = true := by simpa [schemaTailColsTy, htl] using wfSemTy_schemaTailColsTy hs
      have hsr := wfSemTy_schemaSlushRetTy hs hu
      simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hsr
      simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
        wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
        wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
        wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
        wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hsr]
    by_cases hstat : ∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew
    · rcases hstat with ⟨kOld, kNew, rfl, rfl⟩
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        cases s with
        | mk es tl ord =>
          simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
            wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
          have hren := wfSemKeyFields_renameColEntries (Δ := Δ) (ar := []) kOld kNew (es := es) (by
            simp [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
              hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1])
          simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hren
          simp [Schema.entries, Schema.tail, WfSemTy, WfSemPreTy, WfExtraTy,
            wfDataArities, wfDataAritiesSchema, wfMuClosed, wfMuClosedSchema, wfRecDistinct,
            wfRecDistinctSchema, wfArrowParams, wfArrowParamsSchema, wfMuValClosed,
            wfMuValClosedSchema, hren, hs]
      · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
          try (cases hok; done)
        rename_i u; injection hok with heq; subst heq; exact hslush u htl
    · have hfall : (if strictSubCheck subCheckFuel oldTy .str && strictSubCheck subCheckFuel newTy .str then
          match s.tail with
          | .slush u => Except.ok (Ty.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => Except.error "table-rename dynamic requires slush table"
        else Except.error "table-rename columns must be string") = .ok t0 := by
        cases oldTy with
        | singStr kOld =>
          cases newTy with
          | singStr kNew => exact False.elim (hstat ⟨kOld, kNew, rfl, rfl⟩)
          | _ => exact hok
        | _ => exact hok
      split at hfall
      · cases htl : s.tail <;> rw [htl] at hfall <;> try dsimp only at hfall <;>
          try (cases hfall; done)
        rename_i u; injection hfall with heq; subst heq; exact hslush u htl
      · cases hfall
  | tvars, ΓK, ΓR, Γ, letExit, .tableSelect tbl colsExprs, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv' ht0
      try dsimp only at hrest
      obtain ⟨colTys, _, hok⟩ := bind_ok_inv' hrest
      try dsimp only at hok
      have htU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ htbl)
      cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hok htU <;> try dsimp only at hok <;>
        try (cases hok; done)
      rename_i s
      have hs : WfSemSchema Δ [] s = true := htU
      have hslush : ∀ u, s.tail = .slush u →
          WfSemTy Δ [] (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
        intro u htl
        have hu : WfSemTy Δ [] u = true := by simpa [schemaTailColsTy, htl] using wfSemTy_schemaTailColsTy hs
        have hsr := wfSemTy_schemaSlushRetTy hs hu
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hsr
        simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesKeyFields,
          wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedKeyFields, wfMuClosedRowTail,
          wfRecDistinct, wfRecDistinctSchema, wfRecDistinctKeyFields, wfRecDistinctRowTail,
          wfArrowParams, wfArrowParamsSchema, wfArrowParamsKeyFields, wfArrowParamsRowTail,
          wfMuValClosed, wfMuValClosedSchema, wfMuValClosedKeyFields, wfMuValClosedRowTail, hsr]
      cases hex : extractSingKeys colTys with
      | some ks =>
        rw [hex] at hok; try dsimp only at hok
        cases hsel : selectLookupCols s.entries ks with
        | some outEs =>
          rw [hsel] at hok; try dsimp only at hok
          split at hok
          · injection hok with heq; subst heq
            have hes : WfSemKeyFields Δ [] s.entries = true := by
              cases s with
              | mk es tl ord =>
                simp only [WfSemSchema, WfSemPreSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
                  wfRecDistinctSchema, wfArrowParamsSchema, wfMuValClosedSchema, Bool.and_eq_true] at hs
                simp [Schema.entries, WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields,
                  hs.1.1.1.1.1, hs.1.1.1.2.1, hs.1.1.2.1, hs.1.2.1, hs.2.1]
            have hout := wfSemKeyFields_selectLookupCols hes hsel
            simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true] at hout
            simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema, wfDataAritiesRowTail,
              wfMuClosed, wfMuClosedSchema, wfMuClosedRowTail, wfRecDistinct, wfRecDistinctSchema,
              wfRecDistinctRowTail, wfArrowParams, wfArrowParamsSchema, wfArrowParamsRowTail,
              wfMuValClosed, wfMuValClosedSchema, wfMuValClosedRowTail, hout]
          · cases hok
        | none =>
          rw [hsel] at hok; try dsimp only at hok
          cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
            try (cases hok; done)
          rename_i u; injection hok with heq; subst heq; exact hslush u htl
      | none =>
        rw [hex] at hok; try dsimp only at hok
        split at hok
        · cases htl : s.tail <;> rw [htl] at hok <;> try dsimp only at hok <;>
            try (cases hok; done)
          rename_i u; injection hok with heq; subst heq; exact hslush u htl
        · cases hok
    · cases ht0
  | _, _, _, _, letExit, .refVal _, T, _, h => by
    unfold synthExprTR at h
    exact applyLetExitExcept_wfSemTy letExit (fun _ ht0 => by cases ht0) h
  | tvars, ΓK, ΓR, Γ, letExit, .allocRef ty init, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        change WfSemTy Δ [] ty = true
        exact wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .allocUninit ty, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      injection ht0 with heq; subst heq
      change WfSemTy Δ [] ty = true
      exact wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .deref e, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨eTy0, he, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have heU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ he)
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hok heU <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; exact heU
  | tvars, ΓK, ΓR, Γ, letExit, .setRef r v, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨rTy0, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    cases hunf : unfoldRefineHead rTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; rfl
    · cases hok
  | _, _, _, _, letExit, .arrVal _, T, _, h => by
    unfold synthExprTR at h
    exact applyLetExitExcept_wfSemTy letExit (fun _ ht0 => by cases ht0) h
  | tvars, ΓK, ΓR, Γ, letExit, .rawArrayLit elemTy elems, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      change WfSemTy Δ [] elemTy = true
      exact wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .rawArrayOf elemTy init count, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
      try dsimp only at hrest
      obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq
        change WfSemTy Δ [] elemTy = true
        exact wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .rawArrayGet arr idx, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨arrTy0, harr, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have haU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ harr)
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hok haU <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; exact haU
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rawArraySet arr idx val, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨arrTy0, harr, hrest1⟩ := bind_ok_inv' ht0
    try dsimp only at hrest1
    obtain ⟨_, _, hrest2⟩ := bind_ok_inv' hrest1
    try dsimp only at hrest2
    obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest2
    try dsimp only at hok
    have haU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ harr)
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hok haU <;> try dsimp only at hok <;>
      try (cases hok; done)
    split at hok
    · injection hok with heq; subst heq; exact haU
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .rawArrayLen arr, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨arrTy0, _, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hok <;> try dsimp only at hok <;>
      try (cases hok; done)
    injection hok with heq; subst heq; rfl
  | tvars, ΓK, ΓR, Γ, letExit, .adtCtor adtId varIdx tyArgs _ args, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at ht0; cases ht0
    | some adt =>
      rw [hadt] at ht0; try dsimp only at ht0
      cases hvar : adt.variants[varIdx]? with
      | none => rw [hvar] at ht0; cases ht0
      | some vdecl =>
        rw [hvar] at ht0; try dsimp only at ht0
        split at ht0
        · rename_i hlen_beq
          have hlen : tyArgs.length = adt.variances.length := LawfulBEq.eq_of_beq hlen_beq
          split at ht0
          · rename_i hc; simp only [Bool.and_eq_true] at hc
            obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
            try dsimp only at hok
            injection hok with heq; subst heq
            have hsemA := wfTyList_wfRefineTyList_to_wfSemList hc.1.1.1 hc.1.1.2
            have hsemV := wfSemVars_zip adt.variances hsemA
            simp only [WfSemVars, WfSemPreVars, WfExtraVars, Bool.and_eq_true] at hsemV
            have hfst : (adt.variances.zip tyArgs).map Prod.fst = adt.variances := by
              suffices ∀ (vs : List Variance) (ts : List Ty),
                  ts.length = vs.length → (vs.zip ts).map Prod.fst = vs from
                this adt.variances tyArgs hlen
              intro vs
              induction vs with
              | nil => intros; rfl
              | cons v vs ih =>
                intro ts hts
                cases ts with
                | nil => cases hts
                | cons _ rest => exact congrArg (v :: ·) (ih rest (Nat.succ.inj hts))
            simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
              wfArrowParams, wfMuValClosed, hadt, hfst, hsemV]
          · cases ht0
        · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .cases_ adtId tyArgs retTy scrut branches elseBr, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at ht0; cases ht0
    | some adt =>
      rw [hadt] at ht0; try dsimp only at ht0
      split at ht0
      · split at ht0
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
          try dsimp only at hrest
          split at hrest
          · obtain ⟨_, _, hrest2⟩ := bind_ok_inv' hrest
            try dsimp only at hrest2
            obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest2
            try dsimp only at hok
            injection hok with heq; subst heq
            exact wfTy_wfRefineTy_to_wfSemTy hc.1.1.2 hc.1.2
          · cases hrest
        · cases ht0
      · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .isAdt adtId e, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq; rfl
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .isVariant adtId varIdx e, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at ht0; cases ht0
    | some _ =>
      rw [hadt] at ht0; try dsimp only at ht0
      split at ht0
      · obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
        try dsimp only at hok
        split at hok
        · injection hok with heq; subst heq; rfl
        · cases hok
      · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .asTag tag s e, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i htag
      obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
      try dsimp only at hrest
      obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq; exact wfSemTy_validGroundTag htag
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .app fn args, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨fnTy0, hfn, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    have hfnU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hfn)
    cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hok hfnU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i paramTys retTy
    split at hok
    · obtain ⟨_, _, hok2⟩ := bind_ok_inv' hok
      try dsimp only at hok2
      injection hok2 with heq; subst heq
      have hret : WfSemTy Δ [paramTys.length] retTy = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
          wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hfnU
        simp [WfSemTy, WfSemPreTy, WfExtraTy,
          hfnU.1.1.1.1.2, hfnU.1.1.1.2.2, hfnU.1.1.2.2, hfnU.1.2.2, hfnU.2.2]
      refine wfSemTy_substArrowParams (fun p repl ha => ?_) .cov hret
      obtain ⟨e, _, heqE⟩ := List.getElem?_map_some_inv ha
      exact extractArgValIdx_not_param e repl heqE
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .primApp p args, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases hp1 : isStructEq2Prim p with
    | some _ =>
      rw [hp1] at ht0; try dsimp only at ht0
      cases args with
      | nil => cases ht0
      | cons e1 r1 =>
        cases r1 with
        | nil => cases ht0
        | cons e2 r2 =>
          cases r2 with
          | cons _ _ => cases ht0
          | nil =>
            try dsimp only at ht0
            obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
            try dsimp only at hrest
            obtain ⟨_, _, hok⟩ := bind_ok_inv' hrest
            try dsimp only at hok
            split at hok
            · injection hok with heq; subst heq; rfl
            · cases hok
    | none =>
      rw [hp1] at ht0; try dsimp only at ht0
      cases hp2 : isStructWithin3Prim p with
      | some _ =>
        rw [hp2] at ht0; try dsimp only at ht0
        cases args with
        | nil => cases ht0
        | cons e0 r0 =>
          cases r0 with
          | nil => cases ht0
          | cons e1 r1 =>
            cases r1 with
            | nil => cases ht0
            | cons e2 r2 =>
              cases r2 with
              | cons _ _ => cases ht0
              | nil =>
                try dsimp only at ht0
                obtain ⟨_, _, hr1⟩ := bind_ok_inv' ht0
                try dsimp only at hr1
                obtain ⟨_, _, hr2⟩ := bind_ok_inv' hr1
                try dsimp only at hr2
                obtain ⟨_, _, hok⟩ := bind_ok_inv' hr2
                try dsimp only at hok
                split at hok
                · injection hok with heq; subst heq; rfl
                · cases hok
      | none =>
        rw [hp2] at ht0; try dsimp only at ht0
        obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
        try dsimp only at hok
        injection hok with heq; subst heq
        exact wfSemTy_delta_ret Δ p
  | tvars, ΓK, ΓR, Γ, letExit, .eqStep sId rId mId args, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i heqS
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      injection hok with heq; subst heq
      exact wfSemTy_eqStepAdt heqS
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .if_ cond tBr eBr, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨_, _, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    split at hrest
    · obtain ⟨tTy, htB, hrest2⟩ := bind_ok_inv' hrest
      try dsimp only at hrest2
      obtain ⟨eTy, heB, hok⟩ := bind_ok_inv' hrest2
      try dsimp only at hok
      have htS := synthExprTR_wfSemTy hwfF hwfD hsemΓ htB
      have heS := synthExprTR_wfSemTy hwfF hwfD hsemΓ heB
      split at hok
      · injection hok with heq; subst heq; exact heS
      · split at hok
        · injection hok with heq; subst heq; exact htS
        · injection hok with heq; subst heq
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at htS heS
          simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
            wfArrowParams, wfMuValClosed, htS, heS]
    · cases hrest
  | tvars, ΓK, ΓR, Γ, letExit, .sub e targetTy, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
      try dsimp only at hok
      split at hok
      · injection hok with heq; subst heq; exact wfTy_wfRefineTy_to_wfSemTy hc.1 hc.2
      · cases hok
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .tryCatch body handler, T, hsemΓ, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨bTy, hb, hrest⟩ := bind_ok_inv' ht0
    try dsimp only at hrest
    obtain ⟨hTy0, hh, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    have hbS := synthExprTR_wfSemTy hwfF hwfD hsemΓ hb
    have hhU := wfSemTy_unfoldRefineHead (synthExprTR_wfSemTy hwfF hwfD hsemΓ hh)
    cases hunf : unfoldRefineHead hTy0 <;> rw [hunf] at hok hhU <;> try dsimp only at hok <;>
      try (cases hok; done)
    rename_i ps rTy
    cases ps with
    | nil => cases hok
    | cons p1 ps1 =>
      cases ps1 with
      | nil => cases hok
      | cons p2 ps2 =>
        cases ps2 with
        | cons _ _ => cases hok
        | nil =>
          try dsimp only at hok
          have hr2 : WfSemTy Δ [2] rTy = true := by
            simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
              wfArrowParams, wfMuValClosed, List.length, Bool.and_eq_true] at hhU
            simp [WfSemTy, WfSemPreTy, WfExtraTy,
              hhU.1.1.1.1.2, hhU.1.1.1.2.2, hhU.1.1.2.2, hhU.1.2.2, hhU.2.2]
          have houtR : WfSemTy Δ [] (substArrowParamsInTy [none, none] 0 .cov rTy) = true :=
            wfSemTy_substArrowParams (fun p _ ha => by
              cases p with
              | zero => cases ha
              | succ p0 =>
                cases p0 with
                | zero => cases ha
                | succ _ => simp at ha) .cov hr2
          split at hok
          · split at hok
            · split at hok
              · injection hok with heq; subst heq; exact houtR
              · split at hok
                · injection hok with heq; subst heq; exact hbS
                · injection hok with heq; subst heq
                  simp only [WfSemTy, WfSemPreTy, WfExtraTy, Bool.and_eq_true] at hbS houtR
                  simp [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed, wfRecDistinct,
                    wfArrowParams, wfMuValClosed, hbS, houtR]
            · cases hok
          · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .raise e, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    obtain ⟨_, _, hok⟩ := bind_ok_inv' ht0
    try dsimp only at hok
    split at hok
    · injection hok with heq; subst heq; rfl
    · cases hok
  | tvars, ΓK, ΓR, Γ, letExit, .unverifiedCast ty _ val cond, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases ty <;> try dsimp only at ht0 <;> try (cases ht0; done)
    rename_i rId args valArgs unfolded
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      cases hr : R[rId]? with
      | none => rw [hr] at ht0; cases ht0
      | some _ =>
        rw [hr] at ht0; try dsimp only at ht0
        split at ht0
        · obtain ⟨_, _, hr1⟩ := bind_ok_inv' ht0
          try dsimp only at hr1
          split at hr1
          · obtain ⟨_, _, hr2⟩ := bind_ok_inv' hr1
            try dsimp only at hr2
            split at hr2
            · injection hr2 with heq; subst heq; exact wfTy_wfRefineTy_to_wfSemTy hc.1 hc.2
            · cases hr2
          · cases hr1
        · cases ht0
    · cases ht0
  | tvars, ΓK, ΓR, Γ, letExit, .verifiedCast ty _ val cond, T, _, h => by
    unfold synthExprTR at h
    refine applyLetExitExcept_wfSemTy letExit (fun t0 ht0 => ?_) h
    cases ty <;> try dsimp only at ht0 <;> try (cases ht0; done)
    rename_i rId args valArgs unfolded
    split at ht0
    · rename_i hc; simp only [Bool.and_eq_true] at hc
      cases hr : R[rId]? with
      | none => rw [hr] at ht0; cases ht0
      | some _ =>
        rw [hr] at ht0; try dsimp only at ht0
        split at ht0
        · obtain ⟨_, _, hr1⟩ := bind_ok_inv' ht0
          try dsimp only at hr1
          split at hr1
          · obtain ⟨_, _, hr2⟩ := bind_ok_inv' hr1
            try dsimp only at hr2
            split at hr2
            · injection hr2 with heq; subst heq; exact wfTy_wfRefineTy_to_wfSemTy hc.1 hc.2
            · cases hr2
          · cases hr1
        · cases ht0
    · cases ht0

theorem synthTupleList_wfSemList {Δ : Adts} {R : Refines} {D : Defs}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      WfSemList Δ [] Γ = true →
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      WfSemList Δ [] ts = true
  | _, _, _, _, [], _, _, h => by unfold synthTupleList at h; injection h with heq; subst heq; rfl
  | _, _, _, _, _ :: _, _, hsemΓ, h => by
    unfold synthTupleList at h
    obtain ⟨t, ht, hrest⟩ := bind_ok_inv' h
    try dsimp only at hrest
    obtain ⟨ts, hts, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    injection hok with heq; subst heq
    have htS := synthExprTR_wfSemTy hwfF hwfD hsemΓ ht
    have htsS := synthTupleList_wfSemList hwfF hwfD hsemΓ hts
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, WfSemList, WfSemPreList, WfExtraList, Bool.and_eq_true] at htS htsS
    simp [WfSemList, WfSemPreList, WfExtraList, wfDataAritiesList, wfMuClosedList, wfRecDistinctList,
      wfArrowParamsList, wfMuValClosedList, htS, htsS]

theorem synthFieldList_wfSemFields {Δ : Adts} {R : Refines} {D : Defs}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      WfSemList Δ [] Γ = true →
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      WfSemFields Δ [] fts = true ∧ fts.map Prod.fst = fs.map Prod.fst
  | _, _, _, _, [], _, _, h => by unfold synthFieldList at h; injection h with heq; subst heq; exact ⟨rfl, rfl⟩
  | _, _, _, _, (k, _) :: _, _, hsemΓ, h => by
    unfold synthFieldList at h
    obtain ⟨t, ht, hrest⟩ := bind_ok_inv' h
    try dsimp only at hrest
    obtain ⟨fts, hfts, hok⟩ := bind_ok_inv' hrest
    try dsimp only at hok
    injection hok with heq; subst heq
    have htS := synthExprTR_wfSemTy hwfF hwfD hsemΓ ht
    obtain ⟨hftsS, hfst⟩ := synthFieldList_wfSemFields hwfF hwfD hsemΓ hfts
    simp only [WfSemTy, WfSemPreTy, WfExtraTy, WfSemFields, WfSemPreFields, WfExtraFields, Bool.and_eq_true] at htS hftsS
    exact ⟨by simp [WfSemFields, WfSemPreFields, WfExtraFields, wfDataAritiesFields, wfMuClosedFields,
      wfRecDistinctFields, wfArrowParamsFields, wfMuValClosedFields, htS, hftsS], congrArg (k :: ·) hfst⟩
end

theorem synthExpr_wfSemTy {Δ : Adts} {R : Refines} {D : Defs}
    (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (hsemΓ : WfSemList Δ [] Γ = true)
    (hsynth : synthExpr Δ R D tvars ΓK ΓR Γ e = .ok T) :
    WfSemTy Δ [] T = true :=
  synthExprTR_wfSemTy hwfF hwfD hsemΓ hsynth

end StaticPyretVerify
