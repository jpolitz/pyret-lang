import StaticPyretVerify.LogicalRelValMap

namespace StaticPyretVerify

open StaticPyret

mutual
def wfMuClosed : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => wfMuClosedList ps && wfMuClosed r
  | .meth s fn => wfMuClosed s && wfMuClosed fn
  | .forall_ b | .forallKey _ b | .forallRow _ b => wfMuClosed b
  | .mu b => noFreeArrowParam 0 b && wfMuClosed b
  | .tuple ts => wfMuClosedList ts
  | .record fs => wfMuClosedFields fs
  | .openRec s | .table s | .row s => wfMuClosedSchema s
  | .ref t | .rawArray t => wfMuClosed t
  | .data _ args => wfMuClosedVars args
  | .refine _ args _ u => wfMuClosedVars args && wfMuClosed u
  | .union a b => wfMuClosed a && wfMuClosed b

def wfMuClosedRowTail : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => wfMuClosed t

def wfMuClosedSchema : Schema → Bool
  | .mk es tl _ => wfMuClosedKeyFields es && wfMuClosedRowTail tl

def wfMuClosedKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfMuClosed t && wfMuClosedKeyFields rest

def wfMuClosedList : List Ty → Bool
  | [] => true
  | t :: ts => wfMuClosed t && wfMuClosedList ts

def wfMuClosedFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfMuClosed t && wfMuClosedFields rest

def wfMuClosedVars : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => wfMuClosed t && wfMuClosedVars rest
end

mutual
theorem wfRefineTy_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty},
      WfRefineTy R D vd ar au t = true → wfMuClosed t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .singStr _, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ | _, _, _, .tvar _, _ => rfl
  | _, _, _, .arrow ps r, h => by
    simp [WfRefineTy] at h
    simp [wfMuClosed, wfRefineTyList_wfMuClosed (ts := ps) h.1, wfRefineTy_wfMuClosed (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfRefineTy] at h
    simp [wfMuClosed, wfRefineTy_wfMuClosed (t := s) h.1, wfRefineTy_wfMuClosed (t := fn) h.2]
  | _, _, _, .forall_ b, h | _, _, _, .forallKey _ b, h | _, _, _, .forallRow _ b, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_wfMuClosed (t := b) h
  | _, _, _, .mu b, h => by
    simp [WfRefineTy] at h
    have hnf : noFreeArrowParam 0 b = true := wfRefineTy_noFreeArrowParam (ar := []) b h
    simp [wfMuClosed, hnf, wfRefineTy_wfMuClosed (vd := 0) (ar := []) (au := false) (t := b) h]
  | _, _, _, .tuple ts, h => by simp [WfRefineTy] at h; exact wfRefineTyList_wfMuClosed (ts := ts) h
  | _, _, _, .record fs, h => by simp [WfRefineTy] at h; exact wfRefineTyFields_wfMuClosed (fs := fs) h
  | _, _, _, .openRec s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_wfMuClosed (au := false) (s := s) h
  | _, _, _, .table s, h | _, _, _, .row s, h => by
    simp [WfRefineTy] at h; exact wfRefineSchema_wfMuClosed (s := s) h
  | _, _, _, .ref t, h | _, _, _, .rawArray t, h => by
    simp [WfRefineTy] at h; exact wfRefineTy_wfMuClosed (au := false) (t := t) h
  | _, _, _, .data _ args, h => by simp [WfRefineTy] at h; exact wfRefineTyVars_wfMuClosed (vs := args) h
  | _, _, _, .refine _ args _ u, h => by
    simp only [WfRefineTy, Bool.and_eq_true] at h
    simp [wfMuClosed, wfRefineTyVars_wfMuClosed (vs := args) h.1.2, wfRefineTy_wfMuClosed (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfRefineTy] at h
    simp [wfMuClosed, wfRefineTy_wfMuClosed (t := a) h.1, wfRefineTy_wfMuClosed (t := b) h.2]
termination_by _ _ _ t _ => sizeOf t

theorem wfRefineRowTail_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {tl : RowTail},
      WfRefineRowTail R D vd ar au tl = true → wfMuClosedRowTail tl = true
  | _, _, _, .closed, _ | _, _, _, .rvar _, _ => rfl
  | _, _, _, .slush t, h => wfRefineTy_wfMuClosed (t := t) h
termination_by _ _ _ tl _ => sizeOf tl

theorem wfRefineSchema_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema},
      WfRefineSchema R D vd ar au s = true → wfMuClosedSchema s = true
  | _, _, _, .mk es tl _, h => by
    simp [WfRefineSchema] at h
    simp [wfMuClosedSchema, wfRefineKeyFields_wfMuClosed (es := es) h.1,
      wfRefineRowTail_wfMuClosed (tl := tl) h.2]
termination_by _ _ _ s _ => sizeOf s

theorem wfRefineKeyFields_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {es : List (ColKey × Ty)},
      WfRefineKeyFields R D vd ar au es = true → wfMuClosedKeyFields es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineKeyFields] at h
    simp [wfMuClosedKeyFields, wfRefineTy_wfMuClosed (t := t) h.1,
      wfRefineKeyFields_wfMuClosed (es := rest) h.2]
termination_by _ _ _ es _ => sizeOf es

theorem wfRefineTyList_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {ts : List Ty},
      WfRefineTyList R D vd ar au ts = true → wfMuClosedList ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfRefineTyList] at h
    simp [wfMuClosedList, wfRefineTy_wfMuClosed (t := t) h.1, wfRefineTyList_wfMuClosed (ts := ts) h.2]
termination_by _ _ _ ts _ => sizeOf ts

theorem wfRefineTyFields_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {fs : List (PString × Ty)},
      WfRefineTyFields R D vd ar au fs = true → wfMuClosedFields fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineTyFields] at h
    simp [wfMuClosedFields, wfRefineTy_wfMuClosed (t := t) h.1,
      wfRefineTyFields_wfMuClosed (fs := rest) h.2]
termination_by _ _ _ fs _ => sizeOf fs

theorem wfRefineTyVars_wfMuClosed {R : Refines} {D : Defs} :
    ∀ {vd : Nat} {ar : List Nat} {au : Bool} {vs : List (Variance × Ty)},
      WfRefineTyVars R D vd ar au vs = true → wfMuClosedVars vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfRefineTyVars] at h
    simp [wfMuClosedVars, wfRefineTy_wfMuClosed (t := t) h.1,
      wfRefineTyVars_wfMuClosed (vs := rest) h.2]
termination_by _ _ _ vs _ => sizeOf vs
end

def WfExtraTy (Δ : Adts) (t : Ty) : Bool :=
  wfDataArities Δ t && wfMuClosed t

def WfExtraSchema (Δ : Adts) (s : Schema) : Bool :=
  wfDataAritiesSchema Δ s && wfMuClosedSchema s

def WfExtraKeyFields (Δ : Adts) (es : List (ColKey × Ty)) : Bool :=
  wfDataAritiesKeyFields Δ es && wfMuClosedKeyFields es

def WfExtraList (Δ : Adts) (ts : List Ty) : Bool :=
  wfDataAritiesList Δ ts && wfMuClosedList ts

def WfExtraFields (Δ : Adts) (fs : List (PString × Ty)) : Bool :=
  wfDataAritiesFields Δ fs && wfMuClosedFields fs

def WfExtraVars (Δ : Adts) (vs : List (Variance × Ty)) : Bool :=
  wfDataAritiesVars Δ vs && wfMuClosedVars vs

def WfSubTy (Δ : Adts) (ΓK ΓR : List (List ColKey)) (t : Ty) : Bool :=
  SepTy ΓK ΓR t && WfExtraTy Δ t

def WfSubSchema (Δ : Adts) (ΓK ΓR : List (List ColKey)) (s : Schema) : Bool :=
  SepSchema ΓK ΓR s && WfExtraSchema Δ s

theorem wfTy_wfSubTy {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {t : Ty}
    (hw : WfTy Δ tvars ΓK ΓR t = true)
    (hr : WfRefineTy R D vd ar au t = true) :
    WfSubTy Δ ΓK ΓR t = true := by
  simp [WfSubTy, WfExtraTy, wfTy_to_sepTy hw, wfTy_wfDataArities hw, wfRefineTy_wfMuClosed hr]

theorem wfSchema_wfSubSchema {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vd : Nat} {ar : List Nat} {au : Bool} {s : Schema}
    (hw : WfSchema Δ tvars ΓK ΓR s = true)
    (hr : WfRefineSchema R D vd ar au s = true) :
    WfSubSchema Δ ΓK ΓR s = true := by
  simp [WfSubSchema, WfExtraSchema, wfSchema_to_sepSchema hw,
    wfSchema_wfDataArities hw, wfRefineSchema_wfMuClosed hr]

mutual
theorem noFreeArrowParam_mono_depth :
    ∀ {d1 d2 : Nat} {t : Ty}, d1 ≤ d2 → noFreeArrowParam d1 t = true → noFreeArrowParam d2 t = true
  | _, _, .num, _, _ | _, _, .str, _, _ | _, _, .singStr _, _, _ | _, _, .bool, _, _
  | _, _, .nothing, _, _ | _, _, .top, _, _ | _, _, .bot, _, _ | _, _, .tvar _, _, _ => rfl
  | _, _, .mu _, _, h => h
  | _, _, .arrow ps r, hle, h => by
    simp [noFreeArrowParam] at h ⊢
    exact ⟨noFreeArrowParamList_mono_depth (ts := ps) (Nat.add_le_add_right hle 1) h.1,
      noFreeArrowParam_mono_depth (t := r) (Nat.add_le_add_right hle 1) h.2⟩
  | _, _, .meth s fn, hle, h => by
    simp [noFreeArrowParam] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := s) hle h.1, noFreeArrowParam_mono_depth (t := fn) hle h.2⟩
  | _, _, .forall_ b, hle, h | _, _, .forallKey _ b, hle, h | _, _, .forallRow _ b, hle, h => by
    simp [noFreeArrowParam] at h ⊢; exact noFreeArrowParam_mono_depth (t := b) hle h
  | _, _, .tuple ts, hle, h => noFreeArrowParamList_mono_depth (ts := ts) hle h
  | _, _, .record fs, hle, h => noFreeArrowParamFields_mono_depth (fs := fs) hle h
  | _, _, .openRec s, hle, h | _, _, .table s, hle, h | _, _, .row s, hle, h =>
    noFreeArrowParamSchema_mono_depth (s := s) hle h
  | _, _, .ref t, hle, h | _, _, .rawArray t, hle, h =>
    noFreeArrowParam_mono_depth (t := t) hle h
  | _, _, .data _ args, hle, h => noFreeArrowParamVars_mono_depth (vs := args) hle h
  | _, d2, .refine _ args vas u, hle, h => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at h ⊢
    refine ⟨⟨?_, noFreeArrowParamVars_mono_depth (vs := args) hle h.1.2⟩,
      noFreeArrowParam_mono_depth (t := u) hle h.2⟩
    rw [List.all_eq_true]
    intro vi hvi
    have h0 := List.all_eq_true.mp h.1.1 vi hvi
    cases vi with
    | param ad _ =>
      have hlt : ad < _ := of_decide_eq_true h0
      exact decide_eq_true (Nat.lt_of_lt_of_le hlt hle)
    | _ => rfl
  | _, _, .union a b, hle, h => by
    simp [noFreeArrowParam] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := a) hle h.1, noFreeArrowParam_mono_depth (t := b) hle h.2⟩
termination_by _ _ t _ _ => sizeOf t

theorem noFreeArrowParamRowTail_mono_depth :
    ∀ {d1 d2 : Nat} {tl : RowTail}, d1 ≤ d2 → noFreeArrowParamRowTail d1 tl = true → noFreeArrowParamRowTail d2 tl = true
  | _, _, .closed, _, _ | _, _, .rvar _, _, _ => rfl
  | _, _, .slush t, hle, h => noFreeArrowParam_mono_depth (t := t) hle h
termination_by _ _ tl _ _ => sizeOf tl

theorem noFreeArrowParamSchema_mono_depth :
    ∀ {d1 d2 : Nat} {s : Schema}, d1 ≤ d2 → noFreeArrowParamSchema d1 s = true → noFreeArrowParamSchema d2 s = true
  | _, _, .mk es tl _, hle, h => by
    simp [noFreeArrowParamSchema] at h ⊢
    exact ⟨noFreeArrowParamKeyFields_mono_depth (es := es) hle h.1,
      noFreeArrowParamRowTail_mono_depth (tl := tl) hle h.2⟩
termination_by _ _ s _ _ => sizeOf s

theorem noFreeArrowParamKeyFields_mono_depth :
    ∀ {d1 d2 : Nat} {es : List (ColKey × Ty)},
      d1 ≤ d2 → noFreeArrowParamKeyFields d1 es = true → noFreeArrowParamKeyFields d2 es = true
  | _, _, [], _, _ => rfl
  | _, _, (_, t) :: rest, hle, h => by
    simp [noFreeArrowParamKeyFields] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := t) hle h.1,
      noFreeArrowParamKeyFields_mono_depth (es := rest) hle h.2⟩
termination_by _ _ es _ _ => sizeOf es

theorem noFreeArrowParamList_mono_depth :
    ∀ {d1 d2 : Nat} {ts : List Ty}, d1 ≤ d2 → noFreeArrowParamList d1 ts = true → noFreeArrowParamList d2 ts = true
  | _, _, [], _, _ => rfl
  | _, _, t :: rest, hle, h => by
    simp [noFreeArrowParamList] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := t) hle h.1,
      noFreeArrowParamList_mono_depth (ts := rest) hle h.2⟩
termination_by _ _ ts _ _ => sizeOf ts

theorem noFreeArrowParamFields_mono_depth :
    ∀ {d1 d2 : Nat} {fs : List (PString × Ty)},
      d1 ≤ d2 → noFreeArrowParamFields d1 fs = true → noFreeArrowParamFields d2 fs = true
  | _, _, [], _, _ => rfl
  | _, _, (_, t) :: rest, hle, h => by
    simp [noFreeArrowParamFields] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := t) hle h.1,
      noFreeArrowParamFields_mono_depth (fs := rest) hle h.2⟩
termination_by _ _ fs _ _ => sizeOf fs

theorem noFreeArrowParamVars_mono_depth :
    ∀ {d1 d2 : Nat} {vs : List (Variance × Ty)},
      d1 ≤ d2 → noFreeArrowParamVars d1 vs = true → noFreeArrowParamVars d2 vs = true
  | _, _, [], _, _ => rfl
  | _, _, (_, t) :: rest, hle, h => by
    simp [noFreeArrowParamVars] at h ⊢
    exact ⟨noFreeArrowParam_mono_depth (t := t) hle h.1,
      noFreeArrowParamVars_mono_depth (vs := rest) hle h.2⟩
termination_by _ _ vs _ _ => sizeOf vs
end

mutual
theorem noFreeArrowParam_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {t : Ty}, noFreeArrowParam d t = true → noFreeArrowParam d (renameAll fT fK fR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ | _, .tvar _, _ => rfl
  | _, .arrow ps r, h => by
    simp [noFreeArrowParam] at h
    simp [renameAll, noFreeArrowParam,
      noFreeArrowParamList_renameAll fT fK fR (ts := ps) h.1,
      noFreeArrowParam_renameAll fT fK fR (t := r) h.2]
  | _, .meth s fn, h => by
    simp [noFreeArrowParam] at h
    simp [renameAll, noFreeArrowParam,
      noFreeArrowParam_renameAll fT fK fR (t := s) h.1,
      noFreeArrowParam_renameAll fT fK fR (t := fn) h.2]
  | _, .forall_ b, h => by
    simp [noFreeArrowParam] at h
    exact noFreeArrowParam_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | _, .forallKey _ b, h => by
    simp [noFreeArrowParam] at h
    exact noFreeArrowParam_renameAll fT (liftTyRen 1 fK) fR (t := b) h
  | _, .forallRow _ b, h => by
    simp [noFreeArrowParam] at h
    exact noFreeArrowParam_renameAll fT fK (liftTyRen 1 fR) (t := b) h
  | _, .mu b, h => by
    simp [noFreeArrowParam] at h
    exact noFreeArrowParam_renameAll (liftTyRen 1 fT) fK fR (t := b) h
  | _, .tuple ts, h => noFreeArrowParamList_renameAll fT fK fR (ts := ts) h
  | _, .record fs, h => noFreeArrowParamFields_renameAll fT fK fR (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h =>
    noFreeArrowParamSchema_renameAll fT fK fR (s := s) h
  | _, .ref t, h | _, .rawArray t, h => noFreeArrowParam_renameAll fT fK fR (t := t) h
  | _, .data _ args, h => noFreeArrowParamVars_renameAll fT fK fR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at h
    simp [renameAll, noFreeArrowParam, h.1.1,
      noFreeArrowParamVars_renameAll fT fK fR (vs := args) h.1.2,
      noFreeArrowParam_renameAll fT fK fR (t := u) h.2]
  | _, .union a b, h => by
    simp [noFreeArrowParam] at h
    simp [renameAll, noFreeArrowParam,
      noFreeArrowParam_renameAll fT fK fR (t := a) h.1,
      noFreeArrowParam_renameAll fT fK fR (t := b) h.2]
termination_by _ t _ => sizeOf t

theorem noFreeArrowParamRowTail_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {tl : RowTail},
      noFreeArrowParamRowTail d tl = true → noFreeArrowParamRowTail d (renameAllRowTail fT fK fR tl) = true
  | _, .closed, _ | _, .rvar _, _ => rfl
  | _, .slush t, h => noFreeArrowParam_renameAll fT fK fR (t := t) h
termination_by _ tl _ => sizeOf tl

theorem noFreeArrowParamSchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {s : Schema},
      noFreeArrowParamSchema d s = true → noFreeArrowParamSchema d (renameAllSchema fT fK fR s) = true
  | _, .mk es tl _, h => by
    simp [noFreeArrowParamSchema] at h
    simp [renameAllSchema, noFreeArrowParamSchema,
      noFreeArrowParamKeyFields_renameAll fT fK fR (es := es) h.1,
      noFreeArrowParamRowTail_renameAll fT fK fR (tl := tl) h.2]
termination_by _ s _ => sizeOf s

theorem noFreeArrowParamKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {es : List (ColKey × Ty)},
      noFreeArrowParamKeyFields d es = true → noFreeArrowParamKeyFields d (renameAllKeyFields fT fK fR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamKeyFields] at h
    simp [renameAllKeyFields, noFreeArrowParamKeyFields,
      noFreeArrowParam_renameAll fT fK fR (t := t) h.1,
      noFreeArrowParamKeyFields_renameAll fT fK fR (es := rest) h.2]
termination_by _ es _ => sizeOf es

theorem noFreeArrowParamList_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {ts : List Ty},
      noFreeArrowParamList d ts = true → noFreeArrowParamList d (renameAllList fT fK fR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [noFreeArrowParamList] at h
    simp [renameAllList, noFreeArrowParamList,
      noFreeArrowParam_renameAll fT fK fR (t := t) h.1,
      noFreeArrowParamList_renameAll fT fK fR (ts := rest) h.2]
termination_by _ ts _ => sizeOf ts

theorem noFreeArrowParamFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {fs : List (PString × Ty)},
      noFreeArrowParamFields d fs = true → noFreeArrowParamFields d (renameAllFields fT fK fR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamFields] at h
    simp [renameAllFields, noFreeArrowParamFields,
      noFreeArrowParam_renameAll fT fK fR (t := t) h.1,
      noFreeArrowParamFields_renameAll fT fK fR (fs := rest) h.2]
termination_by _ fs _ => sizeOf fs

theorem noFreeArrowParamVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ {d : Nat} {vs : List (Variance × Ty)},
      noFreeArrowParamVars d vs = true → noFreeArrowParamVars d (renameAllVarList fT fK fR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamVars] at h
    simp [renameAllVarList, noFreeArrowParamVars,
      noFreeArrowParam_renameAll fT fK fR (t := t) h.1,
      noFreeArrowParamVars_renameAll fT fK fR (vs := rest) h.2]
termination_by _ vs _ => sizeOf vs
end

mutual
theorem noOrderedRvar_renameAll (fT fK fR : Nat → Nat) :
    ∀ (t : Ty), noOrderedRvar t = true → noOrderedRvar (renameAll fT fK fR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ | .tvar _, _ => rfl
  | .arrow ps r, h => by
    simp [noOrderedRvar] at h
    simp [renameAll, noOrderedRvar, noOrderedRvarList_renameAll fT fK fR ps h.1, noOrderedRvar_renameAll fT fK fR r h.2]
  | .meth s fn, h => by
    simp [noOrderedRvar] at h
    simp [renameAll, noOrderedRvar, noOrderedRvar_renameAll fT fK fR s h.1, noOrderedRvar_renameAll fT fK fR fn h.2]
  | .forall_ b, h | .mu b, h => noOrderedRvar_renameAll (liftTyRen 1 fT) fK fR b h
  | .forallKey _ b, h => noOrderedRvar_renameAll fT (liftTyRen 1 fK) fR b h
  | .forallRow _ b, h => noOrderedRvar_renameAll fT fK (liftTyRen 1 fR) b h
  | .tuple ts, h => noOrderedRvarList_renameAll fT fK fR ts h
  | .record fs, h => noOrderedRvarFields_renameAll fT fK fR fs h
  | .openRec s, h | .table s, h | .row s, h => noOrderedRvarSchema_renameAll fT fK fR s h
  | .ref t, h | .rawArray t, h => noOrderedRvar_renameAll fT fK fR t h
  | .data _ args, h => noOrderedRvarVars_renameAll fT fK fR args h
  | .refine _ args _ u, h => by
    simp [noOrderedRvar] at h
    simp [renameAll, noOrderedRvar, noOrderedRvarVars_renameAll fT fK fR args h.1, noOrderedRvar_renameAll fT fK fR u h.2]
  | .union a b, h => by
    simp [noOrderedRvar] at h
    simp [renameAll, noOrderedRvar, noOrderedRvar_renameAll fT fK fR a h.1, noOrderedRvar_renameAll fT fK fR b h.2]
termination_by t _ => sizeOf t

theorem noOrderedRvarSchema_renameAll (fT fK fR : Nat → Nat) :
    ∀ (s : Schema), noOrderedRvarSchema s = true → noOrderedRvarSchema (renameAllSchema fT fK fR s) = true
  | .mk es tl ord, h => by
    cases tl with
    | closed =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true] at h
      simp [renameAllSchema, renameAllRowTail, noOrderedRvarSchema, noOrderedRvarRowTail,
        noOrderedRvarKeyFields_renameAll fT fK fR es h]
    | slush ut =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at h
      simp [renameAllSchema, renameAllRowTail, noOrderedRvarSchema, noOrderedRvarRowTail,
        noOrderedRvarKeyFields_renameAll fT fK fR es h.1, noOrderedRvar_renameAll fT fK fR ut h.2]
    | rvar _ =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at h
      simp [renameAllSchema, renameAllRowTail, noOrderedRvarSchema, noOrderedRvarRowTail,
        noOrderedRvarKeyFields_renameAll fT fK fR es h.1, h.2]
termination_by s _ => sizeOf s

theorem noOrderedRvarKeyFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)),
      noOrderedRvarKeyFields es = true → noOrderedRvarKeyFields (renameAllKeyFields fT fK fR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarKeyFields] at h
    simp [renameAllKeyFields, noOrderedRvarKeyFields,
      noOrderedRvar_renameAll fT fK fR t h.1, noOrderedRvarKeyFields_renameAll fT fK fR rest h.2]
termination_by es _ => sizeOf es

theorem noOrderedRvarList_renameAll (fT fK fR : Nat → Nat) :
    ∀ (ts : List Ty), noOrderedRvarList ts = true → noOrderedRvarList (renameAllList fT fK fR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [noOrderedRvarList] at h
    simp [renameAllList, noOrderedRvarList,
      noOrderedRvar_renameAll fT fK fR t h.1, noOrderedRvarList_renameAll fT fK fR rest h.2]
termination_by ts _ => sizeOf ts

theorem noOrderedRvarFields_renameAll (fT fK fR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)),
      noOrderedRvarFields fs = true → noOrderedRvarFields (renameAllFields fT fK fR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarFields] at h
    simp [renameAllFields, noOrderedRvarFields,
      noOrderedRvar_renameAll fT fK fR t h.1, noOrderedRvarFields_renameAll fT fK fR rest h.2]
termination_by fs _ => sizeOf fs

theorem noOrderedRvarVars_renameAll (fT fK fR : Nat → Nat) :
    ∀ (vs : List (Variance × Ty)),
      noOrderedRvarVars vs = true → noOrderedRvarVars (renameAllVarList fT fK fR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarVars] at h
    simp [renameAllVarList, noOrderedRvarVars,
      noOrderedRvar_renameAll fT fK fR t h.1, noOrderedRvarVars_renameAll fT fK fR rest h.2]
termination_by vs _ => sizeOf vs
end

private theorem noOrderedRvarKeyFields_append :
    ∀ {es1 es2 : List (ColKey × Ty)},
      noOrderedRvarKeyFields es1 = true → noOrderedRvarKeyFields es2 = true →
      noOrderedRvarKeyFields (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: rest, _, h1, h2 => by
    simp only [List.cons_append, noOrderedRvarKeyFields, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, noOrderedRvarKeyFields_append h1.2 h2⟩

mutual
theorem noOrderedRvar_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (t : Ty), noOrderedRvar t = true → noOrderedRvar (substAll σT σK σR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ => rfl
  | .tvar i, _ => hT i
  | .arrow ps r, h => by
    simp [noOrderedRvar] at h
    simp [substAll, noOrderedRvar,
      noOrderedRvarList_substAll (σK := σK) hT hR ps h.1,
      noOrderedRvar_substAll (σK := σK) hT hR r h.2]
  | .meth s fn, h => by
    simp [noOrderedRvar] at h
    simp [substAll, noOrderedRvar,
      noOrderedRvar_substAll (σK := σK) hT hR s h.1,
      noOrderedRvar_substAll (σK := σK) hT hR fn h.2]
  | .forall_ b, h | .mu b, h => by
    have hT' : ∀ i, noOrderedRvar (liftTySubstAll 1 0 0 σT i) = true
      | 0 => rfl
      | i + 1 => noOrderedRvar_renameAll (· + 1) (· + 0) (· + 0) _ (hT i)
    have hR' : ∀ r, noOrderedRvarSchema (liftRowSubstAll 1 0 0 σR r) = true :=
      fun r => noOrderedRvarSchema_renameAll (· + 1) (· + 0) (· + 0) _ (hR r)
    exact noOrderedRvar_substAll (σK := σK) hT' hR' b h
  | .forallKey _ b, h => by
    have hT' : ∀ i, noOrderedRvar (liftTySubstAll 0 1 0 σT i) = true :=
      fun i => noOrderedRvar_renameAll (· + 0) (· + 1) (· + 0) _ (hT i)
    have hR' : ∀ r, noOrderedRvarSchema (liftRowSubstAll 0 1 0 σR r) = true :=
      fun r => noOrderedRvarSchema_renameAll (· + 0) (· + 1) (· + 0) _ (hR r)
    exact noOrderedRvar_substAll (σK := liftKeySubstAll 1 σK) hT' hR' b h
  | .forallRow _ b, h => by
    have hT' : ∀ i, noOrderedRvar (liftTySubstAll 0 0 1 σT i) = true :=
      fun i => noOrderedRvar_renameAll (· + 0) (· + 0) (· + 1) _ (hT i)
    have hR' : ∀ r, noOrderedRvarSchema (liftRowSubstAll 0 0 1 σR r) = true
      | 0 => rfl
      | r + 1 => noOrderedRvarSchema_renameAll (· + 0) (· + 0) (· + 1) _ (hR r)
    exact noOrderedRvar_substAll (σK := σK) hT' hR' b h
  | .tuple ts, h => noOrderedRvarList_substAll (σK := σK) hT hR ts h
  | .record fs, h => noOrderedRvarFields_substAll (σK := σK) hT hR fs h
  | .openRec s, h | .table s, h | .row s, h => noOrderedRvarSchema_substAll (σK := σK) hT hR s h
  | .ref t, h | .rawArray t, h => noOrderedRvar_substAll (σK := σK) hT hR t h
  | .data _ args, h => noOrderedRvarVars_substAll (σK := σK) hT hR args h
  | .refine _ args _ u, h => by
    simp [noOrderedRvar] at h
    simp [substAll, noOrderedRvar,
      noOrderedRvarVars_substAll (σK := σK) hT hR args h.1,
      noOrderedRvar_substAll (σK := σK) hT hR u h.2]
  | .union a b, h => by
    simp [noOrderedRvar] at h
    simp [substAll, noOrderedRvar,
      noOrderedRvar_substAll (σK := σK) hT hR a h.1,
      noOrderedRvar_substAll (σK := σK) hT hR b h.2]
termination_by t _ => sizeOf t

theorem noOrderedRvarSchema_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (s : Schema), noOrderedRvarSchema s = true → noOrderedRvarSchema (substAllSchema σT σK σR s) = true
  | .mk es tl ord, h => by
    cases tl with
    | closed =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true] at h
      simp [substAllSchema, noOrderedRvarSchema, noOrderedRvarRowTail,
        noOrderedRvarKeyFields_substAll (σK := σK) hT hR es h]
    | slush ut =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at h
      simp [substAllSchema, noOrderedRvarSchema, noOrderedRvarRowTail,
        noOrderedRvarKeyFields_substAll (σK := σK) hT hR es h.1,
        noOrderedRvar_substAll (σK := σK) hT hR ut h.2]
    | rvar r =>
      simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at h
      have hes' := noOrderedRvarKeyFields_substAll (σK := σK) hT hR es h.1
      have hr0 := hR r
      cases hsr : σR r with
      | mk rEs rTl rOrd =>
        rw [hsr] at hr0
        cases rTl with
        | closed =>
          simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true] at hr0
          simp [substAllSchema, hsr, noOrderedRvarSchema, noOrderedRvarRowTail,
            noOrderedRvarKeyFields_append hes' hr0]
        | slush rut =>
          simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at hr0
          simp [substAllSchema, hsr, noOrderedRvarSchema, noOrderedRvarRowTail,
            noOrderedRvarKeyFields_append hes' hr0.1, hr0.2]
        | rvar rr =>
          simp only [noOrderedRvarSchema, noOrderedRvarRowTail, Bool.and_true, Bool.and_eq_true] at hr0
          simp [substAllSchema, hsr, noOrderedRvarSchema, noOrderedRvarRowTail,
            noOrderedRvarKeyFields_append hes' hr0.1, h.2]
termination_by s _ => sizeOf s

theorem noOrderedRvarKeyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (es : List (ColKey × Ty)),
      noOrderedRvarKeyFields es = true → noOrderedRvarKeyFields (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarKeyFields] at h
    simp [substAllKeyFields, noOrderedRvarKeyFields,
      noOrderedRvar_substAll (σK := σK) hT hR t h.1,
      noOrderedRvarKeyFields_substAll (σK := σK) hT hR rest h.2]
termination_by es _ => sizeOf es

theorem noOrderedRvarList_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (ts : List Ty), noOrderedRvarList ts = true → noOrderedRvarList (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp [noOrderedRvarList] at h
    simp [substAllList, noOrderedRvarList,
      noOrderedRvar_substAll (σK := σK) hT hR t h.1,
      noOrderedRvarList_substAll (σK := σK) hT hR rest h.2]
termination_by ts _ => sizeOf ts

theorem noOrderedRvarFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (fs : List (PString × Ty)),
      noOrderedRvarFields fs = true → noOrderedRvarFields (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarFields] at h
    simp [substAllFields, noOrderedRvarFields,
      noOrderedRvar_substAll (σK := σK) hT hR t h.1,
      noOrderedRvarFields_substAll (σK := σK) hT hR rest h.2]
termination_by fs _ => sizeOf fs

theorem noOrderedRvarVars_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noOrderedRvar (σT i) = true)
    (hR : ∀ r, noOrderedRvarSchema (σR r) = true) :
    ∀ (vs : List (Variance × Ty)),
      noOrderedRvarVars vs = true → noOrderedRvarVars (substAllVarList σT σK σR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [noOrderedRvarVars] at h
    simp [substAllVarList, noOrderedRvarVars,
      noOrderedRvar_substAll (σK := σK) hT hR t h.1,
      noOrderedRvarVars_substAll (σK := σK) hT hR rest h.2]
termination_by vs _ => sizeOf vs
end

mutual
theorem wfExtra_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {t : Ty}, WfExtraTy Δ t = true → WfExtraTy Δ (renameAll fT fK fR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ | .tvar _, _ => rfl
  | .arrow ps r, h => by
    simp only [WfExtraTy, renameAll, wfDataArities, wfMuClosed, Bool.and_eq_true] at h ⊢
    have hps := wfExtraList_renameAll (Δ := Δ) fT fK fR (ts := ps)
      (by rw [WfExtraList, Bool.and_eq_true]; exact ⟨h.1.1, h.2.1⟩)
    have hr := wfExtra_renameAll (Δ := Δ) fT fK fR (t := r)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
    simp only [WfExtraList, WfExtraTy, Bool.and_eq_true] at hps hr
    exact ⟨⟨hps.1, hr.1⟩, ⟨hps.2, hr.2⟩⟩
  | .meth s fn, h => by
    simp only [WfExtraTy, renameAll, wfDataArities, wfMuClosed, Bool.and_eq_true] at h ⊢
    have hs := wfExtra_renameAll (Δ := Δ) fT fK fR (t := s)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.1, h.2.1⟩)
    have hfn := wfExtra_renameAll (Δ := Δ) fT fK fR (t := fn)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
    simp only [WfExtraTy, Bool.and_eq_true] at hs hfn
    exact ⟨⟨hs.1, hfn.1⟩, ⟨hs.2, hfn.2⟩⟩
  | .forall_ b, h => wfExtra_renameAll (Δ := Δ) (liftTyRen 1 fT) fK fR (t := b) h
  | .forallKey _ b, h => wfExtra_renameAll (Δ := Δ) fT (liftTyRen 1 fK) fR (t := b) h
  | .forallRow _ b, h => wfExtra_renameAll (Δ := Δ) fT fK (liftTyRen 1 fR) (t := b) h
  | .mu b, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hb := wfExtra_renameAll (Δ := Δ) (liftTyRen 1 fT) fK fR (t := b) (by simp [WfExtraTy, h.1.1, h.2.2])
    simp only [WfExtraTy, Bool.and_eq_true] at hb
    simp [WfExtraTy, renameAll, wfDataArities, wfMuClosed, hb.1, hb.2,
      noOrderedRvar_renameAll (liftTyRen 1 fT) fK fR b h.1.2,
      noFreeArrowParam_renameAll (liftTyRen 1 fT) fK fR h.2.1]
  | .tuple ts, h => wfExtraList_renameAll (Δ := Δ) fT fK fR (ts := ts) h
  | .record fs, h => wfExtraFields_renameAll (Δ := Δ) fT fK fR (fs := fs) h
  | .openRec s, h | .table s, h | .row s, h => wfExtraSchema_renameAll (Δ := Δ) fT fK fR (s := s) h
  | .ref t, h | .rawArray t, h => wfExtra_renameAll (Δ := Δ) fT fK fR (t := t) h
  | .data _ args, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_renameAll (Δ := Δ) fT fK fR (vs := args) (by simp [WfExtraVars, h.1.2, h.2])
    simp only [WfExtraVars, Bool.and_eq_true] at ha
    have hfst : (renameAllVarList fT fK fR args).map Prod.fst = args.map Prod.fst := by
      clear h ha
      induction args with
      | nil => rfl
      | cons hd rest ih => exact congrArg (_ :: ·) ih
    simp only [WfExtraTy, renameAll, wfDataArities, wfMuClosed, hfst, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ha.1⟩, ha.2⟩
  | .refine _ args _ u, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_renameAll (Δ := Δ) fT fK fR (vs := args) (by simp [WfExtraVars, h.1.1, h.2.1])
    have hu := wfExtra_renameAll (Δ := Δ) fT fK fR (t := u) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraVars, WfExtraTy, Bool.and_eq_true] at ha hu
    simp [WfExtraTy, renameAll, wfDataArities, wfMuClosed, ha.1, ha.2, hu.1, hu.2]
  | .union a b, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtra_renameAll (Δ := Δ) fT fK fR (t := a) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hb := wfExtra_renameAll (Δ := Δ) fT fK fR (t := b) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraTy, Bool.and_eq_true] at ha hb
    simp [WfExtraTy, renameAll, wfDataArities, wfMuClosed, ha.1, ha.2, hb.1, hb.2]
termination_by t _ => sizeOf t

theorem wfExtraSchema_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {s : Schema}, WfExtraSchema Δ s = true → WfExtraSchema Δ (renameAllSchema fT fK fR s) = true
  | .mk es tl _, h => by
    simp only [WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at h
    have hes := wfExtraKeyFields_renameAll (Δ := Δ) fT fK fR (es := es) (by simp [WfExtraKeyFields, h.1.1, h.2.1])
    simp only [WfExtraKeyFields, Bool.and_eq_true] at hes
    cases tl with
    | closed | rvar _ =>
      simp [WfExtraSchema, renameAllSchema, renameAllRowTail, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2]
    | slush ut =>
      have hut := wfExtra_renameAll (Δ := Δ) fT fK fR (t := ut)
        (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
      simp only [WfExtraTy, Bool.and_eq_true] at hut
      simp [WfExtraSchema, renameAllSchema, renameAllRowTail, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2, hut.1, hut.2]
termination_by s _ => sizeOf s

theorem wfExtraKeyFields_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {es : List (ColKey × Ty)}, WfExtraKeyFields Δ es = true → WfExtraKeyFields Δ (renameAllKeyFields fT fK fR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h
    have ht := wfExtra_renameAll (Δ := Δ) fT fK fR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraKeyFields_renameAll (Δ := Δ) fT fK fR (es := rest) (by simp [WfExtraKeyFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraKeyFields, Bool.and_eq_true] at ht hr
    simp [WfExtraKeyFields, renameAllKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, ht.1, ht.2, hr.1, hr.2]
termination_by es _ => sizeOf es

theorem wfExtraList_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {ts : List Ty}, WfExtraList Δ ts = true → WfExtraList Δ (renameAllList fT fK fR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at h
    have ht := wfExtra_renameAll (Δ := Δ) fT fK fR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraList_renameAll (Δ := Δ) fT fK fR (ts := rest) (by simp [WfExtraList, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraList, Bool.and_eq_true] at ht hr
    simp [WfExtraList, renameAllList, wfDataAritiesList, wfMuClosedList, ht.1, ht.2, hr.1, hr.2]
termination_by ts _ => sizeOf ts

theorem wfExtraFields_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {fs : List (PString × Ty)}, WfExtraFields Δ fs = true → WfExtraFields Δ (renameAllFields fT fK fR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at h
    have ht := wfExtra_renameAll (Δ := Δ) fT fK fR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraFields_renameAll (Δ := Δ) fT fK fR (fs := rest) (by simp [WfExtraFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraFields, Bool.and_eq_true] at ht hr
    simp [WfExtraFields, renameAllFields, wfDataAritiesFields, wfMuClosedFields, ht.1, ht.2, hr.1, hr.2]
termination_by fs _ => sizeOf fs

theorem wfExtraVars_renameAll {Δ : Adts} (fT fK fR : Nat → Nat) :
    ∀ {vs : List (Variance × Ty)}, WfExtraVars Δ vs = true → WfExtraVars Δ (renameAllVarList fT fK fR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraVars, wfDataAritiesVars, wfMuClosedVars, Bool.and_eq_true] at h
    have ht := wfExtra_renameAll (Δ := Δ) fT fK fR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraVars_renameAll (Δ := Δ) fT fK fR (vs := rest) (by simp [WfExtraVars, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraVars, Bool.and_eq_true] at ht hr
    simp [WfExtraVars, renameAllVarList, wfDataAritiesVars, wfMuClosedVars, ht.1, ht.2, hr.1, hr.2]
termination_by vs _ => sizeOf vs
end

mutual
theorem noFreeArrowParam_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {t : Ty}, noFreeArrowParam d t = true → noFreeArrowParam d (substAll σT σK σR t) = true
  | _, .num, _ | _, .str, _ | _, .singStr _, _ | _, .bool, _
  | _, .nothing, _ | _, .top, _ | _, .bot, _ => rfl
  | d, .tvar i, _ => noFreeArrowParam_mono_depth (Nat.zero_le d) (hT i)
  | _, .arrow ps r, h => by
    simp [noFreeArrowParam] at h
    simp [substAll, noFreeArrowParam,
      noFreeArrowParamList_substAll (σK := σK) hT hR (ts := ps) h.1,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := r) h.2]
  | _, .meth s fn, h => by
    simp [noFreeArrowParam] at h
    simp [substAll, noFreeArrowParam,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := s) h.1,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := fn) h.2]
  | _, .forall_ b, h | _, .mu b, h => by
    simp [noFreeArrowParam] at h
    have hT' : ∀ i, noFreeArrowParam 0 (liftTySubstAll 1 0 0 σT i) = true
      | 0 => rfl
      | i + 1 => noFreeArrowParam_renameAll (· + 1) (· + 0) (· + 0) (hT i)
    have hR' : ∀ r, noFreeArrowParamSchema 0 (liftRowSubstAll 1 0 0 σR r) = true :=
      fun r => noFreeArrowParamSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r)
    exact noFreeArrowParam_substAll (σK := σK) hT' hR' (t := b) h
  | _, .forallKey _ b, h => by
    simp [noFreeArrowParam] at h
    have hT' : ∀ i, noFreeArrowParam 0 (liftTySubstAll 0 1 0 σT i) = true :=
      fun i => noFreeArrowParam_renameAll (· + 0) (· + 1) (· + 0) (hT i)
    have hR' : ∀ r, noFreeArrowParamSchema 0 (liftRowSubstAll 0 1 0 σR r) = true :=
      fun r => noFreeArrowParamSchema_renameAll (· + 0) (· + 1) (· + 0) (hR r)
    exact noFreeArrowParam_substAll (σK := liftKeySubstAll 1 σK) hT' hR' (t := b) h
  | _, .forallRow _ b, h => by
    simp [noFreeArrowParam] at h
    have hT' : ∀ i, noFreeArrowParam 0 (liftTySubstAll 0 0 1 σT i) = true :=
      fun i => noFreeArrowParam_renameAll (· + 0) (· + 0) (· + 1) (hT i)
    have hR' : ∀ r, noFreeArrowParamSchema 0 (liftRowSubstAll 0 0 1 σR r) = true
      | 0 => rfl
      | r + 1 => noFreeArrowParamSchema_renameAll (· + 0) (· + 0) (· + 1) (hR r)
    exact noFreeArrowParam_substAll (σK := σK) hT' hR' (t := b) h
  | _, .tuple ts, h => noFreeArrowParamList_substAll (σK := σK) hT hR (ts := ts) h
  | _, .record fs, h => noFreeArrowParamFields_substAll (σK := σK) hT hR (fs := fs) h
  | _, .openRec s, h | _, .table s, h | _, .row s, h =>
    noFreeArrowParamSchema_substAll (σK := σK) hT hR (s := s) h
  | _, .ref t, h | _, .rawArray t, h => noFreeArrowParam_substAll (σK := σK) hT hR (t := t) h
  | _, .data _ args, h => noFreeArrowParamVars_substAll (σK := σK) hT hR (vs := args) h
  | _, .refine _ args _ u, h => by
    simp only [noFreeArrowParam, Bool.and_eq_true] at h
    simp [substAll, noFreeArrowParam, h.1.1,
      noFreeArrowParamVars_substAll (σK := σK) hT hR (vs := args) h.1.2,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := u) h.2]
  | _, .union a b, h => by
    simp [noFreeArrowParam] at h
    simp [substAll, noFreeArrowParam,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := a) h.1,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := b) h.2]
termination_by _ t _ => sizeOf t

theorem noFreeArrowParamSchema_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {s : Schema},
      noFreeArrowParamSchema d s = true → noFreeArrowParamSchema d (substAllSchema σT σK σR s) = true
  | d, .mk es tl _, h => by
    simp [noFreeArrowParamSchema] at h
    have hes := noFreeArrowParamKeyFields_substAll (σK := σK) hT hR (d := d) (es := es) h.1
    cases tl with
    | closed => simp [substAllSchema, noFreeArrowParamSchema, noFreeArrowParamRowTail, hes]
    | slush ut =>
      simp [substAllSchema, noFreeArrowParamSchema, noFreeArrowParamRowTail, hes,
        noFreeArrowParam_substAll (σK := σK) hT hR (d := d) (t := ut) h.2]
    | rvar r =>
      have hr0 := noFreeArrowParamSchema_mono_depth (Nat.zero_le d) (hR r)
      cases hsr : σR r with
      | mk rEs rTl _ =>
        rw [hsr] at hr0
        simp only [noFreeArrowParamSchema, Bool.and_eq_true] at hr0
        have hApp : noFreeArrowParamKeyFields d (substAllKeyFields σT σK σR es ++ rEs) = true := by
          clear hsr
          generalize substAllKeyFields σT σK σR es = es' at hes ⊢
          induction es' with
          | nil => exact hr0.1
          | cons hd tl ih =>
            simp only [noFreeArrowParamKeyFields, Bool.and_eq_true] at hes
            simp [noFreeArrowParamKeyFields, hes.1, ih hes.2]
        simp [substAllSchema, hsr, noFreeArrowParamSchema, hApp, hr0.2]
termination_by _ s _ => sizeOf s

theorem noFreeArrowParamKeyFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {es : List (ColKey × Ty)},
      noFreeArrowParamKeyFields d es = true → noFreeArrowParamKeyFields d (substAllKeyFields σT σK σR es) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamKeyFields] at h
    simp [substAllKeyFields, noFreeArrowParamKeyFields,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := t) h.1,
      noFreeArrowParamKeyFields_substAll (σK := σK) hT hR (es := rest) h.2]
termination_by _ es _ => sizeOf es

theorem noFreeArrowParamList_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {ts : List Ty},
      noFreeArrowParamList d ts = true → noFreeArrowParamList d (substAllList σT σK σR ts) = true
  | _, [], _ => rfl
  | _, t :: rest, h => by
    simp [noFreeArrowParamList] at h
    simp [substAllList, noFreeArrowParamList,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := t) h.1,
      noFreeArrowParamList_substAll (σK := σK) hT hR (ts := rest) h.2]
termination_by _ ts _ => sizeOf ts

theorem noFreeArrowParamFields_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {fs : List (PString × Ty)},
      noFreeArrowParamFields d fs = true → noFreeArrowParamFields d (substAllFields σT σK σR fs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamFields] at h
    simp [substAllFields, noFreeArrowParamFields,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := t) h.1,
      noFreeArrowParamFields_substAll (σK := σK) hT hR (fs := rest) h.2]
termination_by _ fs _ => sizeOf fs

theorem noFreeArrowParamVars_substAll {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, noFreeArrowParam 0 (σT i) = true)
    (hR : ∀ r, noFreeArrowParamSchema 0 (σR r) = true) :
    ∀ {d : Nat} {vs : List (Variance × Ty)},
      noFreeArrowParamVars d vs = true → noFreeArrowParamVars d (substAllVarList σT σK σR vs) = true
  | _, [], _ => rfl
  | _, (_, t) :: rest, h => by
    simp [noFreeArrowParamVars] at h
    simp [substAllVarList, noFreeArrowParamVars,
      noFreeArrowParam_substAll (σK := σK) hT hR (t := t) h.1,
      noFreeArrowParamVars_substAll (σK := σK) hT hR (vs := rest) h.2]
termination_by _ vs _ => sizeOf vs
end

private theorem wfExtraKeyFields_append {Δ : Adts} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      WfExtraKeyFields Δ es1 = true → WfExtraKeyFields Δ es2 = true →
      WfExtraKeyFields Δ (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: rest, _, h1, h2 => by
    simp only [List.cons_append, WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h1 ⊢
    have hr := wfExtraKeyFields_append (Δ := Δ) (es1 := rest)
      (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨h1.1.2, h1.2.2⟩) h2
    simp only [WfExtraKeyFields, Bool.and_eq_true] at hr
    exact ⟨⟨h1.1.1, hr.1⟩, ⟨h1.2.1, hr.2⟩⟩

mutual
theorem wfExtra_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {t : Ty}, WfExtraTy Δ t = true → WfExtraTy Δ (substAll σT σK σR t) = true
  | .num, _ | .str, _ | .singStr _, _ | .bool, _
  | .nothing, _ | .top, _ | .bot, _ => rfl
  | .tvar i, _ => (hT i).1
  | .arrow ps r, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hps := wfExtraList_substAll (σK := σK) hT hR (ts := ps)
      (by rw [WfExtraList, Bool.and_eq_true]; exact ⟨h.1.1, h.2.1⟩)
    have hr := wfExtra_substAll (σK := σK) hT hR (t := r)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
    simp only [WfExtraList, WfExtraTy, Bool.and_eq_true] at hps hr
    simp [WfExtraTy, substAll, wfDataArities, wfMuClosed, hps.1, hps.2, hr.1, hr.2]
  | .meth s fn, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hs := wfExtra_substAll (σK := σK) hT hR (t := s)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.1, h.2.1⟩)
    have hfn := wfExtra_substAll (σK := σK) hT hR (t := fn)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
    simp only [WfExtraTy, Bool.and_eq_true] at hs hfn
    simp [WfExtraTy, substAll, wfDataArities, wfMuClosed, hs.1, hs.2, hfn.1, hfn.2]
  | .forall_ b, h => by
    have hT' : ∀ i, WfExtraTy Δ (liftTySubstAll 1 0 0 σT i) = true ∧
        noFreeArrowParam 0 (liftTySubstAll 1 0 0 σT i) = true ∧ noOrderedRvar (liftTySubstAll 1 0 0 σT i) = true
      | 0 => ⟨rfl, rfl, rfl⟩
      | i + 1 => ⟨wfExtra_renameAll (· + 1) (· + 0) (· + 0) (hT i).1,
                  noFreeArrowParam_renameAll (· + 1) (· + 0) (· + 0) (hT i).2.1,
                  noOrderedRvar_renameAll (· + 1) (· + 0) (· + 0) _ (hT i).2.2⟩
    have hR' : ∀ r, WfExtraSchema Δ (liftRowSubstAll 1 0 0 σR r) = true ∧
        noFreeArrowParamSchema 0 (liftRowSubstAll 1 0 0 σR r) = true ∧
        noOrderedRvarSchema (liftRowSubstAll 1 0 0 σR r) = true :=
      fun r => ⟨wfExtraSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).1,
                noFreeArrowParamSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).2.1,
                noOrderedRvarSchema_renameAll (· + 1) (· + 0) (· + 0) _ (hR r).2.2⟩
    exact wfExtra_substAll (σK := σK) hT' hR' (t := b) h
  | .forallKey _ b, h => by
    have hT' : ∀ i, WfExtraTy Δ (liftTySubstAll 0 1 0 σT i) = true ∧
        noFreeArrowParam 0 (liftTySubstAll 0 1 0 σT i) = true ∧ noOrderedRvar (liftTySubstAll 0 1 0 σT i) = true :=
      fun i => ⟨wfExtra_renameAll (· + 0) (· + 1) (· + 0) (hT i).1,
                noFreeArrowParam_renameAll (· + 0) (· + 1) (· + 0) (hT i).2.1,
                noOrderedRvar_renameAll (· + 0) (· + 1) (· + 0) _ (hT i).2.2⟩
    have hR' : ∀ r, WfExtraSchema Δ (liftRowSubstAll 0 1 0 σR r) = true ∧
        noFreeArrowParamSchema 0 (liftRowSubstAll 0 1 0 σR r) = true ∧
        noOrderedRvarSchema (liftRowSubstAll 0 1 0 σR r) = true :=
      fun r => ⟨wfExtraSchema_renameAll (· + 0) (· + 1) (· + 0) (hR r).1,
                noFreeArrowParamSchema_renameAll (· + 0) (· + 1) (· + 0) (hR r).2.1,
                noOrderedRvarSchema_renameAll (· + 0) (· + 1) (· + 0) _ (hR r).2.2⟩
    exact wfExtra_substAll (σK := liftKeySubstAll 1 σK) hT' hR' (t := b) h
  | .forallRow _ b, h => by
    have hT' : ∀ i, WfExtraTy Δ (liftTySubstAll 0 0 1 σT i) = true ∧
        noFreeArrowParam 0 (liftTySubstAll 0 0 1 σT i) = true ∧ noOrderedRvar (liftTySubstAll 0 0 1 σT i) = true :=
      fun i => ⟨wfExtra_renameAll (· + 0) (· + 0) (· + 1) (hT i).1,
                noFreeArrowParam_renameAll (· + 0) (· + 0) (· + 1) (hT i).2.1,
                noOrderedRvar_renameAll (· + 0) (· + 0) (· + 1) _ (hT i).2.2⟩
    have hR' : ∀ r, WfExtraSchema Δ (liftRowSubstAll 0 0 1 σR r) = true ∧
        noFreeArrowParamSchema 0 (liftRowSubstAll 0 0 1 σR r) = true ∧
        noOrderedRvarSchema (liftRowSubstAll 0 0 1 σR r) = true
      | 0 => ⟨rfl, rfl, rfl⟩
      | r + 1 => ⟨wfExtraSchema_renameAll (· + 0) (· + 0) (· + 1) (hR r).1,
                  noFreeArrowParamSchema_renameAll (· + 0) (· + 0) (· + 1) (hR r).2.1,
                  noOrderedRvarSchema_renameAll (· + 0) (· + 0) (· + 1) _ (hR r).2.2⟩
    exact wfExtra_substAll (σK := σK) hT' hR' (t := b) h
  | .mu b, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hT' : ∀ i, WfExtraTy Δ (liftTySubstAll 1 0 0 σT i) = true ∧
        noFreeArrowParam 0 (liftTySubstAll 1 0 0 σT i) = true ∧ noOrderedRvar (liftTySubstAll 1 0 0 σT i) = true
      | 0 => ⟨rfl, rfl, rfl⟩
      | i + 1 => ⟨wfExtra_renameAll (· + 1) (· + 0) (· + 0) (hT i).1,
                  noFreeArrowParam_renameAll (· + 1) (· + 0) (· + 0) (hT i).2.1,
                  noOrderedRvar_renameAll (· + 1) (· + 0) (· + 0) _ (hT i).2.2⟩
    have hR' : ∀ r, WfExtraSchema Δ (liftRowSubstAll 1 0 0 σR r) = true ∧
        noFreeArrowParamSchema 0 (liftRowSubstAll 1 0 0 σR r) = true ∧
        noOrderedRvarSchema (liftRowSubstAll 1 0 0 σR r) = true :=
      fun r => ⟨wfExtraSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).1,
                noFreeArrowParamSchema_renameAll (· + 1) (· + 0) (· + 0) (hR r).2.1,
                noOrderedRvarSchema_renameAll (· + 1) (· + 0) (· + 0) _ (hR r).2.2⟩
    have hb := wfExtra_substAll (σK := σK) hT' hR' (t := b)
      (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.1, h.2.2⟩)
    simp only [WfExtraTy, Bool.and_eq_true] at hb
    have hnfB := noFreeArrowParam_substAll (σK := σK)
      (fun i => (hT' i).2.1) (fun r => (hR' r).2.1) h.2.1
    have hordB := noOrderedRvar_substAll (σT := liftTySubstAll 1 0 0 σT) (σK := σK)
      (σR := liftRowSubstAll 1 0 0 σR)
      (fun i => (hT' i).2.2) (fun r => (hR' r).2.2) b h.1.2
    simp [WfExtraTy, substAll, wfDataArities, wfMuClosed, hb.1, hb.2, hnfB, hordB]
  | .tuple ts, h => wfExtraList_substAll (σK := σK) hT hR (ts := ts) h
  | .record fs, h => wfExtraFields_substAll (σK := σK) hT hR (fs := fs) h
  | .openRec s, h | .table s, h | .row s, h => wfExtraSchema_substAll (σK := σK) hT hR (s := s) h
  | .ref t, h | .rawArray t, h => wfExtra_substAll (σK := σK) hT hR (t := t) h
  | .data _ args, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_substAll (σK := σK) hT hR (vs := args) (by simp [WfExtraVars, h.1.2, h.2])
    simp only [WfExtraVars, Bool.and_eq_true] at ha
    simp only [WfExtraTy, substAll, wfDataArities, wfMuClosed,
      substAllVarList_map_fst, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ha.1⟩, ha.2⟩
  | .refine _ args _ u, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_substAll (σK := σK) hT hR (vs := args) (by simp [WfExtraVars, h.1.1, h.2.1])
    have hu := wfExtra_substAll (σK := σK) hT hR (t := u) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraVars, WfExtraTy, Bool.and_eq_true] at ha hu
    simp [WfExtraTy, substAll, wfDataArities, wfMuClosed, ha.1, ha.2, hu.1, hu.2]
  | .union a b, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtra_substAll (σK := σK) hT hR (t := a) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hb := wfExtra_substAll (σK := σK) hT hR (t := b) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraTy, Bool.and_eq_true] at ha hb
    simp [WfExtraTy, substAll, wfDataArities, wfMuClosed, ha.1, ha.2, hb.1, hb.2]
termination_by t _ => sizeOf t

theorem wfExtraSchema_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {s : Schema}, WfExtraSchema Δ s = true → WfExtraSchema Δ (substAllSchema σT σK σR s) = true
  | .mk es tl _, h => by
    simp only [WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at h
    have hes := wfExtraKeyFields_substAll (σK := σK) hT hR (es := es) (by simp [WfExtraKeyFields, h.1.1, h.2.1])
    cases tl with
    | closed =>
      simp only [WfExtraKeyFields, Bool.and_eq_true] at hes
      simp [WfExtraSchema, substAllSchema, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2]
    | slush ut =>
      simp only [WfExtraKeyFields, Bool.and_eq_true] at hes
      have hut := wfExtra_substAll (σK := σK) hT hR (t := ut)
        (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
      simp only [WfExtraTy, Bool.and_eq_true] at hut
      simp [WfExtraSchema, substAllSchema, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2, hut.1, hut.2]
    | rvar r =>
      have hr0 := (hR r).1
      cases hsr : σR r with
      | mk rEs rTl _ =>
        rw [hsr] at hr0
        simp only [WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at hr0
        have hApp := wfExtraKeyFields_append (Δ := Δ) hes
          (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hr0.1.1, hr0.2.1⟩)
        simp only [WfExtraKeyFields, Bool.and_eq_true] at hApp
        simp [WfExtraSchema, substAllSchema, hsr, wfDataAritiesSchema, wfMuClosedSchema,
          hApp.1, hApp.2, hr0.1.2, hr0.2.2]
termination_by s _ => sizeOf s

theorem wfExtraKeyFields_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {es : List (ColKey × Ty)}, WfExtraKeyFields Δ es = true → WfExtraKeyFields Δ (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h
    have ht := wfExtra_substAll (σK := σK) hT hR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraKeyFields_substAll (σK := σK) hT hR (es := rest) (by simp [WfExtraKeyFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraKeyFields, Bool.and_eq_true] at ht hr
    simp [WfExtraKeyFields, substAllKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, ht.1, ht.2, hr.1, hr.2]
termination_by es _ => sizeOf es

theorem wfExtraList_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {ts : List Ty}, WfExtraList Δ ts = true → WfExtraList Δ (substAllList σT σK σR ts) = true
  | [], _ => rfl
  | t :: rest, h => by
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at h
    have ht := wfExtra_substAll (σK := σK) hT hR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraList_substAll (σK := σK) hT hR (ts := rest) (by simp [WfExtraList, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraList, Bool.and_eq_true] at ht hr
    simp [WfExtraList, substAllList, wfDataAritiesList, wfMuClosedList, ht.1, ht.2, hr.1, hr.2]
termination_by ts _ => sizeOf ts

theorem wfExtraFields_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {fs : List (PString × Ty)}, WfExtraFields Δ fs = true → WfExtraFields Δ (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at h
    have ht := wfExtra_substAll (σK := σK) hT hR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraFields_substAll (σK := σK) hT hR (fs := rest) (by simp [WfExtraFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraFields, Bool.and_eq_true] at ht hr
    simp [WfExtraFields, substAllFields, wfDataAritiesFields, wfMuClosedFields, ht.1, ht.2, hr.1, hr.2]
termination_by fs _ => sizeOf fs

theorem wfExtraVars_substAll {Δ : Adts} {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hT : ∀ i, WfExtraTy Δ (σT i) = true ∧ noFreeArrowParam 0 (σT i) = true ∧ noOrderedRvar (σT i) = true)
    (hR : ∀ r, WfExtraSchema Δ (σR r) = true ∧ noFreeArrowParamSchema 0 (σR r) = true ∧
      noOrderedRvarSchema (σR r) = true) :
    ∀ {vs : List (Variance × Ty)}, WfExtraVars Δ vs = true → WfExtraVars Δ (substAllVarList σT σK σR vs) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp only [WfExtraVars, wfDataAritiesVars, wfMuClosedVars, Bool.and_eq_true] at h
    have ht := wfExtra_substAll (σK := σK) hT hR (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraVars_substAll (σK := σK) hT hR (vs := rest) (by simp [WfExtraVars, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraVars, Bool.and_eq_true] at ht hr
    simp [WfExtraVars, substAllVarList, wfDataAritiesVars, wfMuClosedVars, ht.1, ht.2, hr.1, hr.2]
termination_by vs _ => sizeOf vs
end

mutual
theorem wfExtra_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {t : Ty}, WfExtraTy Δ t = true → WfExtraTy Δ (genValIdxMap drop remap d pol t) = true
  | _, _, .num, _ | _, _, .str, _ | _, _, .singStr _, _ | _, _, .bool, _
  | _, _, .nothing, _ | _, _, .top, _ | _, _, .bot, _ | _, _, .tvar _, _ => rfl
  | _, _, .mu _, h => h
  | d, pol, .arrow ps r, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hps := wfExtraList_genValIdxMap (Δ := Δ) drop remap (d + 1) (flipEscapePol pol) (ts := ps)
      (by simp [WfExtraList, h.1.1, h.2.1])
    have hr := wfExtra_genValIdxMap (Δ := Δ) drop remap (d + 1) pol (t := r) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraList, WfExtraTy, Bool.and_eq_true] at hps hr
    simp [WfExtraTy, genValIdxMap, wfDataArities, wfMuClosed, hps.1, hps.2, hr.1, hr.2]
  | d, pol, .meth s fn, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have hs := wfExtra_genValIdxMap (Δ := Δ) drop remap d (flipEscapePol pol) (t := s) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hfn := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := fn) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraTy, Bool.and_eq_true] at hs hfn
    simp [WfExtraTy, genValIdxMap, wfDataArities, wfMuClosed, hs.1, hs.2, hfn.1, hfn.2]
  | d, pol, .forall_ b, h | d, pol, .forallKey _ b, h | d, pol, .forallRow _ b, h =>
    wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := b) h
  | d, pol, .tuple ts, h => wfExtraList_genValIdxMap (Δ := Δ) drop remap d pol (ts := ts) h
  | d, pol, .record fs, h => by
    dsimp only [genValIdxMap]
    split
    · exact wfExtraFields_genValIdxMap (Δ := Δ) drop remap d pol (fs := fs) h
    · exact h
  | d, _, .openRec s, h => by
    dsimp only [genValIdxMap]
    split
    · exact wfExtraSchema_genValIdxMap (Δ := Δ) drop remap d .inv (s := s) h
    · exact h
  | d, pol, .table s, h | d, pol, .row s, h => wfExtraSchema_genValIdxMap (Δ := Δ) drop remap d pol (s := s) h
  | d, _, .ref t, h | d, _, .rawArray t, h => wfExtra_genValIdxMap (Δ := Δ) drop remap d .inv (t := t) h
  | d, pol, .data _ args, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_genValIdxMap (Δ := Δ) drop remap d pol (vs := args) (by simp [WfExtraVars, h.1.2, h.2])
    simp only [WfExtraVars, Bool.and_eq_true] at ha
    have hfst : (genValIdxMapVarList drop remap d pol args).map Prod.fst = args.map Prod.fst := by
      clear h ha
      induction args with
      | nil => rfl
      | cons hd rest ih => exact congrArg (_ :: ·) ih
    simp only [WfExtraTy, genValIdxMap, wfDataArities, wfMuClosed, hfst, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ha.1⟩, ha.2⟩
  | d, pol, .refine _ args _ u, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtraVars_genValIdxMap (Δ := Δ) drop remap d pol (vs := args) (by simp [WfExtraVars, h.1.1, h.2.1])
    have hu := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := u) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraVars, WfExtraTy, Bool.and_eq_true] at ha hu
    dsimp only [genValIdxMap]
    split
    · simp [WfExtraTy, hu.1, hu.2]
    · simp [WfExtraTy, wfDataArities, wfMuClosed, ha.1, ha.2, hu.1, hu.2]
  | d, pol, .union a b, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    have ha := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := a) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hb := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := b) (by simp [WfExtraTy, h.1.2, h.2.2])
    simp only [WfExtraTy, Bool.and_eq_true] at ha hb
    simp [WfExtraTy, genValIdxMap, wfDataArities, wfMuClosed, ha.1, ha.2, hb.1, hb.2]
termination_by _ _ t _ => sizeOf t

theorem wfExtraSchema_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {s : Schema},
      WfExtraSchema Δ s = true → WfExtraSchema Δ (genValIdxMapSchema drop remap d pol s) = true
  | d, pol, .mk es tl _, h => by
    simp only [WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at h
    have hes := wfExtraKeyFields_genValIdxMap (Δ := Δ) drop remap d pol (es := es)
      (by simp [WfExtraKeyFields, h.1.1, h.2.1])
    simp only [WfExtraKeyFields, Bool.and_eq_true] at hes
    cases tl with
    | closed | rvar _ =>
      simp [WfExtraSchema, genValIdxMapSchema, genValIdxMapRowTail, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2]
    | slush ut =>
      have hut := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := ut)
        (by rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
      simp only [WfExtraTy, Bool.and_eq_true] at hut
      simp [WfExtraSchema, genValIdxMapSchema, genValIdxMapRowTail, wfDataAritiesSchema, wfDataAritiesRowTail,
        wfMuClosedSchema, wfMuClosedRowTail, hes.1, hes.2, hut.1, hut.2]
termination_by _ _ s _ => sizeOf s

theorem wfExtraKeyFields_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      WfExtraKeyFields Δ es = true → WfExtraKeyFields Δ (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h
    have ht := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraKeyFields_genValIdxMap (Δ := Δ) drop remap d pol (es := rest)
      (by simp [WfExtraKeyFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraKeyFields, Bool.and_eq_true] at ht hr
    simp [WfExtraKeyFields, genValIdxMapKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields,
      ht.1, ht.2, hr.1, hr.2]
termination_by _ _ es _ => sizeOf es

theorem wfExtraList_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {ts : List Ty},
      WfExtraList Δ ts = true → WfExtraList Δ (genValIdxMapList drop remap d pol ts) = true
  | _, _, [], _ => rfl
  | d, pol, t :: rest, h => by
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at h
    have ht := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraList_genValIdxMap (Δ := Δ) drop remap d pol (ts := rest) (by simp [WfExtraList, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraList, Bool.and_eq_true] at ht hr
    simp [WfExtraList, genValIdxMapList, wfDataAritiesList, wfMuClosedList, ht.1, ht.2, hr.1, hr.2]
termination_by _ _ ts _ => sizeOf ts

theorem wfExtraFields_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      WfExtraFields Δ fs = true → WfExtraFields Δ (genValIdxMapFields drop remap d pol fs) = true
  | _, _, [], _ => rfl
  | d, pol, (_, t) :: rest, h => by
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at h
    have ht := wfExtra_genValIdxMap (Δ := Δ) drop remap d pol (t := t) (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraFields_genValIdxMap (Δ := Δ) drop remap d pol (fs := rest) (by simp [WfExtraFields, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraFields, Bool.and_eq_true] at ht hr
    simp [WfExtraFields, genValIdxMapFields, wfDataAritiesFields, wfMuClosedFields, ht.1, ht.2, hr.1, hr.2]
termination_by _ _ fs _ => sizeOf fs

theorem wfExtraVars_genValIdxMap {Δ : Adts} (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      WfExtraVars Δ vs = true → WfExtraVars Δ (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, [], _ => rfl
  | d, pol, (v, t) :: rest, h => by
    simp only [WfExtraVars, wfDataAritiesVars, wfMuClosedVars, Bool.and_eq_true] at h
    have ht := wfExtra_genValIdxMap (Δ := Δ) drop remap d (combineEscapePol pol v) (t := t)
      (by simp [WfExtraTy, h.1.1, h.2.1])
    have hr := wfExtraVars_genValIdxMap (Δ := Δ) drop remap d pol (vs := rest) (by simp [WfExtraVars, h.1.2, h.2.2])
    simp only [WfExtraTy, WfExtraVars, Bool.and_eq_true] at ht hr
    simp [WfExtraVars, genValIdxMapVarList, wfDataAritiesVars, wfMuClosedVars, ht.1, ht.2, hr.1, hr.2]
termination_by _ _ vs _ => sizeOf vs
end

theorem wfSubTy_mu_unfold {Δ : Adts} {ΓK ΓR : List (List ColKey)} {muBody : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hmu : WfSubTy Δ ΓK ΓR (.mu muBody) = true) :
    WfSubTy Δ ΓK ΓR (substTy0 (.mu muBody) muBody) = true := by
  simp only [WfSubTy, WfExtraTy, SepTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hmu
  have hsep : SepTy ΓK ΓR (substTy0 (.mu muBody) muBody) = true :=
    sepTy_substTy0 hwfK hmu.1 rfl hmu.1
  have hex : WfExtraTy Δ (substTy0 (.mu muBody) muBody) = true := by
    dsimp only [substTy0, substTyList, substTy]
    refine wfExtra_substAll ?_ (fun _ => ⟨rfl, rfl, rfl⟩) (by simp [WfExtraTy, hmu.2.1.1, hmu.2.2.2])
    intro i
    cases i with
    | zero =>
      dsimp only [List.getElem?_cons_zero]
      exact ⟨by simp [WfExtraTy, wfDataArities, wfMuClosed, hmu.2.1.1, hmu.2.1.2, hmu.2.2.1, hmu.2.2.2],
        hmu.2.2.1, sepTy_noOrderedRvar (.mu muBody) hmu.1⟩
    | succ _ => exact ⟨rfl, rfl, rfl⟩
  simp [WfSubTy, hsep, hex]

theorem wfExtra_extractMuBodies {Δ : Adts} :
    ∀ {t muBody : Ty}, WfExtraTy Δ t = true → muBody ∈ extractMuBodies t → WfExtraTy Δ (.mu muBody) = true
  | .mu _, _, hex, hm => by simp [extractMuBodies] at hm; subst hm; exact hex
  | .refine _ _ _ u, _, hex, hm => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hex
    simp [extractMuBodies] at hm
    exact wfExtra_extractMuBodies (by simp [WfExtraTy, hex.1.2, hex.2.2]) hm
  | .union a b, _, hex, hm => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hex
    simp [extractMuBodies] at hm
    rcases hm with ha | hb
    · exact wfExtra_extractMuBodies (by simp [WfExtraTy, hex.1.1, hex.2.1]) ha
    · exact wfExtra_extractMuBodies (by simp [WfExtraTy, hex.1.2, hex.2.2]) hb
  | .num, _, _, hm | .str, _, _, hm | .singStr _, _, _, hm | .bool, _, _, hm
  | .nothing, _, _, hm | .top, _, _, hm | .bot, _, _, hm | .tvar _, _, _, hm
  | .arrow _ _, _, _, hm | .meth _ _, _, _, hm | .forall_ _, _, _, hm
  | .forallKey _ _, _, _, hm | .forallRow _ _, _, _, hm | .tuple _, _, _, hm
  | .record _, _, _, hm | .openRec _, _, _, hm | .table _, _, _, hm | .row _, _, _, hm
  | .ref _, _, _, hm | .rawArray _, _, _, hm | .data _ _, _, _, hm => by
    simp [extractMuBodies] at hm

theorem wfSubTy_extractMuBodies {Δ : Adts} {ΓK ΓR : List (List ColKey)} {t muBody : Ty}
    (ht : WfSubTy Δ ΓK ΓR t = true) (hm : muBody ∈ extractMuBodies t) :
    WfSubTy Δ ΓK ΓR (.mu muBody) = true := by
  simp only [WfSubTy, Bool.and_eq_true] at ht ⊢
  exact ⟨sepTy_extractMuBodies ht.1 hm, wfExtra_extractMuBodies ht.2 hm⟩

theorem wfExtra_extractMethCandidates {Δ : Adts} :
    ∀ {t selfTy fnTy : Ty},
      WfExtraTy Δ t = true → (selfTy, fnTy) ∈ extractMethCandidates t →
      WfExtraTy Δ selfTy = true ∧ WfExtraTy Δ fnTy = true
  | .meth _ _, _, _, hex, hm => by
    simp [extractMethCandidates] at hm; rcases hm with ⟨rfl, rfl⟩
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hex
    exact ⟨by simp [WfExtraTy, hex.1.1, hex.2.1], by simp [WfExtraTy, hex.1.2, hex.2.2]⟩
  | .refine _ _ _ u, _, _, hex, hm => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hex
    simp [extractMethCandidates] at hm
    exact wfExtra_extractMethCandidates (by simp [WfExtraTy, hex.1.2, hex.2.2]) hm
  | .union a b, _, _, hex, hm => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hex
    simp [extractMethCandidates] at hm
    rcases hm with ha | hb
    · exact wfExtra_extractMethCandidates (by simp [WfExtraTy, hex.1.1, hex.2.1]) ha
    · exact wfExtra_extractMethCandidates (by simp [WfExtraTy, hex.1.2, hex.2.2]) hb
  | .num, _, _, _, hm | .str, _, _, _, hm | .singStr _, _, _, _, hm | .bool, _, _, _, hm
  | .nothing, _, _, _, hm | .top, _, _, _, hm | .bot, _, _, _, hm | .tvar _, _, _, _, hm
  | .arrow _ _, _, _, _, hm | .forall_ _, _, _, _, hm | .forallKey _ _, _, _, _, hm
  | .forallRow _ _, _, _, _, hm | .mu _, _, _, _, hm | .tuple _, _, _, _, hm
  | .record _, _, _, _, hm | .openRec _, _, _, _, hm | .table _, _, _, _, hm
  | .row _, _, _, _, hm | .ref _, _, _, _, hm | .rawArray _, _, _, _, hm
  | .data _ _, _, _, _, hm => by simp [extractMethCandidates] at hm

theorem wfSubTy_extractMethCandidates {Δ : Adts} {ΓK ΓR : List (List ColKey)} {t selfTy fnTy : Ty}
    (ht : WfSubTy Δ ΓK ΓR t = true) (hm : (selfTy, fnTy) ∈ extractMethCandidates t) :
    WfSubTy Δ ΓK ΓR selfTy = true ∧ WfSubTy Δ ΓK ΓR fnTy = true ∧ isCallableMethFnTy fnTy = true := by
  simp only [WfSubTy, Bool.and_eq_true] at ht
  obtain ⟨hs1, hs2, hcall⟩ := sepTy_extractMethCandidates ht.1 hm
  obtain ⟨he1, he2⟩ := wfExtra_extractMethCandidates ht.2 hm
  exact ⟨by simp [WfSubTy, hs1, he1], by simp [WfSubTy, hs2, he2], hcall⟩

private theorem wfExtra_lookupField {Δ : Adts} :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      WfExtraFields Δ fs = true → lookupField fs k = some t → WfExtraTy Δ t = true
  | [], _, _, _, hlk => by cases hlk
  | (nm, t0) :: rest, k, _, h, hlk => by
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == k) = true
    · simp [heq] at hlk; subst hlk; simp [WfExtraTy, h.1.1, h.2.1]
    · simp [heq] at hlk; exact wfExtra_lookupField (by simp [WfExtraFields, h.1.2, h.2.2]) hlk

private theorem wfExtra_lookupColKey {Δ : Adts} :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      WfExtraKeyFields Δ es = true → lookupColKey es k = some t → WfExtraTy Δ t = true
  | [], _, _, _, hlk => by cases hlk
  | (ck0, t0) :: rest, k, _, h, hlk => by
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h
    dsimp only [lookupColKey] at hlk
    by_cases heq : (ck0 == k) = true
    · simp [heq] at hlk; subst hlk; simp [WfExtraTy, h.1.1, h.2.1]
    · simp [heq] at hlk; exact wfExtra_lookupColKey (by simp [WfExtraKeyFields, h.1.2, h.2.2]) hlk

private theorem wfExtraKeyFields_addLitIfFresh {Δ : Adts} (k : PString) {t : Ty}
    {acc : List (ColKey × Ty)}
    (ht : WfExtraTy Δ t = true) (hacc : WfExtraKeyFields Δ acc = true) :
    WfExtraKeyFields Δ (addLitIfFresh k t acc) = true := by
  unfold addLitIfFresh
  split
  · simp only [WfExtraTy, WfExtraKeyFields, Bool.and_eq_true] at ht hacc
    simp [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, ht.1, ht.2, hacc.1, hacc.2]
  · exact hacc

private theorem wfExtraKeyFields_buildObjWitnessAux {Δ : Adts} (sc : Ty → Ty → Bool) (candTy : Ty) :
    ∀ (fs1 : List (PString × Ty)) {acc : List (ColKey × Ty)},
      WfExtraFields Δ fs1 = true → WfExtraKeyFields Δ acc = true →
      WfExtraKeyFields Δ (buildObjWitnessAux sc candTy fs1 acc) = true
  | [], _, _, hacc => hacc
  | (k, t1) :: rest, acc, hfs, hacc => by
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at hfs
    have ht1 : WfExtraTy Δ t1 = true := by simp [WfExtraTy, hfs.1.1, hfs.2.1]
    have hrest : WfExtraFields Δ rest = true := by simp [WfExtraFields, hfs.1.2, hfs.2.2]
    have hacc1 : WfExtraKeyFields Δ (buildObjWitnessStep sc candTy k t1 acc) = true := by
      cases t1 with
      | meth s fn =>
        dsimp only [buildObjWitnessStep]
        split
        · simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht1
          exact wfExtraKeyFields_addLitIfFresh k (by simp [WfExtraTy, ht1.1.2, ht1.2.2]) hacc
        · exact hacc
      | _ => exact wfExtraKeyFields_addLitIfFresh k ht1 hacc
    exact wfExtraKeyFields_buildObjWitnessAux sc candTy rest hrest hacc1

private theorem keyApart_lit_of_lookupNone' (ΓK : List (List ColKey)) (k : PString) :
    ∀ {acc : List (ColKey × Ty)},
      (extractLitFields? acc).isSome = true →
      lookupColKey acc (.lit k) = none →
      (acc.map Prod.fst).all (KeyApart ΓK (.lit k)) = true
  | [], _, _ => rfl
  | (.kvar _, _) :: _, hex, _ => by simp [extractLitFields?] at hex
  | (.lit s, _) :: rest, hex, hnone => by
    have hex' : (extractLitFields? rest).isSome = true := by
      simp only [extractLitFields?] at hex
      cases h : extractLitFields? rest <;> simp [h] at hex ⊢
    simp only [lookupColKey] at hnone
    by_cases heq : (ColKey.lit s == ColKey.lit k) = true
    · simp [heq] at hnone
    · simp only [heq] at hnone
      have hne : (k != s) = true := by
        simp only [bne]
        cases hb : (k == s)
        · rfl
        · have hks : k = s := LawfulBEq.eq_of_beq hb
          subst hks; simp at heq
      simp [KeyApart, hne, keyApart_lit_of_lookupNone' ΓK k hex' hnone]

private theorem sepLitClosed_addLitIfFresh' {ΓK ΓR : List (List ColKey)}
    (k : PString) {t : Ty} {acc : List (ColKey × Ty)}
    (ht : SepTy ΓK ΓR t = true)
    (hex : (extractLitFields? acc).isSome = true)
    (hsep : SepSchema ΓK ΓR (.mk acc .closed false) = true) :
    (extractLitFields? (addLitIfFresh k t acc)).isSome = true ∧
    SepSchema ΓK ΓR (.mk (addLitIfFresh k t acc) .closed false) = true := by
  unfold addLitIfFresh
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    have hex' : (extractLitFields? ((.lit k, t) :: acc)).isSome = true := by
      simp only [extractLitFields?]
      cases h : extractLitFields? acc with
      | none => simp [h] at hex
      | some _ => rfl
    simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hsep
    have hap := keyApart_lit_of_lookupNone' ΓK k hex hc.1
    refine ⟨hex', ?_⟩
    simp only [SepSchema, SepRowTail, List.map_cons, pairwiseKeyApart, noSurfaceMethKeyFields,
      SepKeyFields, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hap, hsep.1.1.1.1⟩, ⟨hc.2, hsep.1.1.1.2⟩⟩, ⟨ht, hsep.1.1.2⟩⟩, trivial⟩, trivial⟩
  · exact ⟨hex, hsep⟩

private theorem sepLitClosed_buildObjWitnessAux' {ΓK ΓR : List (List ColKey)}
    (sc : Ty → Ty → Bool) (candTy : Ty) :
    ∀ (fs1 : List (PString × Ty)) {acc : List (ColKey × Ty)},
      SepTyFields ΓK ΓR fs1 = true →
      (extractLitFields? acc).isSome = true →
      SepSchema ΓK ΓR (.mk acc .closed false) = true →
      (extractLitFields? (buildObjWitnessAux sc candTy fs1 acc)).isSome = true ∧
      SepSchema ΓK ΓR (.mk (buildObjWitnessAux sc candTy fs1 acc) .closed false) = true
  | [], _, _, hex, hsep => ⟨hex, hsep⟩
  | (k, t1) :: rest, acc, hfs1, hex, hsep => by
    simp only [SepTyFields, Bool.and_eq_true] at hfs1
    have ⟨hex1, hsep1⟩ : (extractLitFields? (buildObjWitnessStep sc candTy k t1 acc)).isSome = true ∧
        SepSchema ΓK ΓR (.mk (buildObjWitnessStep sc candTy k t1 acc) .closed false) = true := by
      cases t1 with
      | meth selfTy fnTy =>
        dsimp only [buildObjWitnessStep]
        split
        · simp only [SepTy, Bool.and_eq_true] at hfs1
          exact sepLitClosed_addLitIfFresh' k hfs1.1.1.2 hex hsep
        · exact ⟨hex, hsep⟩
      | _ => exact sepLitClosed_addLitIfFresh' k hfs1.1 hex hsep
    exact sepLitClosed_buildObjWitnessAux' sc candTy rest hfs1.2 hex1 hsep1

theorem wfSubSchema_buildObjWitness {Δ : Adts} {ΓK ΓR : List (List ColKey)}
    (sc : Ty → Ty → Bool) {fs1 : List (PString × Ty)} {es2 : List (ColKey × Ty)} {ord2 : Bool}
    (hfs1 : WfSubTy Δ ΓK ΓR (.record fs1) = true)
    (hes2 : WfSubTy Δ ΓK ΓR (.openRec (.mk es2 .closed ord2)) = true)
    (hex : (extractLitFields? es2).isSome = true) :
    (extractLitFields? (buildObjWitness sc fs1 es2)).isSome = true ∧
    WfSubSchema Δ ΓK ΓR (.mk (buildObjWitness sc fs1 es2) .closed false) = true := by
  simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed,
    wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at hfs1 hes2
  let candTy := Ty.openRec (.mk (buildObjDataAndAllMeths fs1 es2) .closed false)
  have ⟨hexFull, hsepFull⟩ := sepLitClosed_buildObjWitnessAux' sc candTy fs1 hfs1.1 hex (sepSchema_withOrdered hes2.1)
  have hexKf := wfExtraKeyFields_buildObjWitnessAux sc candTy fs1
    (by rw [WfExtraFields, Bool.and_eq_true]; exact ⟨hfs1.2.1, hfs1.2.2⟩)
    (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hes2.2.1.1, hes2.2.2.1⟩)
  simp only [WfExtraKeyFields, Bool.and_eq_true] at hexKf
  dsimp only [candTy] at hsepFull hexKf
  refine ⟨hexFull, ?_⟩
  simp [WfSubSchema, WfExtraSchema, buildObjWitness, wfDataAritiesSchema, wfDataAritiesRowTail,
    wfMuClosedSchema, wfMuClosedRowTail, hsepFull, hexKf.1, hexKf.2]

theorem callableMethFnTy_inhabit0 {Δ : Adts} {R : Refines} :
    ∀ {fnTy : Ty} {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w0 : World 0},
      isCallableMethFnTy fnTy = true →
      rawInterp Δ R 0 ρT ρK ρR γ1 α1 fnTy w0 (.lam 0 (.lit .nothing)) (.lam 0 (.lit .nothing))
  | fnTy, _, _, _, _, _, _, hcall => by
    cases fnTy with
    | arrow _ _ =>
      rw [rawInterp_arrow]
      exact ⟨.lam 0 (.lit .nothing) (.lit .nothing), rfl, rfl, trivial⟩
    | forall_ _ =>
      rw [rawInterp_forall]
      exact ⟨.lam 0 (.lit .nothing) (.lit .nothing), fun _ _ => callableMethFnTy_inhabit0 hcall⟩
    | forallKey _ _ =>
      rw [rawInterp_forallKey]
      exact ⟨.lam 0 (.lit .nothing) (.lit .nothing), fun _ _ => callableMethFnTy_inhabit0 hcall⟩
    | forallRow _ _ =>
      rw [rawInterp_forallRow]
      exact ⟨.lam 0 (.lit .nothing) (.lit .nothing), fun _ _ _ _ _ _ => callableMethFnTy_inhabit0 hcall⟩
    | _ => simp [isCallableMethFnTy] at hcall

theorem distinctStrings_idx_unique :
    ∀ {cols : List PString} {i j : Nat} (hi : i < cols.length) (hj : j < cols.length),
      distinctStrings cols = true → cols[i] = cols[j] → i = j
  | [], _, _, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | c :: rest, 0, 0, _, _, _, _ => rfl
  | c :: rest, 0, j + 1, _, hj, hdist, heq => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hmem : rest[j]'(Nat.lt_of_succ_lt_succ hj) ∈ rest :=
      List.getElem_mem (Nat.lt_of_succ_lt_succ hj)
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    rw [← heq] at hmem
    have hc : rest.contains c = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hdist; cases hdist.1
  | c :: rest, i + 1, 0, hi, _, hdist, heq => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hmem : rest[i]'(Nat.lt_of_succ_lt_succ hi) ∈ rest :=
      List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
    dsimp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    rw [heq] at hmem
    have hc : rest.contains c = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hdist; cases hdist.1
  | _ :: rest, i + 1, j + 1, hi, hj, hdist, heq => by
    simp only [distinctStrings, Bool.and_eq_true] at hdist
    exact congrArg (· + 1) (distinctStrings_idx_unique
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) hdist.2 heq)

theorem lookupDynFieldExpr_of_same_keys :
    ∀ {fs1 fs2 : List (PString × DynExpr)} {col : PString} {v1 v2 : DynExpr},
      fs1.map Prod.fst = fs2.map Prod.fst →
      lookupDynFieldExpr fs1 col = some v1 →
      lookupDynFieldExpr fs2 col = some v2 →
      ∃ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
        fs1[i].1 = col ∧ fs1[i].2 = v1 ∧ fs2[i].2 = v2
  | [], [], _, _, _, _, h1, _ => by cases h1
  | [], _ :: _, _, _, _, hkeys, _, _ => by cases hkeys
  | _ :: _, [], _, _, _, hkeys, _, _ => by cases hkeys
  | (k1, u1) :: r1, (k2, u2) :: r2, col, v1, v2, hkeys, h1, h2 => by
    injection hkeys with hk hr
    subst hk
    dsimp only [lookupDynFieldExpr] at h1 h2
    by_cases heq : (k1 == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h1 h2
      exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, LawfulBEq.eq_of_beq heq, h1, h2⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h1 h2
      obtain ⟨i, hi1, hi2, hcol, hv1, hv2⟩ := lookupDynFieldExpr_of_same_keys hr h1 h2
      exact ⟨i + 1, Nat.succ_lt_succ hi1, Nat.succ_lt_succ hi2, hcol, hv1, hv2⟩

theorem lookupDynFieldExpr_isSome_eq_of_same_keys :
    ∀ {fs1 fs2 : List (PString × DynExpr)} (col : PString),
      fs1.map Prod.fst = fs2.map Prod.fst →
      (lookupDynFieldExpr fs1 col).isSome = (lookupDynFieldExpr fs2 col).isSome
  | [], [], _, _ => rfl
  | _ :: _, [], _, h | [], _ :: _, _, h => by cases h
  | (k1, _) :: r1, (k2, _) :: r2, col, hkeys => by
    injection hkeys with hk hr
    subst hk
    dsimp only [lookupDynFieldExpr]
    by_cases heq : (k1 == col) = true
    · simp [heq]
    · simp [heq, lookupDynFieldExpr_isSome_eq_of_same_keys col hr]

theorem lookupDynFieldExpr_getElem_of_distinct :
    ∀ {fs : List (PString × DynExpr)} (i : Nat) (hi : i < fs.length),
      distinctStrings (fs.map Prod.fst) = true →
      lookupDynFieldExpr fs fs[i].1 = some fs[i].2
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (k, v) :: rest, 0, _, _ => by simp [lookupDynFieldExpr]
  | (k, v) :: rest, i + 1, hi, hdist => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hmem : (rest[i]'(Nat.lt_of_succ_lt_succ hi)).1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[i]'(Nat.lt_of_succ_lt_succ hi), List.getElem_mem _, rfl⟩
    have hne : (k == (rest[i]'(Nat.lt_of_succ_lt_succ hi)).1) = false := by
      cases hb : (k == (rest[i]'(Nat.lt_of_succ_lt_succ hi)).1) with
      | false => rfl
      | true =>
        have hk : k = _ := LawfulBEq.eq_of_beq hb
        rw [← hk] at hmem
        have hc : (rest.map Prod.fst).contains k = true := List.contains_iff_mem.mpr hmem
        rw [hc] at hdist; cases hdist.1
    dsimp only [List.getElem_cons_succ, lookupDynFieldExpr]
    simp [hne, lookupDynFieldExpr_getElem_of_distinct i (Nat.lt_of_succ_lt_succ hi) hdist.2]

theorem lookupDynFieldExpr_to_idx :
    ∀ {fs : List (PString × DynExpr)} {col : PString} {v : DynExpr},
      lookupDynFieldExpr fs col = some v →
      ∃ (i : Nat) (hi : i < fs.length), fs[i] = (col, v)
  | [], _, _, h => by cases h
  | (k, u) :: rest, col, v, h => by
    dsimp only [lookupDynFieldExpr] at h
    by_cases heq : (k == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨0, Nat.zero_lt_succ _, Prod.ext (LawfulBEq.eq_of_beq heq) rfl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i, hi, heqI⟩ := lookupDynFieldExpr_to_idx h
      exact ⟨i + 1, Nat.succ_lt_succ hi, heqI⟩

theorem replaceDynRecExtendFields_map_fst (uvs : List (PString × DynExpr)) :
    ∀ (vfs : List (PString × DynExpr)),
      (replaceDynRecExtendFields uvs vfs).map Prod.fst = vfs.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (replaceDynRecExtendFields_map_fst uvs rest)

theorem lookupDynFieldExpr_replace (uvs : List (PString × DynExpr)) :
    ∀ (vfs : List (PString × DynExpr)) (col : PString),
      distinctStrings (vfs.map Prod.fst) = true →
      lookupDynFieldExpr (replaceDynRecExtendFields uvs vfs) col =
        match lookupDynFieldExpr vfs col with
        | none => none
        | some fv =>
          match lookupDynFieldExpr uvs col with
          | some uv => some uv
          | none => some fv
  | [], _, _ => rfl
  | (k, fv) :: rest, col, hdist => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hdist
    dsimp only [replaceDynRecExtendFields, lookupDynFieldExpr]
    by_cases heq : (k == col) = true
    · have hkc : k = col := LawfulBEq.eq_of_beq heq
      subst hkc
      simp only [beq_self_eq_true, ↓reduceIte]
      cases lookupDynFieldExpr uvs k <;> rfl
    · simp [heq, lookupDynFieldExpr_replace uvs rest col hdist.2]

theorem lookupDynFieldExpr_append_fields :
    ∀ (xs ys : List (PString × DynExpr)) (col : PString),
      lookupDynFieldExpr (xs ++ ys) col =
        match lookupDynFieldExpr xs col with
        | some v => some v
        | none => lookupDynFieldExpr ys col
  | [], _, _ => rfl
  | (k, v) :: rest, ys, col => by
    dsimp only [List.cons_append, lookupDynFieldExpr]
    by_cases heq : (k == col) = true
    · simp [heq]
    · simp [heq, lookupDynFieldExpr_append_fields rest ys col]

theorem lookupDynFieldExpr_appendDynRecExtendFields (vfs : List (PString × DynExpr)) :
    ∀ (uvs : List (PString × DynExpr)) (col : PString),
      lookupDynFieldExpr vfs col = none →
      lookupDynFieldExpr (appendDynRecExtendFields vfs uvs) col = lookupDynFieldExpr uvs col
  | [], _, _ => rfl
  | (k, uv) :: rest, col, hnone => by
    dsimp only [appendDynRecExtendFields]
    cases hlk : lookupDynFieldExpr vfs k with
    | some _ =>
      have hne : (k == col) = false := by
        cases hb : (k == col) with
        | false => rfl
        | true => have hkc := LawfulBEq.eq_of_beq hb; subst hkc; rw [hnone] at hlk; cases hlk
      dsimp only [lookupDynFieldExpr]
      simp [hne, lookupDynFieldExpr_appendDynRecExtendFields vfs rest col hnone]
    | none =>
      dsimp only [lookupDynFieldExpr]
      by_cases heq : (k == col) = true
      · simp [heq]
      · simp [heq, lookupDynFieldExpr_appendDynRecExtendFields vfs rest col hnone]

theorem lookupDynFieldExpr_appendDynRecExtendFields_none_of_some (vfs : List (PString × DynExpr)) :
    ∀ (uvs : List (PString × DynExpr)) (col : PString) (fv : DynExpr),
      lookupDynFieldExpr vfs col = some fv →
      lookupDynFieldExpr (appendDynRecExtendFields vfs uvs) col = none
  | [], _, _, _ => rfl
  | (k, uv) :: rest, col, fv, hsome => by
    dsimp only [appendDynRecExtendFields]
    cases hlk : lookupDynFieldExpr vfs k with
    | some _ => exact lookupDynFieldExpr_appendDynRecExtendFields_none_of_some vfs rest col fv hsome
    | none =>
      have hne : (k == col) = false := by
        cases hb : (k == col) with
        | false => rfl
        | true => have hkc := LawfulBEq.eq_of_beq hb; subst hkc; rw [hsome] at hlk; cases hlk
      dsimp only [lookupDynFieldExpr]
      simp [hne, lookupDynFieldExpr_appendDynRecExtendFields_none_of_some vfs rest col fv hsome]

theorem replaceDynRecExtendFields_comp (uvs2 uvs1 : List (PString × DynExpr)) :
    ∀ (vfs : List (PString × DynExpr)),
      replaceDynRecExtendFields uvs2 (replaceDynRecExtendFields uvs1 vfs) =
        replaceDynRecExtendFields (uvs2 ++ appendDynRecExtendFields uvs2 uvs1) vfs
  | [] => rfl
  | (k, fv) :: rest => by
    dsimp only [replaceDynRecExtendFields]
    rw [replaceDynRecExtendFields_comp uvs2 uvs1 rest, lookupDynFieldExpr_append_fields]
    cases h2 : lookupDynFieldExpr uvs2 k with
    | some _ => rfl
    | none =>
      rw [lookupDynFieldExpr_appendDynRecExtendFields uvs2 uvs1 k h2]

theorem appendDynRecExtendFields_eq_nil_of_all_in {vfs : List (PString × DynExpr)} :
    ∀ {uvs : List (PString × DynExpr)},
      (∀ p ∈ uvs, (lookupDynFieldExpr vfs p.1).isSome = true) →
      appendDynRecExtendFields vfs uvs = []
  | [], _ => rfl
  | (k, uv) :: rest, hall => by
    dsimp only [appendDynRecExtendFields]
    have hk := hall (k, uv) List.mem_cons_self
    cases hlk : lookupDynFieldExpr vfs k with
    | none => simp [hlk] at hk
    | some _ => exact appendDynRecExtendFields_eq_nil_of_all_in (fun p hp => hall p (List.mem_cons_of_mem _ hp))

private theorem contains_eq_isSome_lookup :
    ∀ (fs : List (PString × DynExpr)) (k : PString),
      (fs.map Prod.fst).contains k = (lookupDynFieldExpr fs k).isSome
  | [], _ => rfl
  | (k', _) :: rest, k => by
    dsimp only [List.map, lookupDynFieldExpr]
    rw [List.contains_cons]
    by_cases heq : (k' == k) = true
    · have hk : (k == k') = true := by have := LawfulBEq.eq_of_beq heq; subst this; simp
      simp [heq, hk]
    · have hk : (k == k') = false := by
        cases hb : (k == k') with
        | false => rfl
        | true => have := LawfulBEq.eq_of_beq hb; subst this; simp at heq
      simp only [heq, hk, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact contains_eq_isSome_lookup rest k

private theorem mem_appendDynRecExtendFields_sub (vfs : List (PString × DynExpr)) :
    ∀ {uvs : List (PString × DynExpr)} {p : PString × DynExpr},
      p ∈ appendDynRecExtendFields vfs uvs →
      p ∈ uvs ∧ lookupDynFieldExpr vfs p.1 = none
  | [], _, hm => nomatch hm
  | (k, uv) :: rest, p, hm => by
    dsimp only [appendDynRecExtendFields] at hm
    cases hlk : lookupDynFieldExpr vfs k with
    | some _ =>
      rw [hlk] at hm
      obtain ⟨h1, h2⟩ := mem_appendDynRecExtendFields_sub vfs hm
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    | none =>
      rw [hlk] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨List.mem_cons_self, hlk⟩
      · obtain ⟨h1, h2⟩ := mem_appendDynRecExtendFields_sub vfs hrest
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem distinctStrings_appendDynRecExtendFields (vfs : List (PString × DynExpr)) :
    ∀ {uvs : List (PString × DynExpr)},
      distinctStrings (uvs.map Prod.fst) = true →
      distinctStrings ((appendDynRecExtendFields vfs uvs).map Prod.fst) = true
  | [], _ => rfl
  | (k, uv) :: rest, hdist => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    dsimp only [appendDynRecExtendFields]
    cases lookupDynFieldExpr vfs k with
    | some _ => exact distinctStrings_appendDynRecExtendFields vfs hdist.2
    | none =>
      simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, distinctStrings_appendDynRecExtendFields vfs hdist.2⟩
      cases hc : ((appendDynRecExtendFields vfs rest).map Prod.fst).contains k with
      | false => rfl
      | true =>
        rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨p, hp, hpk⟩
        subst hpk
        have hpRest := (mem_appendDynRecExtendFields_sub vfs hp).1
        have hcRest : (rest.map Prod.fst).contains p.1 = true :=
          List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p, hpRest, rfl⟩)
        rw [hcRest] at hdist; cases hdist.1

private theorem distinctStrings_append_disjoint :
    ∀ {xs ys : List PString},
      distinctStrings xs = true →
      distinctStrings ys = true →
      (∀ x ∈ xs, ys.contains x = false) →
      distinctStrings (xs ++ ys) = true
  | [], _, _, hy, _ => hy
  | x :: rest, ys, hx, hy, hdisj => by
    simp only [List.cons_append, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
    refine ⟨?_, distinctStrings_append_disjoint hx.2 hy (fun z hz => hdisj z (List.mem_cons_of_mem _ hz))⟩
    rw [List.contains_append, hx.1, hdisj x List.mem_cons_self]
    rfl

theorem distinctStrings_combined_updates {uvs2 uvs1 : List (PString × DynExpr)}
    (hd2 : distinctStrings (uvs2.map Prod.fst) = true)
    (hd1 : distinctStrings (uvs1.map Prod.fst) = true) :
    distinctStrings (((uvs2 ++ appendDynRecExtendFields uvs2 uvs1).map Prod.fst)) = true := by
  rw [List.map_append]
  refine distinctStrings_append_disjoint hd2 (distinctStrings_appendDynRecExtendFields uvs2 hd1) ?_
  intro k hk
  rcases List.mem_map.mp hk with ⟨⟨k0, v0⟩, hm2, rfl⟩
  dsimp only
  cases hc : ((appendDynRecExtendFields uvs2 uvs1).map Prod.fst).contains k0 with
  | false => rfl
  | true =>
    rcases List.mem_map.mp (List.contains_iff_mem.mp hc) with ⟨p, hp, hpk⟩
    subst hpk
    have hnone := (mem_appendDynRecExtendFields_sub uvs2 hp).2
    have hsome : (lookupDynFieldExpr uvs2 p.1).isSome = true := by
      rw [← contains_eq_isSome_lookup]
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨(p.1, v0), hm2, rfl⟩)
    rw [hnone] at hsome; cases hsome

theorem appendDynRecExtendFields_same_keys {vfs1 vfs2 : List (PString × DynExpr)}
    (hkeysV : vfs1.map Prod.fst = vfs2.map Prod.fst) :
    ∀ {uvs1 uvs2 : List (PString × DynExpr)},
      uvs1.map Prod.fst = uvs2.map Prod.fst →
      (appendDynRecExtendFields vfs1 uvs1).map Prod.fst =
        (appendDynRecExtendFields vfs2 uvs2).map Prod.fst
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by cases h
  | (k1, _) :: r1, (k2, _) :: r2, hkeysU => by
    injection hkeysU with hk hr
    subst hk
    dsimp only [appendDynRecExtendFields]
    have his := lookupDynFieldExpr_isSome_eq_of_same_keys k1 hkeysV
    cases h1 : lookupDynFieldExpr vfs1 k1 <;> cases h2 : lookupDynFieldExpr vfs2 k1
    · exact congrArg (k1 :: ·) (appendDynRecExtendFields_same_keys hkeysV hr)
    · rw [h1, h2] at his; cases his
    · rw [h1, h2] at his; cases his
    · exact appendDynRecExtendFields_same_keys hkeysV hr

theorem valShapeSimFields_lookup {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)} {col : PString} {v1 v2 : DynExpr},
      ValShapeSimFields abij lbij fs1 fs2 →
      lookupDynFieldExpr fs1 col = some v1 →
      lookupDynFieldExpr fs2 col = some v2 →
      ValShapeSim abij lbij v1 v2
  | _, _, _, _, _, .nil, h1, _ => by cases h1
  | _, _, col, _, _, .cons k hv hrest, h1, h2 => by
    dsimp only [lookupDynFieldExpr] at h1 h2
    by_cases heq : (k == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h1; subst h2; exact hv
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact valShapeSimFields_lookup hrest h1 h2

theorem valShapeSimFields_map_fst_eq {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 → fs1.map Prod.fst = fs2.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons k _ hrest => congrArg (k :: ·) (valShapeSimFields_map_fst_eq hrest)

theorem valShapeSimFields_replace {abij lbij : PartialBij} {uvs1 uvs2 : List (PString × DynExpr)}
    (hu : ValShapeSimFields abij lbij uvs1 uvs2) :
    ∀ {vfs1 vfs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij vfs1 vfs2 →
      ValShapeSimFields abij lbij (replaceDynRecExtendFields uvs1 vfs1) (replaceDynRecExtendFields uvs2 vfs2)
  | _, _, .nil => .nil
  | _, _, .cons k hv hrest => by
    dsimp only [replaceDynRecExtendFields]
    have his := lookupDynFieldExpr_isSome_eq_of_same_keys k (valShapeSimFields_map_fst_eq hu)
    cases h1 : lookupDynFieldExpr uvs1 k <;> cases h2 : lookupDynFieldExpr uvs2 k
    · exact .cons k hv (valShapeSimFields_replace hu hrest)
    · rw [h1, h2] at his; cases his
    · rw [h1, h2] at his; cases his
    · exact .cons k (valShapeSimFields_lookup hu h1 h2) (valShapeSimFields_replace hu hrest)

theorem valShapeSimFields_append_ext {abij lbij : PartialBij} {vfs1 vfs2 : List (PString × DynExpr)}
    (hkeysV : vfs1.map Prod.fst = vfs2.map Prod.fst) :
    ∀ {uvs1 uvs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij uvs1 uvs2 →
      ValShapeSimFields abij lbij (appendDynRecExtendFields vfs1 uvs1) (appendDynRecExtendFields vfs2 uvs2)
  | _, _, .nil => .nil
  | _, _, .cons k hv hrest => by
    dsimp only [appendDynRecExtendFields]
    have his := lookupDynFieldExpr_isSome_eq_of_same_keys k hkeysV
    cases h1 : lookupDynFieldExpr vfs1 k <;> cases h2 : lookupDynFieldExpr vfs2 k
    · exact .cons k hv (valShapeSimFields_append_ext hkeysV hrest)
    · rw [h1, h2] at his; cases his
    · rw [h1, h2] at his; cases his
    · exact valShapeSimFields_append_ext hkeysV hrest

theorem valShapeSimFields_append {abij lbij : PartialBij} :
    ∀ {xs1 xs2 ys1 ys2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij xs1 xs2 →
      ValShapeSimFields abij lbij ys1 ys2 →
      ValShapeSimFields abij lbij (xs1 ++ ys1) (xs2 ++ ys2)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons k hv hx, hy => .cons k hv (valShapeSimFields_append hx hy)

private theorem appendDynRecExtendFields_idx_origin {vfs1 vfs2 : List (PString × DynExpr)}
    (hkeysV : vfs1.map Prod.fst = vfs2.map Prod.fst) :
    ∀ {uvs1 uvs2 : List (PString × DynExpr)} (_ : uvs1.map Prod.fst = uvs2.map Prod.fst)
      (idx : Nat) (h1 : idx < (appendDynRecExtendFields vfs1 uvs1).length)
      (h2 : idx < (appendDynRecExtendFields vfs2 uvs2).length),
      ∃ (uIdx : Nat) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
        (appendDynRecExtendFields vfs1 uvs1)[idx] = uvs1[uIdx] ∧
        (appendDynRecExtendFields vfs2 uvs2)[idx] = uvs2[uIdx]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], h, _, _, _ | [], _ :: _, h, _, _, _ => by cases h
  | (k1, _) :: r1, (k2, _) :: r2, hkeysU, idx, h1, h2 => by
    injection hkeysU with hk hr
    subst hk
    dsimp only [appendDynRecExtendFields] at h1 h2 ⊢
    have his := lookupDynFieldExpr_isSome_eq_of_same_keys k1 hkeysV
    revert h1 h2
    cases hv1 : lookupDynFieldExpr vfs1 k1 <;> cases hv2 : lookupDynFieldExpr vfs2 k1
    · intro h1 h2
      cases idx with
      | zero => exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl⟩
      | succ idx0 =>
        obtain ⟨uIdx, hu1, hu2, he1, he2⟩ :=
          appendDynRecExtendFields_idx_origin hkeysV hr idx0 (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
        exact ⟨uIdx + 1, Nat.succ_lt_succ hu1, Nat.succ_lt_succ hu2, he1, he2⟩
    · rw [hv1, hv2] at his; cases his
    · rw [hv1, hv2] at his; cases his
    · intro h1 h2
      obtain ⟨uIdx, hu1, hu2, he1, he2⟩ := appendDynRecExtendFields_idx_origin hkeysV hr idx h1 h2
      exact ⟨uIdx + 1, Nat.succ_lt_succ hu1, Nat.succ_lt_succ hu2, he1, he2⟩

def openRecSemFamAt (Δ : Adts) (R : Refines) (ρT : List SemTypeFam) (ρK : List PString)
    (ρR : List SemSchema) (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail) (col : PString) : Option SemTypeFam :=
  match lookupKeyFieldSyntax ρK es col with
  | some ft => some (interpFam Δ R ρT ρK ρR γ1 α1 ft)
  | none =>
    match tl with
    | .rvar r =>
      match ρR[r]? with
      | some rs => lookupSemKey rs.entries col
      | none => none
    | _ => none

theorem openRecFieldAt_eq_semFamAt (Δ : Adts) (R : Refines)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail)
    (m : Nat) (wm : World m) (col : PString) :
    openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl m wm col =
      (openRecSemFamAt Δ R ρT ρK ρR γ1 α1 es tl col).map (fun Rf => Rf.rel m wm) := by
  unfold openRecFieldAt openRecSemFamAt
  cases lookupKeyFieldSyntax ρK es col with
  | some _ => rfl
  | none =>
    dsimp only
    cases tl with
    | closed | slush _ => rfl
    | rvar r =>
      dsimp only
      rw [List.getElem?_map]
      cases ρR[r]? with
      | none => rfl
      | some rs =>
        dsimp only [Option.map, SemSchema.toRaw]
        rw [lookupRawKey_toRaw]
        cases lookupSemKey rs.entries col <;> rfl

theorem openRecCanBeMeth_mono_defs {Δ : Adts} {R : Refines}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {es : List (ColKey × Ty)} {tl : RowTail} {d1 d2 : DynDefs} {col : PString}
    (hpre : d1 <+: d2)
    (h : openRecCanBeMeth Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl d1 col) :
    openRecCanBeMeth Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl d2 col := by
  unfold openRecCanBeMeth at h ⊢
  cases hlk : lookupKeyFieldSyntax ρK es col with
  | some ft =>
    rw [hlk] at h
    rcases h with ⟨w0, ar, b1, b2, hd0, hft⟩
    refine ⟨world0WithDefs1 w0 d2, ar, b1, b2, rfl, ?_⟩
    exact (interpFam Δ R ρT ρK ρR γ1 α1 ft).mono (world0WithDefs1_wext w0 (hd0 ▸ hpre)) hft
  | none =>
    rw [hlk] at h
    dsimp only at h ⊢
    cases tl with
    | closed | slush _ => exact h
    | rvar r =>
      dsimp only at h ⊢
      rw [List.getElem?_map] at h ⊢
      cases hr : ρR[r]? with
      | none => rw [hr] at h; exact h
      | some rs =>
        rw [hr] at h
        dsimp only [Option.map, SemSchema.toRaw] at h ⊢
        rw [lookupRawKey_toRaw] at h ⊢
        cases hsk : lookupSemKey rs.entries col with
        | none => rw [hsk] at h; exact h
        | some Rf =>
          rw [hsk] at h
          rcases h with ⟨w0, ar, b1, b2, hd0, hrf⟩
          exact ⟨world0WithDefs1 w0 d2, ar, b1, b2, rfl,
            Rf.mono (world0WithDefs1_wext w0 (hd0 ▸ hpre)) hrf⟩

private theorem mem_of_lookupSemKey_some :
    ∀ {entries : List (PString × SemTypeFam)} {col : PString} {Rf : SemTypeFam},
      lookupSemKey entries col = some Rf → (col, Rf) ∈ entries
  | [], _, _, h => by cases h
  | (k, v) :: rest, col, Rf, h => by
    dsimp only [lookupSemKey] at h
    by_cases heq : (k == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hkc : k = col := LawfulBEq.eq_of_beq heq
      subst hkc; subst h; exact List.mem_cons_self
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_of_lookupSemKey_some h)

theorem openRecSemFamAt_bounded {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {es : List (ColKey × Ty)} {tl : RowTail} {col : PString} {Rf : SemTypeFam}
    (hnm : noSurfaceMethKeyFields es = true)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hfa : openRecSemFamAt Δ R ρT ρK ρR γ1 α1 es tl col = some Rf) :
    BoundedByTopUpTo Δ R k Rf := by
  unfold openRecSemFamAt at hfa
  cases hlk : lookupKeyFieldSyntax ρK es col with
  | some ft =>
    rw [hlk] at hfa
    rcases Option.some.inj hfa with rfl
    obtain ⟨ck, hmem, _⟩ := lookupKeyFieldSyntax_mem hlk
    have hnmFt : noSurfaceMeth ft = true := by
      clear hfa hlk
      induction es with
      | nil => cases hmem
      | cons hd rest ih =>
        simp only [noSurfaceMethKeyFields, Bool.and_eq_true] at hnm
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hnm.1
        · exact ih hnm.2 hrest
    exact noSurfaceMeth_bounded hnmFt hT
  | none =>
    rw [hlk] at hfa
    dsimp only at hfa
    cases tl with
    | closed | slush _ => cases hfa
    | rvar r =>
      dsimp only at hfa
      cases hr : ρR[r]? with
      | none => rw [hr] at hfa; cases hfa
      | some rs =>
        rw [hr] at hfa
        have hrsWf := hR rs (List.mem_of_getElem? hr)
        exact hrsWf.2.2.1 (col, Rf) (mem_of_lookupSemKey_some hfa)

def OpenRecUpdateValid (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail) (ord : Bool)
    (w : World k) (uvs1 uvs2 : List (PString × DynExpr)) : Prop :=
  distinctStrings (uvs1.map Prod.fst) = true ∧
  uvs1.map Prod.fst = uvs2.map Prod.fst ∧
  ValShapeSimFields (wBase w).allocBij (wBase w).locBij uvs1 uvs2 ∧
  ∀ (uIdx : Nat) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
    ∃ Rf : SemTypeFam,
      openRecSemFamAt Δ R ρT ρK ρR γ1 α1 es tl uvs1[uIdx].1 = some Rf ∧
      ((isDynMethVal uvs1[uIdx].2 = false ∧ isDynMethVal uvs2[uIdx].2 = false ∧
        Rf.rel k w uvs1[uIdx].2 uvs2[uIdx].2) ∨
       (∃ ar ub1 ub2,
         uvs1[uIdx].2 = .methVal (.lam ar ub1) ∧
         uvs2[uIdx].2 = .methVal (.lam ar ub2) ∧
         openRecCanBeMeth Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl
           (wBase w).defs1 uvs1[uIdx].1 ∧
         ∀ (i' : Nat) (hi : i' < k) (wi : World i'),
           WExt i' (truncLe (Nat.le_of_lt hi) w) wi →
           ∀ (s1 s2 : DynExpr),
             interpSlice Δ R i' ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) wi s1 s2 →
             Rf.rel i' wi (bindDynMethodSelf Δ s1 (.lam ar ub1))
               (bindDynMethodSelf Δ s2 (.lam ar ub2))))

theorem OpenRecUpdateValid.anti_mono {Δ : Adts} {R : Refines} {j k : Nat} (hjk : j ≤ k)
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    {w : World k} {wj : World j} (hwj : WExt j (truncLe hjk w) wj)
    {uvs1 uvs2 : List (PString × DynExpr)}
    (h : OpenRecUpdateValid Δ R k ρT ρK ρR γ1 α1 es tl ord w uvs1 uvs2) :
    OpenRecUpdateValid Δ R j ρT ρK ρR γ1 α1 es tl ord wj uvs1 uvs2 := by
  refine ⟨h.1, h.2.1, ?_, fun uIdx hu1 hu2 => ?_⟩
  · have hsub := hwj.base
    rw [wBase_truncLe] at hsub
    exact ValShapeSimFields.mono hsub.allocSub hsub.locSub h.2.2.1
  · obtain ⟨Rf, hfa, hdisj⟩ := h.2.2.2 uIdx hu1 hu2
    refine ⟨Rf, hfa, ?_⟩
    rcases hdisj with ⟨hm1, hm2, hrel⟩ | ⟨ar, ub1, ub2, he1, he2, hcm, hcb⟩
    · exact Or.inl ⟨hm1, hm2, Rf.mono hwj (Rf.antiLe hjk hrel)⟩
    · have hpre : (wBase w).defs1 <+: (wBase wj).defs1 := by
        simpa only [wBase_truncLe] using hwj.base.defs1Pre
      refine Or.inr ⟨ar, ub1, ub2, he1, he2, openRecCanBeMeth_mono_defs hpre hcm, ?_⟩
      intro i' hi wi hwi s1 s2 hs
      have hiK : i' < k := Nat.lt_of_lt_of_le hi hjk
      have hwiK : WExt i' (truncLe (Nat.le_of_lt hiK) w) wi := by
        rw [← truncLe_trans (Nat.le_of_lt hi) hjk w]
        exact WExt.trans (truncLe_mono (Nat.le_of_lt hi) hwj) hwi
      exact hcb i' hiK wi hwiK s1 s2 hs

theorem openRec_recExtend_preserves {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    {w : World k} {v1 v2 : DynExpr}
    {id1' id2' : Nat} {uvs1 uvs2 : List (PString × DynExpr)}
    (hnm : noSurfaceMethKeyFields es = true)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hbase : interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) w v1 v2)
    (hid' : (wBase w).allocBij.Rel id1' id2')
    (hupd : OpenRecUpdateValid Δ R k ρT ρK ρR γ1 α1 es tl ord w uvs1 uvs2) :
    ∃ id1 id2 vfs1 vfs2,
      v1 = .record (some id1) vfs1 ∧
      v2 = .record (some id2) vfs2 ∧
      (∀ p ∈ uvs1, (lookupDynFieldExpr vfs1 p.1).isSome = true) ∧
      (∀ p ∈ uvs2, (lookupDynFieldExpr vfs2 p.1).isSome = true) ∧
      interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) w
        (.record (some id1') (replaceDynRecExtendFields uvs1 vfs1))
        (.record (some id2') (replaceDynRecExtendFields uvs2 vfs2)) := by
  dsimp only [interpSlice, interpFam] at hbase ⊢
  rw [rawInterp_openRec_iff] at hbase
  rcases hbase with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdist, hkeys, htopF, hdata, hself⟩
  have hshFields : ValShapeSimFields (wBase w).allocBij (wBase w).locBij vfs1 vfs2 := by
    cases hsh with | record _ hf => exact hf
  have hAllIn1 : ∀ p ∈ uvs1, (lookupDynFieldExpr vfs1 p.1).isSome = true := by
    intro p hp
    obtain ⟨uIdx, hu1, hpu⟩ := List.mem_iff_getElem.mp hp
    have hu2 : uIdx < uvs2.length := by
      have : uvs1.length = uvs2.length := by
        have := congrArg List.length hupd.2.1; simpa using this
      omega
    obtain ⟨Rf, hfa, _⟩ := hupd.2.2.2 uIdx hu1 hu2
    have hfaRaw : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl k w uvs1[uIdx].1 =
        some (Rf.rel k w) := by
      rw [openRecFieldAt_eq_semFamAt, hfa]; rfl
    obtain ⟨fv1, _, hlk1, _, _⟩ := hdata uvs1[uIdx].1 (Rf.rel k w) hfaRaw
    rw [← hpu, hlk1]; rfl
  have hAllIn2 : ∀ p ∈ uvs2, (lookupDynFieldExpr vfs2 p.1).isSome = true := by
    intro p hp
    obtain ⟨uIdx, hu2, hpu⟩ := List.mem_iff_getElem.mp hp
    have hu1 : uIdx < uvs1.length := by
      have : uvs1.length = uvs2.length := by
        have := congrArg List.length hupd.2.1; simpa using this
      omega
    have hkEq : uvs1[uIdx].1 = uvs2[uIdx].1 := by
      have := congrArg (·[uIdx]?) hupd.2.1
      simp [List.getElem?_map, List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2] at this
      exact this
    rw [← hpu, ← hkEq, ← lookupDynFieldExpr_isSome_eq_of_same_keys _ hkeys]
    exact hAllIn1 uvs1[uIdx] (List.getElem_mem hu1)
  refine ⟨id1, id2, vfs1, vfs2, rfl, rfl, hAllIn1, hAllIn2, ?_⟩
  rw [rawInterp_openRec_iff]
  let vfs1' := replaceDynRecExtendFields uvs1 vfs1
  let vfs2' := replaceDynRecExtendFields uvs2 vfs2
  have hsh' : ValShapeSim (wBase w).allocBij (wBase w).locBij (.record (some id1') vfs1') (.record (some id2') vfs2') :=
    .record hid' (valShapeSimFields_replace hupd.2.2.1 hshFields)
  have hfst1' : vfs1'.map Prod.fst = vfs1.map Prod.fst := replaceDynRecExtendFields_map_fst uvs1 vfs1
  have hfst2' : vfs2'.map Prod.fst = vfs2.map Prod.fst := replaceDynRecExtendFields_map_fst uvs2 vfs2
  refine ⟨hsh', id1', id2', vfs1', vfs2', rfl, rfl, hfst1' ▸ hdist, by rw [hfst1', hfst2', hkeys], ?_, ?_, ?_⟩
  · cases k with
    | zero => trivial
    | succ k' =>
      intro i h1' h2'
      have h1 : i < vfs1.length := by
        have := congrArg List.length hfst1'; simp only [List.length_map] at this; omega
      have h2 : i < vfs2.length := by
        have := congrArg List.length hfst2'; simp only [List.length_map] at this; omega
      have hk1 : vfs1'[i].1 = vfs1[i].1 := by
        have := congrArg (·[i]?) hfst1'
        simp [List.getElem?_map, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h1] at this
        exact this
      have hlk1' := lookupDynFieldExpr_getElem_of_distinct i h1' (hfst1' ▸ hdist)
      have hlk2' := lookupDynFieldExpr_getElem_of_distinct i h2' (hfst2' ▸ hkeys ▸ hdist)
      have hk12' : vfs1'[i].1 = vfs2'[i].1 := by
        have := congrArg (·[i]?) (by rw [hfst1', hfst2', hkeys] : vfs1'.map Prod.fst = vfs2'.map Prod.fst)
        simp [List.getElem?_map, List.getElem?_eq_getElem h1', List.getElem?_eq_getElem h2'] at this
        exact this
      rw [← hk12'] at hlk2'
      rw [lookupDynFieldExpr_replace uvs1 vfs1 _ hdist, hk1,
          lookupDynFieldExpr_getElem_of_distinct i h1 hdist] at hlk1'
      have hkv12 : vfs1[i].1 = vfs2[i].1 := by
        have := congrArg (·[i]?) hkeys
        simp [List.getElem?_map, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this
        exact this
      rw [lookupDynFieldExpr_replace uvs2 vfs2 _ (hkeys ▸ hdist), hk1, hkv12,
          lookupDynFieldExpr_getElem_of_distinct i h2 (hkeys ▸ hdist), ← hkv12] at hlk2'
      have hisU := lookupDynFieldExpr_isSome_eq_of_same_keys vfs1[i].1 hupd.2.1
      cases hu1 : lookupDynFieldExpr uvs1 vfs1[i].1 <;> cases hu2 : lookupDynFieldExpr uvs2 vfs1[i].1
      · rw [hu1] at hlk1'; rw [hu2] at hlk2'
        rcases Option.some.inj hlk1' with hveq1
        rcases Option.some.inj hlk2' with hveq2
        rw [← hveq1, ← hveq2]
        exact htopF i h1 h2
      · rw [hu1, hu2] at hisU; cases hisU
      · rw [hu1, hu2] at hisU; cases hisU
      · rename_i uv1 uv2
        rw [hu1] at hlk1'; rw [hu2] at hlk2'
        rcases Option.some.inj hlk1' with hveq1
        rcases Option.some.inj hlk2' with hveq2
        rw [← hveq1, ← hveq2]
        obtain ⟨uIdx, huIdx1, huIdx2, _, huv1, huv2⟩ :=
          lookupDynFieldExpr_of_same_keys hupd.2.1 hu1 hu2
        rw [← huv1, ← huv2]
        obtain ⟨Rf, hfa, hdisj⟩ := hupd.2.2.2 uIdx huIdx1 huIdx2
        rcases hdisj with ⟨_, _, hrel⟩ | ⟨_, _, _, he1, _, _, _⟩
        · have hbnd := openRecSemFamAt_bounded hnm hT hR hfa
          exact Or.inr (hbnd k' (Nat.le_succ k') (trunc1 w) _ _ (Rf.anti hrel))
        · rw [he1]; exact Or.inl rfl
  · intro col P_col hfaRaw
    obtain ⟨fv1, fv2, hlk1, hlk2, hbaseCol⟩ := hdata col P_col hfaRaw
    have hlk1' : lookupDynFieldExpr vfs1' col =
        match lookupDynFieldExpr uvs1 col with | some uv => some uv | none => some fv1 := by
      rw [lookupDynFieldExpr_replace uvs1 vfs1 col hdist, hlk1]
    have hlk2' : lookupDynFieldExpr vfs2' col =
        match lookupDynFieldExpr uvs2 col with | some uv => some uv | none => some fv2 := by
      rw [lookupDynFieldExpr_replace uvs2 vfs2 col (hkeys ▸ hdist), hlk2]
    have hisU := lookupDynFieldExpr_isSome_eq_of_same_keys col hupd.2.1
    cases hu1 : lookupDynFieldExpr uvs1 col <;> cases hu2 : lookupDynFieldExpr uvs2 col
    · rw [hu1] at hlk1'; rw [hu2] at hlk2'
      exact ⟨fv1, fv2, hlk1', hlk2', hbaseCol⟩
    · rw [hu1, hu2] at hisU; cases hisU
    · rw [hu1, hu2] at hisU; cases hisU
    · rename_i uv1 uv2
      rw [hu1] at hlk1'; rw [hu2] at hlk2'
      obtain ⟨uIdx, huIdx1, huIdx2, hcolU, huv1, huv2⟩ :=
        lookupDynFieldExpr_of_same_keys hupd.2.1 hu1 hu2
      obtain ⟨Rf, hfaSem, hdisj⟩ := hupd.2.2.2 uIdx huIdx1 huIdx2
      rw [hcolU] at hfaSem
      rw [openRecFieldAt_eq_semFamAt, hfaSem] at hfaRaw
      rcases Option.some.inj hfaRaw with rfl
      rw [← huv1] at hlk1'
      rw [← huv2] at hlk2'
      refine ⟨uvs1[uIdx].2, uvs2[uIdx].2, hlk1', hlk2', ?_⟩
      rcases hdisj with hdat | ⟨ar, ub1, ub2, he1, he2, hcm, _⟩
      · exact Or.inl hdat
      · exact Or.inr ⟨ar, ub1, ub2, he1, he2, hcolU ▸ hcm⟩
  · cases k with
    | zero => trivial
    | succ k' =>
      intro j' hj wj hwj id1'' id2'' uvs1'' uvs2'' hid'' hdist'' hkeys'' hsh'' huvs''
      have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
      have hwj1 : WExt j' (truncLe hj1 w) wj := by
        rwa [truncLe_succ_right hj w]
      have hupdJ : OpenRecUpdateValid Δ R j' ρT ρK ρR γ1 α1 es tl ord wj uvs1 uvs2 :=
        hupd.anti_mono hj1 hwj1
      let comb1 := uvs1'' ++ appendDynRecExtendFields uvs1'' uvs1
      let comb2 := uvs2'' ++ appendDynRecExtendFields uvs2'' uvs2
      have hCombDist : distinctStrings (comb1.map Prod.fst) = true :=
        distinctStrings_combined_updates hdist'' hupdJ.1
      have hCombKeys : comb1.map Prod.fst = comb2.map Prod.fst := by
        dsimp only [comb1, comb2]
        rw [List.map_append, List.map_append, hkeys'',
            appendDynRecExtendFields_same_keys hkeys'' hupdJ.2.1]
      have hCombSh : ValShapeSimFields (wBase wj).allocBij (wBase wj).locBij comb1 comb2 :=
        valShapeSimFields_append hsh'' (valShapeSimFields_append_ext hkeys'' hupdJ.2.2.1)
      have hCombUvs : ∀ (cIdx : Nat) (hc1 : cIdx < comb1.length) (hc2 : cIdx < comb2.length),
          ∃ P_u,
            openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl j' wj comb1[cIdx].1 = some P_u ∧
            ((isDynMethVal comb1[cIdx].2 = false ∧ isDynMethVal comb2[cIdx].2 = false ∧
              P_u comb1[cIdx].2 comb2[cIdx].2) ∨
             (∃ ar ub1 ub2,
               comb1[cIdx].2 = .methVal (.lam ar ub1) ∧
               comb2[cIdx].2 = .methVal (.lam ar ub2) ∧
               openRecCanBeMeth Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl
                 (wBase wj).defs1 comb1[cIdx].1 ∧
               ∀ (i' : Nat) (hi : i' ≤ j') (wi : World i'),
                 WExt i' (truncLe hi wj) wi →
                 ∀ (s1 s2 : DynExpr),
                   rawInterp Δ R i' (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1
                     (.openRec (.mk es tl ord)) wi s1 s2 →
                   ∀ P_ui, openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl
                     i' wi comb1[cIdx].1 = some P_ui →
                     P_ui (bindDynMethodSelf Δ s1 (.lam ar ub1))
                       (bindDynMethodSelf Δ s2 (.lam ar ub2)))) := by
        intro cIdx hc1 hc2
        by_cases hlt : cIdx < uvs1''.length
        · have hlt2 : cIdx < uvs2''.length := by
            have := congrArg List.length hkeys''; simp only [List.length_map] at this; omega
          have hg1 : comb1[cIdx] = uvs1''[cIdx] := List.getElem_append_left hlt
          have hg2 : comb2[cIdx] = uvs2''[cIdx] := List.getElem_append_left hlt2
          rw [hg1, hg2]
          exact huvs'' cIdx hlt hlt2
        · have hge1 : uvs1''.length ≤ cIdx := Nat.le_of_not_lt hlt
          have hlen12 : uvs1''.length = uvs2''.length := by
            have := congrArg List.length hkeys''; simpa using this
          have hge2 : uvs2''.length ≤ cIdx := hlen12 ▸ hge1
          have hr1 : cIdx - uvs1''.length < (appendDynRecExtendFields uvs1'' uvs1).length := by
            rw [List.length_append] at hc1; omega
          have hr2 : cIdx - uvs2''.length < (appendDynRecExtendFields uvs2'' uvs2).length := by
            rw [List.length_append] at hc2; omega
          have hg1 : comb1[cIdx] = (appendDynRecExtendFields uvs1'' uvs1)[cIdx - uvs1''.length] :=
            List.getElem_append_right hge1
          have hg2 : comb2[cIdx] = (appendDynRecExtendFields uvs2'' uvs2)[cIdx - uvs2''.length] :=
            List.getElem_append_right hge2
          have hsubEq : cIdx - uvs2''.length = cIdx - uvs1''.length := by rw [hlen12]
          obtain ⟨uIdx, hu1, hu2, ha1, ha2⟩ :=
            appendDynRecExtendFields_idx_origin hkeys'' hupdJ.2.1 (cIdx - uvs1''.length) hr1 (hsubEq ▸ hr2)
          have hcEq1 : comb1[cIdx] = uvs1[uIdx] := hg1.trans ha1
          have hcEq2 : comb2[cIdx] = uvs2[uIdx] := by
            rw [hg2]
            have : (appendDynRecExtendFields uvs2'' uvs2)[cIdx - uvs2''.length] =
                (appendDynRecExtendFields uvs2'' uvs2)[cIdx - uvs1''.length]'(hsubEq ▸ hr2) := by
              congr 1
            exact this.trans ha2
          rw [hcEq1, hcEq2]
          obtain ⟨Rf, hfaSem, hdisjK⟩ := hupd.2.2.2 uIdx hu1 hu2
          refine ⟨Rf.rel j' wj, by rw [openRecFieldAt_eq_semFamAt, hfaSem]; rfl, ?_⟩
          rcases hdisjK with ⟨hm1, hm2, hrelK⟩ | ⟨ar, ub1, ub2, he1, he2, hcmK, hcbK⟩
          · exact Or.inl ⟨hm1, hm2, Rf.mono hwj1 (Rf.antiLe hj1 hrelK)⟩
          · have hpreJ : (wBase w).defs1 <+: (wBase wj).defs1 := by
              simpa only [wBase_truncLe] using hwj1.base.defs1Pre
            refine Or.inr ⟨ar, ub1, ub2, he1, he2, openRecCanBeMeth_mono_defs hpreJ hcmK, ?_⟩
            intro i' hi wi hwi s1 s2 hs P_ui hfaI
            rw [openRecFieldAt_eq_semFamAt, hfaSem] at hfaI
            rcases Option.some.inj hfaI with rfl
            have hiK : i' < k' + 1 := Nat.lt_of_le_of_lt hi (Nat.lt_succ_of_le hj)
            have hwiK : WExt i' (truncLe (Nat.le_of_lt hiK) w) wi := by
              rw [← truncLe_trans hi hj1 w]
              exact WExt.trans (truncLe_mono hi hwj1) hwi
            exact hcbK i' hiK wi hwiK s1 s2 hs
      intro col P_j fn1 fn2 hfaJ hlk1'' hlk2''
      dsimp only [vfs1', vfs2'] at hlk1'' hlk2'' ⊢
      rw [replaceDynRecExtendFields_comp uvs1'' uvs1 vfs1] at hlk1'' ⊢
      rw [replaceDynRecExtendFields_comp uvs2'' uvs2 vfs2] at hlk2'' ⊢
      exact hself j' hj wj hwj id1'' id2'' comb1 comb2 hid'' hCombDist hCombKeys hCombSh hCombUvs
        col P_j fn1 fn2 hfaJ hlk1'' hlk2''

def SemSubCtx (Δ : Adts) (R : Refines) (ΓK ΓR : List (List ColKey)) (t u : Ty) : Prop :=
  ∀ {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {v1 v2 : DynExpr},
    EnvApart ΓK ΓR ρK ρR →
    (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
    (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
    interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 →
    interpSlice Δ R k ρT ρK ρR γ1 α1 u w v1 v2

theorem SemSubCtx.refl {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)} {t : Ty} :
    SemSubCtx Δ R ΓK ΓR t t := by
  intro k ρT ρK ρR γ1 α1 w v1 v2 _ _ _ hv
  exact hv

theorem SemSubCtx.trans {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)} {t u s : Ty}
    (h1 : SemSubCtx Δ R ΓK ΓR t u) (h2 : SemSubCtx Δ R ΓK ΓR u s) :
    SemSubCtx Δ R ΓK ΓR t s := by
  intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
  exact h2 henv hT hR (h1 henv hT hR hv)

private theorem openRec_same_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} {es1 es2 : List (ColKey × Ty)}
    {tl : RowTail} {ord1 ord2 : Bool}
    (hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true)
    (hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true)
    (hpres : ∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true)
    (hinv : ∀ (ck : ColKey) (t2 : Ty), lookupColKey es2 ck = some t2 →
      ∃ t1, lookupColKey es1 ck = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2 ∧ SemSubCtx Δ R ΓK ΓR t2 t1) :
    ∀ (k : Nat) {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {v1 v2 : DynExpr},
      EnvApart ΓK ΓR ρK ρR →
      (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
      (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
      (interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es1 tl ord1)) w v1 v2 ↔
       interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es2 tl ord2)) w v1 v2)
  | k, ρT, ρK, ρR, γ1, α1, w, v1, v2, henv, hT, hR => by
    have hLookupSyn : ∀ col,
        (∃ t1 t2, lookupKeyFieldSyntax ρK es1 col = some t1 ∧
          lookupKeyFieldSyntax ρK es2 col = some t2 ∧
          SemSubCtx Δ R ΓK ΓR t1 t2 ∧ SemSubCtx Δ R ΓK ΓR t2 t1) ∨
        (lookupKeyFieldSyntax ρK es1 col = none ∧ lookupKeyFieldSyntax ρK es2 col = none) := by
      intro col
      cases h2 : lookupKeyFieldSyntax ρK es2 col with
      | some t2 =>
        obtain ⟨ck2, hck2, hlk2⟩ := henv.lookupSyntax_to_colKey hpw2 h2
        obtain ⟨t1, hlk1, hs12, hs21⟩ := hinv ck2 t2 hlk2
        have h1 := hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlk1
        exact Or.inl ⟨t1, t2, h1, rfl, hs12, hs21⟩
      | none =>
        cases h1 : lookupKeyFieldSyntax ρK es1 col with
        | none => exact Or.inr ⟨rfl, rfl⟩
        | some t1 =>
          obtain ⟨ck1, hck1, hlk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
          have his2 := hpres (ck1, t1) (lookupColKey_mem hlk1)
          cases hlk2 : lookupColKey es2 ck1 with
          | none => simp [hlk2] at his2
          | some t2 =>
            have h2' := hck1 ▸ henv.lookupColKey_to_syntax hpw2 hlk2
            rw [h2] at h2'; cases h2'
    dsimp only [interpSlice, interpFam]
    refine rawInterp_openRec_congr ?_ ?_ ?_
    · intro m hm wm _ col
      have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj hm)
      have hRm : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m rs :=
        fun rs hrs =>
          let hrs_wf := hR rs hrs
          ⟨hrs_wf.1, hrs_wf.2.1,
            fun p hp j hj => hrs_wf.2.2.1 p hp j (Nat.le_trans hj hm),
            fun Rt hrt j hj => hrs_wf.2.2.2 Rt hrt j (Nat.le_trans hj hm)⟩
      unfold openRecFieldAt
      rcases hLookupSyn col with ⟨t1, t2, h1, h2, hs12, hs21⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        dsimp only [Option.map, RawOptFamEqUpTo]
        intro _ _ _ u1 u2
        exact ⟨hs12 henv hTm hRm, hs21 henv hTm hRm⟩
      · rw [h1, h2]
        dsimp only
        cases tl with
        | closed | slush _ => trivial
        | rvar r =>
          dsimp only
          cases (ρR.map SemSchema.toRaw)[r]? with
          | none => trivial
          | some rs =>
            dsimp only
            cases lookupRawKey rs.entries col with
            | none => trivial
            | some _ => dsimp only [Option.map, RawOptFamEqUpTo]; intro _ _ _ _ _; exact Iff.rfl
    · intro defs1 _ col
      have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
      have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
          fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
      unfold openRecCanBeMeth
      rcases hLookupSyn col with ⟨t1, t2, h1, h2, hs12, hs21⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact ⟨fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0, hs12 henv hT0 hR0 h⟩,
               fun ⟨w0, ar, d1, d2, hd0, h⟩ => ⟨w0, ar, d1, d2, hd0, hs21 henv hT0 hR0 h⟩⟩
      · rw [h1, h2]
    · intro i' hilt wi _ s1 s2
      have hile : i' ≤ k := Nat.le_of_lt hilt
      have hTi : ∀ F ∈ ρT, BoundedByTopUpTo Δ R i' F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj hile)
      have hRi : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R i' rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj hile),
          fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj hile)⟩
      exact openRec_same_semSub hpw1 hpw2 hpres hinv i' henv hTi hRi
termination_by k => k

private theorem openRec_closed_inv_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} {es1 es2 : List (ColKey × Ty)}
    {tl1 : RowTail} {ord1 ord2 : Bool}
    (hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true)
    (hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true)
    (hinv : ∀ (ck : ColKey) (t2 : Ty), lookupColKey es2 ck = some t2 →
      ∃ t1, lookupColKey es1 ck = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2 ∧ SemSubCtx Δ R ΓK ΓR t2 t1) :
    ∀ (k : Nat) {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {v1 v2 : DynExpr},
      EnvApart ΓK ΓR ρK ρR →
      (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
      (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es1 tl1 ord1)) w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es2 .closed ord2)) w v1 v2
  | k, ρT, ρK, ρR, γ1, α1, w, v1, v2, henv, hT, hR, h => by
    have hSubSyn : ∀ col t2, lookupKeyFieldSyntax ρK es2 col = some t2 →
        ∃ t1, lookupKeyFieldSyntax ρK es1 col = some t1 ∧
          SemSubCtx Δ R ΓK ΓR t1 t2 ∧ SemSubCtx Δ R ΓK ΓR t2 t1 := by
      intro col t2 h2
      obtain ⟨ck2, hck2, hlk2⟩ := henv.lookupSyntax_to_colKey hpw2 h2
      obtain ⟨t1, hlk1, hs12, hs21⟩ := hinv ck2 t2 hlk2
      exact ⟨t1, hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlk1, hs12, hs21⟩
    dsimp only [interpSlice, interpFam] at h ⊢
    rw [rawInterp_openRec_iff] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata1, hself1⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
    · intro col P2 hfa2
      unfold openRecFieldAt at hfa2
      cases h2 : lookupKeyFieldSyntax ρK es2 col with
      | none => rw [h2] at hfa2; cases hfa2
      | some t2 =>
        rw [h2] at hfa2
        rcases Option.some.inj hfa2 with rfl
        obtain ⟨t1, h1, hs12, _⟩ := hSubSyn col t2 h2
        have hfa1 : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es1 tl1 k w col =
            some (interpSlice Δ R k ρT ρK ρR γ1 α1 t1 w) := by
          unfold openRecFieldAt; rw [h1]; rfl
        obtain ⟨fv1, fv2, hlk1, hlk2, hdisj⟩ := hdata1 col _ hfa1
        refine ⟨fv1, fv2, hlk1, hlk2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, ht1⟩ | ⟨ar, b1, b2, he1, he2, hcm1⟩
        · exact Or.inl ⟨hm1, hm2, hs12 henv hT hR ht1⟩
        · refine Or.inr ⟨ar, b1, b2, he1, he2, ?_⟩
          unfold openRecCanBeMeth at hcm1 ⊢
          rw [h1] at hcm1; rw [h2]
          rcases hcm1 with ⟨w0, ar0, d1, d2, hd0, hw0⟩
          have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
            fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
          have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
            fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
              fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
              fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
          exact ⟨w0, ar0, d1, d2, hd0, hs12 henv hT0 hR0 hw0⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj id1' id2' uvs1 uvs2 hid' hdistU hkeysU hshU huvs2 col P2 fn1 fn2 hfa2J hlk1' hlk2'
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
          fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 hj1)
        have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
          fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
            fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 hj1),
            fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 hj1)⟩
        have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
          fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 (Nat.zero_le _))
        have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
          fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
            fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 (Nat.zero_le _)),
            fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 (Nat.zero_le _))⟩
        unfold openRecFieldAt at hfa2J
        cases h2col : lookupKeyFieldSyntax ρK es2 col with
        | none => rw [h2col] at hfa2J; cases hfa2J
        | some t2col =>
          rw [h2col] at hfa2J
          rcases Option.some.inj hfa2J with rfl
          obtain ⟨t1col, h1col, hs12col, _⟩ := hSubSyn col t2col h2col
          have hfa1J : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es1 tl1 j' wj col =
              some (interpSlice Δ R j' ρT ρK ρR γ1 α1 t1col wj) := by
            unfold openRecFieldAt; rw [h1col]; rfl
          refine hs12col henv hTj hRj
            (hself1 j' hj wj hwj id1' id2' uvs1 uvs2 hid' hdistU hkeysU hshU ?_ col _ fn1 fn2 hfa1J hlk1' hlk2')
          intro uIdx hu1 hu2
          obtain ⟨Pu2, hfaU2, hdisjU⟩ := huvs2 uIdx hu1 hu2
          unfold openRecFieldAt at hfaU2
          cases h2u : lookupKeyFieldSyntax ρK es2 uvs1[uIdx].1 with
          | none => rw [h2u] at hfaU2; cases hfaU2
          | some t2u =>
            rw [h2u] at hfaU2
            rcases Option.some.inj hfaU2 with rfl
            obtain ⟨t1u, h1u, _, hs21u⟩ := hSubSyn uvs1[uIdx].1 t2u h2u
            have hfaU1 : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es1 tl1 j' wj uvs1[uIdx].1 =
                some (interpSlice Δ R j' ρT ρK ρR γ1 α1 t1u wj) := by
              unfold openRecFieldAt; rw [h1u]; rfl
            refine ⟨_, hfaU1, ?_⟩
            rcases hdisjU with ⟨hm1, hm2, ht2u⟩ | ⟨ar, ub1, ub2, he1, he2, hcm2, hcb2⟩
            · exact Or.inl ⟨hm1, hm2, hs21u henv hTj hRj ht2u⟩
            · refine Or.inr ⟨ar, ub1, ub2, he1, he2, ?_, ?_⟩
              · unfold openRecCanBeMeth at hcm2 ⊢
                rw [h2u] at hcm2; rw [h1u]
                rcases hcm2 with ⟨w0, ar0, d1, d2, hd0, hw0⟩
                exact ⟨w0, ar0, d1, d2, hd0, hs21u henv hT0 hR0 hw0⟩
              · intro i' hi wi hwi s1 s2 hs1 P1ui hfa1I
                unfold openRecFieldAt at hfa1I
                rw [h1u] at hfa1I
                rcases Option.some.inj hfa1I with rfl
                have hTi : ∀ F ∈ ρT, BoundedByTopUpTo Δ R i' F :=
                  fun F hF j hj0 => hTj F hF j (Nat.le_trans hj0 hi)
                have hRi : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R i' rs :=
                  fun rs hrs => ⟨(hRj rs hrs).1, (hRj rs hrs).2.1,
                    fun p hp j hj0 => (hRj rs hrs).2.2.1 p hp j (Nat.le_trans hj0 hi),
                    fun Rt hrt j hj0 => (hRj rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 hi)⟩
                have hilt : i' < k' + 1 := Nat.lt_of_le_of_lt hi (Nat.lt_succ_of_le hj)
                have hs2 := openRec_closed_inv_semSub (ord2 := ord2) hpw1 hpw2 hinv i' henv hTi hRi hs1
                have hfa2I : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es2 .closed i' wi uvs1[uIdx].1 =
                    some (interpSlice Δ R i' ρT ρK ρR γ1 α1 t2u wi) := by
                  unfold openRecFieldAt; rw [h2u]; rfl
                exact hs21u henv hTi hRi (hcb2 i' hi wi hwi s1 s2 hs2 _ hfa2I)
termination_by k => k

private theorem allNonMethKeyFields_lookup {es : List (ColKey × Ty)} {ck : ColKey} {t : Ty}
    (hall : allNonMethKeyFields es = true) (hlk : lookupColKey es ck = some t) :
    nonMethFieldTy t = true := by
  have hmem := lookupColKey_mem hlk
  clear hlk
  induction es with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [allNonMethKeyFields, Bool.and_eq_true] at hall
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact hall.1
    · exact ih hall.2 hrest

private theorem allNonMethFields_lookup {fs : List (PString × Ty)} {k : PString} {t : Ty}
    (hall : allNonMethFields fs = true) (hlk : lookupField fs k = some t) :
    nonMethFieldTy t = true := by
  induction fs with
  | nil => cases hlk
  | cons hd rest ih =>
    rcases hd with ⟨nm, t0⟩
    simp only [allNonMethFields, Bool.and_eq_true] at hall
    dsimp only [lookupField] at hlk
    by_cases heq : (nm == k) = true
    · simp [heq] at hlk; subst hlk; exact hall.1
    · simp [heq] at hlk; exact ih hall.2 hlk

private theorem openRec_closed_cov_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} {es1 es2 : List (ColKey × Ty)}
    {tl1 : RowTail} {ord1 ord2 : Bool}
    (hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true)
    (hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true)
    (hanm2 : allNonMethKeyFields es2 = true)
    (hcov : ∀ (ck : ColKey) (t2 : Ty), lookupColKey es2 ck = some t2 →
      ∃ t1, lookupColKey es1 ck = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {v1 v2 : DynExpr}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (h : interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es1 tl1 ord1)) w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es2 .closed ord2)) w v1 v2 := by
  have hSubSyn : ∀ col t2, lookupKeyFieldSyntax ρK es2 col = some t2 →
      nonMethFieldTy t2 = true ∧
      ∃ t1, lookupKeyFieldSyntax ρK es1 col = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2 := by
    intro col t2 h2
    obtain ⟨ck2, hck2, hlk2⟩ := henv.lookupSyntax_to_colKey hpw2 h2
    obtain ⟨t1, hlk1, hs12⟩ := hcov ck2 t2 hlk2
    exact ⟨allNonMethKeyFields_lookup hanm2 hlk2,
      t1, hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlk1, hs12⟩
  have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
    fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
  have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
    fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
      fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
      fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
  dsimp only [interpSlice, interpFam] at h ⊢
  rw [rawInterp_openRec_iff] at h ⊢
  rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata1, _⟩
  have hDataOnly : ∀ col t2, lookupKeyFieldSyntax ρK es2 col = some t2 →
      ∃ fv1 fv2,
        lookupDynFieldExpr vfs1 col = some fv1 ∧
        lookupDynFieldExpr vfs2 col = some fv2 ∧
        isDynMethVal fv1 = false ∧ isDynMethVal fv2 = false ∧
        interpSlice Δ R k ρT ρK ρR γ1 α1 t2 w fv1 fv2 := by
    intro col t2 h2
    obtain ⟨hnm2, t1, h1, hs12⟩ := hSubSyn col t2 h2
    have hfa1 : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es1 tl1 k w col =
        some (interpSlice Δ R k ρT ρK ρR γ1 α1 t1 w) := by
      unfold openRecFieldAt; rw [h1]; rfl
    obtain ⟨fv1, fv2, hlk1, hlk2, hdisj⟩ := hdata1 col _ hfa1
    rcases hdisj with ⟨hm1, hm2, ht1⟩ | ⟨_, _, _, _, _, hcm1⟩
    · exact ⟨fv1, fv2, hlk1, hlk2, hm1, hm2, hs12 henv hT hR ht1⟩
    · unfold openRecCanBeMeth at hcm1
      rw [h1] at hcm1
      rcases hcm1 with ⟨w0, ar0, d1, d2, _, hw0⟩
      exact False.elim (nonMethFieldTy_not_lam0 t2 hnm2 (hs12 henv hT0 hR0 hw0))
  refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
  · intro col P2 hfa2
    unfold openRecFieldAt at hfa2
    cases h2 : lookupKeyFieldSyntax ρK es2 col with
    | none => rw [h2] at hfa2; cases hfa2
    | some t2 =>
      rw [h2] at hfa2
      rcases Option.some.inj hfa2 with rfl
      obtain ⟨fv1, fv2, hlk1, hlk2, hm1, hm2, ht2⟩ := hDataOnly col t2 h2
      exact ⟨fv1, fv2, hlk1, hlk2, Or.inl ⟨hm1, hm2, ht2⟩⟩
  · cases k with
    | zero => trivial
    | succ k' =>
      intro j' _ wj _ _ _ uvs1 uvs2 _ hdistU hkeysU _ huvs2 col P2 fn1 _ hfa2J hlk1' _
      unfold openRecFieldAt at hfa2J
      cases h2col : lookupKeyFieldSyntax ρK es2 col with
      | none => rw [h2col] at hfa2J; cases hfa2J
      | some t2col =>
        obtain ⟨fv1, _, hlkV1, _, hmV1, _, _⟩ := hDataOnly col t2col h2col
        rw [lookupDynFieldExpr_replace uvs1 vfs1 col hdist, hlkV1] at hlk1'
        cases hu1 : lookupDynFieldExpr uvs1 col with
        | none =>
          rw [hu1] at hlk1'
          rcases Option.some.inj hlk1' with rfl
          cases hmV1
        | some uv1 =>
          rw [hu1] at hlk1'
          rcases Option.some.inj hlk1' with rfl
          obtain ⟨uIdx, huIdx1, huEq⟩ := lookupDynFieldExpr_to_idx hu1
          have huIdx2 : uIdx < uvs2.length := by
            have := congrArg List.length hkeysU
            simp at this; omega
          obtain ⟨Pu2, hfaU2, hdisjU⟩ := huvs2 uIdx huIdx1 huIdx2
          have huFst : uvs1[uIdx].1 = col := congrArg Prod.fst huEq
          have huSnd : uvs1[uIdx].2 = .methVal fn1 := congrArg Prod.snd huEq
          rcases hdisjU with ⟨hmU1, _, _⟩ | ⟨_, _, _, _, _, hcm2, _⟩
          · rw [huSnd] at hmU1; cases hmU1
          · unfold openRecCanBeMeth at hcm2
            rw [huFst, h2col] at hcm2
            rcases hcm2 with ⟨w0, ar0, d1, d2, _, hw0⟩
            exact False.elim (nonMethFieldTy_not_lam0 t2col (hSubSyn col t2col h2col).1 hw0)

private theorem mu_fold_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} {recTy muBody : Ty}
    (hnmRec : noSurfaceMeth recTy = true)
    (hmuWf : WfSubTy Δ ΓK ΓR (.mu muBody) = true)
    (hunfSub : SemSubCtx Δ R ΓK ΓR recTy (substTy0 (.mu muBody) muBody)) :
    SemSubCtx Δ R ΓK ΓR recTy (.mu muBody) := by
  intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hrec
  have htop : topSlice Δ R k w v1 v2 := noSurfaceMeth_semTop hnmRec hT hrec
  have hunf := hunfSub henv hT hR hrec
  simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hmuWf
  have hbody := (interpSlice_substTy0_iff (u := .mu muBody) (t := muBody) hmuWf.2.1.2 hmuWf.2.2.1).mp hunf
  dsimp only [interpSlice, interpFam] at hbody ⊢
  exact rawInterp_mu_unfold_iff.mpr ⟨htop, hbody⟩

private theorem topSlice_not_methVal {Δ : Adts} {R : Refines} {k : Nat}
    {w : World k} {v1 v2 : DynExpr}
    (h : topSlice Δ R k w v1 v2) :
    isDynMethVal v1 = false ∧ isDynMethVal v2 = false := by
  unfold topSlice at h
  conv at h => rw [rawInterp.eq_def]
  exact ⟨h.2.1, h.2.2.1⟩

private theorem extractLitFields_no_kvar :
    ∀ {es : List (ColKey × Ty)} {kv : Nat} {t : Ty},
      (extractLitFields? es).isSome = true → (.kvar kv, t) ∈ es → False
  | [], _, _, _, hm => nomatch hm
  | (.kvar _, _) :: _, _, _, hex, _ => by simp [extractLitFields?] at hex
  | (.lit _, _) :: rest, _, _, hex, hm => by
    have hex' : (extractLitFields? rest).isSome = true := by
      simp only [extractLitFields?] at hex
      cases h : extractLitFields? rest <;> simp [h] at hex ⊢
    rcases List.mem_cons.mp hm with hc | hrest
    · cases hc
    · exact extractLitFields_no_kvar hex' hrest

private theorem record_to_openRec_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)}
    (hexFull : (extractLitFields? esFull).isSome = true)
    (hpwFull : pairwiseKeyApart ΓK (esFull.map Prod.fst) = true)
    (hnmFull : noSurfaceMethKeyFields esFull = true)
    (hlko : ∀ (col : PString) (t2 : Ty), lookupColKey esFull (.lit col) = some t2 →
      ∃ t1, lookupField fs1 col = some t1 ∧
        (SemSubCtx Δ R ΓK ΓR t1 t2 ∨
         ∃ selfTy fnTy,
           isCallableMethFnTy fnTy = true ∧
           SemSubCtx Δ R ΓK ΓR t1 (.meth selfTy fnTy) ∧
           SemSubCtx Δ R ΓK ΓR fnTy t2 ∧
           SemSubCtx Δ R ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy)) :
    ∀ (k : Nat) {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
      {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k} {v1 v2 : DynExpr},
      EnvApart ΓK ΓR ρK ρR →
      (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
      (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (.record fs1) w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk esFull .closed false)) w v1 v2
  | k, ρT, ρK, ρR, γ1, α1, w, v1, v2, henv, hT, hR, hrec => by
    have hSynFull : ∀ col t2, lookupKeyFieldSyntax ρK esFull col = some t2 →
        noSurfaceMeth t2 = true ∧
        ∃ t1, lookupField fs1 col = some t1 ∧
          (SemSubCtx Δ R ΓK ΓR t1 t2 ∨
           ∃ selfTy fnTy,
             isCallableMethFnTy fnTy = true ∧
             SemSubCtx Δ R ΓK ΓR t1 (.meth selfTy fnTy) ∧
             SemSubCtx Δ R ΓK ΓR fnTy t2 ∧
             SemSubCtx Δ R ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy) := by
      intro col t2 hsyn
      obtain ⟨ck, hck, hlkCk⟩ := henv.lookupSyntax_to_colKey hpwFull hsyn
      have hnm2 : noSurfaceMeth t2 = true := by
        have hmem := lookupColKey_mem hlkCk
        clear hlko hsyn hexFull hpwFull hlkCk
        induction esFull with
        | nil => cases hmem
        | cons hd rest ih =>
          simp only [noSurfaceMethKeyFields, Bool.and_eq_true] at hnmFull
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hnmFull.1
          · exact ih hnmFull.2 hrest
      have hlit : ck = .lit col := by
        cases ck with
        | lit s => exact congrArg ColKey.lit hck
        | kvar kv => exact False.elim (extractLitFields_no_kvar hexFull (lookupColKey_mem hlkCk))
      subst hlit
      exact ⟨hnm2, hlko col t2 hlkCk⟩
    have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
      fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
    have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
      fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
        fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
        fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
    have hrecOrig := hrec
    dsimp only [interpSlice, interpFam] at hrec ⊢
    rw [rawInterp_record] at hrec
    rw [rawInterp_openRec_iff]
    rcases hrec with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdist, hkeys, htopF, hfields1⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdist, hkeys, htopF, ?_, ?_⟩
    · intro col P2 hfa2
      unfold openRecFieldAt at hfa2
      cases h2 : lookupKeyFieldSyntax ρK esFull col with
      | none => rw [h2] at hfa2; cases hfa2
      | some t2 =>
        rw [h2] at hfa2
        rcases Option.some.inj hfa2 with rfl
        obtain ⟨hnm2, t1, hlk1, hdisjSub⟩ := hSynFull col t2 h2
        obtain ⟨fv1, fv2, hfv1, hfv2, ht1⟩ := hfields1 col t1 hlk1
        refine ⟨fv1, fv2, hfv1, hfv2, ?_⟩
        rcases hdisjSub with hs12 | ⟨selfTy, fnTy, hcall, hsMeth, hsFn, _⟩
        · have ht2 : interpSlice Δ R k ρT ρK ρR γ1 α1 t2 w fv1 fv2 := hs12 henv hT hR ht1
          obtain ⟨hm1, hm2⟩ := topSlice_not_methVal (noSurfaceMeth_semTop hnm2 hT ht2)
          exact Or.inl ⟨hm1, hm2, ht2⟩
        · have hmW := hsMeth henv hT hR ht1
          dsimp only [interpSlice, interpFam] at hmW
          rw [rawInterp_meth] at hmW
          rcases hmW.2.1 with ⟨ar, b1, b2, he1, he2⟩
          refine Or.inr ⟨ar, b1, b2, he1, he2, ?_⟩
          unfold openRecCanBeMeth
          rw [h2]
          let w0 : World 0 := truncLe (Nat.zero_le k) w
          have hinh : interpSlice Δ R 0 ρT ρK ρR γ1 α1 fnTy w0 (.lam 0 (.lit .nothing)) (.lam 0 (.lit .nothing)) :=
            callableMethFnTy_inhabit0 hcall
          exact ⟨w0, 0, .lit .nothing, .lit .nothing,
            congrArg BaseWorld.defs1 (wBase_truncLe (Nat.zero_le k) w), hsFn henv hT0 hR0 hinh⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj id1' id2' uvs1 uvs2 hid' hdistU hkeysU hshU huvs col Pj fn1 fn2 hfaJ hlk1' hlk2'
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
          fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 hj1)
        have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
          fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
            fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 hj1),
            fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 hj1)⟩
        have hwj1 : WExt j' (truncLe hj1 w) wj := by
          rwa [truncLe_succ_right hj w]
        have hrecWj : interpSlice Δ R j' ρT ρK ρR γ1 α1 (.record fs1) wj
            (.record (some id1) vfs1) (.record (some id2) vfs2) :=
          (interpFam Δ R ρT ρK ρR γ1 α1 (.record fs1)).mono hwj1
            ((interpFam Δ R ρT ρK ρR γ1 α1 (.record fs1)).antiLe hj1 hrecOrig)
        have hbaseWj : interpSlice Δ R j' ρT ρK ρR γ1 α1 (.openRec (.mk esFull .closed false)) wj
            (.record (some id1) vfs1) (.record (some id2) vfs2) :=
          record_to_openRec_semSub hexFull hpwFull hnmFull hlko j' henv hTj hRj hrecWj
        have hupdWj : OpenRecUpdateValid Δ R j' ρT ρK ρR γ1 α1 esFull .closed false wj uvs1 uvs2 := by
          refine ⟨hdistU, hkeysU, hshU, fun uIdx hu1 hu2 => ?_⟩
          obtain ⟨Pu, hfaU, hdisjU⟩ := huvs uIdx hu1 hu2
          rw [openRecFieldAt_eq_semFamAt] at hfaU
          rcases Option.map_eq_some_iff.mp hfaU with ⟨Rf, hfaSem, rfl⟩
          refine ⟨Rf, hfaSem, ?_⟩
          rcases hdisjU with hdat | ⟨ar, ub1, ub2, he1, he2, hcm, hcb⟩
          · exact Or.inl hdat
          · refine Or.inr ⟨ar, ub1, ub2, he1, he2, hcm, ?_⟩
            intro i' hi wi hwi s1 s2 hs
            exact hcb i' (Nat.le_of_lt hi) wi hwi s1 s2 hs (Rf.rel i' wi)
              (by rw [openRecFieldAt_eq_semFamAt, hfaSem]; rfl)
        obtain ⟨_, _, vfs1_0, vfs2_0, heqV1, heqV2, _, _, hRecJ'⟩ :=
          openRec_recExtend_preserves hnmFull hTj hRj hbaseWj hid' hupdWj
        injection heqV1 with _ hvfs1Eq
        injection heqV2 with _ hvfs2Eq
        subst hvfs1Eq; subst hvfs2Eq
        have hfaJOrig := hfaJ
        unfold openRecFieldAt at hfaJ
        cases h2col : lookupKeyFieldSyntax ρK esFull col with
        | none => rw [h2col] at hfaJ; cases hfaJ
        | some t2col =>
          rw [h2col] at hfaJ
          rcases Option.some.inj hfaJ with rfl
          obtain ⟨hnm2col, t1col, hlk1col, hdisjCol⟩ := hSynFull col t2col h2col
          obtain ⟨fv1, fv2, hfv1, hfv2, ht1col⟩ := hfields1 col t1col hlk1col
          rw [lookupDynFieldExpr_replace uvs1 vfs1 col hdist, hfv1] at hlk1'
          rw [lookupDynFieldExpr_replace uvs2 vfs2 col (hkeys ▸ hdist), hfv2] at hlk2'
          have hisU := lookupDynFieldExpr_isSome_eq_of_same_keys col hkeysU
          cases hu1 : lookupDynFieldExpr uvs1 col <;> cases hu2 : lookupDynFieldExpr uvs2 col
          · rw [hu1] at hlk1'; rw [hu2] at hlk2'
            rcases Option.some.inj hlk1' with rfl
            rcases Option.some.inj hlk2' with rfl
            rcases hdisjCol with hs12 | ⟨selfTy, fnTy, _, hsMeth, hsFn, hsSelf⟩
            · have ht2W := hs12 henv hT hR ht1col
              obtain ⟨hm1, _⟩ := topSlice_not_methVal (noSurfaceMeth_semTop hnm2col hT ht2W)
              cases hm1
            · have hmW := hsMeth henv hT hR ht1col
              dsimp only [interpSlice, interpFam] at hmW
              rw [rawInterp_meth] at hmW
              rcases hmW with ⟨_, ⟨ar, b1, b2, he1, he2⟩, hbodyM⟩
              injection he1 with hfn1Eq
              injection he2 with hfn2Eq
              subst hfn1Eq; subst hfn2Eq
              have hSelfJ' := hsSelf henv hTj hRj hRecJ'
              have hFnJ' : interpSlice Δ R j' ρT ρK ρR γ1 α1 fnTy wj
                  (bindDynMethodSelf Δ (.record (some id1') (replaceDynRecExtendFields uvs1 vfs1)) (.lam ar b1))
                  (bindDynMethodSelf Δ (.record (some id2') (replaceDynRecExtendFields uvs2 vfs2)) (.lam ar b2)) :=
                hbodyM ar b1 b2 rfl rfl j' hj wj hwj _ _ hSelfJ'
              exact hsFn henv hTj hRj hFnJ'
          · rw [hu1, hu2] at hisU; cases hisU
          · rw [hu1, hu2] at hisU; cases hisU
          · rename_i uv1 uv2
            rw [hu1] at hlk1'; rw [hu2] at hlk2'
            rcases Option.some.inj hlk1' with rfl
            rcases Option.some.inj hlk2' with rfl
            obtain ⟨uIdx, huIdx1, huIdx2, hcolU, huv1, huv2⟩ :=
              lookupDynFieldExpr_of_same_keys hkeysU hu1 hu2
            obtain ⟨Pu, _, hdisjU⟩ := huvs uIdx huIdx1 huIdx2
            rcases hdisjU with ⟨hmU1, _, _⟩ | ⟨ar, ub1, ub2, he1, he2, _, hcb⟩
            · rw [huv1] at hmU1; cases hmU1
            · rw [huv1] at he1; rw [huv2] at he2
              injection he1 with hfn1Eq
              injection he2 with hfn2Eq
              subst hfn1Eq; subst hfn2Eq
              have hwiRefl : WExt j' (truncLe (Nat.le_refl j') wj) wj := by
                rw [truncLe_refl]; exact WExt.refl j' wj
              rw [hcolU] at hcb
              exact hcb j' (Nat.le_refl j') wj hwiRefl _ _ hRecJ' _ hfaJOrig
termination_by k => k

private theorem scCov_getElem {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {xs ys : List Ty},
      SepTyList ΓK ΓR xs = true → WfExtraList Δ xs = true →
      SepTyList ΓK ΓR ys = true → WfExtraList Δ ys = true →
      scCov sc xs ys = true →
      xs.length = ys.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), SemSubCtx Δ R ΓK ΓR xs[i] ys[i]
  | [], [], _, _, _, _, _ => ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, _, _, _, h | [], _ :: _, _, _, _, _, h => by simp [scCov] at h
  | a :: as_, b :: bs, hsx, hex, hsy, hey, h => by
    simp [SepTyList] at hsx hsy
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hex hey
    simp [scCov] at h
    have ⟨hlen, hrest⟩ := scCov_getElem hsc hsx.2 (by simp [WfExtraList, hex.1.2, hex.2.2])
      hsy.2 (by simp [WfExtraList, hey.1.2, hey.2.2]) h.2
    refine ⟨congrArg (· + 1) hlen, fun i hx hy => ?_⟩
    cases i with
    | zero =>
      exact hsc a b (by simp [WfSubTy, WfExtraTy, hsx.1, hex.1.1, hex.2.1])
        (by simp [WfSubTy, WfExtraTy, hsy.1, hey.1.1, hey.2.1]) h.1
    | succ i0 =>
      exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem scContra_getElem {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {xs ys : List Ty},
      SepTyList ΓK ΓR xs = true → WfExtraList Δ xs = true →
      SepTyList ΓK ΓR ys = true → WfExtraList Δ ys = true →
      scContra sc xs ys = true →
      xs.length = ys.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), SemSubCtx Δ R ΓK ΓR ys[i] xs[i]
  | [], [], _, _, _, _, _ => ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, _, _, _, h | [], _ :: _, _, _, _, _, h => by simp [scContra] at h
  | a :: as_, b :: bs, hsx, hex, hsy, hey, h => by
    simp [SepTyList] at hsx hsy
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hex hey
    simp [scContra] at h
    have ⟨hlen, hrest⟩ := scContra_getElem hsc hsx.2 (by simp [WfExtraList, hex.1.2, hex.2.2])
      hsy.2 (by simp [WfExtraList, hey.1.2, hey.2.2]) h.2
    refine ⟨congrArg (· + 1) hlen, fun i hx hy => ?_⟩
    cases i with
    | zero =>
      exact hsc b a (by simp [WfSubTy, WfExtraTy, hsy.1, hey.1.1, hey.2.1])
        (by simp [WfSubTy, WfExtraTy, hsx.1, hex.1.1, hex.2.1]) h.1
    | succ i0 =>
      exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem scData_getElem {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {xs ys : List (Variance × Ty)},
      SepTyVars ΓK ΓR xs = true → WfExtraVars Δ xs = true →
      SepTyVars ΓK ΓR ys = true → WfExtraVars Δ ys = true →
      scData sc xs ys = true →
      xs.map Prod.fst = ys.map Prod.fst ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        match xs[i].1 with
        | .cov => SemSubCtx Δ R ΓK ΓR xs[i].2 ys[i].2
        | .contra => SemSubCtx Δ R ΓK ΓR ys[i].2 xs[i].2
        | .inv => SemSubCtx Δ R ΓK ΓR xs[i].2 ys[i].2 ∧ SemSubCtx Δ R ΓK ΓR ys[i].2 xs[i].2
        | .bivar => True
  | [], [], _, _, _, _, _ => ⟨rfl, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, _, _, _, h | [], _ :: _, _, _, _, _, h => by simp [scData] at h
  | (v1, t1) :: as1, (v2, t2) :: as2, hsx, hex, hsy, hey, h => by
    simp [SepTyVars] at hsx hsy
    simp only [WfExtraVars, wfDataAritiesVars, wfMuClosedVars, Bool.and_eq_true] at hex hey
    have ht1 : WfSubTy Δ ΓK ΓR t1 = true := by simp [WfSubTy, WfExtraTy, hsx.1, hex.1.1, hex.2.1]
    have ht2 : WfSubTy Δ ΓK ΓR t2 = true := by simp [WfSubTy, WfExtraTy, hsy.1, hey.1.1, hey.2.1]
    have hex1 : WfExtraVars Δ as1 = true := by simp [WfExtraVars, hex.1.2, hex.2.2]
    have hey2 : WfExtraVars Δ as2 = true := by simp [WfExtraVars, hey.1.2, hey.2.2]
    cases v1 <;> cases v2 <;> simp [scData] at h
    · obtain ⟨hfst, hrest⟩ := scData_getElem hsc hsx.2 hex1 hsy.2 hey2 h.2
      refine ⟨congrArg (Variance.cov :: ·) hfst, fun i hx hy => ?_⟩
      cases i with
      | zero => exact hsc t1 t2 ht1 ht2 h.1
      | succ i0 => exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
    · obtain ⟨hfst, hrest⟩ := scData_getElem hsc hsx.2 hex1 hsy.2 hey2 h.2
      refine ⟨congrArg (Variance.contra :: ·) hfst, fun i hx hy => ?_⟩
      cases i with
      | zero => exact hsc t2 t1 ht2 ht1 h.1
      | succ i0 => exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
    · obtain ⟨hfst, hrest⟩ := scData_getElem hsc hsx.2 hex1 hsy.2 hey2 h.2
      refine ⟨congrArg (Variance.inv :: ·) hfst, fun i hx hy => ?_⟩
      cases i with
      | zero => exact ⟨hsc t1 t2 ht1 ht2 h.1.1, hsc t2 t1 ht2 ht1 h.1.2⟩
      | succ i0 => exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
    · obtain ⟨hfst, hrest⟩ := scData_getElem hsc hsx.2 hex1 hsy.2 hey2 h
      refine ⟨congrArg (Variance.bivar :: ·) hfst, fun i hx hy => ?_⟩
      cases i with
      | zero => trivial
      | succ i0 => exact hrest i0 (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem scMuSelf_semSub {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {recTy selfTy : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hnmRec : noSurfaceMeth recTy = true)
    (hrec : WfSubTy Δ ΓK ΓR recTy = true)
    (hself : WfSubTy Δ ΓK ΓR selfTy = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {mus : List Ty},
      (∀ mb ∈ mus, WfSubTy Δ ΓK ΓR (.mu mb) = true) →
      scMuSelf sc recTy selfTy mus = true →
      SemSubCtx Δ R ΓK ΓR recTy selfTy
  | [], _, h => by simp [scMuSelf] at h
  | muBody :: rest, hmb_all, h => by
    simp [scMuSelf] at h
    rcases h with ⟨h1, h2⟩ | hrest
    · have hmuWf : WfSubTy Δ ΓK ΓR (.mu muBody) = true := hmb_all muBody List.mem_cons_self
      have hunfWf : WfSubTy Δ ΓK ΓR (substTy0 (.mu muBody) muBody) = true := wfSubTy_mu_unfold hwfK hmuWf
      have hsFold : SemSubCtx Δ R ΓK ΓR recTy (.mu muBody) :=
        mu_fold_semSub hnmRec hmuWf (hsc _ _ hrec hunfWf h2)
      have hsSelf : SemSubCtx Δ R ΓK ΓR (.mu muBody) selfTy := hsc _ _ hmuWf hself h1
      exact hsFold.trans hsSelf
    · exact scMuSelf_semSub hwfK hnmRec hrec hself hsc
        (fun mb hm => hmb_all mb (List.mem_cons_of_mem _ hm)) hrest

private theorem scMethEraseObj_semSub {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {esFull : List (ColKey × Ty)} {t1 t2 : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hesFull : WfSubSchema Δ ΓK ΓR (.mk esFull .closed false) = true)
    (ht1 : WfSubTy Δ ΓK ΓR t1 = true)
    (ht2 : WfSubTy Δ ΓK ΓR t2 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {cands : List (Ty × Ty)},
      (∀ c ∈ cands, WfSubTy Δ ΓK ΓR c.1 = true ∧ WfSubTy Δ ΓK ΓR c.2 = true ∧ isCallableMethFnTy c.2 = true) →
      scMethEraseObj sc esFull t1 t2 cands = true →
      ∃ selfTy fnTy,
        isCallableMethFnTy fnTy = true ∧
        SemSubCtx Δ R ΓK ΓR t1 (.meth selfTy fnTy) ∧
        SemSubCtx Δ R ΓK ΓR fnTy t2 ∧
        SemSubCtx Δ R ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy
  | [], _, h => by simp [scMethEraseObj] at h
  | (selfTy, fnTy) :: cs, hcands, h => by
    simp [scMethEraseObj] at h
    have hobjWf : WfSubTy Δ ΓK ΓR (.openRec (.mk esFull .closed false)) = true := hesFull
    rcases h with ⟨⟨hm, harr⟩, hself | hmu⟩ | hcs
    · obtain ⟨hsWf, hfnWf, hcall⟩ := hcands (selfTy, fnTy) List.mem_cons_self
      have hmWf : WfSubTy Δ ΓK ΓR (.meth selfTy fnTy) = true := by
        simp only [WfSubTy, WfExtraTy, Bool.and_eq_true] at hsWf hfnWf
        simp [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed,
          hsWf.1, hfnWf.1, hcall, hsWf.2.1, hsWf.2.2, hfnWf.2.1, hfnWf.2.2]
      exact ⟨selfTy, fnTy, hcall, hsc _ _ ht1 hmWf hm, hsc _ _ hfnWf ht2 harr, hsc _ _ hobjWf hsWf hself⟩
    · obtain ⟨hsWf, hfnWf, hcall⟩ := hcands (selfTy, fnTy) List.mem_cons_self
      have hmWf : WfSubTy Δ ΓK ΓR (.meth selfTy fnTy) = true := by
        simp only [WfSubTy, WfExtraTy, Bool.and_eq_true] at hsWf hfnWf
        simp [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed,
          hsWf.1, hfnWf.1, hcall, hsWf.2.1, hsWf.2.2, hfnWf.2.1, hfnWf.2.2]
      have hsMu : SemSubCtx Δ R ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy :=
        scMuSelf_semSub hwfK rfl hobjWf hsWf hsc
          (fun _ hmb => wfSubTy_extractMuBodies hsWf hmb) hmu
      exact ⟨selfTy, fnTy, hcall, hsc _ _ ht1 hmWf hm, hsc _ _ hfnWf ht2 harr, hsMu⟩
    · exact scMethEraseObj_semSub hwfK hesFull ht1 ht2 hsc
        (fun c hc => hcands c (List.mem_cons_of_mem _ hc)) hcs

private theorem scLitKeyObj_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)}
    (hwfK : WfKeyCtx ΓK = true)
    (hfs1 : WfSubTy Δ ΓK ΓR (.record fs1) = true)
    (hesFull : WfSubSchema Δ ΓK ΓR (.mk esFull .closed false) = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {rem : List (ColKey × Ty)} {col : PString} {t2 : Ty},
      SepKeyFields ΓK ΓR rem = true → WfExtraKeyFields Δ rem = true →
      scLitKeyObj sc fs1 esFull rem = true →
      lookupColKey rem (.lit col) = some t2 →
      ∃ t1, lookupField fs1 col = some t1 ∧
        (SemSubCtx Δ R ΓK ΓR t1 t2 ∨
         ∃ selfTy fnTy,
           isCallableMethFnTy fnTy = true ∧
           SemSubCtx Δ R ΓK ΓR t1 (.meth selfTy fnTy) ∧
           SemSubCtx Δ R ΓK ΓR fnTy t2 ∧
           SemSubCtx Δ R ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy)
  | [], _, _, _, _, _, hlk => by cases hlk
  | (.kvar _, _) :: _, _, _, _, _, h, _ => by simp [scLitKeyObj] at h
  | (.lit str2, t2_0) :: rest, col, t2, hsRem, hexRem, h, hlk => by
    simp [SepKeyFields] at hsRem
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at hexRem
    simp [scLitKeyObj] at h
    dsimp only [lookupColKey] at hlk
    by_cases heq : (ColKey.lit str2 == ColKey.lit col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      have hsc2 : str2 = col := by
        have := LawfulBEq.eq_of_beq heq; injection this
      subst hsc2; subst hlk
      cases hlk1 : lookupField fs1 str2 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        simp only [WfSubTy, SepTy, Bool.and_eq_true] at hfs1
        have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
          simp [WfSubTy, sepTy_of_lookupField hfs1.1 hlk1, wfExtra_lookupField hfs1.2 hlk1]
        have ht2Wf : WfSubTy Δ ΓK ΓR t2_0 = true := by
          simp [WfSubTy, WfExtraTy, hsRem.1, hexRem.1.1, hexRem.2.1]
        refine ⟨t1, rfl, ?_⟩
        rcases h.1 with hkeep | herase
        · exact Or.inl (hsc _ _ ht1Wf ht2Wf hkeep)
        · exact Or.inr (scMethEraseObj_semSub hwfK hesFull ht1Wf ht2Wf hsc
            (fun _ hm => wfSubTy_extractMethCandidates ht1Wf hm) herase)
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact scLitKeyObj_lookup hwfK hfs1 hesFull hsc hsRem.2
        (by simp [WfExtraKeyFields, hexRem.1.2, hexRem.2.2]) h.2 hlk

private theorem scKeyLookup_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hs1 : SepKeyFields ΓK ΓR es1 = true) (hex1 : WfExtraKeyFields Δ es1 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {es2 : List (ColKey × Ty)} {ck : ColKey} {t2 : Ty},
      SepKeyFields ΓK ΓR es2 = true → WfExtraKeyFields Δ es2 = true →
      scKeyLookup sc es1 es2 = true →
      lookupColKey es2 ck = some t2 →
      ∃ t1, lookupColKey es1 ck = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2
  | [], _, _, _, _, _, hlk => by cases hlk
  | (k2, t2_0) :: rest, ck, t2, hs2, hex2, h, hlk => by
    simp [SepKeyFields] at hs2
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at hex2
    simp [scKeyLookup] at h
    dsimp only [lookupColKey] at hlk
    by_cases heq : (k2 == ck) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      have hkEq := LawfulBEq.eq_of_beq heq
      subst hkEq; subst hlk
      cases hlk1 : lookupColKey es1 k2 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
          simp [WfSubTy, sepTy_of_lookupColKey hs1 hlk1, wfExtra_lookupColKey hex1 hlk1]
        have ht2Wf : WfSubTy Δ ΓK ΓR t2_0 = true := by
          simp [WfSubTy, WfExtraTy, hs2.1, hex2.1.1, hex2.2.1]
        exact ⟨t1, rfl, hsc _ _ ht1Wf ht2Wf h.1⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact scKeyLookup_lookup hs1 hex1 hsc hs2.2
        (by simp [WfExtraKeyFields, hex2.1.2, hex2.2.2]) h.2 hlk

private theorem scKeyLookupInv_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hs1 : SepKeyFields ΓK ΓR es1 = true) (hex1 : WfExtraKeyFields Δ es1 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {es2 : List (ColKey × Ty)} {ck : ColKey} {t2 : Ty},
      SepKeyFields ΓK ΓR es2 = true → WfExtraKeyFields Δ es2 = true →
      scKeyLookupInv sc es1 es2 = true →
      lookupColKey es2 ck = some t2 →
      ∃ t1, lookupColKey es1 ck = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2 ∧ SemSubCtx Δ R ΓK ΓR t2 t1
  | [], _, _, _, _, _, hlk => by cases hlk
  | (k2, t2_0) :: rest, ck, t2, hs2, hex2, h, hlk => by
    simp [SepKeyFields] at hs2
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at hex2
    simp [scKeyLookupInv] at h
    dsimp only [lookupColKey] at hlk
    by_cases heq : (k2 == ck) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      have hkEq := LawfulBEq.eq_of_beq heq
      subst hkEq; subst hlk
      cases hlk1 : lookupColKey es1 k2 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
          simp [WfSubTy, sepTy_of_lookupColKey hs1 hlk1, wfExtra_lookupColKey hex1 hlk1]
        have ht2Wf : WfSubTy Δ ΓK ΓR t2_0 = true := by
          simp [WfSubTy, WfExtraTy, hs2.1, hex2.1.1, hex2.2.1]
        exact ⟨t1, rfl, hsc _ _ ht1Wf ht2Wf h.1.1, hsc _ _ ht2Wf ht1Wf h.1.2⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact scKeyLookupInv_lookup hs1 hex1 hsc hs2.2
        (by simp [WfExtraKeyFields, hex2.1.2, hex2.2.2]) h.2 hlk

private theorem scRecFields_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {fs1 : List (PString × Ty)}
    (hs1 : SepTyFields ΓK ΓR fs1 = true) (hex1 : WfExtraFields Δ fs1 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {fs2 : List (PString × Ty)} {col : PString} {t2 : Ty},
      SepTyFields ΓK ΓR fs2 = true → WfExtraFields Δ fs2 = true →
      scRecFields sc fs1 fs2 = true →
      lookupField fs2 col = some t2 →
      ∃ t1, lookupField fs1 col = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2
  | [], _, _, _, _, _, hlk => by cases hlk
  | (k2, t2_0) :: rest, col, t2, hs2, hex2, h, hlk => by
    simp [SepTyFields] at hs2
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at hex2
    simp [scRecFields] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (k2 == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      have hkEq := LawfulBEq.eq_of_beq heq
      subst hkEq; subst hlk
      cases hlk1 : lookupField fs1 k2 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
          simp [WfSubTy, sepTy_of_lookupField hs1 hlk1, wfExtra_lookupField hex1 hlk1]
        have ht2Wf : WfSubTy Δ ΓK ΓR t2_0 = true := by
          simp [WfSubTy, WfExtraTy, hs2.1, hex2.1.1, hex2.2.1]
        exact ⟨t1, rfl, hsc _ _ ht1Wf ht2Wf h.1⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact scRecFields_lookup hs1 hex1 hsc hs2.2
        (by simp [WfExtraFields, hex2.1.2, hex2.2.2]) h.2 hlk

private theorem scOpenToRec_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hs1 : SepKeyFields ΓK ΓR es1 = true) (hex1 : WfExtraKeyFields Δ es1 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {fs2 : List (PString × Ty)} {col : PString} {t2 : Ty},
      SepTyFields ΓK ΓR fs2 = true → WfExtraFields Δ fs2 = true →
      scOpenToRec sc es1 fs2 = true →
      lookupField fs2 col = some t2 →
      ∃ t1, lookupColKey es1 (.lit col) = some t1 ∧ SemSubCtx Δ R ΓK ΓR t1 t2
  | [], _, _, _, _, _, hlk => by cases hlk
  | (k2, t2_0) :: rest, col, t2, hs2, hex2, h, hlk => by
    simp [SepTyFields] at hs2
    simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at hex2
    simp [scOpenToRec] at h
    dsimp only [lookupField] at hlk
    by_cases heq : (k2 == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
      have hkEq := LawfulBEq.eq_of_beq heq
      subst hkEq; subst hlk
      cases hlk1 : lookupColKey es1 (.lit k2) with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
          simp [WfSubTy, sepTy_of_lookupColKey hs1 hlk1, wfExtra_lookupColKey hex1 hlk1]
        have ht2Wf : WfSubTy Δ ΓK ΓR t2_0 = true := by
          simp [WfSubTy, WfExtraTy, hs2.1, hex2.1.1, hex2.2.1]
        exact ⟨t1, rfl, hsc _ _ ht1Wf ht2Wf h.1⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
      exact scOpenToRec_lookup hs1 hex1 hsc hs2.2
        (by simp [WfExtraFields, hex2.1.2, hex2.2.2]) h.2 hlk

private theorem scSlushDropped_lookup {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hs1 : SepKeyFields ΓK ΓR es1 = true) (hex1 : WfExtraKeyFields Δ es1 = true)
    (hu2 : WfSubTy Δ ΓK ΓR u2 = true)
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b) :
    ∀ {rem : List (ColKey × Ty)} {ck : ColKey} {t1 : Ty},
      scSlushDropped sc es1 es2 u2 rem = true →
      (ck, t1) ∈ rem →
      lookupColKey es2 ck = none →
      lookupColKey es1 ck = some t1 →
      SemSubCtx Δ R ΓK ΓR t1 u2
  | [], _, _, h, hm, _, _ => nomatch hm
  | (k1, t0) :: rest, ck, t1, h, hm, hnone2, hlk1 => by
    simp [scSlushDropped] at h
    rcases List.mem_cons.mp hm with heq | hrest
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [hnone2, hlk1] at h
      have ht1Wf : WfSubTy Δ ΓK ΓR t1 = true := by
        simp [WfSubTy, sepTy_of_lookupColKey hs1 hlk1, wfExtra_lookupColKey hex1 hlk1]
      exact hsc _ _ ht1Wf hu2 h.1
    · exact scSlushDropped_lookup hs1 hex1 hu2 hsc h.2 hrest hnone2 hlk1

private theorem wfExtraList_of_keyFields {Δ : Adts} :
    ∀ {es : List (ColKey × Ty)}, WfExtraKeyFields Δ es = true → WfExtraList Δ (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp only [WfExtraKeyFields, wfDataAritiesKeyFields, wfMuClosedKeyFields, Bool.and_eq_true] at h
    have hr := wfExtraList_of_keyFields (es := rest)
      (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨h.1.2, h.2.2⟩)
    simp only [WfExtraList, Bool.and_eq_true] at hr
    simp [WfExtraList, wfDataAritiesList, wfMuClosedList, h.1.1, h.2.1, hr.1, hr.2]

private theorem sepTyList_of_keyFields' {ΓK ΓR : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)}, SepKeyFields ΓK ΓR es = true → SepTyList ΓK ΓR (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp [SepKeyFields] at h
    simp [SepTyList, h.1, sepTyList_of_keyFields' h.2]

private theorem lookupSyntax_of_same_fst_cov {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {ρK : List PString} :
    ∀ {es1 es2 : List (ColKey × Ty)} {col : PString} {ft2 : Ty},
      es1.map Prod.fst = es2.map Prod.fst →
      (∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length),
        SemSubCtx Δ R ΓK ΓR es1[i].2 es2[i].2) →
      (lookupKeyFieldSyntax ρK es1 col).isSome = (lookupKeyFieldSyntax ρK es2 col).isSome ∧
      (lookupKeyFieldSyntax ρK es2 col = some ft2 →
        ∃ ft1, lookupKeyFieldSyntax ρK es1 col = some ft1 ∧ SemSubCtx Δ R ΓK ΓR ft1 ft2)
  | [], [], _, _, _, _ => ⟨rfl, fun h => by cases h⟩
  | _ :: _, [], _, _, h, _ | [], _ :: _, _, _, h, _ => by cases h
  | (ck1, t1) :: r1, (ck2, t2) :: r2, col, ft2, hfst, hsub => by
    injection hfst with hck hr
    subst hck
    dsimp only [lookupKeyFieldSyntax]
    by_cases heq : (evalColKey ρK ck1 == col) = true
    · simp only [heq, ↓reduceIte, Option.isSome_some, Option.some.injEq, true_and]
      intro hft; subst hft
      exact ⟨t1, rfl, hsub 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact lookupSyntax_of_same_fst_cov hr
        (fun i h1 h2 => hsub (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))

private theorem scSchema_row_semSub {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {s1 s2 : Schema}
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b)
    (hs1 : WfSubSchema Δ ΓK ΓR s1 = true)
    (hs2 : WfSubSchema Δ ΓK ΓR s2 = true)
    (h : scSchema sc s1 s2 = true) :
    SemSubCtx Δ R ΓK ΓR (.row s1) (.row s2) := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    cases s2 with
    | mk es2 tl2 ord2 =>
      intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hrow1
      simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        Bool.and_eq_true] at hs1 hs2
      have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := hs1.1.1.1.1.1
      have hkf1 : SepKeyFields ΓK ΓR es1 = true := hs1.1.1.1.2
      have hex1 : WfExtraKeyFields Δ es1 = true := by simp [WfExtraKeyFields, hs1.2.1.1, hs1.2.2.1]
      have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := hs2.1.1.1.1.1
      have hkf2 : SepKeyFields ΓK ΓR es2 = true := hs2.1.1.1.2
      have hex2 : WfExtraKeyFields Δ es2 = true := by simp [WfExtraKeyFields, hs2.2.1.1, hs2.2.2.1]
      dsimp only [interpSlice, interpFam] at hrow1 ⊢
      rw [rawInterp_row] at hrow1 ⊢
      rcases hrow1 with ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hexp1, htail1⟩
      refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_⟩
      cases ord2 with
      | true =>
        cases tl1 <;> cases tl2 <;> cases ord1 <;> simp [scSchema] at h
        have hfstEq : es1.map Prod.fst = es2.map Prod.fst := h.1
        have ⟨hlenSnd, hcovGet⟩ := scCov_getElem hsc
          (sepTyList_of_keyFields' hkf1) (wfExtraList_of_keyFields hex1)
          (sepTyList_of_keyFields' hkf2) (wfExtraList_of_keyFields hex2) h.2
        have hsubIdx : ∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length),
            SemSubCtx Δ R ΓK ΓR es1[i].2 es2[i].2 := by
          intro i h1 h2 k' ρT' ρK' ρR' γ1' α1' w' u1 u2 henv' hT' hR' hu
          have h1' : i < (es1.map Prod.snd).length := by rw [List.length_map]; exact h1
          have h2' : i < (es2.map Prod.snd).length := by rw [List.length_map]; exact h2
          have hu' : interpSlice Δ R k' ρT' ρK' ρR' γ1' α1' (es1.map Prod.snd)[i] w' u1 u2 := by
            simpa only [List.getElem_map] using hu
          simpa only [List.getElem_map] using hcovGet i h1' h2' henv' hT' hR' hu'
        refine ⟨fun col ft2 hlk2 => ?_, fun col fv1 hlkF => ?_⟩
        · obtain ⟨ft1, hlk1, hs12⟩ := (lookupSyntax_of_same_fst_cov (ρK := ρK) hfstEq hsubIdx).2 hlk2
          obtain ⟨fv1, fv2, hf1, hf2, hft1⟩ := hexp1 col ft1 hlk1
          exact ⟨fv1, fv2, hf1, hf2, hs12 henv hT hR hft1⟩
        · rw [← (lookupSyntax_of_same_fst_cov (ρK := ρK) (col := col) (ft2 := .top) hfstEq hsubIdx).1]
          exact htail1 col fv1 hlkF
      | false =>
        cases tl2 with
        | closed =>
          cases tl1 <;> simp [scSchema] at h
          refine ⟨fun col ft2 hlk2 => ?_, fun col fv1 hlkF => ?_⟩
          · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
            obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 h.1 hlkCk2
            obtain ⟨fv1, fv2, hf1, hf2, hft1⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
            exact ⟨fv1, fv2, hf1, hf2, hs12 henv hT hR hft1⟩
          · have his1 := htail1 col fv1 hlkF
            cases h1 : lookupKeyFieldSyntax ρK es1 col with
            | none => rw [h1] at his1; cases his1
            | some ft1 =>
              obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
              have hisCk2 := h.2 ck1 ft1 (lookupColKey_mem hlkCk1)
              cases hlkCk2 : lookupColKey es2 ck1 with
              | none => rw [hlkCk2] at hisCk2; cases hisCk2
              | some ft2 =>
                rw [← hck1, henv.lookupColKey_to_syntax hpw2 hlkCk2]; rfl
        | rvar r2 =>
          cases tl1 with
          | closed | slush _ => simp [scSchema] at h
          | rvar r1 =>
            simp [scSchema] at h
            obtain ⟨⟨hkl, hrEq⟩, hpres⟩ := h
            subst r1
            dsimp only at htail1 ⊢
            have hNoneIff : ∀ col, lookupKeyFieldSyntax ρK es1 col = none ↔
                lookupKeyFieldSyntax ρK es2 col = none := by
              intro col
              constructor
              · intro hn1
                cases h2 : lookupKeyFieldSyntax ρK es2 col with
                | none => rfl
                | some ft2 =>
                  obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 h2
                  obtain ⟨ft1, hlkCk1, _⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
                  have h1 := hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1
                  rw [hn1] at h1; cases h1
              · intro hn2
                cases h1 : lookupKeyFieldSyntax ρK es1 col with
                | none => rfl
                | some ft1 =>
                  obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
                  have hisCk2 := hpres ck1 ft1 (lookupColKey_mem hlkCk1)
                  cases hlkCk2 : lookupColKey es2 ck1 with
                  | none => rw [hlkCk2] at hisCk2; cases hisCk2
                  | some ft2 =>
                    have h2 := hck1 ▸ henv.lookupColKey_to_syntax hpw2 hlkCk2
                    rw [hn2] at h2; cases h2
            have hIsSomeEq : ∀ col, (lookupKeyFieldSyntax ρK es1 col).isSome =
                (lookupKeyFieldSyntax ρK es2 col).isSome := by
              intro col
              cases h1 : lookupKeyFieldSyntax ρK es1 col <;> cases h2 : lookupKeyFieldSyntax ρK es2 col
              · rfl
              · have := (hNoneIff col).mp h1; rw [h2] at this; cases this
              · have := (hNoneIff col).mpr h2; rw [h1] at this; cases this
              · rfl
            refine ⟨fun col ft2 hlk2 => ?_, ?_⟩
            · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
              obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
              obtain ⟨fv1, fv2, hf1, hf2, hft1⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
              exact ⟨fv1, fv2, hf1, hf2, hs12 henv hT hR hft1⟩
            · cases hrr : (ρR.map SemSchema.toRaw)[r2]? with
              | none =>
                rw [hrr] at htail1
                exact fun col fv1 hlkF => hIsSomeEq col ▸ htail1 col fv1 hlkF
              | some rs =>
                rw [hrr] at htail1
                dsimp only at htail1
                rcases htail1 with ⟨htail1_1, htail1_2⟩
                refine ⟨fun col rf hn2 hlkR => htail1_1 col rf ((hNoneIff col).mpr hn2) hlkR, ?_⟩
                cases hrtl : rs.tail with
                | closed =>
                  rw [hrtl] at htail1_2
                  dsimp only at htail1_2 ⊢
                  exact fun col fv1 hlkF => by rw [← hIsSomeEq col]; exact htail1_2 col fv1 hlkF
                | slush rSlush =>
                  rw [hrtl] at htail1_2
                  dsimp only at htail1_2 ⊢
                  exact fun col fv1 fv2 hn2 hnR hf1 hf2 =>
                    htail1_2 col fv1 fv2 ((hNoneIff col).mpr hn2) hnR hf1 hf2
        | slush u2 =>
          simp only [scSchema, Bool.and_eq_true] at h
          obtain ⟨⟨hkl, hd⟩, htl⟩ := h
          have hu2Wf : WfSubTy Δ ΓK ΓR u2 = true := by
            have hs2Tl := hs2.1.1.2
            have hd2Tl := hs2.2.1.2
            have hm2Tl := hs2.2.2.2
            simp only [SepRowTail, wfDataAritiesRowTail, wfMuClosedRowTail, Bool.and_eq_true] at hs2Tl hd2Tl hm2Tl
            simp [WfSubTy, WfExtraTy, hs2Tl.1, hd2Tl, hm2Tl]
          refine ⟨fun col ft2 hlk2 => ?_, fun col fv1 fv2 hn2 hf1 hf2 => ?_⟩
          · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
            obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
            obtain ⟨fv1', fv2', hf1', hf2', hft1⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
            exact ⟨fv1', fv2', hf1', hf2', hs12 henv hT hR hft1⟩
          · cases h1 : lookupKeyFieldSyntax ρK es1 col with
            | some ft1 =>
              obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
              have hnoneCk2 : lookupColKey es2 ck1 = none := by
                cases hc : lookupColKey es2 ck1 with
                | none => rfl
                | some ft2 =>
                  have := hck1 ▸ henv.lookupColKey_to_syntax hpw2 hc
                  rw [hn2] at this; cases this
              have hs12 : SemSubCtx Δ R ΓK ΓR ft1 u2 := scSlushDropped_lookup hkf1 hex1 hu2Wf hsc hd
                (lookupColKey_mem hlkCk1) hnoneCk2 hlkCk1
              obtain ⟨fv1', fv2', hf1', hf2', hft1⟩ := hexp1 col ft1 h1
              rw [hf1] at hf1'; rw [hf2] at hf2'
              rcases Option.some.inj hf1' with rfl
              rcases Option.some.inj hf2' with rfl
              exact hs12 henv hT hR hft1
            | none =>
              cases tl1 with
              | closed =>
                have his1 := htail1 col fv1 hf1
                rw [h1] at his1; cases his1
              | slush u1 =>
                have hu1Wf : WfSubTy Δ ΓK ΓR u1 = true := by
                  have hs1Tl := hs1.1.1.2
                  have hd1Tl := hs1.2.1.2
                  have hm1Tl := hs1.2.2.2
                  simp only [SepRowTail, wfDataAritiesRowTail, wfMuClosedRowTail, Bool.and_eq_true] at hs1Tl hd1Tl hm1Tl
                  simp [WfSubTy, WfExtraTy, hs1Tl.1, hd1Tl, hm1Tl]
                have hs12 : SemSubCtx Δ R ΓK ΓR u1 u2 := hsc u1 u2 hu1Wf hu2Wf htl
                exact hs12 henv hT hR (htail1 col fv1 fv2 h1 hf1 hf2)
              | rvar r1 =>
                have hsTop : SemSubCtx Δ R ΓK ΓR .top u2 := hsc .top u2 rfl hu2Wf htl
                obtain ⟨i, hi1, hi2, _, hfv1, hfv2⟩ := lookupDynFieldExpr_of_same_keys hkeys hf1 hf2
                have htopI : interpSlice Δ R k ρT ρK ρR γ1 α1 .top w fv1 fv2 := by
                  dsimp only [interpSlice, interpFam]
                  rw [rawInterp_top_env, ← hfv1, ← hfv2]
                  exact htopC i hi1 hi2
                exact hsTop henv hT hR htopI

private theorem scSchema_table_semSub {Δ : Adts} {R : Refines} {ΓK ΓR : List (List ColKey)}
    {sc : Ty → Ty → Bool} {s1 s2 : Schema}
    (hsc : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true → sc a b = true → SemSubCtx Δ R ΓK ΓR a b)
    (hs1 : WfSubSchema Δ ΓK ΓR s1 = true)
    (hs2 : WfSubSchema Δ ΓK ΓR s2 = true)
    (h : scSchema sc s1 s2 = true) :
    SemSubCtx Δ R ΓK ΓR (.table s1) (.table s2) := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    cases s2 with
    | mk es2 tl2 ord2 =>
      intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR htbl1
      simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        Bool.and_eq_true] at hs1 hs2
      have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := hs1.1.1.1.1.1
      have hkf1 : SepKeyFields ΓK ΓR es1 = true := hs1.1.1.1.2
      have hex1 : WfExtraKeyFields Δ es1 = true := by simp [WfExtraKeyFields, hs1.2.1.1, hs1.2.2.1]
      have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := hs2.1.1.1.1.1
      have hkf2 : SepKeyFields ΓK ΓR es2 = true := hs2.1.1.1.2
      have hex2 : WfExtraKeyFields Δ es2 = true := by simp [WfExtraKeyFields, hs2.2.1.1, hs2.2.2.1]
      dsimp only [interpSlice, interpFam] at htbl1 ⊢
      rw [rawInterp_table] at htbl1 ⊢
      rcases htbl1 with ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord1, hexp1, htail1⟩
      refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_⟩
      cases ord2 with
      | true =>
        cases tl1 <;> cases tl2 <;> cases ord1 <;> simp [scSchema] at h
        have hfstEq : es1.map Prod.fst = es2.map Prod.fst := h.1
        have hlen12 : es1.length = es2.length := by
          have := congrArg List.length hfstEq; simpa using this
        have ⟨_, hcovGet⟩ := scCov_getElem hsc
          (sepTyList_of_keyFields' hkf1) (wfExtraList_of_keyFields hex1)
          (sepTyList_of_keyFields' hkf2) (wfExtraList_of_keyFields hex2) h.2
        have hsubIdx : ∀ (i : Nat) (h1 : i < es1.length) (h2 : i < es2.length),
            SemSubCtx Δ R ΓK ΓR es1[i].2 es2[i].2 := by
          intro i h1 h2 k' ρT' ρK' ρR' γ1' α1' w' u1 u2 henv' hT' hR' hu
          have h1' : i < (es1.map Prod.snd).length := by rw [List.length_map]; exact h1
          have h2' : i < (es2.map Prod.snd).length := by rw [List.length_map]; exact h2
          have hu' : interpSlice Δ R k' ρT' ρK' ρR' γ1' α1' (es1.map Prod.snd)[i] w' u1 u2 := by
            simpa only [List.getElem_map] using hu
          simpa only [List.getElem_map] using hcovGet i h1' h2' henv' hT' hR' hu'
        have hColsEvalEq : es1.map (fun (ck, _) => evalColKey ρK ck) =
            es2.map (fun (ck, _) => evalColKey ρK ck) := by
          have h1 : es1.map (fun (ck, _) => evalColKey ρK ck) = (es1.map Prod.fst).map (evalColKey ρK) := by
            rw [List.map_map]; rfl
          have h2 : es2.map (fun (ck, _) => evalColKey ρK ck) = (es2.map Prod.fst).map (evalColKey ρK) := by
            rw [List.map_map]; rfl
          rw [h1, h2, hfstEq]
        refine ⟨fun _ => ?_, fun col ft2 hlk2 => ?_, fun cIdx hc => ?_⟩
        · obtain ⟨_, hcols1, hcells1⟩ := hord1 rfl
          refine ⟨rfl, hcols1.trans hColsEvalEq, fun cIdx hc he2 rIdx hr1 hr2 hc1 hc2 => ?_⟩
          have he1 : cIdx < es1.length := hlen12 ▸ he2
          exact hsubIdx cIdx he1 he2 henv hT hR (hcells1 cIdx hc he1 rIdx hr1 hr2 hc1 hc2)
        · obtain ⟨ft1, hlk1, hs12⟩ := (lookupSyntax_of_same_fst_cov (ρK := ρK) hfstEq hsubIdx).2 hlk2
          obtain ⟨cIdx, hc, hce, hcells⟩ := hexp1 col ft1 hlk1
          exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 =>
            hs12 henv hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
        · rw [← (lookupSyntax_of_same_fst_cov (ρK := ρK) (col := cols[cIdx]) (ft2 := .top) hfstEq hsubIdx).1]
          exact htail1 cIdx hc
      | false =>
        refine ⟨(fun ho => nomatch ho), ?_⟩
        cases tl2 with
        | closed =>
          cases tl1 <;> simp [scSchema] at h
          refine ⟨fun col ft2 hlk2 => ?_, fun cIdx hc => ?_⟩
          · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
            obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 h.1 hlkCk2
            obtain ⟨cIdx, hci, hce, hcells⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
            exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
              hs12 henv hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · have his1 := htail1 cIdx hc
            cases h1 : lookupKeyFieldSyntax ρK es1 cols[cIdx] with
            | none => rw [h1] at his1; cases his1
            | some ft1 =>
              obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
              have hisCk2 := h.2 ck1 ft1 (lookupColKey_mem hlkCk1)
              cases hlkCk2 : lookupColKey es2 ck1 with
              | none => rw [hlkCk2] at hisCk2; cases hisCk2
              | some ft2 =>
                rw [← hck1, henv.lookupColKey_to_syntax hpw2 hlkCk2]; rfl
        | rvar r2 =>
          cases tl1 with
          | closed | slush _ => simp [scSchema] at h
          | rvar r1 =>
            simp [scSchema] at h
            obtain ⟨⟨hkl, hrEq⟩, hpres⟩ := h
            subst r1
            dsimp only at htail1 ⊢
            have hNoneIff : ∀ col, lookupKeyFieldSyntax ρK es1 col = none ↔
                lookupKeyFieldSyntax ρK es2 col = none := by
              intro col
              constructor
              · intro hn1
                cases h2 : lookupKeyFieldSyntax ρK es2 col with
                | none => rfl
                | some ft2 =>
                  obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 h2
                  obtain ⟨ft1, hlkCk1, _⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
                  have h1 := hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1
                  rw [hn1] at h1; cases h1
              · intro hn2
                cases h1 : lookupKeyFieldSyntax ρK es1 col with
                | none => rfl
                | some ft1 =>
                  obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
                  have hisCk2 := hpres ck1 ft1 (lookupColKey_mem hlkCk1)
                  cases hlkCk2 : lookupColKey es2 ck1 with
                  | none => rw [hlkCk2] at hisCk2; cases hisCk2
                  | some ft2 =>
                    have h2 := hck1 ▸ henv.lookupColKey_to_syntax hpw2 hlkCk2
                    rw [hn2] at h2; cases h2
            have hIsSomeEq : ∀ col, (lookupKeyFieldSyntax ρK es1 col).isSome =
                (lookupKeyFieldSyntax ρK es2 col).isSome := by
              intro col
              cases h1 : lookupKeyFieldSyntax ρK es1 col <;> cases h2 : lookupKeyFieldSyntax ρK es2 col
              · rfl
              · have := (hNoneIff col).mp h1; rw [h2] at this; cases this
              · have := (hNoneIff col).mpr h2; rw [h1] at this; cases this
              · rfl
            refine ⟨fun col ft2 hlk2 => ?_, ?_⟩
            · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
              obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
              obtain ⟨cIdx, hci, hce, hcells⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
              exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
                hs12 henv hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
            · cases hrr : (ρR.map SemSchema.toRaw)[r2]? with
              | none =>
                rw [hrr] at htail1
                exact fun cIdx hc => hIsSomeEq cols[cIdx] ▸ htail1 cIdx hc
              | some rs =>
                rw [hrr] at htail1
                dsimp only at htail1
                rcases htail1 with ⟨htail1_1, htail1_2⟩
                refine ⟨fun col rf hn2 hlkR => htail1_1 col rf ((hNoneIff col).mpr hn2) hlkR, ?_⟩
                cases hrtl : rs.tail with
                | closed =>
                  rw [hrtl] at htail1_2
                  dsimp only at htail1_2 ⊢
                  exact fun cIdx hc => by rw [← hIsSomeEq cols[cIdx]]; exact htail1_2 cIdx hc
                | slush rSlush =>
                  rw [hrtl] at htail1_2
                  dsimp only at htail1_2 ⊢
                  exact fun cIdx hc hn2 hnR rIdx hr1 hr2 hc1 hc2 =>
                    htail1_2 cIdx hc ((hNoneIff cols[cIdx]).mpr hn2) hnR rIdx hr1 hr2 hc1 hc2
        | slush u2 =>
          simp only [scSchema, Bool.and_eq_true] at h
          obtain ⟨⟨hkl, hd⟩, htl⟩ := h
          have hu2Wf : WfSubTy Δ ΓK ΓR u2 = true := by
            have hs2Tl := hs2.1.1.2
            have hd2Tl := hs2.2.1.2
            have hm2Tl := hs2.2.2.2
            simp only [SepRowTail, wfDataAritiesRowTail, wfMuClosedRowTail, Bool.and_eq_true] at hs2Tl hd2Tl hm2Tl
            simp [WfSubTy, WfExtraTy, hs2Tl.1, hd2Tl, hm2Tl]
          refine ⟨fun col ft2 hlk2 => ?_, fun cIdx hc hn2 rIdx hr1 hr2 hc1 hc2 => ?_⟩
          · obtain ⟨ck2, hck2, hlkCk2⟩ := henv.lookupSyntax_to_colKey hpw2 hlk2
            obtain ⟨ft1, hlkCk1, hs12⟩ := scKeyLookup_lookup hkf1 hex1 hsc hkf2 hex2 hkl hlkCk2
            obtain ⟨cIdx, hci, hce, hcells⟩ := hexp1 col ft1 (hck2 ▸ henv.lookupColKey_to_syntax hpw1 hlkCk1)
            exact ⟨cIdx, hci, hce, fun rIdx hr1 hr2 hc1 hc2 =>
              hs12 henv hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · cases h1 : lookupKeyFieldSyntax ρK es1 cols[cIdx] with
            | some ft1 =>
              obtain ⟨ck1, hck1, hlkCk1⟩ := henv.lookupSyntax_to_colKey hpw1 h1
              have hnoneCk2 : lookupColKey es2 ck1 = none := by
                cases hc2' : lookupColKey es2 ck1 with
                | none => rfl
                | some ft2 =>
                  have := hck1 ▸ henv.lookupColKey_to_syntax hpw2 hc2'
                  rw [hn2] at this; cases this
              have hs12 : SemSubCtx Δ R ΓK ΓR ft1 u2 := scSlushDropped_lookup hkf1 hex1 hu2Wf hsc hd
                (lookupColKey_mem hlkCk1) hnoneCk2 hlkCk1
              obtain ⟨cIdx1, hc1', hce1, hcells1⟩ := hexp1 cols[cIdx] ft1 h1
              have hIdxEq : cIdx1 = cIdx := distinctStrings_idx_unique hc1' hc hdist hce1
              subst hIdxEq
              exact hs12 henv hT hR (hcells1 rIdx hr1 hr2 hc1 hc2)
            | none =>
              cases tl1 with
              | closed =>
                have his1 := htail1 cIdx hc
                rw [h1] at his1; cases his1
              | slush u1 =>
                have hu1Wf : WfSubTy Δ ΓK ΓR u1 = true := by
                  have hs1Tl := hs1.1.1.2
                  have hd1Tl := hs1.2.1.2
                  have hm1Tl := hs1.2.2.2
                  simp only [SepRowTail, wfDataAritiesRowTail, wfMuClosedRowTail, Bool.and_eq_true] at hs1Tl hd1Tl hm1Tl
                  simp [WfSubTy, WfExtraTy, hs1Tl.1, hd1Tl, hm1Tl]
                have hs12 : SemSubCtx Δ R ΓK ΓR u1 u2 := hsc u1 u2 hu1Wf hu2Wf htl
                exact hs12 henv hT hR (htail1 cIdx hc h1 rIdx hr1 hr2 hc1 hc2)
              | rvar r1 =>
                have hsTop : SemSubCtx Δ R ΓK ΓR .top u2 := hsc .top u2 rfl hu2Wf htl
                have htopCell : interpSlice Δ R k ρT ρK ρR γ1 α1 .top w rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
                  dsimp only [interpSlice, interpFam]
                  rw [rawInterp_top_env]
                  exact (htopC rIdx hr1 hr2).2.2 cIdx hc1 hc2
                exact hsTop henv hT hR htopCell

private theorem wfSubSchema_withOrdered {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (h : WfSubSchema Δ ΓK ΓR s = true) : WfSubSchema Δ ΓK ΓR (s.withOrdered false) = true := by
  simp only [WfSubSchema, Bool.and_eq_true] at h ⊢
  refine ⟨sepSchema_withOrdered h.1, ?_⟩
  cases s; exact h.2

private theorem scStruct_strict_semSub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hwfK : WfKeyCtx ΓK = true)
    (hscAll : ∀ {ΓK' ΓR'} a b, WfKeyCtx ΓK' = true →
      WfSubTy Δ ΓK' ΓR' a = true → WfSubTy Δ ΓK' ΓR' b = true →
      sc a b = true → SemSubCtx Δ R ΓK' ΓR' a b)
    {t u : Ty} (ht : WfSubTy Δ ΓK ΓR t = true) (hu : WfSubTy Δ ΓK ΓR u = true)
    (h : scStruct true sc t u = true) :
    SemSubCtx Δ R ΓK ΓR t u := by
  have ih0 : ∀ a b, WfSubTy Δ ΓK ΓR a = true → WfSubTy Δ ΓK ΓR b = true →
      sc a b = true → SemSubCtx Δ R ΓK ΓR a b :=
    fun a b ha hb hs => hscAll a b hwfK ha hb hs
  unfold scStruct at h
  split at h
  · rename_i ck
    intro k ρT ρK ρR γ1 α1 w v1 v2 _ _ _ hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_singStr] at hv
    rw [rawInterp_str]
    exact ⟨evalColKey ρK ck, hv.1, hv.2⟩
  · rename_i ps1 r1 ps2 r2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    simp only [Bool.and_eq_true] at h
    have ⟨hlenPs, hcontraPs⟩ := scContra_getElem ih0
      ht.1.1 (by simp [WfExtraList, ht.2.1.1, ht.2.2.1])
      hu.1.1 (by simp [WfExtraList, hu.2.1.1, hu.2.2.1]) h.1
    have hrSub : SemSubCtx Δ R ΓK ΓR r1 r2 := ih0 r1 r2
      (by simp [WfSubTy, WfExtraTy, ht.1.2, ht.2.1.2, ht.2.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1.2, hu.2.1.2, hu.2.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_arrow] at hv ⊢
    rcases hv with ⟨hsh, hf1, hf2, hbody⟩
    refine ⟨hsh, hf1, hf2, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs2
      have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
        fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 (Nat.le_succ_of_le hj))
      have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 (Nat.le_succ_of_le hj)),
          fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 (Nat.le_succ_of_le hj))⟩
      have hargs1 : ∀ (i : Nat) (hp1 : i < ps1.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          interpSlice Δ R j' ρT ρK ρR γ1 (vs1 :: α1) ps1[i] (trunc1 wj) vs1[i] vs2[i] := by
        intro i hp1 h1 h2
        have hp2 : i < ps2.length := hlenPs ▸ hp1
        exact hcontraPs i hp1 hp2 henv hTj' hRj' (hargs2 i hp2 h1 h2)
      refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_
        (hbody j' hj wj hwj hwfDefs vs1 vs2 (hl1.trans hlenPs.symm) (hl2.trans hlenPs.symm) hargs1)
      intro m hm wm u1 u2 hr1
      have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
      simp only [hmle, ↓reduceDIte] at hr1 ⊢
      have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
        fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 hmle)
      have hRm : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 hmle),
          fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 hmle)⟩
      exact hrSub henv hTm hRm hr1
  · rename_i s1 fn1 s2 fn2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    simp only [Bool.and_eq_true] at h
    have hsSub : SemSubCtx Δ R ΓK ΓR s2 s1 := ih0 s2 s1
      (by simp [WfSubTy, WfExtraTy, hu.1.1.1, hu.2.1.1, hu.2.2.1])
      (by simp [WfSubTy, WfExtraTy, ht.1.1.1, ht.2.1.1, ht.2.2.1]) h.1
    have hfnSub : SemSubCtx Δ R ΓK ΓR fn1 fn2 := ih0 fn1 fn2
      (by simp [WfSubTy, WfExtraTy, ht.1.1.2, ht.2.1.2, ht.2.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1.1.2, hu.2.1.2, hu.2.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_meth] at hv ⊢
    rcases hv with ⟨hsh, hmv, hbody⟩
    refine ⟨hsh, hmv, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2
      have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
      have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
        fun F hF j hj0 => hT F hF j (Nat.le_trans hj0 hj1)
      have hRj' : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj0 => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj0 hj1),
          fun Rt hrt j hj0 => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj0 hj1)⟩
      exact hfnSub henv hTj' hRj' (hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 (hsSub henv hTj' hRj' hself2))
  · rename_i b1 b2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have hbSub : SemSubCtx Δ R ΓK ΓR b1 b2 := ih0 b1 b2
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2]) h
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_forall] at hv ⊢
    refine ⟨hv.1, fun Rf hRf => ?_⟩
    have hT' : ∀ F ∈ (Rf :: ρT), BoundedByTopUpTo Δ R k F := by
      intro F hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact hRf
      · exact hT F hrest
    exact hbSub henv hT' hR (hv.2 Rf hRf)
  · rename_i av1 b1 av2 b2
    simp only [Bool.and_eq_true] at h
    have havEq : av1 = av2 := LawfulBEq.eq_of_beq h.1
    subst havEq
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have hbSub : SemSubCtx Δ R ((shiftKeyList 1 av1) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b1 b2 :=
      hscAll b1 b2 (wfKeyCtx_enterKey av1 hwfK)
        (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2])
        (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_forallKey] at hv ⊢
    exact ⟨hv.1, fun s hap => hbSub (henv.enterKey hap) hT hR (hv.2 s hap)⟩
  · rename_i av1 b1 av2 b2
    simp only [Bool.and_eq_true] at h
    have havEq : av1 = av2 := LawfulBEq.eq_of_beq h.1
    subst havEq
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have hbSub : SemSubCtx Δ R ΓK (av1 :: ΓR) b1 b2 := hscAll b1 b2 hwfK
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_forallRow] at hv ⊢
    refine ⟨hv.1, fun rs hord hdist hap htopE htopT => ?_⟩
    have hR' : ∀ rs0 ∈ (rs :: ρR), WfSemSchemaUpTo Δ R k rs0 := by
      intro rs0 hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨hord, hdist, htopE, htopT⟩
      · exact hR rs0 hrest
    exact hbSub (henv.enterRow hap) hT hR' (hv.2 rs hord hdist hap htopE htopT)
  · rename_i ts1 ts2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have ⟨hlenTs, hcovTs⟩ := scCov_getElem ih0
      ht.1 (by simp [WfExtraList, ht.2.1, ht.2.2])
      hu.1 (by simp [WfExtraList, hu.2.1, hu.2.2]) h
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_tuple] at hv ⊢
    rcases hv with ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
    refine ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1.trans hlenTs, hl2.trans hlenTs, fun i ht2 h1 h2 => ?_⟩
    have ht1 : i < ts1.length := hlenTs ▸ ht2
    exact hcovTs i ht1 ht2 henv hT hR (helems i ht1 h1 h2)
  · rename_i t1 t2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    simp only [Bool.and_eq_true] at h
    have hs12 : SemSubCtx Δ R ΓK ΓR t1 t2 := ih0 t1 t2
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2]) h.1
    have hs21 : SemSubCtx Δ R ΓK ΓR t2 t1 := ih0 t2 t1
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2])
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_ref] at hv ⊢
    rcases hv with ⟨l1, l2, hv1, hv2, href, htopR⟩
    refine ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr_defs ?_ href, htopR⟩
    intro j hj wj _ u1 u2
    have hle : j ≤ k := Nat.le_of_lt hj
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F :=
      fun F hF m hm => hT F hF m (Nat.le_trans hm hle)
    have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs :=
      fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
        fun p hp m hm => (hR rs hrs).2.2.1 p hp m (Nat.le_trans hm hle),
        fun Rt hrt m hm => (hR rs hrs).2.2.2 Rt hrt m (Nat.le_trans hm hle)⟩
    simp only [hj, ↓reduceDIte]
    exact ⟨hs12 henv hTj hRj, hs21 henv hTj hRj⟩
  · rename_i t1 t2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    simp only [Bool.and_eq_true] at h
    have hs12 : SemSubCtx Δ R ΓK ΓR t1 t2 := ih0 t1 t2
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2]) h.1
    have hs21 : SemSubCtx Δ R ΓK ΓR t2 t1 := ih0 t2 t1
      (by simp [WfSubTy, WfExtraTy, hu.1, hu.2.1, hu.2.2])
      (by simp [WfSubTy, WfExtraTy, ht.1, ht.2.1, ht.2.2]) h.2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_rawArray] at hv ⊢
    rcases hv with ⟨l1, l2, hv1, hv2, harr, htopA⟩
    refine ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr_defs ?_ harr, htopA⟩
    intro j hj wj _ u1 u2
    have hle : j ≤ k := Nat.le_of_lt hj
    have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F :=
      fun F hF m hm => hT F hF m (Nat.le_trans hm hle)
    have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs :=
      fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
        fun p hp m hm => (hR rs hrs).2.2.1 p hp m (Nat.le_trans hm hle),
        fun Rt hrt m hm => (hR rs hrs).2.2.2 Rt hrt m (Nat.le_trans hm hle)⟩
    simp only [hj, ↓reduceDIte]
    exact ⟨hs12 henv hTj hRj, hs21 henv hTj hRj⟩
  · rename_i id1 as1 id2 as2
    simp only [Bool.and_eq_true] at h
    have hidEq : id1 = id2 := LawfulBEq.eq_of_beq h.1
    subst hidEq
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have ⟨hfstAs, hdataAs⟩ := scData_getElem ih0
      ht.1 (by simp [WfExtraVars, ht.2.1.2, ht.2.2])
      hu.1 (by simp [WfExtraVars, hu.2.1.2, hu.2.2]) h.2
    have hlenAs : as1.length = as2.length := by
      have := congrArg List.length hfstAs; simpa using this
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_data] at hv ⊢
    rcases hv with ⟨hsh, adt, varIdx, cid1, cid2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist1, hfields1⟩
    refine ⟨hsh, adt, varIdx, cid1, cid2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
    · refine dataListClause_imp (Δ := Δ) id1 (wBase w).allocBij v1 v2
        (fun ft u1 u2 => interpSlice Δ R k ρT ρK ρR γ1 α1 ft w u1 u2)
        (fun ft u1 u2 => interpSlice Δ R k ρT ρK ρR γ1 α1 ft w u1 u2)
        as1 as2 hfstAs (fun vr t1 t2 he1 he2 hvc u1 u2 hu12 => ?_) hlist1
      have hd0 := hdataAs 0 (by simp [he1]) (by simp [he2])
      simp only [he1, he2, List.getElem_cons_zero] at hd0
      cases vr
      · exact hd0 henv hT hR hu12
      · simp at hvc
      · exact hd0.1 henv hT hR hu12
      · simp at hvc
    · cases k with
      | zero => trivial
      | succ k' =>
        rcases hfields1 with ⟨hf1, Rs, hRs⟩
        refine ⟨fun i hf h1 h2 => ?_, Rs, hRs⟩
        obtain ⟨hwfField, _, hcfField⟩ := wfAdts_variantField_wf hwfΔ hadt hvar i hf
        have hArity1 : as1.map Prod.fst = adt.variances := by
          have ha := ht.2.1.1; simp [hadt] at ha; exact ha
        have hLenAdt1 : as1.length = adt.variances.length := by
          have := congrArg List.length hArity1; simpa using this
        let argRaws1 : List RawFam :=
          as1.map (fun (_, argTy) => fun m wm u1 u2 =>
            if _ : m < k' + 1 then interpSlice Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)
        let argRaws2 : List RawFam :=
          as2.map (fun (_, argTy) => fun m wm u1 u2 =>
            if _ : m < k' + 1 then interpSlice Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)
        have hSubEnv : VarRawEnvRel (wBase (trunc1 w)).defs1 k' 0 adt.variances argRaws1 argRaws2 := by
          refine ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_, fun j hj => ?_⟩
          · rw [Nat.zero_add]
            have hj1 : j < as1.length := hLenAdt1 ▸ hj
            have hj2 : j < as2.length := hlenAs ▸ hj1
            have hvrEq : as1[j].1 = adt.variances[j] := by
              have := congrArg (·[j]?) hArity1
              simp [List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj] at this
              exact this
            have hg1 : argRaws1.getD j botRawFam =
                (fun m wm u1 u2 => if _ : m < k' + 1 then interpSlice Δ R m ρT ρK ρR γ1 α1 as1[j].2 wm u1 u2 else False) := by
              simp [argRaws1, List.getD, List.getElem?_map, List.getElem?_eq_getElem hj1]
            have hg2 : argRaws2.getD j botRawFam =
                (fun m wm u1 u2 => if _ : m < k' + 1 then interpSlice Δ R m ρT ρK ρR γ1 α1 as2[j].2 wm u1 u2 else False) := by
              simp [argRaws2, List.getD, List.getElem?_map, List.getElem?_eq_getElem hj2]
            have hdJ := hdataAs j hj1 hj2
            rw [hvrEq] at hdJ
            cases hvarJ : adt.variances[j] <;> rw [hvarJ] at hdJ
            · intro m hm wm _ u1 u2 hr1
              rw [hg1] at hr1; rw [hg2]
              have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
              have hml : m ≤ k' + 1 := Nat.le_of_lt hmlt
              simp only [hmlt, ↓reduceDIte] at hr1 ⊢
              exact hdJ henv
                (fun F hF m0 hm0 => hT F hF m0 (Nat.le_trans hm0 hml))
                (fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
                  fun p hp m0 hm0 => (hR rs hrs).2.2.1 p hp m0 (Nat.le_trans hm0 hml),
                  fun Rt hrt m0 hm0 => (hR rs hrs).2.2.2 Rt hrt m0 (Nat.le_trans hm0 hml)⟩)
                hr1
            · intro m hm wm _ u1 u2 hr2
              rw [hg2] at hr2; rw [hg1]
              have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
              have hml : m ≤ k' + 1 := Nat.le_of_lt hmlt
              simp only [hmlt, ↓reduceDIte] at hr2 ⊢
              exact hdJ henv
                (fun F hF m0 hm0 => hT F hF m0 (Nat.le_trans hm0 hml))
                (fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
                  fun p hp m0 hm0 => (hR rs hrs).2.2.1 p hp m0 (Nat.le_trans hm0 hml),
                  fun Rt hrt m0 hm0 => (hR rs hrs).2.2.2 Rt hrt m0 (Nat.le_trans hm0 hml)⟩)
                hr2
            · intro m hm wm _ u1 u2
              rw [hg1, hg2]
              have hmlt : m < k' + 1 := Nat.lt_succ_of_le hm
              have hml : m ≤ k' + 1 := Nat.le_of_lt hmlt
              simp only [hmlt, ↓reduceDIte]
              have hTm : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m F :=
                fun F hF m0 hm0 => hT F hF m0 (Nat.le_trans hm0 hml)
              have hRm : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R m rs :=
                fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
                  fun p hp m0 hm0 => (hR rs hrs).2.2.1 p hp m0 (Nat.le_trans hm0 hml),
                  fun Rt hrt m0 hm0 => (hR rs hrs).2.2.2 Rt hrt m0 (Nat.le_trans hm0 hml)⟩
              exact ⟨hdJ.1 henv hTm hRm, hdJ.2 henv hTm hRm⟩
            · trivial
          · have hge1 : as1.length ≤ j := by omega
            have hge2 : as2.length ≤ j := by omega
            simp [argRaws1, argRaws2, List.getD, List.getElem?_map,
              List.getElem?_eq_none hge1, List.getElem?_eq_none hge2, RawFamEqUpTo.refl]
        exact rawInterp_variance hwfΔ k' true vdecl.fields[i].2 (wfTy_wfDataArities hwfField)
          hSubEnv (fun idx hidx => by simpa using hcfField idx hidx) (hf1 i hf h1 h2)
  · rename_i id1 as1 va1 u1 id2 as2 va2 u2
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hid, hva⟩, _⟩, hu12⟩ := h
    have hidEq : id1 = id2 := LawfulBEq.eq_of_beq hid
    have hvaEq : va1 = va2 := LawfulBEq.eq_of_beq hva
    subst hidEq; subst hvaEq
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    have huSub : SemSubCtx Δ R ΓK ΓR u1 u2 := ih0 u1 u2
      (by simp [WfSubTy, WfExtraTy, ht.1.2, ht.2.1.2, ht.2.2.2])
      (by simp [WfSubTy, WfExtraTy, hu.1.2, hu.2.1.2, hu.2.2.2]) hu12
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_refine] at hv ⊢
    exact ⟨huSub henv hT hR hv.1, hv.2⟩
  · rename_i fs1 fs2
    simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht hu
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    dsimp only [interpSlice, interpFam] at hv ⊢
    rw [rawInterp_record] at hv ⊢
    rcases hv with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields1⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft2 hlk2 => ?_⟩
    obtain ⟨ft1, hlk1, hs12⟩ := scRecFields_lookup ht.1
      (by rw [WfExtraFields, Bool.and_eq_true]; exact ⟨ht.2.1, ht.2.2⟩) ih0 hu.1
      (by rw [WfExtraFields, Bool.and_eq_true]; exact ⟨hu.2.1, hu.2.2⟩) h hlk2
    obtain ⟨fv1, fv2, hf1, hf2, hft1⟩ := hfields1 col ft1 hlk1
    exact ⟨fv1, fv2, hf1, hf2, hs12 henv hT hR hft1⟩
  · rename_i s1 s2
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    exact scSchema_table_semSub ih0 ht hu h henv hT hR hv
  · rename_i s1 s2
    have hrow0 : SemSubCtx Δ R ΓK ΓR (.row (s1.withOrdered false)) (.row (s2.withOrdered false)) :=
      scSchema_row_semSub ih0 (wfSubSchema_withOrdered ht) (wfSubSchema_withOrdered hu) h
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    have hv' : interpSlice Δ R k ρT ρK ρR γ1 α1 (.row (s1.withOrdered false)) w v1 v2 := by
      cases s1; dsimp only [Schema.withOrdered, interpSlice, interpFam] at hv ⊢
      rw [rawInterp_row] at hv ⊢; exact hv
    have hout := hrow0 henv hT hR hv'
    cases s2; dsimp only [Schema.withOrdered, interpSlice, interpFam] at hout ⊢
    rw [rawInterp_row] at hout ⊢; exact hout
  · rename_i s1 s2
    have htSch : WfSubSchema Δ ΓK ΓR s1 = true := ht
    have huSch : WfSubSchema Δ ΓK ΓR s2 = true := hu
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with hsame | hclosed
    · cases s1 with
      | mk es1 tl1 ord1 =>
        cases s2 with
        | mk es2 tl2 ord2 =>
          simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
            Bool.and_eq_true] at htSch huSch
          have hpw1 := htSch.1.1.1.1.1
          have hkf1 := htSch.1.1.1.2
          have hex1 : WfExtraKeyFields Δ es1 = true := by simp [WfExtraKeyFields, htSch.2.1.1, htSch.2.2.1]
          have hpw2 := huSch.1.1.1.1.1
          have hkf2 := huSch.1.1.1.2
          have hex2 : WfExtraKeyFields Δ es2 = true := by simp [WfExtraKeyFields, huSch.2.1.1, huSch.2.2.1]
          cases tl1 <;> cases tl2 <;> simp [scOpenSame] at hsame
          · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
            exact (openRec_same_semSub hpw1 hpw2 (fun p hp => hsame.2 p.1 p.2 hp)
              (fun _ _ hlk => scKeyLookupInv_lookup hkf1 hex1 ih0 hkf2 hex2 hsame.1 hlk)
              k henv hT hR).mp hv
          · obtain ⟨⟨hkl, rfl⟩, hpres⟩ := hsame
            intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
            exact (openRec_same_semSub hpw1 hpw2 (fun p hp => hpres p.1 p.2 hp)
              (fun _ _ hlk => scKeyLookupInv_lookup hkf1 hex1 ih0 hkf2 hex2 hkl hlk)
              k henv hT hR).mp hv
    · cases s1 with
      | mk es1 tl1 ord1 =>
        cases s2 with
        | mk es2 tl2 ord2 =>
          simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
            Bool.and_eq_true] at htSch huSch
          have hpw1 := htSch.1.1.1.1.1
          have hkf1 := htSch.1.1.1.2
          have hex1 : WfExtraKeyFields Δ es1 = true := by simp [WfExtraKeyFields, htSch.2.1.1, htSch.2.2.1]
          have hpw2 := huSch.1.1.1.1.1
          have hkf2 := huSch.1.1.1.2
          have hex2 : WfExtraKeyFields Δ es2 = true := by simp [WfExtraKeyFields, huSch.2.1.1, huSch.2.2.1]
          cases tl2 with
          | closed =>
            simp only [Schema.tail, Schema.entries, Bool.or_eq_true, Bool.and_eq_true] at hclosed
            rcases hclosed with hinv | ⟨hanm2, hcov⟩
            · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
              exact openRec_closed_inv_semSub hpw1 hpw2
                (fun _ _ hlk => scKeyLookupInv_lookup hkf1 hex1 ih0 hkf2 hex2 hinv hlk)
                k henv hT hR hv
            · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
              exact openRec_closed_cov_semSub hpw1 hpw2 hanm2
                (fun _ _ hlk => scKeyLookup_lookup hkf1 hex1 ih0 hkf2 hex2 hcov hlk)
                henv hT hR hv
          | slush _ => cases hclosed
          | rvar _ => cases hclosed
  · rename_i fs1 es2 ord2
    simp only [Bool.and_eq_true] at h
    have hex2 : (extractLitFields? es2).isSome = true := h.1.2
    let esFull := buildObjWitness sc fs1 es2
    have hlko : scLitKeyObj sc fs1 esFull esFull = true := h.2.1
    have hkl2 : scKeyLookupInv sc esFull es2 = true := h.2.2
    obtain ⟨hexFull, hesFullWf⟩ := wfSubSchema_buildObjWitness sc ht hu hex2
    have hesFullWf0 := hesFullWf
    simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
      Bool.and_eq_true] at hesFullWf0
    have hpwFull := hesFullWf0.1.1.1.1.1
    have hnmFull := hesFullWf0.1.1.1.1.2
    have hkfFull := hesFullWf0.1.1.1.2
    have hexKfFull : WfExtraKeyFields Δ esFull = true := by
      rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hesFullWf0.2.1.1, hesFullWf0.2.2.1⟩
    have huSch : WfSubSchema Δ ΓK ΓR (.mk es2 .closed ord2) = true := hu
    simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
      Bool.and_eq_true] at huSch
    have hpw2 := huSch.1.1.1.1.1
    have hkf2 := huSch.1.1.1.2
    have hexKf2 : WfExtraKeyFields Δ es2 = true := by
      rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨huSch.2.1.1, huSch.2.2.1⟩
    intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    have hmid := record_to_openRec_semSub hexFull hpwFull hnmFull
      (fun _ _ hlk => scLitKeyObj_lookup hwfK ht hesFullWf ih0 hkfFull hexKfFull hlko hlk)
      k henv hT hR hv
    exact openRec_closed_inv_semSub hpwFull hpw2
      (fun _ _ hlk => scKeyLookupInv_lookup hkfFull hexKfFull ih0 hkf2 hexKf2 hkl2 hlk)
      k henv hT hR hmid
  · rename_i s1 fs2
    cases s1 with
    | mk es1 tl1 ord1 =>
      have htSch : WfSubSchema Δ ΓK ΓR (.mk es1 tl1 ord1) = true := ht
      simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        Bool.and_eq_true] at htSch
      simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hu
      simp only [Schema.entries, Bool.and_eq_true] at h
      have hpw1 := htSch.1.1.1.1.1
      have hkf1 := htSch.1.1.1.2
      have hex1 : WfExtraKeyFields Δ es1 = true := by simp [WfExtraKeyFields, htSch.2.1.1, htSch.2.2.1]
      have hanm2 := h.1.2
      intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
      have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
      have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
          fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
      dsimp only [interpSlice, interpFam] at hv ⊢
      rw [rawInterp_openRec_iff] at hv
      rw [rawInterp_record]
      rcases hv with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata1, _⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft2 hlk2 => ?_⟩
      obtain ⟨ft1, hlkCk1, hs12⟩ := scOpenToRec_lookup hkf1 hex1 ih0 hu.1
        (by rw [WfExtraFields, Bool.and_eq_true]; exact ⟨hu.2.1, hu.2.2⟩) h.2 hlk2
      have hsyn1 : lookupKeyFieldSyntax ρK es1 col = some ft1 :=
        henv.lookupColKey_to_syntax hpw1 hlkCk1
      have hfa1 : openRecFieldAt Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es1 tl1 k w col =
          some (interpSlice Δ R k ρT ρK ρR γ1 α1 ft1 w) := by
        unfold openRecFieldAt; rw [hsyn1]; rfl
      obtain ⟨fv1, fv2, hf1, hf2, hdisj⟩ := hdata1 col _ hfa1
      rcases hdisj with ⟨_, _, hft1⟩ | ⟨_, _, _, _, _, hcm1⟩
      · exact ⟨fv1, fv2, hf1, hf2, hs12 henv hT hR hft1⟩
      · unfold openRecCanBeMeth at hcm1
        rw [hsyn1] at hcm1
        rcases hcm1 with ⟨w0, ar0, d1, d2, _, hw0⟩
        exact False.elim (nonMethFieldTy_not_lam0 ft2 (allNonMethFields_lookup hanm2 hlk2) (hs12 henv hT0 hR0 hw0))
  · cases h

theorem subCheckGen_strict_semSub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ) :
    ∀ {fuel : Nat} {ΓK ΓR : List (List ColKey)} {t u : Ty},
      WfKeyCtx ΓK = true →
      WfSubTy Δ ΓK ΓR t = true →
      WfSubTy Δ ΓK ΓR u = true →
      subCheckGen true fuel t u = true →
      SemSubCtx Δ R ΓK ΓR t u := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ h
    simp [subCheckGen] at h
  | succ fuel ih0 =>
    intro ΓK ΓR t u hwfK ht hu h
    have ih : ∀ {ΓK' ΓR'} a b, WfKeyCtx ΓK' = true →
        WfSubTy Δ ΓK' ΓR' a = true → WfSubTy Δ ΓK' ΓR' b = true →
        subCheckGen true fuel a b = true → SemSubCtx Δ R ΓK' ΓR' a b :=
      fun _ _ hw ha hb hs => ih0 hw ha hb hs
    cases t with
    | bot =>
      intro k ρT ρK ρR γ1 α1 w v1 v2 _ _ _ hv
      dsimp only [interpSlice, interpFam] at hv
      rw [rawInterp_bot] at hv; exact False.elim hv
    | union t1 t2 =>
      simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht
      simp [subCheckGen] at h
      have hs1 : SemSubCtx Δ R ΓK ΓR t1 u :=
        ih t1 u hwfK (by simp [WfSubTy, WfExtraTy, ht.1.1, ht.2.1.1, ht.2.2.1]) hu h.1
      have hs2 : SemSubCtx Δ R ΓK ΓR t2 u :=
        ih t2 u hwfK (by simp [WfSubTy, WfExtraTy, ht.1.2, ht.2.1.2, ht.2.2.2]) hu h.2
      intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
      dsimp only [interpSlice, interpFam] at hv
      rw [rawInterp_union] at hv
      rcases hv with h1 | h2
      · exact hs1 henv hT hR h1
      · exact hs2 henv hT hR h2
    | _ =>
      unfold subCheckGen at h
      simp only at h
      split at h
      · rename_i heq
        rw [tyEq_sound heq]
        exact fun {_ _ _ _ _ _ _ _ _} _ _ _ hv => hv
      · simp only [Bool.or_eq_true] at h
        rcases h with hdir | hfb
        · cases u with
          | top =>
            intro k ρT ρK ρR γ1 α1 w v1 v2 _ hT _ hv
            dsimp only [interpSlice, interpFam]
            rw [rawInterp_top_env]
            exact noSurfaceMeth_semTop hdir hT hv
          | union u1 u2 =>
            simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hu
            simp at hdir
            rcases hdir with h1 | h2
            · have hs1 : SemSubCtx Δ R ΓK ΓR _ u1 :=
                ih _ u1 hwfK ht (by simp [WfSubTy, WfExtraTy, hu.1.1, hu.2.1.1, hu.2.2.1]) h1
              intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
              have hv1 := hs1 henv hT hR hv
              dsimp only [interpSlice, interpFam] at hv1 ⊢
              rw [rawInterp_union]; exact Or.inl hv1
            · have hs2 : SemSubCtx Δ R ΓK ΓR _ u2 :=
                ih _ u2 hwfK ht (by simp [WfSubTy, WfExtraTy, hu.1.2, hu.2.1.2, hu.2.2.2]) h2
              intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
              have hv2 := hs2 henv hT hR hv
              dsimp only [interpSlice, interpFam] at hv2 ⊢
              rw [rawInterp_union]; exact Or.inr hv2
          | _ =>
            intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
            exact scStruct_strict_semSub hwfΔ hwfK ih ht hu hdir henv hT hR hv
        · first
          | exact Bool.noConfusion hfb
          | (simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at ht
             have hsU : SemSubCtx Δ R ΓK ΓR _ u :=
               ih _ u hwfK (by simp [WfSubTy, WfExtraTy, ht.1.2, ht.2.1.2, ht.2.2.2]) hu hfb
             intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
             dsimp only [interpSlice, interpFam] at hv
             rw [rawInterp_refine] at hv
             exact hsU henv hT hR hv.1)

theorem strictSubCheck_semSub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {fuel : Nat} {ΓK ΓR : List (List ColKey)} {t u : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (ht : WfSubTy Δ ΓK ΓR t = true)
    (hu : WfSubTy Δ ΓK ΓR u = true)
    (h : strictSubCheck fuel t u = true) :
    SemSubCtx Δ R ΓK ΓR t u := by
  intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
  exact subCheckGen_strict_semSub hwfΔ hwfK ht hu h henv hT hR hv

theorem wfExtra_unfoldRefineHead {Δ : Adts} :
    ∀ {t : Ty}, WfExtraTy Δ t = true → WfExtraTy Δ (unfoldRefineHead t) = true
  | .refine _ _ _ u, h => by
    simp only [WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at h
    exact wfExtra_unfoldRefineHead (t := u) (by simp [WfExtraTy, h.1.2, h.2.2])
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .tuple _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .ref _, h | .rawArray _, h | .data _ _, h | .union _ _, h => h

theorem wfSubTy_unfoldRefineHead {Δ : Adts} {ΓK ΓR : List (List ColKey)} {t : Ty}
    (h : WfSubTy Δ ΓK ΓR t = true) : WfSubTy Δ ΓK ΓR (unfoldRefineHead t) = true := by
  simp only [WfSubTy, Bool.and_eq_true] at h ⊢
  exact ⟨sepTy_unfoldRefineHead h.1, wfExtra_unfoldRefineHead h.2⟩

theorem unfoldRefineHead_semSub {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} :
    ∀ {t : Ty} {w : World k} {v1 v2 : DynExpr},
      interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2 →
      interpSlice Δ R k ρT ρK ρR γ1 α1 (unfoldRefineHead t) w v1 v2
  | .refine _ _ _ u, _, _, _, h => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_refine] at h
    exact unfoldRefineHead_semSub (t := u) h.1
  | .num, _, _, _, h | .str, _, _, _, h | .singStr _, _, _, _, h | .bool, _, _, _, h
  | .nothing, _, _, _, h | .top, _, _, _, h | .bot, _, _, _, h | .tvar _, _, _, _, h
  | .arrow _ _, _, _, _, h | .meth _ _, _, _, _, h | .forall_ _, _, _, _, h
  | .forallKey _ _, _, _, _, h | .forallRow _ _, _, _, _, h | .mu _, _, _, _, h
  | .tuple _, _, _, _, h | .record _, _, _, _, h | .openRec _, _, _, _, h
  | .table _, _, _, _, h | .row _, _, _, _, h | .ref _, _, _, _, h
  | .rawArray _, _, _, _, h | .data _ _, _, _, _, h | .union _ _, _, _, _, h => h

theorem strictValidSelfCheck_semSub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {fuel : Nat} {ΓK ΓR : List (List ColKey)} {recTy selfTy : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hnmRec : noSurfaceMeth recTy = true)
    (hrec : WfSubTy Δ ΓK ΓR recTy = true)
    (hself : WfSubTy Δ ΓK ΓR selfTy = true)
    (h : strictValidSelfCheck fuel recTy selfTy = true) :
    SemSubCtx Δ R ΓK ΓR recTy selfTy := by
  unfold strictValidSelfCheck validSelfCheckGen at h
  simp only [Bool.or_eq_true] at h
  rcases h with hdirect | hmu
  · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    exact strictSubCheck_semSub hwfΔ hwfK hrec hself hdirect henv hT hR hv
  · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
    exact scMuSelf_semSub hwfK hnmRec hrec hself
      (fun _ _ ha hb hs => strictSubCheck_semSub hwfΔ hwfK ha hb hs)
      (fun _ hmb => wfSubTy_extractMuBodies hself hmb) hmu henv hT hR hv

theorem wfExtra_joinTyList {Δ : Adts} :
    ∀ {ts : List Ty}, WfExtraList Δ ts = true → WfExtraTy Δ (joinTyList ts) = true
  | [], _ => rfl
  | [t], h => by
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_true, Bool.and_eq_true] at h
    dsimp only [joinTyList]
    rw [WfExtraTy, Bool.and_eq_true]
    exact ⟨h.1, h.2⟩
  | t :: b :: rest, h => by
    simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at h
    have hr := wfExtra_joinTyList (ts := b :: rest)
      (by rw [WfExtraList, Bool.and_eq_true]
          exact ⟨by rw [wfDataAritiesList, Bool.and_eq_true]; exact ⟨h.1.2.1, h.1.2.2⟩,
                 by rw [wfMuClosedList, Bool.and_eq_true]; exact ⟨h.2.2.1, h.2.2.2⟩⟩)
    simp only [joinTyList]
    split
    · exact hr
    · split
      · rw [WfExtraTy, Bool.and_eq_true]; exact ⟨h.1.1, h.2.1⟩
      · simp only [WfExtraTy, Bool.and_eq_true] at hr
        simp [WfExtraTy, wfDataArities, wfMuClosed, h.1.1, h.2.1, hr.1, hr.2]

theorem mem_joinTyList_semSub {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true) :
    ∀ {ts : List Ty} {x : Ty},
      SepTyList ΓK ΓR ts = true →
      WfExtraList Δ ts = true →
      x ∈ ts →
      SemSubCtx Δ R ΓK ΓR x (joinTyList ts) := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ _ hm
    exact nomatch hm
  | cons t rest0 ih0 =>
    cases rest0 with
    | nil =>
      intro x _ _ hm
      rcases List.mem_singleton.mp hm with rfl
      exact fun {_ _ _ _ _ _ _ _ _} _ _ _ hv => hv
    | cons b rest =>
      intro x hsep hex hm
      simp only [SepTyList, Bool.and_eq_true] at hsep
      simp only [WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hex
      have hsepRest : SepTyList ΓK ΓR (b :: rest) = true := by simp [SepTyList, hsep.2.1, hsep.2.2]
      have hexRest : WfExtraList Δ (b :: rest) = true := by
        rw [WfExtraList, Bool.and_eq_true]
        exact ⟨by rw [wfDataAritiesList, Bool.and_eq_true]; exact ⟨hex.1.2.1, hex.1.2.2⟩,
               by rw [wfMuClosedList, Bool.and_eq_true]; exact ⟨hex.2.2.1, hex.2.2.2⟩⟩
      have htWf : WfSubTy Δ ΓK ΓR t = true := by simp [WfSubTy, WfExtraTy, hsep.1, hex.1.1, hex.2.1]
      have hrWf : WfSubTy Δ ΓK ΓR (joinTyList (b :: rest)) = true := by
        simp [WfSubTy, sepTy_joinTyList hsepRest, wfExtra_joinTyList hexRest]
      simp only [joinTyList]
      split
      · rename_i hsc1
        rcases List.mem_cons.mp hm with rfl | hrest
        · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
          exact strictSubCheck_semSub hwfΔ hwfK htWf hrWf hsc1 henv hT hR hv
        · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
          exact ih0 hsepRest hexRest hrest henv hT hR hv
      · split
        · rename_i _ hsc2
          rcases List.mem_cons.mp hm with rfl | hrest
          · exact fun {_ _ _ _ _ _ _ _ _} _ _ _ hv => hv
          · have hsub1 : SemSubCtx Δ R ΓK ΓR x (joinTyList (b :: rest)) := ih0 hsepRest hexRest hrest
            have hsub2 : SemSubCtx Δ R ΓK ΓR (joinTyList (b :: rest)) t :=
              strictSubCheck_semSub hwfΔ hwfK hrWf htWf hsc2
            exact fun {_ _ _ _ _ _ _ _ _} henv hT hR hv => hsub2 henv hT hR (hsub1 henv hT hR hv)
        · rcases List.mem_cons.mp hm with rfl | hrest
          · intro k ρT ρK ρR γ1 α1 w v1 v2 _ _ _ hv
            dsimp only [interpSlice, interpFam]
            rw [rawInterp_union]; exact Or.inl hv
          · have hsub1 : SemSubCtx Δ R ΓK ΓR x (joinTyList (b :: rest)) := ih0 hsepRest hexRest hrest
            intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
            have hv' := hsub1 henv hT hR hv
            dsimp only [interpSlice, interpFam] at hv' ⊢
            rw [rawInterp_union]; exact Or.inr hv'

theorem joinTyList_lub_semSub {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty} {u : Ty},
      (∀ x ∈ ts, SemSubCtx Δ R ΓK ΓR x u) →
      SemSubCtx Δ R ΓK ΓR (joinTyList ts) u := by
  intro ts
  induction ts with
  | nil =>
    intro _ _ k ρT ρK ρR γ1 α1 w v1 v2 _ _ _ hv
    dsimp only [joinTyList, interpSlice, interpFam] at hv
    rw [rawInterp_bot] at hv; exact False.elim hv
  | cons t rest0 ih0 =>
    cases rest0 with
    | nil =>
      intro u hall k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
      exact hall t List.mem_cons_self henv hT hR hv
    | cons b rest =>
      intro u hall
      simp only [joinTyList]
      split
      · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
        exact ih0 (fun x hx => hall x (List.mem_cons_of_mem _ hx)) henv hT hR hv
      · split
        · intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
          exact hall t List.mem_cons_self henv hT hR hv
        · have htSub : SemSubCtx Δ R ΓK ΓR t u := hall t List.mem_cons_self
          have hrSub : SemSubCtx Δ R ΓK ΓR (joinTyList (b :: rest)) u :=
            ih0 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          intro k ρT ρK ρR γ1 α1 w v1 v2 henv hT hR hv
          dsimp only [interpSlice, interpFam] at hv
          rw [rawInterp_union] at hv
          rcases hv with h1 | h2
          · exact htSub henv hT hR h1
          · exact hrSub henv hT hR h2

private theorem valShapeSimFields_of_getElem {abij lbij : PartialBij} :
    ∀ {xs ys : List (PString × DynExpr)},
      xs.map Prod.fst = ys.map Prod.fst →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length),
        ValShapeSim abij lbij xs[i].2 ys[i].2) →
      ValShapeSimFields abij lbij xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by cases h
  | (k1, _) :: _, (k2, _) :: _, hkeys, hv => by
    injection hkeys with hk hr
    subst hk
    exact .cons k1 (hv 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (valShapeSimFields_of_getElem hr (fun i h1 h2 =>
        hv (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

theorem checkOpenOverrides_sem {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {fuel : Nat} {ΓK ΓR : List (List ColKey)} {sObj : Schema}
    (hwfK : WfKeyCtx ΓK = true)
    (hsObj : WfSubSchema Δ ΓK ΓR sObj = true)
    {updTys : List (PString × Ty)}
    (hsepUpd : SepTyFields ΓK ΓR updTys = true)
    (hexUpd : WfExtraFields Δ updTys = true)
    (hchk : checkOpenOverrides fuel sObj updTys = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    {uvs1 uvs2 : List (PString × DynExpr)}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hdist : distinctStrings (uvs1.map Prod.fst) = true)
    (hkeys1 : uvs1.map Prod.fst = updTys.map Prod.fst)
    (hkeys2 : uvs2.map Prod.fst = updTys.map Prod.fst)
    (hvals : ∀ (uIdx : Nat) (hu : uIdx < updTys.length) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
      interpSlice Δ R k ρT ρK ρR γ1 α1 updTys[uIdx].2 w uvs1[uIdx].2 uvs2[uIdx].2) :
    OpenRecUpdateValid Δ R k ρT ρK ρR γ1 α1 sObj.entries sObj.tail sObj.ordered w uvs1 uvs2 := by
  have hkeys12 : uvs1.map Prod.fst = uvs2.map Prod.fst := hkeys1.trans hkeys2.symm
  have hlen1 : uvs1.length = updTys.length := by
    have := congrArg List.length hkeys1; simpa using this
  have hshU : ValShapeSimFields (wBase w).allocBij (wBase w).locBij uvs1 uvs2 := by
    refine valShapeSimFields_of_getElem hkeys12 (fun i hi1 hi2 => ?_)
    have hu : i < updTys.length := hlen1 ▸ hi1
    exact (interpFam Δ R ρT ρK ρR γ1 α1 updTys[i].2).shape (hvals i hu hi1 hi2)
  cases hsEq : sObj with
  | mk es tl ord =>
    subst hsEq
    have hsObj0 := hsObj
    simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
      Bool.and_eq_true] at hsObj0
    have hpwObj := hsObj0.1.1.1.1.1
    have hnmObj := hsObj0.1.1.1.1.2
    have hkfObj := hsObj0.1.1.1.2
    have hexKfObj : WfExtraKeyFields Δ es = true := by simp [WfExtraKeyFields, hsObj0.2.1.1, hsObj0.2.2.1]
    have hChkIdx : ∀ (uIdx : Nat) (hu : uIdx < updTys.length),
        WfSubTy Δ ΓK ΓR updTys[uIdx].2 = true ∧
        ∃ tDecl,
          lookupColKey es (.lit updTys[uIdx].1) = some tDecl ∧
          WfSubTy Δ ΓK ΓR tDecl = true ∧
          noSurfaceMeth tDecl = true ∧
          ((noSurfaceMeth updTys[uIdx].2 = true ∧ SemSubCtx Δ R ΓK ΓR updTys[uIdx].2 tDecl) ∨
           (∃ selfU fnTy,
             updTys[uIdx].2 = .meth selfU fnTy ∧
             isCallableMethFnTy fnTy = true ∧
             SemSubCtx Δ R ΓK ΓR (.openRec (.mk es tl ord)) selfU ∧
             SemSubCtx Δ R ΓK ΓR fnTy tDecl)) := by
      clear hvals hshU hlen1 hkeys12 hkeys1 hkeys2 hdist
      induction updTys with
      | nil => intro _ hu; exact absurd hu (Nat.not_lt_zero _)
      | cons hd rest ih =>
        rcases hd with ⟨colK, uTy⟩
        simp only [SepTyFields, Bool.and_eq_true] at hsepUpd
        simp only [WfExtraFields, wfDataAritiesFields, wfMuClosedFields, Bool.and_eq_true] at hexUpd
        simp only [checkOpenOverrides, Bool.and_eq_true] at hchk
        intro uIdx hu
        cases uIdx with
        | zero =>
          dsimp only [List.getElem_cons_zero]
          have huWf : WfSubTy Δ ΓK ΓR uTy = true := by
            simp [WfSubTy, WfExtraTy, hsepUpd.1, hexUpd.1.1, hexUpd.2.1]
          cases hlk : lookupColKey es (.lit colK) with
          | none => have h0 := hchk.1; simp [Schema.entries, hlk] at h0
          | some tDecl =>
            have h0 := hchk.1
            simp only [Schema.entries, hlk] at h0
            have htDeclWf : WfSubTy Δ ΓK ΓR tDecl = true := by
              simp [WfSubTy, sepTy_of_lookupColKey hkfObj hlk, wfExtra_lookupColKey hexKfObj hlk]
            have hnmDecl : noSurfaceMeth tDecl = true := by
              have hmem := lookupColKey_mem hlk
              clear hchk h0 ih hsObj hsObj0 hpwObj hkfObj hexKfObj hlk
              induction es with
              | nil => cases hmem
              | cons ehd erest eih =>
                simp only [noSurfaceMethKeyFields, Bool.and_eq_true] at hnmObj
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact hnmObj.1
                · exact eih hnmObj.2 hrest
            refine ⟨huWf, tDecl, rfl, htDeclWf, hnmDecl, ?_⟩
            by_cases hnmU : noSurfaceMeth uTy = true
            · simp only [hnmU, ↓reduceIte] at h0
              exact Or.inl ⟨hnmU, fun {_ _ _ _ _ _ _ _ _} henv0 hT0 hR0 hv0 =>
                strictSubCheck_semSub hwfΔ hwfK huWf htDeclWf h0 henv0 hT0 hR0 hv0⟩
            · have hnmUF : noSurfaceMeth uTy = false := Bool.eq_false_iff.mpr hnmU
              simp only [hnmUF, Bool.false_eq_true, ↓reduceIte] at h0
              cases uTy with
              | meth selfU fnTy =>
                simp only [Bool.and_eq_true] at h0
                have huWf0 := huWf
                simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at huWf0
                have hselfWf : WfSubTy Δ ΓK ΓR selfU = true := by
                  simp [WfSubTy, WfExtraTy, huWf0.1.1.1, huWf0.2.1.1, huWf0.2.2.1]
                have hfnWf : WfSubTy Δ ΓK ΓR fnTy = true := by
                  simp [WfSubTy, WfExtraTy, huWf0.1.1.2, huWf0.2.1.2, huWf0.2.2.2]
                have hObjTyWf : WfSubTy Δ ΓK ΓR (.openRec (.mk es tl ord)) = true := hsObj
                exact Or.inr ⟨selfU, fnTy, rfl, huWf0.1.2,
                  fun {_ _ _ _ _ _ _ _ _} henv0 hT0 hR0 hv0 =>
                    strictValidSelfCheck_semSub hwfΔ hwfK rfl hObjTyWf hselfWf h0.1 henv0 hT0 hR0 hv0,
                  fun {_ _ _ _ _ _ _ _ _} henv0 hT0 hR0 hv0 =>
                    strictSubCheck_semSub hwfΔ hwfK hfnWf htDeclWf h0.2 henv0 hT0 hR0 hv0⟩
              | _ => cases h0
        | succ idx0 =>
          exact ih hsepUpd.2 (by simp [WfExtraFields, hexUpd.1.2, hexUpd.2.2]) hchk.2
            idx0 (Nat.lt_of_succ_lt_succ hu)
    refine ⟨hdist, hkeys12, hshU, fun uIdx hu1 hu2 => ?_⟩
    have hu : uIdx < updTys.length := hlen1 ▸ hu1
    have hkeyEq : uvs1[uIdx].1 = updTys[uIdx].1 := by
      have := congrArg (·[uIdx]?) hkeys1
      simp [List.getElem?_map, List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu] at this
      exact this
    obtain ⟨_, tDecl, hlkCk, _, hnmDecl, hdisj⟩ := hChkIdx uIdx hu
    have hsyn : lookupKeyFieldSyntax ρK es uvs1[uIdx].1 = some tDecl := by
      rw [hkeyEq]; exact henv.lookupColKey_to_syntax hpwObj hlkCk
    have hfaSem : openRecSemFamAt Δ R ρT ρK ρR γ1 α1 es tl uvs1[uIdx].1 =
        some (interpFam Δ R ρT ρK ρR γ1 α1 tDecl) := by
      unfold openRecSemFamAt; rw [hsyn]
    have hvU := hvals uIdx hu hu1 hu2
    refine ⟨interpFam Δ R ρT ρK ρR γ1 α1 tDecl, hfaSem, ?_⟩
    rcases hdisj with ⟨_, hsSub⟩ | ⟨selfU, fnTy, heqMeth, hcall, hsSelf, hsFn⟩
    · have htDecl := hsSub henv hT hR hvU
      obtain ⟨hm1, hm2⟩ := topSlice_not_methVal (noSurfaceMeth_semTop hnmDecl hT htDecl)
      exact Or.inl ⟨hm1, hm2, htDecl⟩
    · rw [heqMeth] at hvU
      dsimp only [interpSlice, interpFam] at hvU
      rw [rawInterp_meth] at hvU
      rcases hvU with ⟨_, ⟨ar, ub1, ub2, he1, he2⟩, hbodyM⟩
      have hT0 : ∀ F ∈ ρT, BoundedByTopUpTo Δ R 0 F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj (Nat.zero_le k))
      have hR0 : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R 0 rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj (Nat.zero_le k)),
          fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj (Nat.zero_le k))⟩
      have hcm : openRecCanBeMeth Δ R (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 es tl
          (wBase w).defs1 uvs1[uIdx].1 := by
        unfold openRecCanBeMeth
        rw [hsyn]
        let w0 : World 0 := truncLe (Nat.zero_le k) w
        exact ⟨w0, 0, .lit .nothing, .lit .nothing,
          congrArg BaseWorld.defs1 (wBase_truncLe (Nat.zero_le k) w),
          hsFn henv hT0 hR0 (callableMethFnTy_inhabit0 hcall)⟩
      refine Or.inr ⟨ar, ub1, ub2, he1, he2, hcm, ?_⟩
      intro i' hi wi hwi s1 s2 hsObjI
      have hile : i' ≤ k := Nat.le_of_lt hi
      have hTi : ∀ F ∈ ρT, BoundedByTopUpTo Δ R i' F :=
        fun F hF j hj => hT F hF j (Nat.le_trans hj hile)
      have hRi : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R i' rs :=
        fun rs hrs => ⟨(hR rs hrs).1, (hR rs hrs).2.1,
          fun p hp j hj => (hR rs hrs).2.2.1 p hp j (Nat.le_trans hj hile),
          fun Rt hrt j hj => (hR rs hrs).2.2.2 Rt hrt j (Nat.le_trans hj hile)⟩
      cases k with
      | zero => exact absurd hi (Nat.not_lt_zero _)
      | succ k' =>
        have hlt : i' ≤ k' := Nat.le_of_lt_succ hi
        have hwi' : WExt i' (truncLe hlt (trunc1 w)) wi := by
          rwa [← truncLe_succ_right hlt w]
        exact hsFn henv hTi hRi (hbodyM ar ub1 ub2 he1 he2 i' hlt wi hwi' s1 s2 (hsSelf henv hTi hRi hsObjI))

theorem wfSubTy_schemaSlushRetTy {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema} {u : Ty}
    (hs : WfSubSchema Δ ΓK ΓR s = true) (hu : WfSubTy Δ ΓK ΓR u = true) :
    WfSubTy Δ ΓK ΓR (schemaSlushRetTy s u) = true := by
  cases s with
  | mk es tl ord =>
    simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
      WfSubTy, WfExtraTy, Bool.and_eq_true] at hs hu
    have hsepL : SepTyList ΓK ΓR (u :: es.map Prod.snd) = true := by
      simp [SepTyList, hu.1, sepTyList_of_keyFields' hs.1.1.1.2]
    have hexL : WfExtraList Δ (u :: es.map Prod.snd) = true := by
      have hexEs := wfExtraList_of_keyFields (Δ := Δ) (es := es)
        (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hs.2.1.1, hs.2.2.1⟩)
      simp only [WfExtraList, Bool.and_eq_true] at hexEs
      simp [WfExtraList, wfDataAritiesList, wfMuClosedList, hu.2.1, hu.2.2, hexEs.1, hexEs.2]
    simp [schemaSlushRetTy, Schema.entries, WfSubTy, sepTy_joinTyList hsepL, wfExtra_joinTyList hexL]

theorem wfSubTy_schemaAllColsTy {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : WfSubSchema Δ ΓK ΓR s = true) :
    WfSubTy Δ ΓK ΓR (schemaAllColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | rvar _ => rfl
    | closed =>
      simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        Bool.and_eq_true] at hs
      have hsepL := sepTyList_of_keyFields' hs.1.1.1.2
      have hexL := wfExtraList_of_keyFields (Δ := Δ) (es := es)
        (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hs.2.1.1, hs.2.2.1⟩)
      simp [schemaAllColsTy, Schema.tail, Schema.entries, WfSubTy, sepTy_joinTyList hsepL, wfExtra_joinTyList hexL]
    | slush u =>
      have hs0 := hs
      simp only [WfSubSchema, SepSchema, SepRowTail, WfExtraSchema, wfDataAritiesSchema,
        wfDataAritiesRowTail, wfMuClosedSchema, wfMuClosedRowTail, Bool.and_eq_true] at hs0
      have hu : WfSubTy Δ ΓK ΓR u = true := by
        simp [WfSubTy, WfExtraTy, hs0.1.1.2.1, hs0.2.1.2, hs0.2.2.2]
      exact wfSubTy_schemaSlushRetTy hs hu

theorem wfSubTy_schemaTailColsTy {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : WfSubSchema Δ ΓK ΓR s = true) :
    WfSubTy Δ ΓK ΓR (schemaTailColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | closed | rvar _ => rfl
    | slush u =>
      simp only [WfSubSchema, SepSchema, SepRowTail, WfExtraSchema, wfDataAritiesSchema,
        wfDataAritiesRowTail, wfMuClosedSchema, wfMuClosedRowTail, Bool.and_eq_true] at hs
      simp [schemaTailColsTy, Schema.tail, WfSubTy, WfExtraTy, hs.1.1.2.1, hs.2.1.2, hs.2.2.2]

theorem row_lookup_schemaSlushRetTy {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {es : List (ColKey × Ty)} {u : Ty} {ord : Bool}
    (hs : WfSubSchema Δ ΓK ΓR (.mk es (.slush u) ord) = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    {v1 v2 : DynExpr}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hrow : interpSlice Δ R k ρT ρK ρR γ1 α1 (.row (.mk es (.slush u) ord)) w v1 v2) :
    ∃ id1 id2 fs1 fs2,
      v1 = .rowLit (some id1) fs1 ∧
      v2 = .rowLit (some id2) fs2 ∧
      fs1.map Prod.fst = fs2.map Prod.fst ∧
      ∀ (col : PString) (fv1 fv2 : DynExpr),
        lookupDynFieldExpr fs1 col = some fv1 →
        lookupDynFieldExpr fs2 col = some fv2 →
        interpSlice Δ R k ρT ρK ρR γ1 α1 (schemaSlushRetTy (.mk es (.slush u) ord) u) w fv1 fv2 := by
  simp only [WfSubSchema, SepSchema, SepRowTail, WfExtraSchema, wfDataAritiesSchema,
    wfDataAritiesRowTail, wfMuClosedSchema, wfMuClosedRowTail, Bool.and_eq_true] at hs
  have hsepL : SepTyList ΓK ΓR (u :: es.map Prod.snd) = true := by
    simp [SepTyList, hs.1.1.2.1, sepTyList_of_keyFields' hs.1.1.1.2]
  have hexL : WfExtraList Δ (u :: es.map Prod.snd) = true := by
    have hexEs := wfExtraList_of_keyFields (Δ := Δ) (es := es)
      (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hs.2.1.1, hs.2.2.1⟩)
    simp only [WfExtraList, Bool.and_eq_true] at hexEs
    simp [WfExtraList, wfDataAritiesList, wfMuClosedList, hs.2.1.2, hs.2.2.2, hexEs.1, hexEs.2]
  dsimp only [interpSlice, interpFam] at hrow
  rw [rawInterp_row] at hrow
  rcases hrow with ⟨_, id1, id2, fs1, fs2, hv1, hv2, _, hkeys, _, hexp, htail⟩
  refine ⟨id1, id2, fs1, fs2, hv1, hv2, hkeys, fun col fv1 fv2 hf1 hf2 => ?_⟩
  cases hsyn : lookupKeyFieldSyntax ρK es col with
  | some ft =>
    obtain ⟨fv1', fv2', hf1', hf2', hft⟩ := hexp col ft hsyn
    rw [hf1] at hf1'; rw [hf2] at hf2'
    rcases Option.some.inj hf1' with rfl
    rcases Option.some.inj hf2' with rfl
    obtain ⟨ck, hmemCk, _⟩ := lookupKeyFieldSyntax_mem hsyn
    have hmemL : ft ∈ u :: es.map Prod.snd :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(ck, ft), hmemCk, rfl⟩)
    exact mem_joinTyList_semSub hwfΔ hwfK hsepL hexL hmemL henv hT hR hft
  | none =>
    have huRel := htail col fv1 fv2 hsyn hf1 hf2
    exact mem_joinTyList_semSub hwfΔ hwfK hsepL hexL List.mem_cons_self henv hT hR huRel

theorem table_cell_schemaSlushRetTy {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {es : List (ColKey × Ty)} {u : Ty} {ord : Bool}
    (hs : WfSubSchema Δ ΓK ΓR (.mk es (.slush u) ord) = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    {cols : List PString} {rs1 rs2 : List (List DynExpr)} {id1 id2 : Option Nat}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (htbl : interpSlice Δ R k ρT ρK ρR γ1 α1 (.table (.mk es (.slush u) ord)) w
      (.tableLit id1 cols rs1) (.tableLit id2 cols rs2))
    {cIdx rIdx : Nat} (hc : cIdx < cols.length)
    (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (schemaSlushRetTy (.mk es (.slush u) ord) u) w
      rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
  simp only [WfSubSchema, SepSchema, SepRowTail, WfExtraSchema, wfDataAritiesSchema,
    wfDataAritiesRowTail, wfMuClosedSchema, wfMuClosedRowTail, Bool.and_eq_true] at hs
  have hsepL : SepTyList ΓK ΓR (u :: es.map Prod.snd) = true := by
    simp [SepTyList, hs.1.1.2.1, sepTyList_of_keyFields' hs.1.1.1.2]
  have hexL : WfExtraList Δ (u :: es.map Prod.snd) = true := by
    have hexEs := wfExtraList_of_keyFields (Δ := Δ) (es := es)
      (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hs.2.1.1, hs.2.2.1⟩)
    simp only [WfExtraList, Bool.and_eq_true] at hexEs
    simp [WfExtraList, wfDataAritiesList, wfMuClosedList, hs.2.1.2, hs.2.2.2, hexEs.1, hexEs.2]
  dsimp only [interpSlice, interpFam] at htbl
  rw [rawInterp_table] at htbl
  rcases htbl with ⟨_, id1', id2', cols', rs1', rs2', hv1, hv2, hdist, _, _, _, hexp, htail⟩
  injection hv1 with _ hcols1 hrs1
  injection hv2 with _ _ hrs2
  subst hcols1; subst hrs1; subst hrs2
  cases hsyn : lookupKeyFieldSyntax ρK es cols[cIdx] with
  | some ft =>
    obtain ⟨cIdx1, hc1', hce1, hcells⟩ := hexp cols[cIdx] ft hsyn
    have hIdxEq : cIdx1 = cIdx := distinctStrings_idx_unique hc1' hc hdist hce1
    subst hIdxEq
    obtain ⟨ck, hmemCk, _⟩ := lookupKeyFieldSyntax_mem hsyn
    have hmemL : ft ∈ u :: es.map Prod.snd :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(ck, ft), hmemCk, rfl⟩)
    exact mem_joinTyList_semSub hwfΔ hwfK hsepL hexL hmemL henv hT hR
      (hcells rIdx hr1 hr2 hc1 hc2)
  | none =>
    exact mem_joinTyList_semSub hwfΔ hwfK hsepL hexL List.mem_cons_self henv hT hR
      (htail cIdx hc hsyn rIdx hr1 hr2 hc1 hc2)

theorem table_cell_schemaAllColsTy {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {s : Schema} (hs : WfSubSchema Δ ΓK ΓR s = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    {cols : List PString} {rs1 rs2 : List (List DynExpr)} {id1 id2 : Option Nat}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (htbl : interpSlice Δ R k ρT ρK ρR γ1 α1 (.table s) w
      (.tableLit id1 cols rs1) (.tableLit id2 cols rs2))
    {cIdx rIdx : Nat} (hc : cIdx < cols.length)
    (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (schemaAllColsTy s) w
      rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | slush u =>
      exact table_cell_schemaSlushRetTy hwfΔ hwfK hs henv hT hR htbl hc hr1 hr2 hc1 hc2
    | rvar _ =>
      dsimp only [schemaAllColsTy, Schema.tail, interpSlice, interpFam] at htbl ⊢
      rw [rawInterp_table] at htbl
      rcases htbl with ⟨_, _, _, cols', rs1', rs2', hv1, hv2, _, _, htopC, _⟩
      injection hv1 with _ hcols1 hrs1
      injection hv2 with _ _ hrs2
      subst hcols1; subst hrs1; subst hrs2
      rw [rawInterp_top_env]
      exact (htopC rIdx hr1 hr2).2.2 cIdx hc1 hc2
    | closed =>
      simp only [WfSubSchema, SepSchema, WfExtraSchema, wfDataAritiesSchema, wfMuClosedSchema,
        Bool.and_eq_true] at hs
      have hsepL := sepTyList_of_keyFields' hs.1.1.1.2
      have hexL := wfExtraList_of_keyFields (Δ := Δ) (es := es)
        (by rw [WfExtraKeyFields, Bool.and_eq_true]; exact ⟨hs.2.1.1, hs.2.2.1⟩)
      dsimp only [schemaAllColsTy, Schema.tail, Schema.entries, interpSlice, interpFam] at htbl ⊢
      rw [rawInterp_table] at htbl
      rcases htbl with ⟨_, _, _, cols', rs1', rs2', hv1, hv2, hdist, _, _, _, hexp, htail⟩
      injection hv1 with _ hcols1 hrs1
      injection hv2 with _ _ hrs2
      subst hcols1; subst hrs1; subst hrs2
      have his := htail cIdx hc
      cases hsyn : lookupKeyFieldSyntax ρK es cols[cIdx] with
      | none => rw [hsyn] at his; cases his
      | some ft =>
        obtain ⟨cIdx1, hc1', hce1, hcells⟩ := hexp cols[cIdx] ft hsyn
        have hIdxEq : cIdx1 = cIdx := distinctStrings_idx_unique hc1' hc hdist hce1
        subst hIdxEq
        obtain ⟨ck, hmemCk, _⟩ := lookupKeyFieldSyntax_mem hsyn
        have hmemL : ft ∈ es.map Prod.snd := List.mem_map.mpr ⟨(ck, ft), hmemCk, rfl⟩
        exact mem_joinTyList_semSub hwfΔ hwfK hsepL hexL hmemL henv hT hR
          (hcells rIdx hr1 hr2 hc1 hc2)

theorem table_tailCell_schemaTailColsTy {Δ : Adts} {R : Refines}
    {s : Schema}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {w : World k}
    {cols : List PString} {rs1 rs2 : List (List DynExpr)} {id1 id2 : Option Nat}
    (htbl : interpSlice Δ R k ρT ρK ρR γ1 α1 (.table s) w
      (.tableLit id1 cols rs1) (.tableLit id2 cols rs2))
    {cIdx rIdx : Nat} (hc : cIdx < cols.length)
    (hnone : lookupKeyFieldSyntax ρK s.entries cols[cIdx] = none)
    (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length) :
    interpSlice Δ R k ρT ρK ρR γ1 α1 (schemaTailColsTy s) w
      rs1[rIdx][cIdx] rs2[rIdx][cIdx] := by
  cases s with
  | mk es tl ord =>
    dsimp only [Schema.entries] at hnone
    dsimp only [interpSlice, interpFam] at htbl
    rw [rawInterp_table] at htbl
    rcases htbl with ⟨_, _, _, cols', rs1', rs2', hv1, hv2, _, _, htopC, _, _, htail⟩
    injection hv1 with _ hcols1 hrs1
    injection hv2 with _ _ hrs2
    subst hcols1; subst hrs1; subst hrs2
    cases tl with
    | closed =>
      have his := htail cIdx hc
      rw [hnone] at his; cases his
    | slush u =>
      exact htail cIdx hc hnone rIdx hr1 hr2 hc1 hc2
    | rvar _ =>
      dsimp only [schemaTailColsTy, Schema.tail, interpSlice, interpFam]
      rw [rawInterp_top_env]
      exact (htopC rIdx hr1 hr2).2.2 cIdx hc1 hc2

end StaticPyretVerify
