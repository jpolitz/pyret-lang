import StaticPyretVerify.CastUpgradeCompat

namespace StaticPyretVerify

open StaticPyret

private theorem genValIdxMapKeyFields_fst' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)),
      (genValIdxMapKeyFields drop remap d pol es).map Prod.fst = es.map Prod.fst
  | [] => rfl
  | (ck, _) :: rest => congrArg (ck :: ·) (genValIdxMapKeyFields_fst' drop remap d pol rest)

private theorem genValIdxMapKeyFields_all_fst' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) (p : ColKey → Bool) :
    ∀ (es : List (ColKey × Ty)),
      (genValIdxMapKeyFields drop remap d pol es).all (fun (ck, _) => p ck) =
        es.all (fun (ck, _) => p ck)
  | [] => rfl
  | (ck, _) :: rest =>
    congrArg (p ck && ·) (genValIdxMapKeyFields_all_fst' drop remap d pol p rest)

private theorem noSurfaceMeth_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) (t : Ty),
      noSurfaceMeth (genValIdxMap drop remap d pol t) = noSurfaceMeth t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .arrow _ _ | _, _, .meth _ _ | _, _, .mu _
  | _, _, .tuple _ | _, _, .table _ | _, _, .row _
  | _, _, .ref _ | _, _, .rawArray _ | _, _, .data _ _ => rfl
  | _, _, .record _ | _, _, .openRec _ => by dsimp only [genValIdxMap]; split <;> rfl
  | d, pol, .forall_ b | d, pol, .forallKey _ b | d, pol, .forallRow _ b =>
    noSurfaceMeth_genValIdxMap' drop remap d pol b
  | d, pol, .refine _ _ _ u => by
    dsimp only [genValIdxMap]
    split <;> exact noSurfaceMeth_genValIdxMap' drop remap d pol u
  | d, pol, .union a b => by
    simp [genValIdxMap, noSurfaceMeth,
      noSurfaceMeth_genValIdxMap' drop remap d pol a,
      noSurfaceMeth_genValIdxMap' drop remap d pol b]

private theorem noSurfaceMethKeyFields_genValIdxMap' (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)),
      noSurfaceMethKeyFields (genValIdxMapKeyFields drop remap d pol es) = noSurfaceMethKeyFields es
  | [] => rfl
  | (_, t) :: rest => by
    simp [genValIdxMapKeyFields, noSurfaceMethKeyFields,
      noSurfaceMeth_genValIdxMap' drop remap d pol t,
      noSurfaceMethKeyFields_genValIdxMap' drop remap d pol rest]

private theorem isCallableMethFnTy_genValIdxMap' (drop : Nat → List ValIndex → Bool)
    (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {t : Ty},
      isCallableMethFnTy t = true → isCallableMethFnTy (genValIdxMap drop remap d pol t) = true
  | _, _, .arrow _ _, _ => rfl
  | d, pol, .forall_ b, h | d, pol, .forallKey _ b, h | d, pol, .forallRow _ b, h =>
    isCallableMethFnTy_genValIdxMap' drop remap d pol (t := b) h
  | _, _, .num, h | _, _, .str, h | _, _, .singStr _, h | _, _, .bool, h | _, _, .nothing, h
  | _, _, .top, h | _, _, .bot, h | _, _, .tvar _, h | _, _, .meth _ _, h | _, _, .mu _, h
  | _, _, .tuple _, h | _, _, .record _, h | _, _, .openRec _, h | _, _, .table _, h
  | _, _, .row _, h | _, _, .ref _, h | _, _, .rawArray _, h | _, _, .data _ _, h
  | _, _, .refine _ _ _ _, h | _, _, .union _ _, h => by cases h

mutual
theorem sepTy_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {t : Ty},
      SepTy ΓK ΓR t = true → SepTy ΓK ΓR (genValIdxMap drop remap d pol t) = true
  | _, _, _, _, .num, _ | _, _, _, _, .str, _ | _, _, _, _, .singStr _, _
  | _, _, _, _, .bool, _ | _, _, _, _, .nothing, _ | _, _, _, _, .top, _
  | _, _, _, _, .bot, _ | _, _, _, _, .tvar _, _ => rfl
  | _, _, _, _, .mu _, h => h
  | _, _, d, pol, .arrow ps r, h => by
    simp [SepTy, genValIdxMap] at h ⊢
    exact ⟨sepTyList_genValIdxMap' drop remap (d + 1) (flipEscapePol pol) h.1,
      sepTy_genValIdxMap' drop remap (d + 1) pol h.2⟩
  | _, _, d, pol, .meth s fn, h => by
    simp only [SepTy, genValIdxMap, Bool.and_eq_true] at h ⊢
    exact ⟨⟨sepTy_genValIdxMap' drop remap d (flipEscapePol pol) h.1.1,
      sepTy_genValIdxMap' drop remap d pol h.1.2⟩,
      isCallableMethFnTy_genValIdxMap' drop remap d pol h.2⟩
  | _, _, d, pol, .forall_ b, h | _, _, d, pol, .forallKey _ b, h | _, _, d, pol, .forallRow _ b, h =>
    sepTy_genValIdxMap' drop remap d pol (t := b) h
  | _, _, d, pol, .tuple ts, h => sepTyList_genValIdxMap' drop remap d pol (ts := ts) h
  | _, _, d, pol, .record fs, h => by
    simp only [genValIdxMap]
    split
    · exact sepTyFields_genValIdxMap' drop remap d pol (fs := fs) h
    · exact h
  | _, _, d, _, .openRec s, h => by
    simp only [genValIdxMap]
    split
    · exact sepSchema_genValIdxMap' drop remap d .inv (s := s) h
    · exact h
  | _, _, d, pol, .table s, h | _, _, d, pol, .row s, h =>
    sepSchema_genValIdxMap' drop remap d pol (s := s) h
  | _, _, d, _, .ref t, h | _, _, d, _, .rawArray t, h =>
    sepTy_genValIdxMap' drop remap d .inv (t := t) h
  | _, _, d, pol, .data _ args, h => sepTyVars_genValIdxMap' drop remap d pol (vs := args) h
  | _, _, d, pol, .refine _ args _ u, h => by
    simp only [SepTy, Bool.and_eq_true] at h
    simp only [genValIdxMap]
    split
    · exact sepTy_genValIdxMap' drop remap d pol (t := u) h.2
    · simp only [SepTy, Bool.and_eq_true]
      exact ⟨sepTyVars_genValIdxMap' drop remap d pol (vs := args) h.1,
        sepTy_genValIdxMap' drop remap d pol (t := u) h.2⟩
  | _, _, d, pol, .union a b, h => by
    simp [SepTy, genValIdxMap] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d pol h.1, sepTy_genValIdxMap' drop remap d pol h.2⟩

theorem sepRowTail_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {tl : RowTail},
      SepRowTail ΓK ΓR tl = true → SepRowTail ΓK ΓR (genValIdxMapRowTail drop remap d pol tl) = true
  | _, _, _, _, .closed, _ | _, _, _, _, .rvar _, _ => rfl
  | _, _, d, pol, .slush t, h => by
    simp [SepRowTail, genValIdxMapRowTail, noSurfaceMeth_genValIdxMap'] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d pol h.1, h.2⟩

theorem sepSchema_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {s : Schema},
      SepSchema ΓK ΓR s = true → SepSchema ΓK ΓR (genValIdxMapSchema drop remap d pol s) = true
  | _, _, d, pol, .mk es tl ord, h => by
    simp only [SepSchema, genValIdxMapSchema, genValIdxMapKeyFields_fst',
      noSurfaceMethKeyFields_genValIdxMap', Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, sepKeyFields_genValIdxMap' drop remap d pol h.1.1.2⟩,
      sepRowTail_genValIdxMap' drop remap d pol h.1.2⟩, ?_⟩
    cases tl with
    | closed => trivial
    | slush _ => exact h.2
    | rvar _ =>
      dsimp only [genValIdxMapRowTail] at h ⊢
      rw [genValIdxMapKeyFields_all_fst']
      exact h.2

theorem sepKeyFields_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      SepKeyFields ΓK ΓR es = true → SepKeyFields ΓK ΓR (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (_, t) :: rest, h => by
    simp [SepKeyFields, genValIdxMapKeyFields] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d pol h.1, sepKeyFields_genValIdxMap' drop remap d pol h.2⟩

theorem sepTyList_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {ts : List Ty},
      SepTyList ΓK ΓR ts = true → SepTyList ΓK ΓR (genValIdxMapList drop remap d pol ts) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, t :: ts, h => by
    simp [SepTyList, genValIdxMapList] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d pol h.1, sepTyList_genValIdxMap' drop remap d pol h.2⟩

theorem sepTyFields_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      SepTyFields ΓK ΓR fs = true → SepTyFields ΓK ΓR (genValIdxMapFields drop remap d pol fs) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (_, t) :: rest, h => by
    simp [SepTyFields, genValIdxMapFields] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d pol h.1, sepTyFields_genValIdxMap' drop remap d pol h.2⟩

theorem sepTyVars_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      SepTyVars ΓK ΓR vs = true → SepTyVars ΓK ΓR (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (v, t) :: rest, h => by
    simp [SepTyVars, genValIdxMapVarList] at h ⊢
    exact ⟨sepTy_genValIdxMap' drop remap d (combineEscapePol pol v) h.1,
      sepTyVars_genValIdxMap' drop remap d pol h.2⟩
end

mutual
theorem freeFrom_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {t : Ty},
      freeFrom nt nk nr t = true → freeFrom nt nk nr (genValIdxMap drop remap d pol t) = true
  | _, _, _, _, _, .num, _ | _, _, _, _, _, .str, _ | _, _, _, _, _, .bool, _
  | _, _, _, _, _, .nothing, _ | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ => rfl
  | _, _, _, _, _, .singStr _, h | _, _, _, _, _, .tvar _, h | _, _, _, _, _, .mu _, h => h
  | _, _, _, d, pol, .arrow ps r, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFromList_genValIdxMap' drop remap (d + 1) (flipEscapePol pol) h.1,
      freeFrom_genValIdxMap' drop remap (d + 1) pol h.2⟩
  | _, _, _, d, pol, .meth s fn, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFrom_genValIdxMap' drop remap d (flipEscapePol pol) h.1,
      freeFrom_genValIdxMap' drop remap d pol h.2⟩
  | _, _, _, d, pol, .forall_ b, h => freeFrom_genValIdxMap' drop remap d pol (t := b) h
  | _, _, _, d, pol, .forallKey _ b, h | _, _, _, d, pol, .forallRow _ b, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨h.1, freeFrom_genValIdxMap' drop remap d pol (t := b) h.2⟩
  | _, _, _, d, pol, .tuple ts, h => freeFromList_genValIdxMap' drop remap d pol (ts := ts) h
  | _, _, _, d, pol, .record fs, h => by
    simp only [genValIdxMap]
    split
    · exact freeFromFields_genValIdxMap' drop remap d pol (fs := fs) h
    · exact h
  | _, _, _, d, _, .openRec s, h => by
    simp only [genValIdxMap]
    split
    · exact freeFromSchema_genValIdxMap' drop remap d .inv (s := s) h
    · exact h
  | _, _, _, d, pol, .table s, h | _, _, _, d, pol, .row s, h =>
    freeFromSchema_genValIdxMap' drop remap d pol (s := s) h
  | _, _, _, d, _, .ref t, h | _, _, _, d, _, .rawArray t, h =>
    freeFrom_genValIdxMap' drop remap d .inv (t := t) h
  | _, _, _, d, pol, .data _ args, h => freeFromVars_genValIdxMap' drop remap d pol (vs := args) h
  | _, _, _, d, pol, .refine _ args _ u, h => by
    simp only [freeFrom, Bool.and_eq_true] at h
    simp only [genValIdxMap]
    split
    · exact freeFrom_genValIdxMap' drop remap d pol (t := u) h.2
    · simp only [freeFrom, Bool.and_eq_true]
      exact ⟨freeFromVars_genValIdxMap' drop remap d pol (vs := args) h.1,
        freeFrom_genValIdxMap' drop remap d pol (t := u) h.2⟩
  | _, _, _, d, pol, .union a b, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFrom_genValIdxMap' drop remap d pol h.1, freeFrom_genValIdxMap' drop remap d pol h.2⟩

theorem freeFromRowTail_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {tl : RowTail},
      freeFromRowTail nt nk nr tl = true → freeFromRowTail nt nk nr (genValIdxMapRowTail drop remap d pol tl) = true
  | _, _, _, _, _, .closed, _ => rfl
  | _, _, _, _, _, .rvar _, h => h
  | _, _, _, d, pol, .slush t, h => freeFrom_genValIdxMap' drop remap d pol (t := t) h

theorem freeFromSchema_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {s : Schema},
      freeFromSchema nt nk nr s = true → freeFromSchema nt nk nr (genValIdxMapSchema drop remap d pol s) = true
  | _, _, _, d, pol, .mk es tl _, h => by
    simp [freeFromSchema, genValIdxMapSchema] at h ⊢
    exact ⟨freeFromKeyFields_genValIdxMap' drop remap d pol h.1,
      freeFromRowTail_genValIdxMap' drop remap d pol h.2⟩

theorem freeFromKeyFields_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es = true → freeFromKeyFields nt nk nr (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (_, t) :: rest, h => by
    simp [freeFromKeyFields, genValIdxMapKeyFields] at h ⊢
    exact ⟨⟨h.1.1, freeFrom_genValIdxMap' drop remap d pol h.1.2⟩,
      freeFromKeyFields_genValIdxMap' drop remap d pol h.2⟩

theorem freeFromList_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {ts : List Ty},
      freeFromList nt nk nr ts = true → freeFromList nt nk nr (genValIdxMapList drop remap d pol ts) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, t :: ts, h => by
    simp [freeFromList, genValIdxMapList] at h ⊢
    exact ⟨freeFrom_genValIdxMap' drop remap d pol h.1, freeFromList_genValIdxMap' drop remap d pol h.2⟩

theorem freeFromFields_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      freeFromFields nt nk nr fs = true → freeFromFields nt nk nr (genValIdxMapFields drop remap d pol fs) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (_, t) :: rest, h => by
    simp [freeFromFields, genValIdxMapFields] at h ⊢
    exact ⟨freeFrom_genValIdxMap' drop remap d pol h.1, freeFromFields_genValIdxMap' drop remap d pol h.2⟩

theorem freeFromVars_genValIdxMap' (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      freeFromVars nt nk nr vs = true → freeFromVars nt nk nr (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (v, t) :: rest, h => by
    simp [freeFromVars, genValIdxMapVarList] at h ⊢
    exact ⟨freeFrom_genValIdxMap' drop remap d (combineEscapePol pol v) h.1,
      freeFromVars_genValIdxMap' drop remap d pol h.2⟩
end

theorem sepTy_shiftValTy' {ΓK ΓR : List (List ColKey)} (n : Nat) {t : Ty}
    (h : SepTy ΓK ΓR t = true) : SepTy ΓK ΓR (shiftValTy n t) = true := by
  unfold shiftValTy
  split
  · exact h
  · rw [mapValIdxInTy_eq_genVal]; exact sepTy_genValIdxMap' _ _ 0 .inv h

theorem sepTyList_map_shiftValTy' {ΓK ΓR : List (List ColKey)} (n : Nat) :
    ∀ {ts : List Ty}, SepTyList ΓK ΓR ts = true → SepTyList ΓK ΓR (ts.map (shiftValTy n)) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [SepTyList, List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨sepTy_shiftValTy' n h.1, sepTyList_map_shiftValTy' n h.2⟩

theorem sepTy_openArrowTy' {ΓK ΓR : List (List ColKey)} (m td : Nat) {t : Ty}
    (h : SepTy ΓK ΓR t = true) : SepTy ΓK ΓR (openArrowTy m td t) = true := by
  unfold openArrowTy
  rw [mapValIdxInTy_eq_genVal]; exact sepTy_genValIdxMap' _ _ 0 .inv h

theorem sepTyList_map_openArrowTy' {ΓK ΓR : List (List ColKey)} (m td : Nat) :
    ∀ {ts : List Ty}, SepTyList ΓK ΓR ts = true → SepTyList ΓK ΓR (ts.map (openArrowTy m td)) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [SepTyList, List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨sepTy_openArrowTy' m td h.1, sepTyList_map_openArrowTy' m td h.2⟩

theorem freeFrom_shiftValTy' {nt nk nr : Nat} (n : Nat) {t : Ty}
    (h : freeFrom nt nk nr t = true) : freeFrom nt nk nr (shiftValTy n t) = true := by
  unfold shiftValTy
  split
  · exact h
  · rw [mapValIdxInTy_eq_genVal]; exact freeFrom_genValIdxMap' _ _ 0 .inv h

theorem freeFromList_map_shiftValTy' {nt nk nr : Nat} (n : Nat) :
    ∀ {ts : List Ty}, freeFromList nt nk nr ts = true → freeFromList nt nk nr (ts.map (shiftValTy n)) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [freeFromList, List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨freeFrom_shiftValTy' n h.1, freeFromList_map_shiftValTy' n h.2⟩

theorem freeFrom_openArrowTy' {nt nk nr : Nat} (m td : Nat) {t : Ty}
    (h : freeFrom nt nk nr t = true) : freeFrom nt nk nr (openArrowTy m td t) = true := by
  unfold openArrowTy
  rw [mapValIdxInTy_eq_genVal]; exact freeFrom_genValIdxMap' _ _ 0 .inv h

theorem freeFromList_map_openArrowTy' {nt nk nr : Nat} (m td : Nat) :
    ∀ {ts : List Ty}, freeFromList nt nk nr ts = true → freeFromList nt nk nr (ts.map (openArrowTy m td)) = true
  | [], _ => rfl
  | _ :: _, h => by
    simp only [freeFromList, List.map_cons, Bool.and_eq_true] at h ⊢
    exact ⟨freeFrom_openArrowTy' m td h.1, freeFromList_map_openArrowTy' m td h.2⟩

theorem wfSubTy_substArrowParams {Δ : Adts} {ΓK ΓR : List (List ColKey)}
    (actuals : List (Option ValIndex)) (td : Nat) (pol : EscapePol) {t : Ty}
    (h : WfSubTy Δ ΓK ΓR t = true) :
    WfSubTy Δ ΓK ΓR (substArrowParamsInTy actuals td pol t) = true := by
  simp only [WfSubTy, Bool.and_eq_true] at h ⊢
  rw [substArrowParamsInTy_eq_genVal actuals td pol t]
  exact ⟨sepTy_genValIdxMap' _ _ td pol h.1, wfExtra_genValIdxMap _ _ td pol h.2⟩

theorem wfSubTy_substArrowParamsList_getElem {Δ : Adts} {ΓK ΓR : List (List ColKey)}
    (actuals : List (Option ValIndex)) (td : Nat) (pol : EscapePol) :
    ∀ {ts : List Ty} (i : Nat) (hi : i < (substArrowParamsInTyList actuals td pol ts).length),
      SepTyList ΓK ΓR ts = true →
      WfExtraList Δ ts = true →
      WfSubTy Δ ΓK ΓR ((substArrowParamsInTyList actuals td pol ts)[i]'hi) = true
  | [], _, hi, _, _ => nomatch hi
  | t :: rest, 0, _, hsep, hex => by
    simp only [SepTyList, WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hsep hex
    exact wfSubTy_substArrowParams actuals td pol (by simp [WfSubTy, WfExtraTy, hsep.1, hex.1.1, hex.2.1])
  | _ :: rest, i + 1, hi, hsep, hex => by
    simp only [SepTyList, WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hsep hex
    exact wfSubTy_substArrowParamsList_getElem actuals td pol (ts := rest) i
      (Nat.lt_of_succ_lt_succ hi) hsep.2 (by simp [WfExtraList, hex.1.2, hex.2.2])

theorem isDynVal_of_isValWrapper {Δ : Adts} (γ : List DynExpr) :
    ∀ {e : Expr}, isValWrapper e = true → isDynVal (dynSubstList Δ γ (eraseExpr e)) = true
  | .lit _, _ | .lam _ _, _ | .recLam _ _ _ _, _ | .methVal _ _, _ => rfl
  | .adtCtor _ _ _ (some _) [], _ => rfl
  | .tyLam e, h | .keyLam _ e, h | .rowLam _ e, h | .fold _ e, h | .sub e _, h
  | .tyApp e _, h | .keyApp e _, h | .rowApp e _, h | .unfold e, h | .instFields e _, h =>
    isDynVal_of_isValWrapper γ (e := e) h
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tuple _ _, h | .tupleGet _ _, h
  | .record _ _, h | .recExtend _ _, h | .getField _ _, h | .getFieldDirect _ _, h
  | .rowLit _ _, h | .rowLit1 _ _, h | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h
  | .rowColNameN _ _, h | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h
  | .tableLen _, h | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h
  | .tableCell _ _ _, h | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h
  | .tableAddRow _ _, h | .tableStack _ _, h | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h
  | .tableDrop _ _, h | .tableRename _ _ _, h | .tableSelect _ _, h | .refVal _, h
  | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h | .arrVal _, h
  | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ none _, h | .adtCtor _ _ _ (some _) (_ :: _), h
  | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h | .asTag _ _ _, h
  | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h
  | .seq _ _, h | .tryCatch _ _, h | .raise _, h | .unverifiedCast _ _ _ _, h
  | .verifiedCast _ _ _ _, h => by simp [isValWrapper] at h

theorem VerifiedUpgrade.isValWrapper_eq {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact} {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      isValWrapper e2 = isValWrapper e1
  | _, _, _, _, _, _, _, .lit | _, _, _, _, _, _, _, .lam _
  | _, _, _, _, _, _, _, .recLam _ | _, _, _, _, _, _, _, .methVal _ => rfl
  | _, _, _, _, _, _, _, .tyLam h | _, _, _, _, _, _, _, .keyLam h
  | _, _, _, _, _, _, _, .rowLam h | _, _, _, _, _, _, _, .fold h
  | _, _, _, _, _, _, _, .sub h | _, _, _, _, _, _, _, .tyApp h
  | _, _, _, _, _, _, _, .keyApp h | _, _, _, _, _, _, _, .rowApp h
  | _, _, _, _, _, _, _, .unfold h | _, _, _, _, _, _, _, .instFields h =>
    h.isValWrapper_eq
  | _, _, _, _, _, .adtCtor _ _ _ alloc _, _, .adtCtor hl => by
    cases alloc with
    | none => rfl
    | some _ => cases hl <;> rfl
  | _, _, _, _, _, _, _, .bvar | _, _, _, _, _, _, _, .gvar
  | _, _, _, _, _, _, _, .letrec _ _ | _, _, _, _, _, _, _, .tuple _
  | _, _, _, _, _, _, _, .tupleGet _ | _, _, _, _, _, _, _, .record _
  | _, _, _, _, _, _, _, .recExtend _ _ | _, _, _, _, _, _, _, .getField _
  | _, _, _, _, _, _, _, .getFieldDirect _ | _, _, _, _, _, _, _, .rowLit _
  | _, _, _, _, _, _, _, .rowLit1 _ _ | _, _, _, _, _, _, _, .rowGet _ _
  | _, _, _, _, _, _, _, .rowHas _ _ | _, _, _, _, _, _, _, .rowColCount _
  | _, _, _, _, _, _, _, .rowColNameN _ _ | _, _, _, _, _, _, _, .tableLit _
  | _, _, _, _, _, _, _, .tableEmpty1 _ | _, _, _, _, _, _, _, .tableEmptyFromRow _
  | _, _, _, _, _, _, _, .tableLen _ | _, _, _, _, _, _, _, .tableColCount _
  | _, _, _, _, _, _, _, .tableColNameN _ _ | _, _, _, _, _, _, _, .tableRowN _ _
  | _, _, _, _, _, _, _, .tableCell _ _ _ | _, _, _, _, _, _, _, .tableCellIndex _ _ _
  | _, _, _, _, _, _, _, .tableRow _ _ | _, _, _, _, _, _, _, .tableEmpty _
  | _, _, _, _, _, _, _, .tableAddRow _ _ | _, _, _, _, _, _, _, .tableStack _ _
  | _, _, _, _, _, _, _, .tableHConcat _ _ | _, _, _, _, _, _, _, .tableReplaceCol _ _ _
  | _, _, _, _, _, _, _, .tableDrop _ _ | _, _, _, _, _, _, _, .tableRename _ _ _
  | _, _, _, _, _, _, _, .tableSelect _ _ | _, _, _, _, _, _, _, .allocRef _
  | _, _, _, _, _, _, _, .allocUninit | _, _, _, _, _, _, _, .deref _
  | _, _, _, _, _, _, _, .setRef _ _ | _, _, _, _, _, _, _, .rawArrayLit _
  | _, _, _, _, _, _, _, .rawArrayOf _ _ | _, _, _, _, _, _, _, .rawArrayGet _ _
  | _, _, _, _, _, _, _, .rawArraySet _ _ _ | _, _, _, _, _, _, _, .rawArrayLen _
  | _, _, _, _, _, _, _, .cases_ _ _ _ | _, _, _, _, _, _, _, .isAdt _
  | _, _, _, _, _, _, _, .isVariant _ | _, _, _, _, _, _, _, .asTag _ _
  | _, _, _, _, _, _, _, .app _ _ | _, _, _, _, _, _, _, .primApp _
  | _, _, _, _, _, _, _, .eqStep _ | _, _, _, _, _, _, _, .let_ _ _
  | _, _, _, _, _, _, _, .if_ _ _ _ | _, _, _, _, _, _, _, .seq _ _
  | _, _, _, _, _, _, _, .tryCatch _ _ | _, _, _, _, _, _, _, .raise _
  | _, _, _, _, _, _, _, .unverifiedCast _ => rfl
  | _, _, _, _, _, _, _, .elideCast _ _ _ _ => rfl

structure CtxWf (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) : Prop where
  wfK   : WfKeyCtx ΓK = true
  sepΓ  : SepTyList ΓK ΓR Γ = true
  freeΓ : freeFromList tvars ΓK.length ΓR.length Γ = true
  semΓ  : WfSemList Δ [] Γ = true

theorem CtxWf.empty (Δ : Adts) : CtxWf Δ 0 [] [] [] := ⟨rfl, rfl, rfl, rfl⟩

theorem CtxWf.enterTy {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (h : CtxWf Δ tvars ΓK ΓR Γ) :
    CtxWf Δ (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) :=
  ⟨h.wfK, sepTyList_map_shiftTy 1 h.sepΓ,
   by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) h.freeΓ,
   wfSemList_map_shiftAll 1 0 0 h.semΓ⟩

theorem CtxWf.enterKey {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (avoid : List ColKey) (h : CtxWf Δ tvars ΓK ΓR Γ) :
    CtxWf Δ tvars ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (Γ.map (shiftAll 0 1 0)) :=
  ⟨wfKeyCtx_enterKey avoid h.wfK,
   sepTyList_map_shiftKey1 avoid h.sepΓ,
   by simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) h.freeΓ,
   wfSemList_map_shiftAll 0 1 0 h.semΓ⟩

theorem CtxWf.enterRow {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (avoid : List ColKey) (h : CtxWf Δ tvars ΓK ΓR Γ) :
    CtxWf Δ tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) :=
  ⟨h.wfK,
   sepTyList_map_shiftRow1 avoid h.sepΓ,
   by simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) h.freeΓ,
   wfSemList_map_shiftAll 0 0 1 h.semΓ⟩

theorem CtxWf.enterPoly {Δ : Adts} :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty},
      CtxWf Δ tvars ΓK ΓR Γ →
      checkPolyBindersWf ΓK.length pbs = true →
      CtxWf Δ (enterPolyBinders tvars ΓK ΓR Γ pbs).1
        (enterPolyBinders tvars ΓK ΓR Γ pbs).2.1
        (enterPolyBinders tvars ΓK ΓR Γ pbs).2.2.1
        (enterPolyBinders tvars ΓK ΓR Γ pbs).2.2.2
  | [], _, _, _, _, h, _ => h
  | .ty :: bs, _, _, _, _, h, hpb => CtxWf.enterPoly (pbs := bs) h.enterTy hpb
  | .key avoid :: bs, _, ΓK, _, _, h, hpb => by
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    have hpb' : checkPolyBindersWf (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length bs = true := by
      simpa using hpb.2
    exact CtxWf.enterPoly (pbs := bs) (h.enterKey avoid) hpb'
  | .row avoid :: bs, _, _, _, _, h, hpb => by
    simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
    exact CtxWf.enterPoly (pbs := bs) (h.enterRow avoid) hpb.2

theorem CtxWf.prependShift {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_pre Γ : List Ty}
    (h : CtxWf Δ tvars ΓK ΓR Γ)
    (hsep : SepTyList ΓK ΓR Γ_pre = true)
    (hfree : freeFromList tvars ΓK.length ΓR.length Γ_pre = true)
    (hsem : WfSemList Δ [] Γ_pre = true)
    (n : Nat) :
    CtxWf Δ tvars ΓK ΓR (Γ_pre ++ Γ.map (shiftValTy n)) :=
  ⟨h.wfK,
   sepTyList_append hsep (sepTyList_map_shiftValTy' n h.sepΓ),
   freeFromList_append hfree (freeFromList_map_shiftValTy' n h.freeΓ),
   wfSemList_append hsem (wfSemList_map_shiftValTy n h.semΓ)⟩

theorem wfSemTy_to_wfExtraTy {Δ : Adts} {ar : List Nat} {t : Ty}
    (h : WfSemTy Δ ar t = true) : WfExtraTy Δ t = true := by
  simp only [WfSemTy, WfSemPreTy, Bool.and_eq_true] at h
  exact h.1.1.1

theorem wfSemList_to_wfExtraList {Δ : Adts} {ar : List Nat} {ts : List Ty}
    (h : WfSemList Δ ar ts = true) : WfExtraList Δ ts = true := by
  simp only [WfSemList, WfSemPreList, Bool.and_eq_true] at h
  exact h.1.1.1

theorem wfSemFields_to_wfExtraFields {Δ : Adts} {ar : List Nat} {fs : List (PString × Ty)}
    (h : WfSemFields Δ ar fs = true) : WfExtraFields Δ fs = true := by
  simp only [WfSemFields, WfSemPreFields, Bool.and_eq_true] at h
  exact h.1.1.1

theorem synthExpr_wfAndSub {Δ : Adts} {R : Refines} {D : Defs}
    (hwfΔ : WfAdts Δ) (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (hctx : CtxWf Δ tvars ΓK ΓR Γ)
    (hsyn : synthExpr Δ R D tvars ΓK ΓR Γ e = .ok T) :
    WfSemTy Δ [] T = true ∧ WfSubTy Δ ΓK ΓR T = true := by
  have hsem := synthExpr_wfSemTy hwfF hwfD hctx.semΓ hsyn
  have hsep := (synthExpr_sound hwfΔ hctx.wfK hctx.sepΓ hctx.freeΓ hsyn).2
  exact ⟨hsem, by simp [WfSubTy, hsep, wfSemTy_to_wfExtraTy hsem]⟩

theorem sepTy_unfoldRefineHead' {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepTy ΓK ΓR (unfoldRefineHead t) = true
  | .refine _ _ _ u, h => by
    simp only [SepTy, Bool.and_eq_true] at h
    exact sepTy_unfoldRefineHead' (t := u) h.2
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .tuple _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .ref _, h | .rawArray _, h | .data _ _, h | .union _ _, h => h

theorem wfSubTy_unfoldRefineHead' {Δ : Adts} {ΓK ΓR : List (List ColKey)} {t : Ty}
    (hsem : WfSemTy Δ [] t = true) (hwf : WfSubTy Δ ΓK ΓR t = true) :
    WfSemTy Δ [] (unfoldRefineHead t) = true ∧ WfSubTy Δ ΓK ΓR (unfoldRefineHead t) = true := by
  simp only [WfSubTy, Bool.and_eq_true] at hwf
  have hsem' := wfSemTy_unfoldRefineHead hsem
  exact ⟨hsem', by simp [WfSubTy, sepTy_unfoldRefineHead' hwf.1, wfSemTy_to_wfExtraTy hsem']⟩

theorem wfSubSchema_of_table {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (h : WfSubTy Δ ΓK ΓR (.table s) = true) : WfSubSchema Δ ΓK ΓR s = true := h

theorem wfSubSchema_of_row {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (h : WfSubTy Δ ΓK ΓR (.row s) = true) : WfSubSchema Δ ΓK ΓR s = true := h

theorem wfSubSchema_of_openRec_unord {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (h : WfSubTy Δ ΓK ΓR (.openRec s) = true) : WfSubSchema Δ ΓK ΓR (s.withOrdered false) = true :=
  wfSubSchema_withOrdered_false h

mutual
private theorem wfTy_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → freeFrom tvars ΓK.length ΓR.length t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ => rfl
  | _, _, _, .singStr _, h | _, _, _, .tvar _, h => h
  | _, _, _, .arrow ps r, h => by
    simp [WfTy, freeFrom] at h ⊢; exact ⟨wfTyList_freeFrom h.1, wfTy_freeFrom h.2⟩
  | _, _, _, .meth s fn, h => by
    simp [WfTy, freeFrom] at h ⊢; exact ⟨wfTy_freeFrom h.1.1, wfTy_freeFrom h.1.2⟩
  | _, _, _, .forall_ b, h => wfTy_freeFrom (t := b) h
  | _, _, _, .forallKey _ b, h => by
    simp [WfTy, freeFrom] at h ⊢
    have h1 := wfTy_freeFrom (t := b) h.2
    simp at h1
    exact ⟨wfColKeyList_eq_freeColKeyList _ _ ▸ h.1, h1⟩
  | _, _, _, .forallRow _ b, h => by
    simp [WfTy, freeFrom] at h ⊢
    exact ⟨wfColKeyList_eq_freeColKeyList _ _ ▸ h.1, wfTy_freeFrom (t := b) h.2⟩
  | _, _, _, .mu b, h => by simp [WfTy, freeFrom] at h ⊢; exact wfTy_freeFrom (t := b) h.1
  | _, _, _, .tuple ts, h => wfTyList_freeFrom (ts := ts) h
  | _, _, _, .record fs, h => by simp [WfTy, freeFrom] at h ⊢; exact wfTyFields_freeFrom h.2
  | _, _, _, .openRec s, h => by simp [WfTy, freeFrom] at h ⊢; exact wfSchema_freeFrom h.1.1
  | _, _, _, .table s, h => wfSchema_freeFrom (s := s) h
  | _, _, _, .row s, h => by simp [WfTy, freeFrom] at h ⊢; exact wfSchema_freeFrom h.1
  | _, _, _, .ref t, h | _, _, _, .rawArray t, h => by
    simp [WfTy, freeFrom] at h ⊢; exact wfTy_freeFrom (t := t) h.1
  | _, _, _, .data _ args, h => by
    simp [WfTy, freeFrom] at h ⊢; exact wfTyVars_freeFrom h.2
  | _, _, _, .refine _ args _ u, h => by
    simp [WfTy, freeFrom] at h ⊢; exact ⟨wfTyVars_freeFrom h.1, wfTy_freeFrom h.2⟩
  | _, _, _, .union a b, h => by
    simp [WfTy, freeFrom] at h ⊢; exact ⟨wfTy_freeFrom h.1, wfTy_freeFrom h.2⟩

private theorem wfSchema_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → freeFromSchema tvars ΓK.length ΓR.length s = true
  | _, _, _, .mk es .closed _, h => by
    simp [WfSchema, freeFromSchema, freeFromRowTail] at h ⊢
    exact wfKeyFields_freeFrom (es := es) h.2
  | _, _, _, .mk es (.slush t) _, h => by
    simp [WfSchema, freeFromSchema, freeFromRowTail] at h ⊢
    exact ⟨wfKeyFields_freeFrom (es := es) h.1.2, wfTy_freeFrom (t := t) h.2.1.2⟩
  | _, _, _, .mk es (.rvar _) _, h => by
    simp [WfSchema, freeFromSchema, freeFromRowTail] at h ⊢
    exact ⟨wfKeyFields_freeFrom (es := es) h.1.2, h.2.1.2⟩

private theorem wfKeyFields_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → freeFromKeyFields tvars ΓK.length ΓR.length es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfKeyFields, freeFromKeyFields] at h ⊢
    exact ⟨⟨h.1.1, wfTy_freeFrom (t := t) h.1.2⟩, wfKeyFields_freeFrom (es := rest) h.2⟩

private theorem wfTyList_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true → freeFromList tvars ΓK.length ΓR.length ts = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: rest, h => by
    simp [WfTyList, freeFromList] at h ⊢
    exact ⟨wfTy_freeFrom (t := t) h.1, wfTyList_freeFrom (ts := rest) h.2⟩

private theorem wfTyFields_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {fs : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR fs = true → freeFromFields tvars ΓK.length ΓR.length fs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyFields, freeFromFields] at h ⊢
    exact ⟨wfTy_freeFrom (t := t) h.1, wfTyFields_freeFrom (fs := rest) h.2⟩

private theorem wfTyVars_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {vs : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR vs = true → freeFromVars tvars ΓK.length ΓR.length vs = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfTyVars, freeFromVars] at h ⊢
    exact ⟨wfTy_freeFrom (t := t) h.1, wfTyVars_freeFrom (vs := rest) h.2⟩
end

def GlobalEnvRelLt (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs) (k : Nat) (w : World k) : Prop :=
  ∀ (j' : Nat) (hj : j' < k), GlobalEnvRel Δ R D canonDefs j' (truncLe (Nat.le_of_lt hj) w)

theorem GlobalEnvRel.toLt {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {k : Nat} {w : World k} (h : GlobalEnvRel Δ R D canonDefs k w) :
    GlobalEnvRelLt Δ R D canonDefs k w :=
  fun _ hj => h.antitone_le (Nat.le_of_lt hj)

def FundGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (e1 e2 : Expr) : Prop :=
  ∀ {T : Ty},
    CtxWf Δ tvars ΓK ΓR Γ →
    checkInputAllocsWith true Δ e1 = true →
    synthExpr Δ R D tvars ΓK ΓR Γ e1 = .ok T →
    ∀ (k : Nat)
      (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
      (γ1 γ2 : List DynExpr) (w : World k),
      ρT.length = tvars →
      EnvApart ΓK ΓR ρK ρR →
      (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
      (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
      LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2 →
      LocalFactsHold Δ (wBase w).defs1 γ1 facts →
      (GlobalEnvRel Δ R D canonDefs k w →
        WorldDefsWf Δ R k w →
        exprRel Δ R k w
          (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
          (dynSubstList Δ γ1 (eraseExpr e1))
          (dynSubstList Δ γ2 (eraseExpr e2))) ∧
      (GlobalEnvRelLt Δ R D canonDefs k w →
        isValWrapper e1 = true →
        interpSlice Δ R k ρT ρK ρR γ1 [] T w
          (dynSubstList Δ γ1 (eraseExpr e1))
          (dynSubstList Δ γ2 (eraseExpr e2))) ∧
      (∃ t_peel,
        synthExpr Δ R D tvars ΓK ΓR Γ (peeledVal e1) = .ok t_peel ∧
        (GlobalEnvRel Δ R D canonDefs k w →
          WorldDefsWf Δ R k w →
          exprRel Δ R k w
            (fun j wj u1 u2 =>
              interpSlice Δ R j ρT ρK ρR γ1 [] t_peel wj u1 u2 ∧
              interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
            (dynSubstList Δ γ1 (eraseExpr e1))
            (dynSubstList Δ γ2 (eraseExpr e2))))

def FundListGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (es1 es2 : List Expr) : Prop :=
  es1.length = es2.length ∧
  ∀ (i : Nat) (a1 a2 : Expr),
    es1[i]? = some a1 →
    es2[i]? = some a2 →
    FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2

def FundFieldsGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (fs1 fs2 : List (PString × Expr)) : Prop :=
  fs1.map Prod.fst = fs2.map Prod.fst ∧
  ∀ (i : Nat) (nm : PString) (a1 a2 : Expr),
    fs1[i]? = some (nm, a1) →
    fs2[i]? = some (nm, a2) →
    FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts a1 a2

def FundRowsGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (rs1 rs2 : List (List Expr)) : Prop :=
  rs1.length = rs2.length ∧
  ∀ (rIdx : Nat) (r1 r2 : List Expr),
    rs1[rIdx]? = some r1 →
    rs2[rIdx]? = some r2 →
    FundListGoal Δ R D canonDefs tvars ΓK ΓR Γ facts r1 r2

def FundBranchesGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (adtId : Nat) (tyArgs : List Ty) (scrut1 : Expr)
    (brs1 brs2 : List (Nat × Expr)) : Prop :=
  brs1.map Prod.fst = brs2.map Prod.fst ∧
  ∀ (bIdx varIdx : Nat) (b1 b2 : Expr),
    brs1[bIdx]? = some (varIdx, b1) →
    brs2[bIdx]? = some (varIdx, b2) →
    let inst := match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
      | some vd => instantiateVariantFields vd tyArgs
      | none => []
    let m := inst.length
    FundGoal Δ R D canonDefs tvars ΓK ΓR
      (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
      (facts.map (shiftLocalFact Δ m) ++
        [.casesMatch (vcShiftExpr Δ m scrut1) adtId varIdx (List.range m)])
      b1 b2

def FundOptGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (facts : List LocalFact)
    (eb1 eb2 : Option Expr) : Prop :=
  (eb1 = none ∧ eb2 = none) ∨
  ∃ e1 e2, eb1 = some e1 ∧ eb2 = some e2 ∧ FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2

def FundBodiesGoal (Δ : Adts) (R : Refines) (D : Defs) (canonDefs : DynDefs)
    (k_rec tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty) (facts : List LocalFact)
    (sig : List RecSig) (bs1 bs2 : List Expr) : Prop :=
  bs1.length = sig.length ∧
  bs2.length = sig.length ∧
  ∀ (idx : Nat) (pbs : List PolyBinder) (ps : List Ty) (rt : Ty) (b1 b2 : Expr),
    sig[idx]? = some (pbs, ps, rt) →
    bs1[idx]? = some b1 →
    bs2[idx]? = some b2 →
    let nt := (countPolyBinders pbs).1
    let ep := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
    let m := ps.length
    let ps_inner := (ps.map (shiftValTy k_rec)).map (openArrowTy m 0)
    FundGoal Δ R D canonDefs ep.1 ep.2.1 ep.2.2.1
      (ps_inner ++ ep.2.2.2.map (shiftValTy m))
      (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + k_rec) f)))
      b1 b2

private theorem mkFund_nonVal {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {e1 e2 : Expr} {T : Ty}
    (hpeel : peeledVal e1 = e1)
    (hnvw : isValWrapper e1 = false)
    (hsyn : synthExpr Δ R D tvars ΓK ΓR Γ e1 = .ok T)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hexpr : GlobalEnvRel Δ R D canonDefs k w →
      WorldDefsWf Δ R k w →
      exprRel Δ R k w
        (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) :
    (GlobalEnvRel Δ R D canonDefs k w →
      WorldDefsWf Δ R k w →
      exprRel Δ R k w
        (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) ∧
    (GlobalEnvRelLt Δ R D canonDefs k w →
      isValWrapper e1 = true →
      interpSlice Δ R k ρT ρK ρR γ1 [] T w
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) ∧
    (∃ t_peel,
      synthExpr Δ R D tvars ΓK ΓR Γ (peeledVal e1) = .ok t_peel ∧
      (GlobalEnvRel Δ R D canonDefs k w →
        WorldDefsWf Δ R k w →
        exprRel Δ R k w
          (fun j wj u1 u2 =>
            interpSlice Δ R j ρT ρK ρR γ1 [] t_peel wj u1 u2 ∧
            interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
          (dynSubstList Δ γ1 (eraseExpr e1))
          (dynSubstList Δ γ2 (eraseExpr e2)))) := by
  refine ⟨hexpr, (fun _ hvw => by rw [hnvw] at hvw; cases hvw), ⟨T, by rw [hpeel]; exact hsyn, ?_⟩⟩
  intro hG hdefs
  exact exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => ⟨h, h⟩) (hexpr hG hdefs)

private theorem mkFund_both {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {e1 e2 : Expr} {T : Ty}
    (hpeel : peeledVal e1 = e1)
    (hsyn : synthExpr Δ R D tvars ΓK ΓR Γ e1 = .ok T)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hexpr : GlobalEnvRel Δ R D canonDefs k w →
      WorldDefsWf Δ R k w →
      exprRel Δ R k w
        (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2)))
    (hval : GlobalEnvRelLt Δ R D canonDefs k w →
      isValWrapper e1 = true →
      interpSlice Δ R k ρT ρK ρR γ1 [] T w
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) :
    (GlobalEnvRel Δ R D canonDefs k w →
      WorldDefsWf Δ R k w →
      exprRel Δ R k w
        (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) ∧
    (GlobalEnvRelLt Δ R D canonDefs k w →
      isValWrapper e1 = true →
      interpSlice Δ R k ρT ρK ρR γ1 [] T w
        (dynSubstList Δ γ1 (eraseExpr e1))
        (dynSubstList Δ γ2 (eraseExpr e2))) ∧
    (∃ t_peel,
      synthExpr Δ R D tvars ΓK ΓR Γ (peeledVal e1) = .ok t_peel ∧
      (GlobalEnvRel Δ R D canonDefs k w →
        WorldDefsWf Δ R k w →
        exprRel Δ R k w
          (fun j wj u1 u2 =>
            interpSlice Δ R j ρT ρK ρR γ1 [] t_peel wj u1 u2 ∧
            interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
          (dynSubstList Δ γ1 (eraseExpr e1))
          (dynSubstList Δ γ2 (eraseExpr e2)))) := by
  refine ⟨hexpr, hval, ⟨T, by rw [hpeel]; exact hsyn, ?_⟩⟩
  intro hG hdefs
  exact exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ h => ⟨h, h⟩) (hexpr hG hdefs)

private theorem fund_at_keepDefs {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {e1 e2 : Expr} {T : Ty}
    (hfg : FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2)
    (hctx : CtxWf Δ tvars ΓK ΓR Γ)
    (halloc : checkInputAllocsWith true Δ e1 = true)
    (hsyn : synthExpr Δ R D tvars ΓK ΓR Γ e1 = .ok T)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hlenT : ρT.length = tvars)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hF : LocalFactsHold Δ (wBase w).defs1 γ1 facts)
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hdefs : WorldDefsWf Δ R k w)
    (j : Nat) (hjk : j ≤ k) (w1 : World j)
    (hkeep : WExtKeepDefs j (truncLe hjk w) w1) :
    exprRel Δ R j w1
      (fun n wn u1 u2 => interpSlice Δ R n ρT ρK ρR γ1 [] T wn u1 u2)
      (dynSubstList Δ γ1 (eraseExpr e1))
      (dynSubstList Δ γ2 (eraseExpr e2)) := by
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have hLj : LocalEnvRel Δ R Γ j ρT ρK ρR w1 γ1 γ2 := (hL.antitone_le hjk).mono hkeep.1
  have hFj : LocalFactsHold Δ (wBase w1).defs1 γ1 facts := by
    have hd : (wBase w1).defs1 = (wBase w).defs1 := by simpa only [wBase_truncLe] using hkeep.2.1
    rwa [hd]
  have hGj : GlobalEnvRel Δ R D canonDefs j w1 := (hG.antitone_le hjk).mono hkeep.1
  have hdefsj : WorldDefsWf Δ R j w1 := (hdefs.antiLe hjk).mono_keepDefs hkeep
  exact (hfg hctx halloc hsyn j ρT ρK ρR γ1 γ2 w1 hlenT henv hTj hRj hLj hFj).1 hGj hdefsj

private theorem dynSubstExprs_eraseExprList_length (Δ : Adts) (γ : List DynExpr) :
    ∀ (es : List Expr), (dynSubstExprs Δ (dynSubstEnv γ) (eraseExprList es)).length = es.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (dynSubstExprs_eraseExprList_length Δ γ rest)

private theorem dynSubstExprs_eraseExprList_getElem (Δ : Adts) (γ : List DynExpr) :
    ∀ (es : List Expr) (i : Nat) (h1 : i < (dynSubstExprs Δ (dynSubstEnv γ) (eraseExprList es)).length)
      (h2 : i < es.length),
      (dynSubstExprs Δ (dynSubstEnv γ) (eraseExprList es))[i]'h1 =
        dynSubstList Δ γ (eraseExpr (es[i]'h2))
  | [], _, _, h2 => nomatch h2
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, i + 1, h1, h2 =>
    dynSubstExprs_eraseExprList_getElem Δ γ rest i
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem dynSubstFields_eraseExprFields_fst (Δ : Adts) (γ : List DynExpr) :
    ∀ (fs : List (PString × Expr)),
      (dynSubstFields Δ (dynSubstEnv γ) (eraseExprFields fs)).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (k, _) :: rest => congrArg (k :: ·) (dynSubstFields_eraseExprFields_fst Δ γ rest)

private theorem dynSubstFields_eraseExprFields_length (Δ : Adts) (γ : List DynExpr) (fs : List (PString × Expr)) :
    (dynSubstFields Δ (dynSubstEnv γ) (eraseExprFields fs)).length = fs.length := by
  have h := congrArg List.length (dynSubstFields_eraseExprFields_fst Δ γ fs)
  simpa using h

private theorem dynSubstFields_eraseExprFields_getElem_snd (Δ : Adts) (γ : List DynExpr) :
    ∀ (fs : List (PString × Expr)) (i : Nat)
      (h1 : i < (dynSubstFields Δ (dynSubstEnv γ) (eraseExprFields fs)).length)
      (h2 : i < fs.length),
      ((dynSubstFields Δ (dynSubstEnv γ) (eraseExprFields fs))[i]'h1).2 =
        dynSubstList Δ γ (eraseExpr (fs[i]'h2).2)
  | [], _, _, h2 => nomatch h2
  | (_, _) :: _, 0, _, _ => rfl
  | (_, _) :: rest, i + 1, h1, h2 =>
    dynSubstFields_eraseExprFields_getElem_snd Δ γ rest i
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem dynSubstRows_eraseExprRows_length (Δ : Adts) (γ : List DynExpr) :
    ∀ (rs : List (List Expr)), (dynSubstRows Δ (dynSubstEnv γ) (eraseExprRows rs)).length = rs.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (dynSubstRows_eraseExprRows_length Δ γ rest)

private theorem dynSubstRows_eraseExprRows_getElem (Δ : Adts) (γ : List DynExpr) :
    ∀ (rs : List (List Expr)) (rIdx : Nat)
      (h1 : rIdx < (dynSubstRows Δ (dynSubstEnv γ) (eraseExprRows rs)).length)
      (h2 : rIdx < rs.length),
      (dynSubstRows Δ (dynSubstEnv γ) (eraseExprRows rs))[rIdx]'h1 =
        dynSubstExprs Δ (dynSubstEnv γ) (eraseExprList (rs[rIdx]'h2))
  | [], _, _, h2 => nomatch h2
  | _ :: _, 0, _, _ => rfl
  | _ :: rest, rIdx + 1, h1, h2 =>
    dynSubstRows_eraseExprRows_getElem Δ γ rest rIdx
      (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

private theorem checkInputAllocsList_getElem {allow : Bool} {Δ : Adts} :
    ∀ {es : List Expr} {i : Nat} (hi : i < es.length),
      checkInputAllocsListWith allow Δ es = true →
      checkInputAllocsWith allow Δ (es[i]'hi) = true
  | [], _, hi, _ => nomatch hi
  | _ :: _, 0, _, h => by simp [checkInputAllocsListWith] at h; exact h.1
  | _ :: rest, i + 1, hi, h => by
    simp [checkInputAllocsListWith] at h
    exact checkInputAllocsList_getElem (es := rest) (Nat.lt_of_succ_lt_succ hi) h.2

private theorem checkInputAllocsFields_getElem {allow : Bool} {Δ : Adts} :
    ∀ {fs : List (PString × Expr)} {i : Nat} (hi : i < fs.length),
      checkInputAllocsFieldsWith allow Δ fs = true →
      checkInputAllocsWith allow Δ (fs[i]'hi).2 = true
  | [], _, hi, _ => nomatch hi
  | (_, _) :: _, 0, _, h => by simp [checkInputAllocsFieldsWith] at h; exact h.1
  | (_, _) :: rest, i + 1, hi, h => by
    simp [checkInputAllocsFieldsWith] at h
    exact checkInputAllocsFields_getElem (fs := rest) (Nat.lt_of_succ_lt_succ hi) h.2

private theorem checkInputAllocsRows_getElem {allow : Bool} {Δ : Adts} :
    ∀ {rs : List (List Expr)} {rIdx : Nat} (hr : rIdx < rs.length),
      checkInputAllocsRowsWith allow Δ rs = true →
      checkInputAllocsListWith allow Δ (rs[rIdx]'hr) = true
  | [], _, hr, _ => nomatch hr
  | _ :: _, 0, _, h => by simp [checkInputAllocsRowsWith] at h; exact h.1
  | _ :: rest, rIdx + 1, hr, h => by
    simp [checkInputAllocsRowsWith] at h
    exact checkInputAllocsRows_getElem (rs := rest) (Nat.lt_of_succ_lt_succ hr) h.2

private theorem checkInputAllocsBranches_getElem {allow : Bool} {Δ : Adts} :
    ∀ {brs : List (Nat × Expr)} {bIdx varIdx : Nat} {b : Expr},
      checkInputAllocsBranchesWith allow Δ brs = true →
      brs[bIdx]? = some (varIdx, b) →
      checkInputAllocsWith allow Δ b = true
  | [], _, _, _, _, hg => by simp at hg
  | (_, _) :: _, 0, _, _, h, hg => by
    simp [checkInputAllocsBranchesWith] at h
    rcases Option.some.inj hg with ⟨rfl, rfl⟩
    exact h.1
  | (_, _) :: rest, bIdx + 1, _, _, h, hg => by
    simp [checkInputAllocsBranchesWith] at h
    exact checkInputAllocsBranches_getElem (brs := rest) h.2 hg

private theorem synthTupleList_inv {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty},
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      es.length = ts.length ∧
      ∀ (i : Nat) (he : i < es.length) (ht : i < ts.length),
        synthExpr Δ R D tvars ΓK ΓR Γ (es[i]'he) = .ok (ts[i]'ht)
  | [], _, h => by
    unfold synthTupleList at h; injection h with heq; subst heq
    exact ⟨rfl, fun _ he => nomatch he⟩
  | e :: rest, _, h => by
    unfold synthTupleList at h
    cases he0 : synthExprTR Δ R D tvars ΓK ΓR Γ 0 e with
    | error _ => rw [he0] at h; cases h
    | ok t0 =>
      rw [he0] at h; dsimp only [Bind.bind, Except.bind] at h
      cases hrs : synthTupleList Δ R D tvars ΓK ΓR Γ rest with
      | error _ => rw [hrs] at h; cases h
      | ok tsRest =>
        rw [hrs] at h; injection h with heq; subst heq
        obtain ⟨hlen, hget⟩ := synthTupleList_inv hrs
        refine ⟨congrArg (· + 1) hlen, fun i he ht => ?_⟩
        cases i with
        | zero => exact he0
        | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ he) (Nat.lt_of_succ_lt_succ ht)

private theorem synthFieldList_inv {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      fs.map Prod.fst = fts.map Prod.fst ∧
      ∀ (i : Nat) (hf : i < fs.length) (ht : i < fts.length),
        synthExpr Δ R D tvars ΓK ΓR Γ (fs[i]'hf).2 = .ok (fts[i]'ht).2
  | [], _, h => by
    unfold synthFieldList at h; injection h with heq; subst heq
    exact ⟨rfl, fun _ hf => nomatch hf⟩
  | (nm, e) :: rest, _, h => by
    unfold synthFieldList at h
    cases he0 : synthExprTR Δ R D tvars ΓK ΓR Γ 0 e with
    | error _ => rw [he0] at h; cases h
    | ok t0 =>
      rw [he0] at h; dsimp only [Bind.bind, Except.bind] at h
      cases hrs : synthFieldList Δ R D tvars ΓK ΓR Γ rest with
      | error _ => rw [hrs] at h; cases h
      | ok ftsRest =>
        rw [hrs] at h; injection h with heq; subst heq
        obtain ⟨hfst, hget⟩ := synthFieldList_inv hrs
        refine ⟨congrArg (nm :: ·) hfst, fun i hf ht => ?_⟩
        cases i with
        | zero => exact he0
        | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hf) (Nat.lt_of_succ_lt_succ ht)

private theorem checkArgList_inv {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty},
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () →
      es.length = ts.length ∧
      ∀ (i : Nat) (he : i < es.length) (ht : i < ts.length),
        ∃ eTy,
          synthExpr Δ R D tvars ΓK ΓR Γ (es[i]'he) = .ok eTy ∧
          strictSubCheck subCheckFuel eTy (ts[i]'ht) = true
  | [], [], _ => ⟨rfl, fun _ he => nomatch he⟩
  | [], _ :: _, h | _ :: _, [], h => by unfold checkArgList at h; cases h
  | e :: esRest, t :: tsRest, h => by
    unfold checkArgList at h
    cases he0 : synthExprTR Δ R D tvars ΓK ΓR Γ 0 e with
    | error _ => rw [he0] at h; cases h
    | ok eTy0 =>
      rw [he0] at h; dsimp only [Bind.bind, Except.bind] at h
      by_cases hsub : strictSubCheck subCheckFuel eTy0 t = true
      · simp only [hsub, ↓reduceIte] at h
        obtain ⟨hlen, hget⟩ := checkArgList_inv h
        refine ⟨congrArg (· + 1) hlen, fun i he ht => ?_⟩
        cases i with
        | zero => exact ⟨eTy0, he0, hsub⟩
        | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ he) (Nat.lt_of_succ_lt_succ ht)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem checkTableRows_inv {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {colTys : List Ty} :
    ∀ {rs : List (List Expr)},
      checkTableRows Δ R D tvars ΓK ΓR Γ rs colTys = .ok () →
      ∀ (rIdx : Nat) (hr : rIdx < rs.length),
        checkArgList Δ R D tvars ΓK ΓR Γ (rs[rIdx]'hr) colTys = .ok ()
  | [], _, _, hr => nomatch hr
  | r :: rest, h, rIdx, hr => by
    unfold checkTableRows at h
    cases hr0 : checkArgList Δ R D tvars ΓK ΓR Γ r colTys with
    | error _ => rw [hr0] at h; cases h
    | ok _ =>
      rw [hr0] at h; dsimp only [Bind.bind, Except.bind] at h
      cases rIdx with
      | zero => exact hr0
      | succ rIdx' => exact checkTableRows_inv h rIdx' (Nat.lt_of_succ_lt_succ hr)

private theorem bind_ok_ex' {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem checkRecBodies_inv {Δ : Adts} {R : Refines} {D : Defs}
    {k_rec tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} :
    ∀ {sig : List RecSig} {bs : List Expr},
      checkRecBodies Δ R D k_rec tvars ΓK ΓR Γ_rec sig bs = .ok () →
      ∀ (idx : Nat) (pbs : List PolyBinder) (ps : List Ty) (rt : Ty) (b : Expr),
        sig[idx]? = some (pbs, ps, rt) →
        bs[idx]? = some b →
        ∃ bTy,
          synthExpr Δ R D (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).1
            (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.1
            (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.1
            (((ps.map (shiftValTy k_rec)).map (openArrowTy ps.length 0)) ++
              (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.2.map (shiftValTy ps.length)) b = .ok bTy ∧
          strictSubCheck subCheckFuel bTy (openArrowTy ps.length 0 (shiftValTy k_rec rt)) = true
  | [], _, _, _, _, _, _, _, hs, _ => by simp at hs
  | _, [], _, _, _, _, _, _, _, hb => by simp at hb
  | (pbs0, ps0, rt0) :: restS, b0 :: restB, h, idx, pbs, ps, rt, b, hs, hb => by
    unfold checkRecBodies at h
    dsimp only at h
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs0 with
    | mk tv' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      rw [hep] at h
      obtain ⟨bTy0, hb0, hrest⟩ := bind_ok_ex' h
      split at hrest
      · rename_i hsub0
        cases idx with
        | zero =>
          rcases Option.some.inj hs with ⟨rfl, rfl, rfl⟩
          rcases Option.some.inj hb with rfl
          rw [hep]
          exact ⟨bTy0, hb0, hsub0⟩
        | succ idx' =>
          exact checkRecBodies_inv hrest idx' pbs ps rt b hs hb
      · cases hrest

private theorem checkCasesBranches_inv {Δ : Adts} {R : Refines} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} :
    ∀ {brs : List (Nat × Expr)} {bIdx varIdx : Nat} {vdecl : VariantDecl} {b : Expr},
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs = .ok () →
      brs[bIdx]? = some (varIdx, b) →
      adt.variants[varIdx]? = some vdecl →
      let inst := instantiateVariantFields vdecl tyArgs
      let m := inst.length
      ∃ bTy,
        synthExpr Δ R D tvars ΓK ΓR (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m)) b = .ok bTy ∧
        strictSubCheck subCheckFuel bTy (shiftValTy m retTy) = true
  | [], _, _, _, _, _, hg, _ => by simp at hg
  | (vIdx0, b0) :: rest, bIdx, varIdx, vdecl, b, h, hg, hvar => by
    unfold checkCasesBranches at h
    dsimp only at h
    cases hv0 : adt.variants[vIdx0]? with
    | none => rw [hv0] at h; cases h
    | some vd0 =>
      rw [hv0] at h
      obtain ⟨bTy0, hb0, hrest⟩ := bind_ok_ex' h
      split at hrest
      · rename_i hsub0
        cases bIdx with
        | zero =>
          rcases Option.some.inj hg with ⟨rfl, rfl⟩
          rw [hv0] at hvar; rcases Option.some.inj hvar with rfl
          exact ⟨bTy0, hb0, hsub0⟩
        | succ bIdx' =>
          exact checkCasesBranches_inv hrest hg hvar
      · cases hrest

private theorem wfSubTy_getElem_list {Δ : Adts} {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty} (i : Nat) (hi : i < ts.length),
      SepTyList ΓK ΓR ts = true →
      WfExtraList Δ ts = true →
      WfSubTy Δ ΓK ΓR (ts[i]'hi) = true
  | [], _, hi, _, _ => nomatch hi
  | _ :: _, 0, _, hs, he => by
    simp only [SepTyList, WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hs he
    simp [WfSubTy, WfExtraTy, hs.1, he.1.1, he.2.1]
  | _ :: rest, i + 1, hi, hs, he => by
    simp only [SepTyList, WfExtraList, wfDataAritiesList, wfMuClosedList, Bool.and_eq_true] at hs he
    exact wfSubTy_getElem_list (ts := rest) i (Nat.lt_of_succ_lt_succ hi) hs.2
      (by simp [WfExtraList, he.1.2, he.2.2])

private theorem fundList_checkArgList {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ) (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {es1 es2 : List Expr} {ts : List Ty}
    (hl : FundListGoal Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2)
    (hctx : CtxWf Δ tvars ΓK ΓR Γ)
    (halloc : checkInputAllocsListWith true Δ es1 = true)
    (hchk : checkArgList Δ R D tvars ΓK ΓR Γ es1 ts = .ok ())
    (hsepTs : SepTyList ΓK ΓR ts = true)
    (hexTs : WfExtraList Δ ts = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hlenT : ρT.length = tvars)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hF : LocalFactsHold Δ (wBase w).defs1 γ1 facts)
    (hG : GlobalEnvRel Δ R D canonDefs k w)
    (hdefs : WorldDefsWf Δ R k w) :
    let d1 := dynSubstExprs Δ (dynSubstEnv γ1) (eraseExprList es1)
    let d2 := dynSubstExprs Δ (dynSubstEnv γ2) (eraseExprList es2)
    d1.length = ts.length ∧
    d2.length = ts.length ∧
    ∀ (i : Nat) (ht : i < ts.length) (h1 : i < d1.length) (h2 : i < d2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1
        (interpFam Δ R ρT ρK ρR γ1 [] (ts[i]'ht)).rel
        (d1[i]'h1) (d2[i]'h2) := by
  obtain ⟨hlen1, hinv⟩ := checkArgList_inv hchk
  have hlen2 : es2.length = ts.length := hl.1.symm.trans hlen1
  refine ⟨(dynSubstExprs_eraseExprList_length Δ γ1 es1).trans hlen1,
    (dynSubstExprs_eraseExprList_length Δ γ2 es2).trans hlen2, ?_⟩
  intro i ht h1 h2 j hjk w1 hkeep
  have he1 : i < es1.length := hlen1.symm ▸ ht
  have he2 : i < es2.length := hlen2.symm ▸ ht
  rw [dynSubstExprs_eraseExprList_getElem Δ γ1 es1 i h1 he1,
      dynSubstExprs_eraseExprList_getElem Δ γ2 es2 i h2 he2]
  obtain ⟨eTy, hsynI, hsubI⟩ := hinv i he1 ht
  have hfgI : FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts (es1[i]'he1) (es2[i]'he2) :=
    hl.2 i (es1[i]'he1) (es2[i]'he2)
      (List.getElem?_eq_getElem he1) (List.getElem?_eq_getElem he2)
  have hallocI := checkInputAllocsList_getElem he1 halloc
  have hexprI := fund_at_keepDefs hfgI hctx hallocI hsynI hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
  have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
  have hwfTI := wfSubTy_getElem_list i ht hsepTs hexTs
  refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn wn u1 u2 hu => ?_) hexprI
  exact strictSubCheck_semSub hwfΔ hctx.wfK hwfETy hwfTI hsubI henv
    (fun F hF => (hT F hF).mono_le (Nat.le_trans hn hjk))
    (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hn hjk))
    hu

private theorem wfRefineSig_getElem {R : Refines} {D : Defs} {vd : Nat} :
    ∀ {sig : List RecSig} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      WfRefineSig R D vd sig = true →
      sig[idx]? = some (pbs, ps, rt) →
      WfRefineTyList R D vd [ps.length] true ps = true ∧
      WfRefineTy R D vd [ps.length] true rt = true
  | [], _, _, _, _, _, hs => by simp at hs
  | (_, _, _) :: _, 0, _, _, _, hr, hs => by
    rcases Option.some.inj hs with ⟨rfl, rfl, rfl⟩
    simp only [WfRefineSig, Bool.and_eq_true] at hr
    exact ⟨hr.1.1, hr.1.2⟩
  | _ :: rest, idx + 1, _, _, _, hr, hs => by
    simp only [WfRefineSig, Bool.and_eq_true] at hr
    exact wfRefineSig_getElem (sig := rest) hr.2 hs

private theorem checkSigWf_mem {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      (pbs, ps, rt) ∈ sig →
      checkPolyBindersWf ΓK.length pbs = true ∧
      (WfTyList Δ (enterPolyBinders tvars ΓK ΓR [] pbs).1
         (enterPolyBinders tvars ΓK ΓR [] pbs).2.1
         (enterPolyBinders tvars ΓK ΓR [] pbs).2.2.1 ps = true ∧
       WfTy Δ (enterPolyBinders tvars ΓK ΓR [] pbs).1
         (enterPolyBinders tvars ΓK ΓR [] pbs).2.1
         (enterPolyBinders tvars ΓK ΓR [] pbs).2.2.1 rt = true)
  | [], _, _, _, _, hm => nomatch hm
  | (pbs0, ps0, rt0) :: rest, pbs, ps, rt, hc, hm => by
    simp only [checkSigWf, Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hm with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
      rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
      exact ⟨hc.1.1, hc.1.2⟩
    · exact checkSigWf_mem hc.2 htl

private theorem enterPolyBinders_fst3_eq :
    ∀ (pbs : List PolyBinder) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ1 Γ2 : List Ty),
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).1 ∧
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).2.1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.1 ∧
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).2.2.1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.2.1
  | [], _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | .ty :: bs, tv, ΓK, ΓR, Γ1, Γ2 =>
    enterPolyBinders_fst3_eq bs (tv + 1) ΓK ΓR (Γ1.map (shiftAll 1 0 0)) (Γ2.map (shiftAll 1 0 0))
  | .key avoid :: bs, tv, ΓK, ΓR, Γ1, Γ2 =>
    enterPolyBinders_fst3_eq bs tv ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
      (ΓR.map (shiftKeyList 1)) (Γ1.map (shiftAll 0 1 0)) (Γ2.map (shiftAll 0 1 0))
  | .row avoid :: bs, tv, ΓK, ΓR, Γ1, Γ2 =>
    enterPolyBinders_fst3_eq bs tv ΓK (avoid :: ΓR) (Γ1.map (shiftAll 0 0 1)) (Γ2.map (shiftAll 0 0 1))

private theorem checkSigWf_to_wfTyList' {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      WfTyList Δ tvars ΓK ΓR (sigRecTys sig) = true
  | [], _ => rfl
  | (pbs, ps, rt) :: rest, h => by
    simp only [checkSigWf, Bool.and_eq_true] at h
    simp only [sigRecTys, List.map_cons, WfTyList, Bool.and_eq_true]
    refine ⟨?_, checkSigWf_to_wfTyList' h.2⟩
    have hwrap : ∀ (bs : List PolyBinder) (tv : Nat) (gK gR : List (List ColKey)),
        checkPolyBindersWf gK.length bs = true →
        WfTyList Δ (enterPolyBinders tv gK gR [] bs).1
          (enterPolyBinders tv gK gR [] bs).2.1
          (enterPolyBinders tv gK gR [] bs).2.2.1 ps = true ∧
        WfTy Δ (enterPolyBinders tv gK gR [] bs).1
          (enterPolyBinders tv gK gR [] bs).2.1
          (enterPolyBinders tv gK gR [] bs).2.2.1 rt = true →
        WfTy Δ tv gK gR (wrapPolyBinders bs (.arrow ps rt)) = true := by
      intro bs
      induction bs with
      | nil =>
        intro tv gK gR _ hw
        dsimp only [enterPolyBinders, wrapPolyBinders, WfTy] at hw ⊢
        exact Bool.and_eq_true_iff.mpr hw
      | cons b bs' ih =>
        intro tv gK gR hpb hw
        cases b with
        | ty =>
          dsimp only [enterPolyBinders] at hw
          have h3 := enterPolyBinders_fst3_eq bs' (tv + 1) gK gR ([].map (shiftAll 1 0 0)) []
          rw [h3.1, h3.2.1, h3.2.2] at hw
          exact ih (tv + 1) gK gR hpb hw
        | key avoid =>
          simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
          have hpb' : checkPolyBindersWf (shiftKeyList 1 avoid :: gK.map (shiftKeyList 1)).length bs' = true := by
            simpa using hpb.2
          dsimp only [enterPolyBinders] at hw
          have h3 := enterPolyBinders_fst3_eq bs' tv (shiftKeyList 1 avoid :: gK.map (shiftKeyList 1))
            (gR.map (shiftKeyList 1)) ([].map (shiftAll 0 1 0)) []
          rw [h3.1, h3.2.1, h3.2.2] at hw
          simp [wrapPolyBinders, WfTy, hpb.1, ih _ _ _ hpb' hw]
        | row avoid =>
          simp only [checkPolyBindersWf, Bool.and_eq_true] at hpb
          dsimp only [enterPolyBinders] at hw
          have h3 := enterPolyBinders_fst3_eq bs' tv gK (avoid :: gR) ([].map (shiftAll 0 0 1)) []
          rw [h3.1, h3.2.1, h3.2.2] at hw
          simp [wrapPolyBinders, WfTy, hpb.1, ih _ _ _ hpb.2 hw]
    exact hwrap pbs tvars ΓK ΓR h.1.1 h.1.2

private theorem recSigArities_length : ∀ (sig : List RecSig), (recSigArities sig).length = sig.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (recSigArities_length rest)

private theorem fundBodies_to_recGroup_hyp {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ) (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
    {sig : List RecSig} {bs1 bs2 : List Expr}
    (hctx : CtxWf Δ tvars ΓK ΓR Γ)
    (hcheckSig : checkSigWf Δ tvars ΓK ΓR sig = true)
    (hrefSig : WfRefineSig R D Γ.length sig = true)
    (hallocBs : checkInputAllocsListWith true Δ bs1 = true)
    (hchkRec : checkRecBodies Δ R D sig.length tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) sig bs1 = .ok ())
    (hbGoal : FundBodiesGoal Δ R D canonDefs sig.length tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) facts sig bs1 bs2)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 γ2 : List DynExpr} {w : World k}
    (hlenT : ρT.length = tvars)
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    (hL : LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2)
    (hF : LocalFactsHold Δ (wBase w).defs1 γ1 facts)
    (hGLt : GlobalEnvRelLt Δ R D canonDefs k w) :
    (WfSemList Δ [] (sigRecTys sig) = true ∧
      ∀ pbs ps rt, (pbs, ps, rt) ∈ sig →
        WfSemList Δ [ps.length] ps = true ∧ WfSemTy Δ [ps.length] rt = true) ∧
    ∀ (idx0 : Nat) (pbs0 : List PolyBinder) (ps0 : List Ty) (rt0 : Ty) (fb1 fb2 : DynExpr),
      sig[idx0]? = some (pbs0, ps0, rt0) →
      (eraseExprList bs1)[idx0]? = some fb1 →
      (eraseExprList bs2)[idx0]? = some fb2 →
      ∀ (j' : Nat) (hj : j' < k) (wj : World j'),
        WExt j' (truncLe (Nat.le_of_lt hj) w) wj →
        WorldDefsWf Δ R j' wj →
        (∀ (rIdx : Nat) (t : Ty),
          (sigRecTys sig)[rIdx]? = some t →
          ∃ v1 v2,
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1)))[rIdx]? = some v1 ∧
            (mkDynRecLams (recSigArities sig)
              (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) (eraseExprList bs2)))[rIdx]? = some v2 ∧
            isDynVal v1 = true ∧
            isDynVal v2 = true ∧
            interpSlice Δ R j' ρT ρK ρR
              (mkDynRecLams (recSigArities sig)
                (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1)) ++ γ1)
              [] (shiftValTy sig.length t) wj v1 v2) →
        ∀ tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR',
          PolyEnvExt Δ R j' pbs0 tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            ρT ρK ρR tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' →
          ∀ (vs1 vs2 : List DynExpr),
            vs1.length = ps0.length →
            vs2.length = ps0.length →
            (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
              isDynVal vs1[i] = true ∧ isDynVal vs2[i] = true) →
            (∀ (i : Nat) (hp : i < ps0.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
              interpSlice Δ R j' ρT' ρK' ρR'
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1)) ++ γ1)
                [] (openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[i]'hp))) wj (vs1[i]'h1) (vs2[i]'h2)) →
            exprRel Δ R j' wj
              (fun n wn u1 u2 =>
                interpSlice Δ R n ρT' ρK' ρR'
                  (vs1 ++ mkDynRecLams (recSigArities sig)
                    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1)) ++ γ1)
                  [] (openArrowTy ps0.length 0 (shiftValTy sig.length rt0)) wn u1 u2)
              (dynSubstList Δ
                (vs1 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1)) ++ γ1)
                fb1)
              (dynSubstList Δ
                (vs2 ++ mkDynRecLams (recSigArities sig)
                  (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) (eraseExprList bs2)) ++ γ2)
                fb2) := by
  obtain ⟨hsemRecTys, hsemMem⟩ := wfSemList_sigRecTys hcheckSig hrefSig
  refine ⟨⟨hsemRecTys, hsemMem⟩, ?_⟩
  intro idx0 pbs0 ps0 rt0 fb1 fb2 hsig0 hfb1 hfb2 j' hj wj hwext hdefsWf hrecEnv
    tvars' ΓK' ΓR' Γ_rec' ρT' ρK' ρR' hpoly vs1 vs2 hvs1 hvs2 hvsVal hvsRel
  have heL_get : ∀ (es : List Expr) (i : Nat) (fb : DynExpr),
      (eraseExprList es)[i]? = some fb → ∃ b, es[i]? = some b ∧ fb = eraseExpr b := by
    intro es
    induction es with
    | nil => intro _ _ h; simp [eraseExprList] at h
    | cons e rest ih =>
      intro i fb h
      cases i with
      | zero => simp [eraseExprList] at h; exact ⟨e, rfl, h.symm⟩
      | succ i' => exact ih i' fb h
  obtain ⟨b1, hb1, rfl⟩ := heL_get bs1 idx0 fb1 hfb1
  obtain ⟨b2, hb2, rfl⟩ := heL_get bs2 idx0 fb2 hfb2
  have hwfRecTys := checkSigWf_to_wfTyList' hcheckSig
  have hctxRec : CtxWf Δ tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) :=
    hctx.prependShift
      (sepTyList_map_shiftValTy' sig.length (wfTyList_to_sepTyList hwfRecTys))
      (freeFromList_map_shiftValTy' sig.length (wfTyList_freeFrom hwfRecTys))
      (wfSemList_map_shiftValTy sig.length hsemRecTys)
      sig.length
  obtain ⟨hpb0, hwfPsRt0⟩ := checkSigWf_mem hcheckSig (List.mem_of_getElem? hsig0)
  have h3 := enterPolyBinders_fst3_eq pbs0 tvars ΓK ΓR
    ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) []
  have hepEq := hpoly.enter_eq
  have hctxPoly0 := hctxRec.enterPoly hpb0
  rw [hepEq] at hctxPoly0
  rw [← h3.1, ← h3.2.1, ← h3.2.2, hepEq] at hwfPsRt0
  obtain ⟨hsemPs0, hsemRt0⟩ := hsemMem pbs0 ps0 rt0 (List.mem_of_getElem? hsig0)
  let k_rec := sig.length
  let m := ps0.length
  let ps_inner := (ps0.map (shiftValTy k_rec)).map (openArrowTy m 0)
  let rt_inner := openArrowTy m 0 (shiftValTy k_rec rt0)
  have hsepPsIn : SepTyList ΓK' ΓR' ps_inner = true :=
    sepTyList_map_openArrowTy' m 0 (sepTyList_map_shiftValTy' k_rec (wfTyList_to_sepTyList hwfPsRt0.1))
  have hfreePsIn : freeFromList tvars' ΓK'.length ΓR'.length ps_inner = true :=
    freeFromList_map_openArrowTy' m 0 (freeFromList_map_shiftValTy' k_rec (wfTyList_freeFrom hwfPsRt0.1))
  have hsemPsIn : WfSemList Δ [] ps_inner = true :=
    wfSemList_map_openArrowTy m (wfSemList_map_shiftValTy k_rec hsemPs0)
  have hctxBody : CtxWf Δ tvars' ΓK' ΓR' (ps_inner ++ Γ_rec'.map (shiftValTy m)) :=
    hctxPoly0.prependShift hsepPsIn hfreePsIn hsemPsIn m
  obtain ⟨bTy, hsynB, hsubB⟩ := checkRecBodies_inv hchkRec idx0 pbs0 ps0 rt0 b1 hsig0 hb1
  rw [hepEq] at hsynB
  have hfgB : FundGoal Δ R D canonDefs tvars' ΓK' ΓR'
      (ps_inner ++ Γ_rec'.map (shiftValTy m))
      (facts.map (fun f => shiftTyLocalFact (countPolyBinders pbs0).1 (shiftLocalFact Δ (m + k_rec) f)))
      b1 b2 := by
    have h0 : (let nt := (countPolyBinders pbs0).1
      let ep := enterPolyBinders tvars ΓK ΓR
        ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) pbs0
      let m := ps0.length
      let ps_inner := (ps0.map (shiftValTy sig.length)).map (openArrowTy m 0)
      FundGoal Δ R D canonDefs ep.1 ep.2.1 ep.2.2.1
        (ps_inner ++ ep.2.2.2.map (shiftValTy m))
        (facts.map (fun f => shiftTyLocalFact nt (shiftLocalFact Δ (m + sig.length) f)))
        b1 b2) := hbGoal.2.2 idx0 pbs0 ps0 rt0 b1 b2 hsig0 hb1 hb2
    dsimp only at h0
    rwa [hepEq] at h0
  have hb1Lt : idx0 < bs1.length :=
    Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hb1; cases hb1)
  have hb1Eq : bs1[idx0]'hb1Lt = b1 := Option.some.inj ((List.getElem?_eq_getElem hb1Lt).symm.trans hb1)
  have hallocB1 : checkInputAllocsWith true Δ b1 = true :=
    hb1Eq ▸ checkInputAllocsList_getElem hb1Lt hallocBs
  let rl1 := mkDynRecLams (recSigArities sig)
    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1))
  let rl2 := mkDynRecLams (recSigArities sig)
    (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) (eraseExprList bs2))
  have hrl1Len : rl1.length = ((sigRecTys sig).map (shiftValTy sig.length)).length := by
    simp [rl1, mkDynRecLams, sigRecTys]
  have hrl2Len : rl2.length = ((sigRecTys sig).map (shiftValTy sig.length)).length := by
    simp [rl2, mkDynRecLams, sigRecTys]
  have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR wj γ1 γ2 :=
    (hL.antitone_le (Nat.le_of_lt hj)).mono hwext
  have hsigShLen : ((sigRecTys sig).map (shiftValTy sig.length)).length = sig.length := by
    simp [sigRecTys]
  have hLRec : LocalEnvRel Δ R ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
      j' ρT ρK ρR wj (rl1 ++ γ1) (rl2 ++ γ2) := by
    have hLRec0 := hLj.prepend hwfΔ hctx.semΓ hrl1Len hrl2Len (fun rIdx tSh htSh => by
      obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv htSh
      exact hrecEnv rIdx t ht)
    rwa [hsigShLen] at hLRec0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
  obtain ⟨hlenT', henv', hT', hR', hLPoly⟩ := hpoly.preserves hlenT henv hTj hRj hLRec
  have hpsInLen : ps_inner.length = ps0.length := by simp [ps_inner]
  have hLBody : LocalEnvRel Δ R (ps_inner ++ Γ_rec'.map (shiftValTy m))
      j' ρT' ρK' ρR' wj (vs1 ++ (rl1 ++ γ1)) (vs2 ++ (rl2 ++ γ2)) := by
    have hLBody0 := hLPoly.prepend hwfΔ hctxPoly0.semΓ (hvs1.trans hpsInLen.symm) (hvs2.trans hpsInLen.symm) (by
      intro pIdx tIn htIn
      have hpIn : pIdx < ps_inner.length :=
        Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at htIn; cases htIn)
      have hp0 : pIdx < ps0.length := hpsInLen ▸ hpIn
      have hv1Lt : pIdx < vs1.length := hvs1.symm ▸ hp0
      have hv2Lt : pIdx < vs2.length := hvs2.symm ▸ hp0
      have htEq : tIn = openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[pIdx]'hp0)) := by
        have h0 : ps_inner[pIdx]? = some (openArrowTy ps0.length 0 (shiftValTy sig.length (ps0[pIdx]'hp0))) := by
          simp [ps_inner, m, k_rec, List.getElem?_eq_getElem hp0]
        exact Option.some.inj (htIn.symm.trans h0)
      subst htEq
      refine ⟨vs1[pIdx]'hv1Lt, vs2[pIdx]'hv2Lt,
        List.getElem?_eq_getElem hv1Lt, List.getElem?_eq_getElem hv2Lt,
        (hvsVal pIdx hv1Lt hv2Lt).1, (hvsVal pIdx hv1Lt hv2Lt).2, ?_⟩
      rw [← List.append_assoc]
      exact hvsRel pIdx hp0 hv1Lt hv2Lt)
    dsimp only at hLBody0
    rwa [hpsInLen] at hLBody0
  have hFBody : LocalFactsHold Δ (wBase wj).defs1 (vs1 ++ (rl1 ++ γ1))
      (facts.map (fun f => shiftTyLocalFact (countPolyBinders pbs0).1 (shiftLocalFact Δ (m + k_rec) f))) := by
    have hpreD : (wBase w).defs1 <+: (wBase wj).defs1 := by
      have hp := hwext.base.defs1Pre
      rwa [wBase_truncLe] at hp
    have hFj := hF.mono_defs hpreD
    have hlenPre : (vs1 ++ rl1).length = m + k_rec := by
      have hrl1K : rl1.length = k_rec := by simpa [sigRecTys] using hrl1Len
      simp [hvs1, hrl1K, m]
    have hsh := (hFj.shiftVal (vs1 ++ rl1))
    rw [hlenPre, List.append_assoc] at hsh
    have hshT := hsh.shiftTy (countPolyBinders pbs0).1
    rwa [List.map_map] at hshT
  have hGj : GlobalEnvRel Δ R D canonDefs j' wj := (hGLt j' hj).mono hwext
  have hexprB := (hfgB hctxBody hallocB1 hsynB j' ρT' ρK' ρR'
    (vs1 ++ (rl1 ++ γ1)) (vs2 ++ (rl2 ++ γ2)) wj hlenT' henv' hT' hR' hLBody hFBody).1 hGj hdefsWf
  have hwfBTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxBody hsynB).2
  have hwfRtIn : WfSubTy Δ ΓK' ΓR' rt_inner = true := by
    have hsepR : SepTy ΓK' ΓR' rt_inner = true :=
      sepTy_openArrowTy' m 0 (sepTy_shiftValTy' k_rec (wfTy_to_sepTy hwfPsRt0.2))
    have hsemR : WfSemTy Δ [] rt_inner = true :=
      wfSemTy_openArrowTy m (wfSemTy_shiftValTy k_rec hsemRt0)
    simp only [WfSubTy, Bool.and_eq_true]
    exact ⟨hsepR, wfSemTy_to_wfExtraTy hsemR⟩
  rw [← List.append_assoc vs1 rl1 γ1, ← List.append_assoc vs2 rl2 γ2] at hexprB
  refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn wn u1 u2 hu => ?_) hexprB
  exact strictSubCheck_semSub hwfΔ hctxBody.wfK hwfBTy hwfRtIn hsubB henv'
    (fun F hF => (hT' F hF).mono_le hn)
    (fun rs hrs => (hR' rs hrs).mono_le hn)
    hu

private theorem wfSemPreArgs_of_wf {Δ : Adts} {R : Refines} {D : Defs}
    {tvars vd : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty},
      WfTyList Δ tvars ΓK ΓR ts = true →
      WfRefineTyList R D vd [] true ts = true →
      ∀ x ∈ ts, WfSemPreTy Δ [] x = true ∧ noOrderedRvar x = true
  | [], _, _, _, hm => nomatch hm
  | t :: rest, hw, hr, x, hm => by
    simp only [WfTyList, WfRefineTyList, Bool.and_eq_true] at hw hr
    rcases List.mem_cons.mp hm with rfl | htl
    · have hs := wfTy_wfRefineTy_to_wfSemTy hw.1 hr.1
      simp only [WfSemTy, Bool.and_eq_true] at hs
      exact ⟨hs.1, wfTy_noOrderedRvar hw.1⟩
    · exact wfSemPreArgs_of_wf hw.2 hr.2 x htl

private inductive IsCastCondExpr : Expr → Prop where
  | lit (l : Lit) : IsCastCondExpr (.lit l)
  | bvar (i : Nat) : IsCastCondExpr (.bvar i)
  | gvar (i : Nat) : IsCastCondExpr (.gvar i)
  | sub {e : Expr} (ty : Ty) : IsCastCondExpr e → IsCastCondExpr (.sub e ty)
  | tyApp {e : Expr} (argTy : Ty) : IsCastCondExpr e → IsCastCondExpr (.tyApp e argTy)
  | keyApp {e : Expr} (ck : ColKey) : IsCastCondExpr e → IsCastCondExpr (.keyApp e ck)
  | rowApp {e : Expr} (sch : Schema) : IsCastCondExpr e → IsCastCondExpr (.rowApp e sch)
  | app {fn : Expr} {args : List Expr} :
      IsCastCondExpr fn →
      (∀ a ∈ args, IsCastCondExpr a) →
      IsCastCondExpr (.app fn args)

private theorem isCastCondExpr_of_peelSubOnly :
    ∀ {e : Expr}, IsCastCondExpr (peelSubOnly e) → IsCastCondExpr e
  | .sub _ ty, h => .sub ty (isCastCondExpr_of_peelSubOnly h)
  | .bvar _, h | .gvar _, h | .lit _, h | .lam _ _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tyLam _, h | .tyApp _ _, h | .keyLam _ _, h | .keyApp _ _, h
  | .rowLam _ _, h | .rowApp _ _, h | .fold _ _, h | .unfold _, h | .tuple _ _, h
  | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h | .rowLit1 _ _, h
  | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h
  | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h
  | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h
  | .tableStack _ _, h | .tableHConcat _ _, h | .tableReplaceCol _ _ _, h | .tableDrop _ _, h
  | .tableRename _ _ _, h | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h
  | .allocUninit _, h | .deref _, h | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h
  | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h | .rawArrayLen _, h
  | .adtCtor _ _ _ _ _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h
  | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h | .let_ _ _ _, h
  | .if_ _ _ _, h | .seq _ _, h | .tryCatch _ _, h | .raise _, h
  | .unverifiedCast _ _ _ _, h | .verifiedCast _ _ _ _, h => h

private theorem isCastCondExpr_of_extractArgValIdx :
    ∀ {e : Expr} {vi : ValIndex}, extractArgValIdx e = some vi → IsCastCondExpr e
  | .bvar i, _, _ => .bvar i
  | .gvar i, _, _ => .gvar i
  | .sub _ ty, _, h => .sub ty (isCastCondExpr_of_extractArgValIdx h)
  | .tyApp _ argTy, _, h => .tyApp argTy (isCastCondExpr_of_extractArgValIdx h)
  | .keyApp _ ck, _, h => .keyApp ck (isCastCondExpr_of_extractArgValIdx h)
  | .rowApp _ sch, _, h => .rowApp sch (isCastCondExpr_of_extractArgValIdx h)
  | .lit _, _, h | .lam _ _, _, h | .recLam _ _ _ _, _, h | .letrec _ _ _, _, h
  | .methVal _ _, _, h | .tyLam _, _, h | .keyLam _ _, _, h
  | .rowLam _ _, _, h | .fold _ _, _, h | .unfold _, _, h | .tuple _ _, _, h
  | .tupleGet _ _, _, h | .record _ _, _, h | .recExtend _ _, _, h | .instFields _ _, _, h
  | .getField _ _, _, h | .getFieldDirect _ _, _, h | .rowLit _ _, _, h | .rowLit1 _ _, _, h
  | .rowGet _ _, _, h | .rowHas _ _, _, h | .rowColCount _, _, h | .rowColNameN _ _, _, h
  | .tableLit _ _ _ _, _, h | .tableEmpty1 _ _, _, h | .tableEmptyFromRow _, _, h | .tableLen _, _, h
  | .tableColCount _, _, h | .tableColNameN _ _, _, h | .tableRowN _ _, _, h | .tableCell _ _ _, _, h
  | .tableCellIndex _ _ _, _, h | .tableRow _ _, _, h | .tableEmpty _, _, h | .tableAddRow _ _, _, h
  | .tableStack _ _, _, h | .tableHConcat _ _, _, h | .tableReplaceCol _ _ _, _, h | .tableDrop _ _, _, h
  | .tableRename _ _ _, _, h | .tableSelect _ _, _, h | .refVal _, _, h | .allocRef _ _, _, h
  | .allocUninit _, _, h | .deref _, _, h | .setRef _ _, _, h | .arrVal _, _, h | .rawArrayLit _ _, _, h
  | .rawArrayOf _ _ _, _, h | .rawArrayGet _ _, _, h | .rawArraySet _ _ _, _, h | .rawArrayLen _, _, h
  | .adtCtor _ _ _ _ _, _, h | .cases_ _ _ _ _ _ _, _, h | .isAdt _ _, _, h | .isVariant _ _ _, _, h
  | .asTag _ _ _, _, h | .app _ _, _, h | .primApp _ _, _, h | .eqStep _ _ _ _, _, h | .let_ _ _ _, _, h
  | .if_ _ _ _, _, h | .seq _ _, _, h | .tryCatch _ _, _, h | .raise _, _, h
  | .unverifiedCast _ _ _ _, _, h | .verifiedCast _ _ _ _, _, h => by cases h

private theorem isCastCondExpr_of_extractPredFnGvar :
    ∀ {e : Expr} {p : Nat × List Ty}, extractPredFnGvar e = some p → IsCastCondExpr e
  | .gvar i, _, _ => .gvar i
  | .sub _ ty, _, h => .sub ty (isCastCondExpr_of_extractPredFnGvar h)
  | .tyApp e0 argTy, _, h => by
    dsimp only [extractPredFnGvar] at h
    cases hex : extractPredFnGvar e0 with
    | none => rw [hex] at h; cases h
    | some p0 => exact .tyApp argTy (isCastCondExpr_of_extractPredFnGvar hex)
  | .bvar _, _, h | .lit _, _, h | .lam _ _, _, h | .recLam _ _ _ _, _, h | .letrec _ _ _, _, h
  | .methVal _ _, _, h | .tyLam _, _, h | .keyLam _ _, _, h | .keyApp _ _, _, h
  | .rowLam _ _, _, h | .rowApp _ _, _, h | .fold _ _, _, h | .unfold _, _, h | .tuple _ _, _, h
  | .tupleGet _ _, _, h | .record _ _, _, h | .recExtend _ _, _, h | .instFields _ _, _, h
  | .getField _ _, _, h | .getFieldDirect _ _, _, h | .rowLit _ _, _, h | .rowLit1 _ _, _, h
  | .rowGet _ _, _, h | .rowHas _ _, _, h | .rowColCount _, _, h | .rowColNameN _ _, _, h
  | .tableLit _ _ _ _, _, h | .tableEmpty1 _ _, _, h | .tableEmptyFromRow _, _, h | .tableLen _, _, h
  | .tableColCount _, _, h | .tableColNameN _ _, _, h | .tableRowN _ _, _, h | .tableCell _ _ _, _, h
  | .tableCellIndex _ _ _, _, h | .tableRow _ _, _, h | .tableEmpty _, _, h | .tableAddRow _ _, _, h
  | .tableStack _ _, _, h | .tableHConcat _ _, _, h | .tableReplaceCol _ _ _, _, h | .tableDrop _ _, _, h
  | .tableRename _ _ _, _, h | .tableSelect _ _, _, h | .refVal _, _, h | .allocRef _ _, _, h
  | .allocUninit _, _, h | .deref _, _, h | .setRef _ _, _, h | .arrVal _, _, h | .rawArrayLit _ _, _, h
  | .rawArrayOf _ _ _, _, h | .rawArrayGet _ _, _, h | .rawArraySet _ _ _, _, h | .rawArrayLen _, _, h
  | .adtCtor _ _ _ _ _, _, h | .cases_ _ _ _ _ _ _, _, h | .isAdt _ _, _, h | .isVariant _ _ _, _, h
  | .asTag _ _ _, _, h | .app _ _, _, h | .primApp _ _, _, h | .eqStep _ _ _ _, _, h | .let_ _ _ _, _, h
  | .if_ _ _ _, _, h | .seq _ _, _, h | .tryCatch _ _, _, h | .raise _, _, h
  | .unverifiedCast _ _ _ _, _, h | .verifiedCast _ _ _ _, _, h => by cases h

private theorem isCastCondExpr_of_matchCastValArgs :
    ∀ {vas : List ValIndex} {args : List Expr},
      matchCastValArgs vas args = true → ∀ a ∈ args, IsCastCondExpr a
  | [], [lastArg], h, a, hm => by
    rcases List.mem_singleton.mp hm with rfl
    dsimp only [matchCastValArgs] at h
    cases hp : peelSubOnly a <;> rw [hp] at h <;> try cases h
    rename_i n; cases n <;> try cases h
    have hb0 : IsCastCondExpr (peelSubOnly a) := by rw [hp]; exact .bvar 0
    exact isCastCondExpr_of_peelSubOnly hb0
  | [], [], h, _, _ | [], _ :: _ :: _, h, _, _ | _ :: _, [], h, _, _ => by
    simp [matchCastValArgs] at h
  | va :: vas, arg :: args, h, a, hm => by
    simp only [matchCastValArgs, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · match va with
      | ValIndex.local idx =>
        simp only [matchCastValArg, beq_iff_eq] at h
        exact isCastCondExpr_of_extractArgValIdx h.1
      | ValIndex.global defIdx false =>
        simp only [matchCastValArg, beq_iff_eq] at h
        exact isCastCondExpr_of_extractArgValIdx h.1
      | ValIndex.global _ true => simp [matchCastValArg] at h
      | ValIndex.param _ _ | ValIndex.unres => simp [matchCastValArg] at h
    · exact isCastCondExpr_of_matchCastValArgs h.2 a htl

private theorem isCastCondExpr_of_checkRefineCastCond {rd : RefineDecl} {tyArgs : List Ty}
    {valArgs : List ValIndex} {cond : Expr}
    (h : checkRefineCastCond rd tyArgs valArgs cond = true) :
    IsCastCondExpr cond := by
  unfold checkRefineCastCond at h
  cases hpd : rd.predDefIdx with
  | none =>
    rw [hpd] at h
    cases cond with
    | lit l => exact .lit l
    | _ => cases h
  | some _ =>
    rw [hpd] at h
    cases hp : peelSubOnly cond <;> rw [hp] at h <;> try cases h
    rename_i fn callArgs
    dsimp only at h
    cases hex : extractPredFnGvar fn with
    | none => rw [hex] at h; cases h
    | some _ =>
      rw [hex] at h
      simp only [Bool.and_eq_true] at h
      have happ : IsCastCondExpr (peelSubOnly cond) := by
        rw [hp]
        exact .app (isCastCondExpr_of_extractPredFnGvar hex)
          (isCastCondExpr_of_matchCastValArgs h.2)
      exact isCastCondExpr_of_peelSubOnly happ

private theorem localEnvRel_all_vals' {Δ : Adts} {R : Refines} {Γ : List Ty} {k : Nat}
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

private theorem substArrowParamsInTyList_length (actuals : List (Option ValIndex))
    (td : Nat) (pol : EscapePol) :
    ∀ (ts : List Ty), (substArrowParamsInTyList actuals td pol ts).length = ts.length
  | [] => rfl
  | _ :: rest => congrArg (· + 1) (substArrowParamsInTyList_length actuals td pol rest)

private theorem isCastCondExpr_exprRel {Δ : Adts} {R : Refines} {D : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ) (hwfF : WfAdtFieldsSem Δ = true)
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    (hnlD : ∀ d ∈ D, noLocalValIdx d.ty = true)
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (hctx : CtxWf Δ tvars ΓK ΓR Γ) :
    ∀ {c : Expr},
      IsCastCondExpr c →
      ∀ {T : Ty},
        synthExpr Δ R D tvars ΓK ΓR Γ c = .ok T →
        ∀ (k : Nat) (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
          (γ1 γ2 : List DynExpr) (w : World k),
          EnvApart ΓK ΓR ρK ρR →
          (∀ F ∈ ρT, BoundedByTopUpTo Δ R k F) →
          (∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs) →
          LocalEnvRel Δ R Γ k ρT ρK ρR w γ1 γ2 →
          GlobalEnvRel Δ R D canonDefs k w →
          WorldDefsWf Δ R k w →
          exprRel Δ R k w
            (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] T wj u1 u2)
            (dynSubstList Δ γ1 (eraseExpr c))
            (dynSubstList Δ γ2 (eraseExpr c))
  | _, .lit l, T, hsyn, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have hTeq : T = litTy l := by
      cases l <;> (unfold synthExpr synthExprTR at hsyn; injection hsyn with h; exact h.symm)
    subst hTeq; exact exprRel_lit l
  | _, .bvar i, _, hsyn, _, _, _, _, _, _, _, _, _, _, hL, _, _ => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hg : Γ[i]? with
    | none => simp [hg] at hsyn
    | some t => simp [hg] at hsyn; subst hsyn; exact exprRel_bvar hL hg
  | _, .gvar i, _, hsyn, _, _, _, _, _, _, _, _, _, _, _, hG, _ => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hd : D[i]? with
    | none => simp [hd] at hsyn
    | some d =>
      rw [hd] at hsyn; dsimp only at hsyn
      split at hsyn
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        injection hsyn with heq; subst heq
        exact exprRel_gvar hG hd hc.1 hc.2 (hnlD d (List.mem_of_getElem? hd))
      · cases hsyn
  | _, .sub _ hc, _, hsyn, k, ρT, ρK, ρR, γ1, γ2, w, henv, hT, hR_env, hL, hG, hdefs => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hwf; simp only [Bool.and_eq_true] at hwf
      obtain ⟨S, hsynE, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · rename_i hsub; injection hrest with hTeq; subst hTeq
        exact exprRel_sub hwfΔ hctx.wfK henv hT hR_env
          (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2 (wfTy_wfSubTy hwf.1 hwf.2) hsub
          (isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx hc hsynE k ρT ρK ρR γ1 γ2 w henv hT hR_env hL hG hdefs)
      · cases hrest
    · cases hsyn
  | _, .tyApp argTy hc, _, hsyn, k, ρT, ρK, ρR, γ1, γ2, w, henv, hT, hR_env, hL, hG, hdefs => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hwf; simp only [Bool.and_eq_true] at hwf
      obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i bodyTy; dsimp only at hrest
      split at hrest
      · injection hrest with hTeq; subst hTeq
        obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
        have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
        rw [hunf] at hwfUnf; simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
        exact exprRel_tyApp hT hunf (sepTy_noOrderedRvar bodyTy hwfUnf.1)
          (wfRefineTy_noFreeArrowParam argTy hwf.1.2) hwf.2
          (isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx hc hsynE k ρT ρK ρR γ1 γ2 w henv hT hR_env hL hG hdefs)
      · cases hrest
    · cases hsyn
  | _, .keyApp _ hc, _, hsyn, k, ρT, ρK, ρR, γ1, γ2, w, henv, hT, hR_env, hL, hG, hdefs => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i avoid bodyTy; dsimp only at hrest
      split at hrest
      · rename_i hap; injection hrest with hTeq; subst hTeq
        obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
        have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
        rw [hunf] at hwfUnf; simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
        exact exprRel_keyApp henv hunf (sepTy_noOrderedRvar bodyTy hwfUnf.1) hap
          (isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx hc hsynE k ρT ρK ρR γ1 γ2 w henv hT hR_env hL hG hdefs)
      · cases hrest
    · cases hsyn
  | _, .rowApp sch hc, _, hsyn, k, ρT, ρK, ρR, γ1, γ2, w, henv, hT, hR_env, hL, hG, hdefs => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hwf; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwf
      obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i avoid bodyTy; dsimp only at hrest
      split at hrest
      · rename_i hap
        split at hrest
        · injection hrest with hTeq; subst hTeq
          obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
          have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
          rw [hunf] at hwfUnf; simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
          exact exprRel_rowApp henv hT hR_env hunf (sepTy_noOrderedRvar bodyTy hwfUnf.1)
            (wfSchema_to_sepSchema hwf.1.1) hwf.2 (wfRefineSchema_noFreeArrowParam sch hwf.1.2) hap
            (isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx hc hsynE k ρT ρK ρR γ1 γ2 w henv hT hR_env hL hG hdefs)
        · cases hrest
      · cases hrest
    · cases hsyn
  | _, .app (args := as1) hfn hargs, _, hsyn, k, ρT, ρK, ρR, γ1, γ2, w, henv, hT, hR_env, hL, hG, hdefs => by
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨fnTy0, hsynF, hrest1⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest1 <;> try (cases hrest1; done)
    rename_i paramTys retTy; dsimp only at hrest1
    split at hrest1
    · rename_i hnun; simp only [Bool.and_eq_true] at hnun
      obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hrest1
      injection hret with hTeq; subst hTeq
      obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynF
      obtain ⟨hsemUnf, hwfUnf⟩ := wfSubTy_unfoldRefineHead' hsemFn hwfFn
      rw [hunf] at hsemUnf hwfUnf
      have hsemPs : WfSemList Δ [paramTys.length] paramTys = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed,
          wfRecDistinct, wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsemUnf
        simp [WfSemList, WfSemPreList, WfExtraList,
          hsemUnf.1.1.1.1.1, hsemUnf.1.1.1.2.1, hsemUnf.1.1.2.1, hsemUnf.1.2.1, hsemUnf.2.1]
      have hsemRet : WfSemTy Δ [paramTys.length] retTy = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed,
          wfRecDistinct, wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsemUnf
        simp [WfSemTy, WfSemPreTy, WfExtraTy,
          hsemUnf.1.1.1.1.2, hsemUnf.1.1.1.2.2, hsemUnf.1.1.2.2, hsemUnf.1.2.2, hsemUnf.2.2]
      let actuals := as1.map extractArgValIdx
      let instPs := substArrowParamsInTyList actuals 0 .contra paramTys
      have hinstLen : instPs.length = paramTys.length :=
        substArrowParamsInTyList_length actuals 0 .contra paramTys
      obtain ⟨hlenAs1, hinvAs⟩ := checkArgList_inv hchkAs
      have hlen1 : as1.length = paramTys.length := hlenAs1.trans hinstLen
      have hsepPs : SepTyList ΓK ΓR paramTys = true := by
        simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf; exact hwfUnf.1.1
      have hexPs : WfExtraList Δ paramTys = true := wfSemList_to_wfExtraList hsemPs
      refine exprRel_app hwfΔ (localEnvRel_all_vals' hL) hdefs hunf hsemPs hsemRet hnun.1 hnun.2 hlen1 hlen1
        (isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx hfn hsynF k ρT ρK ρR γ1 γ2 w henv hT hR_env hL hG hdefs)
        (fun i hi h1 _ j hjk w1 hkeep => ?_)
      obtain ⟨eTy, hsynI, hsubI⟩ := hinvAs i h1 hi
      have hexprI := isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctx (hargs _ (List.getElem_mem h1)) hsynI
        j ρT ρK ρR γ1 γ2 w1 henv
        (fun F hF => (hT F hF).mono_le hjk)
        (fun rs hrs => (hR_env rs hrs).mono_le hjk)
        ((hL.antitone_le hjk).mono hkeep.1)
        ((hG.antitone_le hjk).mono hkeep.1)
        ((hdefs.antiLe hjk).mono_keepDefs hkeep)
      have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      have hwfInstI := wfSubTy_substArrowParamsList_getElem actuals 0 .contra i hi hsepPs hexPs
      refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn _ _ _ hu => ?_) hexprI
      exact strictSubCheck_semSub hwfΔ hctx.wfK hwfETy hwfInstI hsubI henv
        (fun F hF => (hT F hF).mono_le (Nat.le_trans hn hjk))
        (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hn hjk))
        hu
    · cases hrest1

private theorem forall2_set' {α β : Type} {P : α → β → Prop} {a : α} {b : β}
    (hab : P a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ P xs ys → ∀ (i : Nat), List.Forall₂ P (xs.set i a) (ys.set i b)
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons _ htl, 0 => .cons hab htl
  | _ :: _, _ :: _, .cons hhd htl, i + 1 => .cons hhd (forall2_set' hab htl i)

private theorem instantiateVariantFields_sep_and_free {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {vars : List Variance} {tyArgs : List Ty}
    (hlenTy : tyArgs.length = vars.length)
    (hargs : WfTyList Δ tvars ΓK ΓR tyArgs = true)
    (hnmArgs : noSurfaceMethList tyArgs = true)
    {flds : List (PString × Ty)}
    (hflds : flds.all (fun (_, ft) =>
      WfTy Δ vars.length [] [] ft && noSurfaceMeth ft && checkFieldVariances vars ft) = true) :
    SepTyList ΓK ΓR (flds.map (fun (_, ft) => substTyList tyArgs ft)) = true ∧
    freeFromList tvars ΓK.length ΓR.length (flds.map (fun (_, ft) => substTyList tyArgs ft)) = true := by
  refine ⟨sepTyList_substTyList_any hwfK (wfTyList_to_sepTyList hargs) hnmArgs (fun p hp => ?_),
    freeFromList_substTyList_any (wfTyList_freeFrom hargs) (fun p hp => ?_)⟩
  · rcases p with ⟨_, ft⟩
    have hf := List.all_eq_true.mp hflds _ hp
    simp only [Bool.and_eq_true] at hf
    exact wfTy_to_sepTy hf.1.1
  · rcases p with ⟨_, ft⟩
    have hf := List.all_eq_true.mp hflds _ hp
    simp only [Bool.and_eq_true] at hf
    exact hlenTy ▸ wfTy_freeFrom hf.1.1

private theorem exprRel_rawArraySet' {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {arrTy0 idxTy valTy elemTy : Ty} {arr1 arr2 idx1 idx2 e1 e2 : DynExpr}
    (hunf : unfoldRefineHead arrTy0 = .rawArray elemTy)
    (hwfElem : WfSubTy Δ ΓK ΓR elemTy = true)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hwfVal : WfSubTy Δ ΓK ΓR valTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (hsubVal : strictSubCheck subCheckFuel valTy elemTy = true)
    (harr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] arrTy0).rel arr1 arr2)
    (hidx : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel idx1 idx2)
    (hval : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] valTy).rel e1 e2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) wj u1 u2)
      (.rawArraySet arr1 idx1 e1) (.rawArraySet arr2 idx2 e2) := by
  refine exprRel_bind3 DynExpr.rawArraySet DynExpr.rawArraySet
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (fun hv1 hv2 hnv hs => by simp [dynStepFn, hv1, hv2, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] arrTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy)
    (interpFam Δ R ρT ρK ρR γ1 [] valTy) harr hidx hval ?_
  intro j hjk w3 va1 va2 vi1 vi2 vv1 vv2 _ _ _ _ _ hvv1 hvv2 haRel0 hiRel0 hvRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have harrTy : interpSlice Δ R j ρT ρK ρR γ1 [] (.rawArray elemTy) w3 va1 va2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub haRel0
  obtain ⟨l1, l2, rfl, rfl, harrInv⟩ := hasArrInv_of_interpSlice harrTy
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w3 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv hTj hRj hiRel0
  have hvElem : interpSlice Δ R j ρT ρK ρR γ1 [] elemTy w3 vv1 vv2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfVal hwfElem hsubVal henv hTj hRj hvRel0
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨vs1, vs2, hs1, hs2, hvsRel⟩ := harrInv.getCell hsat
    have hlenEq : vs1.length = vs2.length := hvsRel.length_eq
    cases hchk : checkExactIndex nv vs1.length with
    | error err =>
      have hchk2 : checkExactIndex nv vs2.length = .error err := hlenEq ▸ hchk
      have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2 (.rawArraySet (.arrVal l2) (.lit (.num nv)) vv2) =
          some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvv2, hs2, hchk2]
      have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1 (.rawArraySet (.arrVal l1) (.lit (.num nv)) vv1) =
          some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvv1, hs1, hchk]
      exact stepSimWith_err_pair rfl rfl herr2 herr1
        (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
    | ok i =>
      have hchk2 : checkExactIndex nv vs2.length = .ok i := hlenEq ▸ hchk
      have hvTr := (interpFam Δ R ρT ρK ρR γ1 [] elemTy).anti hvElem
      have hsat' := stepSetArr hsat harrInv (forall2_set' hvTr hvsRel i)
      have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2 (.rawArraySet (.arrVal l2) (.lit (.num nv)) vv2) =
          some (σ2.set l2 (.arrCell (vs2.set i vv2)), a2, .step (.arrVal l2)) := by
        simp [dynStepFn, isDynVal, hvv2, hs2, hchk2]
      have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1 (.rawArraySet (.arrVal l1) (.lit (.num nv)) vv1) =
          some (σ1.set l1 (.arrCell (vs1.set i vv1)), a1, .step (.arrVal l1)) := by
        simp [dynStepFn, isDynVal, hvv1, hs1, hchk]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w3)) hsat'
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val rfl rfl ((interpFam Δ R ρT ρK ρR γ1 [] (.rawArray elemTy)).anti harrTy))

private theorem sepKeyFields_map_snd {ΓK ΓR : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)},
      SepKeyFields ΓK ΓR es = true → SepTyList ΓK ΓR (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: rest, hk => by
    simp only [SepKeyFields, List.map_cons, SepTyList, Bool.and_eq_true] at hk ⊢
    exact ⟨hk.1, sepKeyFields_map_snd hk.2⟩

private theorem lookupField_wfSubTy {Δ : Adts} {ΓK ΓR : List (List ColKey)} {col : PString} {t : Ty} :
    ∀ {fts : List (PString × Ty)},
      WfSubTy Δ ΓK ΓR (.record fts) = true →
      lookupField fts col = some t →
      WfSubTy Δ ΓK ΓR t = true
  | [], _, hlk => by cases hlk
  | (_, ft) :: rest, hwf, hlk => by
    simp only [WfSubTy, SepTy, SepTyFields, WfExtraTy, wfDataArities, wfDataAritiesFields,
      wfMuClosed, wfMuClosedFields, Bool.and_eq_true] at hwf
    dsimp only [lookupField] at hlk
    split at hlk
    · injection hlk with heq; subst heq
      simp [WfSubTy, WfExtraTy, hwf.1.1, hwf.2.1.1, hwf.2.2.1]
    · exact lookupField_wfSubTy
        (by simp [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, hwf.1.2, hwf.2.1.2, hwf.2.2.2])
        hlk

theorem VerifiedUpgrade.fundamental {Δ : Adts} {R : Refines} {D D_full : Defs} {canonDefs : DynDefs}
    (hwfΔ : WfAdts Δ)
    (hwfRefFull : checkWfRefinesFull Δ R D_full = true)
    (hpreD : D.map (·.ty) <+: D_full.map (·.ty))
    (hwfD : ∀ d ∈ D, WfSemTy Δ [] d.ty = true)
    (hnlD : ∀ d ∈ D, noLocalValIdx d.ty = true) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {facts : List LocalFact}
      {e1 e2 : Expr},
      VerifiedUpgrade Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 →
      FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2 := by
  have hwfF : WfAdtFieldsSem Δ = true := wfAdtFieldsSem_of_wfAdts_and_refines hwfΔ hwfRefFull
  intro tvars ΓK ΓR Γ facts e1 e2 hup
  have hrec := @VerifiedUpgrade.rec Δ R D canonDefs
    (fun tvars ΓK ΓR Γ facts e1 e2 _ => FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts e1 e2)
    (fun tvars ΓK ΓR Γ facts es1 es2 _ => FundListGoal Δ R D canonDefs tvars ΓK ΓR Γ facts es1 es2)
    (fun tvars ΓK ΓR Γ facts fs1 fs2 _ => FundFieldsGoal Δ R D canonDefs tvars ΓK ΓR Γ facts fs1 fs2)
    (fun tvars ΓK ΓR Γ facts rs1 rs2 _ => FundRowsGoal Δ R D canonDefs tvars ΓK ΓR Γ facts rs1 rs2)
    (fun tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2 _ =>
      FundBranchesGoal Δ R D canonDefs tvars ΓK ΓR Γ facts adtId tyArgs scrut1 brs1 brs2)
    (fun tvars ΓK ΓR Γ facts eb1 eb2 _ => FundOptGoal Δ R D canonDefs tvars ΓK ΓR Γ facts eb1 eb2)
    (fun k_rec tvars ΓK ΓR Γ_rec facts sig bs1 bs2 _ =>
      FundBodiesGoal Δ R D canonDefs k_rec tvars ΓK ΓR Γ_rec facts sig bs1 bs2)
  apply hrec
  case nil =>
    intros; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2
    refine ⟨congrArg (· + 1) ih2.1, fun i _ _ h1 h2 => ?_⟩
    cases i with
    | zero =>
      rcases Option.some.inj h1 with rfl
      rcases Option.some.inj h2 with rfl
      exact ih1
    | succ i' => exact ih2.2 i' _ _ h1 h2
  case nil =>
    intros; exact ⟨rfl, fun _ _ _ _ h => by simp at h⟩
  case cons =>
    intro _ _ _ _ _ nm _ _ _ _ _ _ ih1 ih2
    refine ⟨congrArg (nm :: ·) ih2.1, fun i _ _ _ h1 h2 => ?_⟩
    cases i with
    | zero =>
      rcases Option.some.inj h1 with ⟨rfl, rfl⟩
      rcases Option.some.inj h2 with ⟨_, rfl⟩
      exact ih1
    | succ i' => exact ih2.2 i' _ _ _ h1 h2
  case nil =>
    intros; exact ⟨rfl, fun _ _ _ h => by simp at h⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2
    refine ⟨congrArg (· + 1) ih2.1, fun i _ _ h1 h2 => ?_⟩
    cases i with
    | zero =>
      rcases Option.some.inj h1 with rfl
      rcases Option.some.inj h2 with rfl
      exact ih1
    | succ i' => exact ih2.2 i' _ _ h1 h2
  case nil =>
    intros; exact ⟨rfl, fun _ _ _ _ h => by simp at h⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ vIdx _ _ _ _ _ _ ih1 ih2
    refine ⟨congrArg (vIdx :: ·) ih2.1, fun i _ _ _ h1 h2 => ?_⟩
    cases i with
    | zero =>
      rcases Option.some.inj h1 with ⟨rfl, rfl⟩
      rcases Option.some.inj h2 with ⟨_, rfl⟩
      exact ih1
    | succ i' => exact ih2.2 i' _ _ _ h1 h2
  case none =>
    intros; exact Or.inl ⟨rfl, rfl⟩
  case some =>
    intro _ _ _ _ _ e1 e2 _ ih; exact Or.inr ⟨e1, e2, rfl, rfl, ih⟩
  case nil =>
    intros; exact ⟨rfl, rfl, fun _ _ _ _ _ _ h => by simp at h⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2
    refine ⟨congrArg (· + 1) ih2.1, congrArg (· + 1) ih2.2.1, fun i _ _ _ _ _ hs h1 h2 => ?_⟩
    cases i with
    | zero =>
      rcases Option.some.inj hs with ⟨rfl, rfl, rfl⟩
      rcases Option.some.inj h1 with rfl
      rcases Option.some.inj h2 with rfl
      exact ih1
    | succ i' => exact ih2.2.2 i' _ _ _ _ _ hs h1 h2
  case bvar =>
    intro _ _ _ Γ _ i T _ _ hsyn _ _ _ _ _ _ _ _ _ _ _ hL _
    refine mkFund_nonVal rfl rfl hsyn (fun _ _ => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hg : Γ[i]? with
    | none => simp [hg] at hsyn
    | some t =>
      simp [hg] at hsyn; subst hsyn
      exact exprRel_bvar hL hg
  case gvar =>
    intro _ _ _ _ _ i T _ _ hsyn _ _ _ _ _ _ _ _ _ _ _ _ _
    refine mkFund_nonVal rfl rfl hsyn (fun hG _ => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hd : D[i]? with
    | none => simp [hd] at hsyn
    | some d =>
      rw [hd] at hsyn; dsimp only at hsyn
      split at hsyn
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        injection hsyn with heq; subst heq
        exact exprRel_gvar hG hd hc.1 hc.2 (hnlD d (List.mem_of_getElem? hd))
      · cases hsyn
  case lit =>
    intro _ _ _ _ _ l T _ _ hsyn k ρT ρK ρR γ1 _ w _ _ _ _ _ _
    have hTeq : T = litTy l := by
      cases l <;> (unfold synthExpr synthExprTR at hsyn; injection hsyn with h; exact h.symm)
    subst hTeq
    exact mkFund_both rfl hsyn (fun _ _ => exprRel_lit l) (fun _ _ => interpSlice_lit l)
  case lam =>
    intro tvars ΓK ΓR Γ facts paramTys b1 b2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨retTyInner, hbodySyn, hretEq⟩ := bind_ok_ex' hsyn
      injection hretEq with hTeq; subst hTeq
      have hsemPs := wfTyList_wfRefineTyList_to_wfSemList hc.1 hc.2
      let m := paramTys.length
      have hctxIn : CtxWf Δ tvars ΓK ΓR (paramTys.map (openArrowTy m 0) ++ Γ.map (shiftValTy m)) :=
        hctx.prependShift
          (sepTyList_map_openArrowTy' m 0 (wfTyList_to_sepTyList hc.1))
          (freeFromList_map_openArrowTy' m 0 (wfTyList_freeFrom hc.1))
          (wfSemList_map_openArrowTy m hsemPs)
          m
      have hsemRet := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxIn hbodySyn).1
      have hslice : GlobalEnvRelLt Δ R D canonDefs k w →
          interpSlice Δ R k ρT ρK ρR γ1 [] (.arrow paramTys (closeArrowTy m 0 retTyInner)) w
            (dynSubstList Δ γ1 (.lam m (eraseExpr b1)))
            (dynSubstList Δ γ2 (.lam m (eraseExpr b2))) := by
        intro hGLt
        refine interpSlice_lam hwfΔ hsemPs hsemRet (fun j' hj wj vs1 vs2 hwext hdefsWf hvs1 hvs2 hvsVal hvsRel => ?_)
        have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
        have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
        have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR wj γ1 γ2 := (hL.antitone_le (Nat.le_of_lt hj)).mono hwext
        have hpsOpenLen : (paramTys.map (openArrowTy m 0)).length = m := by simp [m]
        have hLIn : LocalEnvRel Δ R (paramTys.map (openArrowTy m 0) ++ Γ.map (shiftValTy m))
            j' ρT ρK ρR wj (vs1 ++ γ1) (vs2 ++ γ2) := by
          have hLIn0 := hLj.prepend hwfΔ hctx.semΓ (hvs1.trans hpsOpenLen.symm) (hvs2.trans hpsOpenLen.symm) (by
            intro i tOpen htOpen
            obtain ⟨pt, hpt, rfl⟩ := List.getElem?_map_some_inv htOpen
            have hp : i < paramTys.length :=
              Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hpt; cases hpt)
            have hptEq : paramTys[i]'hp = pt := Option.some.inj ((List.getElem?_eq_getElem hp).symm.trans hpt)
            subst hptEq
            have hv1 : i < vs1.length := hvs1.symm ▸ hp
            have hv2 : i < vs2.length := hvs2.symm ▸ hp
            exact ⟨vs1[i]'hv1, vs2[i]'hv2, List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2,
              (hvsVal i hv1 hv2).1, (hvsVal i hv1 hv2).2, hvsRel i hp hv1 hv2⟩)
          rwa [hpsOpenLen] at hLIn0
        have hpreD : (wBase w).defs1 <+: (wBase wj).defs1 := by
          have hp := hwext.base.defs1Pre
          rwa [wBase_truncLe] at hp
        have hFIn : LocalFactsHold Δ (wBase wj).defs1 (vs1 ++ γ1) (facts.map (shiftLocalFact Δ m)) := by
          simpa only [hvs1] using (hF.mono_defs hpreD).shiftVal vs1
        have hGj : GlobalEnvRel Δ R D canonDefs j' wj := (hGLt j' hj).mono hwext
        exact (ih hctxIn halloc hbodySyn j' ρT ρK ρR (vs1 ++ γ1) (vs2 ++ γ2) wj
          hlenT henv hTj hRj hLIn hFIn).1 hGj hdefsWf
      exact mkFund_both rfl hsynOrig
        (fun hG _ => exprRelWith_val rfl rfl (hslice hG.toLt))
        (fun hGLt _ => hslice hGLt)
    · cases hsyn
  case recLam =>
    intro tvars ΓK ΓR Γ facts sig bs1 bs2 idx pArgs _ ihBs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      cases hsig : sig[idx]? with
      | none => rw [hsig] at hsyn; cases hsyn
      | some triple =>
        rcases triple with ⟨pbs, ps, rt⟩
        rw [hsig] at hsyn; dsimp only at hsyn
        cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => rw [happ] at hsyn; cases hsyn
        | some resTy =>
          rw [happ] at hsyn; dsimp only at hsyn
          obtain ⟨_, hchkRec, hrest⟩ := bind_ok_ex' hsyn
          split at hrest
          · injection hrest with hTeq; subst hTeq
            have hslice : GlobalEnvRelLt Δ R D canonDefs k w →
                interpSlice Δ R k ρT ρK ρR γ1 [] resTy w
                  (dynSubstList Δ γ1 (.recLam (recSigArities sig) (eraseExprList bs1) idx))
                  (dynSubstList Δ γ2 (.recLam (recSigArities sig) (eraseExprList bs2) idx)) := by
              intro hGLt
              obtain ⟨_, hbodies⟩ := fundBodies_to_recGroup_hyp hwfΔ hwfF hwfD hctx hc.1.1.2 hc.1.2
                halloc hchkRec ihBs hlenT henv hT hR_env hL hF hGLt
              exact interpSlice_recLam hwfΔ henv hT hR_env
                ((eraseExprList_length bs1).trans ihBs.1)
                ((eraseExprList_length bs2).trans ihBs.2.1)
                hc.1.1.2 hc.1.2 hc.2 hsig happ hbodies
            exact mkFund_both rfl hsynOrig
              (fun hG _ => exprRelWith_val rfl rfl (hslice hG.toLt))
              (fun hGLt _ => hslice hGLt)
          · cases hrest
    · cases hsyn
  case letrec =>
    intro tvars ΓK ΓR Γ facts sig bs1 bs2 b1 b2 _ _ ihBs ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hchkRec, hrest1⟩ := bind_ok_ex' hsyn
      obtain ⟨bodyTyInner, hsynB, hrest2⟩ := bind_ok_ex' hrest1
      split at hrest2
      · rename_i hnun
        injection hrest2 with hTeq; subst hTeq
        obtain ⟨hsemSig, hbodies⟩ := fundBodies_to_recGroup_hyp hwfΔ hwfF hwfD hctx hc.1.2 hc.2
          halloc.1 hchkRec ihBs hlenT henv hT hR_env hL hF hG.toLt
        have hwfRecTys := checkSigWf_to_wfTyList' hc.1.2
        have hctxRec : CtxWf Δ tvars ΓK ΓR
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) :=
          hctx.prependShift
            (sepTyList_map_shiftValTy' sig.length (wfTyList_to_sepTyList hwfRecTys))
            (freeFromList_map_shiftValTy' sig.length (wfTyList_freeFrom hwfRecTys))
            (wfSemList_map_shiftValTy sig.length hsemSig.1)
            sig.length
        have hsemBody := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxRec hsynB).1
        refine exprRel_letrec hwfΔ
          ((eraseExprList_length bs1).trans ihBs.1)
          ((eraseExprList_length bs2).trans ihBs.2.1)
          hc.1.2 hc.2 hsemBody hnun hbodies (fun j' hj hrecEnv => ?_)
        have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
        have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
        have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR (truncLe (Nat.le_of_lt hj) w) γ1 γ2 :=
          hL.antitone_le (Nat.le_of_lt hj)
        let rl1 := mkDynRecLams (recSigArities sig)
          (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ1) (eraseExprList bs1))
        let rl2 := mkDynRecLams (recSigArities sig)
          (dynSubstBodies Δ (recSigArities sig) sig.length (dynSubstEnv γ2) (eraseExprList bs2))
        have hrl1Len : rl1.length = ((sigRecTys sig).map (shiftValTy sig.length)).length := by
          simp [rl1, mkDynRecLams, sigRecTys]
        have hrl2Len : rl2.length = ((sigRecTys sig).map (shiftValTy sig.length)).length := by
          simp [rl2, mkDynRecLams, sigRecTys]
        have hsigShLen : ((sigRecTys sig).map (shiftValTy sig.length)).length = sig.length := by
          simp [sigRecTys]
        have hLRec : LocalEnvRel Δ R
            ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length))
            j' ρT ρK ρR (truncLe (Nat.le_of_lt hj) w) (rl1 ++ γ1) (rl2 ++ γ2) := by
          have hLRec0 := hLj.prepend hwfΔ hctx.semΓ hrl1Len hrl2Len (fun rIdx tSh htSh => by
            obtain ⟨t, ht, rfl⟩ := List.getElem?_map_some_inv htSh
            exact hrecEnv rIdx t ht)
          rwa [hsigShLen] at hLRec0
        have hrl1K : rl1.length = sig.length := by simpa [sigRecTys] using hrl1Len
        have hFRec : LocalFactsHold Δ (wBase (truncLe (Nat.le_of_lt hj) w)).defs1 (rl1 ++ γ1)
            (facts.map (shiftLocalFact Δ sig.length)) := by
          rw [wBase_truncLe, ← hrl1K]
          exact hF.shiftVal rl1
        have hGj : GlobalEnvRel Δ R D canonDefs j' (truncLe (Nat.le_of_lt hj) w) := hG.toLt j' hj
        have hdefsj : WorldDefsWf Δ R j' (truncLe (Nat.le_of_lt hj) w) :=
          hdefs.antiLe (Nat.le_of_lt hj)
        exact (ihB hctxRec halloc.2 hsynB j' ρT ρK ρR (rl1 ++ γ1) (rl2 ++ γ2)
          (truncLe (Nat.le_of_lt hj) w) hlenT henv hTj hRj hLRec hFRec).1 hGj hdefsj
      · cases hrest2
    · cases hsyn
  case methVal =>
    intro tvars ΓK ΓR Γ facts selfTy b1 b2 hupB ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨fnTyInner, hsynFn, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · rename_i hcf
        simp only [Bool.and_eq_true] at hcf
        injection hrest with hTeq; subst hTeq
        have hsemSelf := wfTy_wfRefineTy_to_wfSemTy hc.1.1.1 hc.1.1.2
        have hctxIn : CtxWf Δ tvars ΓK ΓR (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) :=
          hctx.prependShift (Γ_pre := [shiftValTy 1 selfTy])
            (by simp [SepTyList, sepTy_shiftValTy' 1 (wfTy_to_sepTy hc.1.1.1)])
            (by simp [freeFromList, freeFrom_shiftValTy' 1 (wfTy_freeFrom hc.1.1.1)])
            (by simp [wfSemList_cons, wfSemTy_shiftValTy 1 hsemSelf]; rfl)
            1
        have hsemFnInner := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxIn hsynFn).1
        obtain ⟨ar, fb1, fb2, heB1, heB2⟩ := hupB.eraseExpr_isMethFnLam hc.2
        have hvwB1 : isValWrapper b1 = true := isValWrapper_of_isMethFnLam hc.2
        have hslice : GlobalEnvRelLt Δ R D canonDefs k w →
            interpSlice Δ R k ρT ρK ρR γ1 [] (.meth selfTy (exitValBindersInTy 1 .cov fnTyInner)) w
              (dynSubstList Δ γ1 (eraseExpr (.methVal selfTy b1)))
              (dynSubstList Δ γ2 (eraseExpr (.methVal selfTy b2))) := by
          intro hGLt
          dsimp only [eraseExpr]
          rw [heB1, heB2]
          refine interpSlice_methVal hwfΔ hsemSelf hsemFnInner hcf.2 (fun j' hj wj s1 s2 hwext hs1 hs2 hsRel => ?_)
          have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
          have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
          have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR wj γ1 γ2 := (hL.antitone_le (Nat.le_of_lt hj)).mono hwext
          have hLIn : LocalEnvRel Δ R (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) j' ρT ρK ρR wj
              (s1 :: γ1) (s2 :: γ2) := by
            refine hLj.prepend (Γ_pre := [shiftValTy 1 selfTy]) (γ1_pre := [s1]) (γ2_pre := [s2])
              hwfΔ hctx.semΓ rfl rfl (fun i t0 ht0 => ?_)
            cases i with
            | zero => rcases Option.some.inj ht0 with rfl; exact ⟨s1, s2, rfl, rfl, hs1, hs2, hsRel⟩
            | succ _ => simp at ht0
          have hpreD : (wBase w).defs1 <+: (wBase wj).defs1 := by
            have hp := hwext.base.defs1Pre
            rwa [wBase_truncLe] at hp
          have hFIn : LocalFactsHold Δ (wBase wj).defs1 (s1 :: γ1) (facts.map (shiftLocalFact Δ 1)) :=
            (hF.mono_defs hpreD).shiftVal [s1]
          have hGLtj : GlobalEnvRelLt Δ R D canonDefs j' wj := ((hGLt j' hj).mono hwext).toLt
          have hres := (ihB hctxIn halloc hsynFn j' ρT ρK ρR (s1 :: γ1) (s2 :: γ2) wj
            hlenT henv hTj hRj hLIn hFIn).2.1 hGLtj hvwB1
          rwa [heB1, heB2] at hres
        exact mkFund_both rfl hsynOrig
          (fun hG _ => exprRelWith_val rfl rfl (hslice hG.toLt))
          (fun hGLt _ => hslice hGLt)
      · cases hrest
    · cases hsyn
  case tyLam =>
    intro tvars ΓK ΓR Γ facts b1 b2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hpoly
      obtain ⟨bodyTy, hsynB, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      have hvwB : isValWrapper b1 = true := isValWrapper_of_isPolySafe hpoly
      have hbody : GlobalEnvRelLt Δ R D canonDefs k w →
          ∀ (Rf : SemTypeFam), BoundedByTopUpTo Δ R k Rf →
            interpSlice Δ R k (Rf :: ρT) ρK ρR γ1 [] bodyTy w
              (dynSubstList Δ γ1 (eraseExpr b1))
              (dynSubstList Δ γ2 (eraseExpr b2)) := by
        intro hGLt Rf hb
        have hT' : ∀ F ∈ Rf :: ρT, BoundedByTopUpTo Δ R k F := by
          intro F hF; rcases List.mem_cons.mp hF with rfl | htl; exact hb; exact hT F htl
        exact (ih hctx.enterTy halloc hsynB k (Rf :: ρT) ρK ρR γ1 γ2 w
          (by simp [hlenT]) henv hT' hR_env (hL.shiftTy Rf) (hF.shiftTy 1)).2.1 hGLt hvwB
      exact mkFund_both rfl hsynOrig
        (fun hG _ => exprRel_tyLam (hbody hG.toLt))
        (fun hGLt _ => interpSlice_tyLam (hbody hGLt))
    · cases hsyn
  case tyApp =>
    intro tvars ΓK ΓR Γ facts e1 e2 argTy _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i bodyTy
      dsimp only at hrest
      split at hrest
      · injection hrest with hTeq; subst hTeq
        obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
        have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
        rw [hunf] at hwfUnf
        simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
        have hordBody := sepTy_noOrderedRvar bodyTy hwfUnf.1
        have hnfArg := wfRefineTy_noFreeArrowParam argTy hc.1.2
        have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
        exact mkFund_both rfl hsynOrig
          (fun hG hdefs => exprRel_tyApp hT hunf hordBody hnfArg hc.2 (hih.1 hG hdefs))
          (fun hGLt hvw => interpSlice_tyApp hT hunf hordBody hnfArg hc.2 (hih.2.1 hGLt hvw))
      · cases hrest
    · cases hsyn
  case keyLam =>
    intro tvars ΓK ΓR Γ facts avoid b1 b2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bodyTy, hsynB, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      have hvwB : isValWrapper b1 = true := isValWrapper_of_isPolySafe hc.1
      have hbody : GlobalEnvRelLt Δ R D canonDefs k w →
          ∀ (s : PString), (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
            interpSlice Δ R k ρT (s :: ρK) ρR γ1 [] bodyTy w
              (dynSubstList Δ γ1 (eraseExpr b1))
              (dynSubstList Δ γ2 (eraseExpr b2)) := by
        intro hGLt s hap
        exact (ih (hctx.enterKey avoid) halloc hsynB k ρT (s :: ρK) ρR γ1 γ2 w
          hlenT (henv.enterKey hap) hT hR_env (hL.shiftKey s) hF).2.1 hGLt hvwB
      exact mkFund_both rfl hsynOrig
        (fun hG _ => exprRel_keyLam (hbody hG.toLt))
        (fun hGLt _ => interpSlice_keyLam (hbody hGLt))
    · cases hsyn
  case keyApp =>
    intro tvars ΓK ΓR Γ facts e1 e2 ck _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i avoid bodyTy
      dsimp only at hrest
      split at hrest
      · rename_i hap
        injection hrest with hTeq; subst hTeq
        obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
        have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
        rw [hunf] at hwfUnf
        simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
        have hordBody := sepTy_noOrderedRvar bodyTy hwfUnf.1
        have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
        exact mkFund_both rfl hsynOrig
          (fun hG hdefs => exprRel_keyApp henv hunf hordBody hap (hih.1 hG hdefs))
          (fun hGLt hvw => interpSlice_keyApp henv hunf hordBody hap (hih.2.1 hGLt hvw))
      · cases hrest
    · cases hsyn
  case rowLam =>
    intro tvars ΓK ΓR Γ facts avoid b1 b2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bodyTy, hsynB, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      have hvwB : isValWrapper b1 = true := isValWrapper_of_isPolySafe hc.1
      have hbody : GlobalEnvRelLt Δ R D canonDefs k w →
          ∀ (rs : SemSchema), WfSemSchemaUpTo Δ R k rs →
            (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
            interpSlice Δ R k ρT ρK (rs :: ρR) γ1 [] bodyTy w
              (dynSubstList Δ γ1 (eraseExpr b1))
              (dynSubstList Δ γ2 (eraseExpr b2)) := by
        intro hGLt rs hrs hap
        have hR' : ∀ r0 ∈ rs :: ρR, WfSemSchemaUpTo Δ R k r0 := by
          intro r0 hr0; rcases List.mem_cons.mp hr0 with rfl | htl; exact hrs; exact hR_env r0 htl
        exact (ih (hctx.enterRow avoid) halloc hsynB k ρT ρK (rs :: ρR) γ1 γ2 w
          hlenT (henv.enterRow hap) hT hR' (hL.shiftRow rs) hF).2.1 hGLt hvwB
      exact mkFund_both rfl hsynOrig
        (fun hG _ => exprRel_rowLam (hbody hG.toLt))
        (fun hGLt _ => interpSlice_rowLam (hbody hGLt))
    · cases hsyn
  case rowApp =>
    intro tvars ΓK ΓR Γ facts e1 e2 sch _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨fnTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i avoid bodyTy
      dsimp only at hrest
      split at hrest
      · rename_i hap
        split at hrest
        · injection hrest with hTeq; subst hTeq
          obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
          have hwfUnf := (wfSubTy_unfoldRefineHead' hsemFn hwfFn).2
          rw [hunf] at hwfUnf
          simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
          have hordBody := sepTy_noOrderedRvar bodyTy hwfUnf.1
          have hsepSch := wfSchema_to_sepSchema hc.1.1
          have hnfSch := wfRefineSchema_noFreeArrowParam sch hc.1.2
          have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
          exact mkFund_both rfl hsynOrig
            (fun hG hdefs => exprRel_rowApp henv hT hR_env hunf hordBody hsepSch hc.2 hnfSch hap (hih.1 hG hdefs))
            (fun hGLt hvw => interpSlice_rowApp henv hT hR_env hunf hordBody hsepSch hc.2 hnfSch hap (hih.2.1 hGLt hvw))
        · cases hrest
      · cases hrest
    · cases hsyn
  case fold =>
    intro tvars ΓK ΓR Γ facts muTy e1 e2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases muTy <;> try (cases hsyn; done)
    rename_i body
    dsimp only at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨eTy, hsynE, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · rename_i hsub
        injection hrest with hTeq; subst hTeq
        have hwfMu := wfTy_wfSubTy hc.1 hc.2
        have hnmBody : noSurfaceMeth body = true := by
          simp only [WfTy, Bool.and_eq_true] at hc; exact hc.1.2
        have hnfMu : noFreeArrowParam 0 (.mu body) = true := wfRefineTy_noFreeArrowParam (.mu body) hc.2
        have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2
        have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
        exact mkFund_both rfl hsynOrig
          (fun hG hdefs => exprRel_fold hwfΔ hctx.wfK henv hT hR_env hwfMu hnmBody hnfMu hwfETy hsub (hih.1 hG hdefs))
          (fun hGLt hvw => interpSlice_fold hwfΔ hctx.wfK henv hT hR_env hwfMu hnmBody hnfMu hwfETy hsub (hih.2.1 hGLt hvw))
      · cases hrest
    · cases hsyn
  case unfold =>
    intro tvars ΓK ΓR Γ facts e1 e2 _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    rename_i body
    injection hrest with hTeq; subst hTeq
    obtain ⟨hsemE, hwfE⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
    obtain ⟨hsemUnf, hwfUnf⟩ := wfSubTy_unfoldRefineHead' hsemE hwfE
    rw [hunf] at hsemUnf hwfUnf
    simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
    have hordBody := sepTy_noOrderedRvar body hwfUnf.1
    have hnfMu := wfSemTy_nil_noFreeArrowParam hsemUnf
    have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
    exact mkFund_both rfl hsynOrig
      (fun hG hdefs => exprRel_unfold hunf hordBody hnfMu (hih.1 hG hdefs))
      (fun hGLt hvw => interpSlice_unfold hunf hordBody hnfMu (hih.2.1 hGLt hvw))
  case tuple =>
    intro tvars ΓK ΓR Γ facts alloc es1 es2 _ ihL T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    cases alloc with
    | some _ => simp [checkInputAllocsWith] at halloc
    | none =>
      unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
      obtain ⟨ts, hsynL, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      obtain ⟨hlen1, hinv⟩ := synthTupleList_inv hsynL
      have hlen2 : es2.length = ts.length := ihL.1.symm.trans hlen1
      refine exprRel_tuple
        ((dynSubstExprs_eraseExprList_length Δ γ1 es1).trans hlen1)
        ((dynSubstExprs_eraseExprList_length Δ γ2 es2).trans hlen2)
        (fun i ht h1 h2 j hjk w1 hkeep => ?_)
      have he1 : i < es1.length := hlen1.symm ▸ ht
      have he2 : i < es2.length := hlen2.symm ▸ ht
      rw [dynSubstExprs_eraseExprList_getElem Δ γ1 es1 i h1 he1,
          dynSubstExprs_eraseExprList_getElem Δ γ2 es2 i h2 he2]
      exact fund_at_keepDefs
        (ihL.2 i _ _ (List.getElem?_eq_getElem he1) (List.getElem?_eq_getElem he2))
        hctx (checkInputAllocsList_getElem he1 halloc) (hinv i he1 ht)
        hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
  case tupleGet =>
    intro tvars ΓK ΓR Γ facts e1 e2 idx _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    rename_i ts
    dsimp only at hrest
    cases hidx : ts[idx]? with
    | none => rw [hidx] at hrest; cases hrest
    | some t =>
      rw [hidx] at hrest; injection hrest with hTeq; subst hTeq
      exact exprRel_tupleGet hunf hidx
        ((ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case record =>
    intro tvars ΓK ΓR Γ facts alloc fs1 fs2 _ ihF T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    cases alloc with
    | some _ => simp [checkInputAllocsWith] at halloc
    | none =>
      unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
      split at hsyn
      · rename_i hdist
        obtain ⟨fts, hsynF, hret⟩ := bind_ok_ex' hsyn
        injection hret with hTeq; subst hTeq
        obtain ⟨hfst1, hinv⟩ := synthFieldList_inv hsynF
        have hdistFts : distinctStrings (fts.map Prod.fst) = true := hfst1 ▸ hdist
        have hlen1 : fs1.length = fts.length := by
          have h := congrArg List.length hfst1; simpa using h
        have hfst2 : fs2.map Prod.fst = fts.map Prod.fst := ihF.1.symm.trans hfst1
        have hlen2 : fs2.length = fts.length := by
          have h := congrArg List.length hfst2; simpa using h
        refine exprRel_record hT hdistFts
          ((dynSubstFields_eraseExprFields_fst Δ γ1 fs1).trans hfst1)
          ((dynSubstFields_eraseExprFields_fst Δ γ2 fs2).trans hfst2)
          (fun i ht h1 h2 j hjk w1 hkeep => ?_)
        have hf1 : i < fs1.length := hlen1.symm ▸ ht
        have hf2 : i < fs2.length := hlen2.symm ▸ ht
        rw [dynSubstFields_eraseExprFields_getElem_snd Δ γ1 fs1 i h1 hf1,
            dynSubstFields_eraseExprFields_getElem_snd Δ γ2 fs2 i h2 hf2]
        have hnmEq : (fs2[i]'hf2).1 = (fs1[i]'hf1).1 := by
          have h1m : (fs1.map Prod.fst)[i]? = some (fs1[i]'hf1).1 := by simp [List.getElem?_eq_getElem hf1]
          have h2m : (fs2.map Prod.fst)[i]? = some (fs2[i]'hf2).1 := by simp [List.getElem?_eq_getElem hf2]
          rw [ihF.1] at h1m
          exact Option.some.inj (h2m.symm.trans h1m)
        have hg1 : fs1[i]? = some ((fs1[i]'hf1).1, (fs1[i]'hf1).2) := List.getElem?_eq_getElem hf1
        have hg2 : fs2[i]? = some ((fs1[i]'hf1).1, (fs2[i]'hf2).2) := by
          rw [← hnmEq]; exact List.getElem?_eq_getElem hf2
        exact fund_at_keepDefs (ihF.2 i _ _ _ hg1 hg2) hctx
          (checkInputAllocsFields_getElem hf1 halloc) (hinv i hf1 ht)
          hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
      · cases hsyn
  case recExtend =>
    intro tvars ΓK ΓR Γ facts b1 b2 u1 u2 _ _ ihB ihU T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hdist
      obtain ⟨baseTy0, hsynB, hrest1⟩ := bind_ok_ex' hsyn
      obtain ⟨updTys, hsynU, hrest2⟩ := bind_ok_ex' hrest1
      obtain ⟨hfst1, hinvU⟩ := synthFieldList_inv hsynU
      have hdistU : distinctStrings (updTys.map Prod.fst) = true := hfst1 ▸ hdist
      have hfst2 : u2.map Prod.fst = updTys.map Prod.fst := ihU.1.symm.trans hfst1
      have hlen1 : u1.length = updTys.length := by have h := congrArg List.length hfst1; simpa using h
      have hlen2 : u2.length = updTys.length := by have h := congrArg List.length hfst2; simpa using h
      have huRel : ∀ (i : Nat) (ht : i < updTys.length)
          (h1 : i < (dynSubstFields Δ (dynSubstEnv γ1) (eraseExprFields u1)).length)
          (h2 : i < (dynSubstFields Δ (dynSubstEnv γ2) (eraseExprFields u2)).length)
          (j : Nat) (hjk : j ≤ k) (w1 : World j),
          WExtKeepDefs j (truncLe hjk w) w1 →
          exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (updTys[i]'ht).2).rel
            ((dynSubstFields Δ (dynSubstEnv γ1) (eraseExprFields u1))[i]'h1).2
            ((dynSubstFields Δ (dynSubstEnv γ2) (eraseExprFields u2))[i]'h2).2 := by
        intro i ht h1 h2 j hjk w1 hkeep
        have hf1 : i < u1.length := hlen1.symm ▸ ht
        have hf2 : i < u2.length := hlen2.symm ▸ ht
        rw [dynSubstFields_eraseExprFields_getElem_snd Δ γ1 u1 i h1 hf1,
            dynSubstFields_eraseExprFields_getElem_snd Δ γ2 u2 i h2 hf2]
        have hnmEq : (u2[i]'hf2).1 = (u1[i]'hf1).1 := by
          have h1m : (u1.map Prod.fst)[i]? = some (u1[i]'hf1).1 := by simp [List.getElem?_eq_getElem hf1]
          have h2m : (u2.map Prod.fst)[i]? = some (u2[i]'hf2).1 := by simp [List.getElem?_eq_getElem hf2]
          rw [ihU.1] at h1m
          exact Option.some.inj (h2m.symm.trans h1m)
        have hg1 : u1[i]? = some ((u1[i]'hf1).1, (u1[i]'hf1).2) := List.getElem?_eq_getElem hf1
        have hg2 : u2[i]? = some ((u1[i]'hf1).1, (u2[i]'hf2).2) := by
          rw [← hnmEq]; exact List.getElem?_eq_getElem hf2
        exact fund_at_keepDefs (ihU.2 i _ _ _ hg1 hg2) hctx
          (checkInputAllocsFields_getElem hf1 halloc.2) (hinvU i hf1 ht)
          hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
      have hbRel := (ihB hctx halloc.1 hsynB k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs
      cases hunf : unfoldRefineHead baseTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
      · rename_i baseFs
        injection hrest2 with hTeq; subst hTeq
        exact exprRel_recExtend_record hT hunf hdistU
          ((dynSubstFields_eraseExprFields_fst Δ γ1 u1).trans hfst1)
          ((dynSubstFields_eraseExprFields_fst Δ γ2 u2).trans hfst2)
          hbRel huRel
      · rename_i s
        dsimp only at hrest2
        split at hrest2
        · rename_i hopenC
          simp only [Bool.and_eq_true] at hopenC
          injection hrest2 with hTeq; subst hTeq
          obtain ⟨hsemB, hwfB⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynB
          have hwfUnf := (wfSubTy_unfoldRefineHead' hsemB hwfB).2
          rw [hunf] at hwfUnf
          have hsObj := wfSubSchema_of_openRec_unord hwfUnf
          have hsepUpd := (synthFieldList_sound hwfΔ hctx.wfK hctx.sepΓ hctx.freeΓ hsynU).2
          have hexUpd := wfSemFields_to_wfExtraFields (synthFieldList_wfSemFields hwfF hwfD hctx.semΓ hsynU).1
          exact exprRel_recExtend_openRec hwfΔ hctx.wfK henv hT hR_env hunf hsObj
            hsepUpd hexUpd hopenC.2 hdistU
            ((dynSubstFields_eraseExprFields_fst Δ γ1 u1).trans hfst1)
            ((dynSubstFields_eraseExprFields_fst Δ γ2 u2).trans hfst2)
            hbRel huRel
        · cases hrest2
    · cases hsyn
  case instFields =>
    intro tvars ΓK ΓR Γ facts e1 e2 insts _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
      cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
      rename_i fts
      dsimp only at hrest
      split at hrest
      · rename_i hfc
        simp only [Bool.and_eq_true] at hfc
        cases happ : applyInstFieldTys Δ tvars ΓK ΓR insts fts with
        | none => rw [happ] at hrest; cases hrest
        | some outFts =>
          rw [happ] at hrest; dsimp only at hrest
          split at hrest
          · injection hrest with hTeq; subst hTeq
            obtain ⟨hsemE, hwfE⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
            have hwfUnf := (wfSubTy_unfoldRefineHead' hsemE hwfE).2
            rw [hunf] at hwfUnf
            simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
            have hih := ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
            exact mkFund_both rfl hsynOrig
              (fun hG hdefs => exprRel_instFields henv hT hR_env hunf hwfUnf.1 hfc.1 hc.2 happ (hih.1 hG hdefs))
              (fun hGLt hvw => interpSlice_instFields henv hT hR_env hunf hwfUnf.1 hfc.1 hc.2 happ (hih.2.1 hGLt hvw))
          · cases hrest
      · cases hrest
    · cases hsyn
  case getField =>
    intro tvars ΓK ΓR Γ facts e1 e2 col _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
    have heRel := (ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs
    obtain ⟨hsemE, hwfE⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
    have hwfUnf := (wfSubTy_unfoldRefineHead' hsemE hwfE).2
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest hwfUnf <;> try (cases hrest; done)
    · rename_i fts
      dsimp only at hrest
      cases hlk : lookupField fts col with
      | none => rw [hlk] at hrest; cases hrest
      | some t =>
        rw [hlk] at hrest; dsimp only at hrest
        by_cases hnm : noSurfaceMeth t = true
        · simp only [hnm, ↓reduceIte] at hrest
          injection hrest with hTeq; subst hTeq
          exact exprRel_getField_record hwfΔ hctx.wfK henv hT hR_env hunf hwfUnf hlk
            (Or.inl ⟨hnm, rfl⟩) heRel
        · simp only [hnm, Bool.false_eq_true, ↓reduceIte] at hrest
          cases t <;> try (cases hrest; done)
          rename_i selfTy fnTy
          dsimp only at hrest
          split at hrest
          · rename_i hvself
            injection hrest with hTeq; subst hTeq
            have hwfMeth : WfSubTy Δ ΓK ΓR (.meth selfTy fnTy) = true := lookupField_wfSubTy hwfUnf hlk
            have hwfSelf : WfSubTy Δ ΓK ΓR selfTy = true := by
              simp only [WfSubTy, SepTy, WfExtraTy, wfDataArities, wfMuClosed, Bool.and_eq_true] at hwfMeth
              simp [WfSubTy, WfExtraTy, hwfMeth.1.1.1, hwfMeth.2.1.1, hwfMeth.2.2.1]
            exact exprRel_getField_record hwfΔ hctx.wfK henv hT hR_env hunf hwfUnf hlk
              (Or.inr ⟨selfTy, fnTy, rfl, rfl, hwfSelf, hvself⟩) heRel
          · cases hrest
    · rename_i s
      dsimp only at hrest
      cases hlk : lookupColKey s.entries (.lit col) with
      | none => rw [hlk] at hrest; cases hrest
      | some t =>
        rw [hlk] at hrest; dsimp only at hrest
        split at hrest
        · injection hrest with hTeq; subst hTeq
          have hpw : pairwiseKeyApart ΓK (s.entries.map Prod.fst) = true := by
            cases s with
            | mk es tl ord =>
              simp only [WfSubTy, SepTy, SepSchema, Bool.and_eq_true] at hwfUnf
              exact hwfUnf.1.1.1.1.1
          exact exprRel_getField_openRec henv hunf hpw hlk heRel
        · cases hrest
  case getFieldDirect =>
    intro tvars ΓK ΓR Γ facts e1 e2 col _ ih T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
    have heRel := (ih hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs
    obtain ⟨hsemE, hwfE⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE
    have hwfUnf := (wfSubTy_unfoldRefineHead' hsemE hwfE).2
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest hwfUnf <;> try (cases hrest; done)
    · rename_i fts
      dsimp only at hrest
      cases hlk : lookupField fts col with
      | none => rw [hlk] at hrest; cases hrest
      | some t =>
        rw [hlk] at hrest; dsimp only at hrest
        split at hrest
        · rename_i hnm
          injection hrest with hTeq; subst hTeq
          exact exprRel_getFieldDirect_record hT hunf hlk hnm heRel
        · cases hrest
    · rename_i s
      dsimp only at hrest
      cases hlk : lookupColKey s.entries (.lit col) with
      | none => rw [hlk] at hrest; cases hrest
      | some t =>
        rw [hlk] at hrest; dsimp only at hrest
        split at hrest
        · rename_i hnm
          injection hrest with hTeq; subst hTeq
          have hpw : pairwiseKeyApart ΓK (s.entries.map Prod.fst) = true := by
            cases s with
            | mk es tl ord =>
              simp only [WfSubTy, SepTy, SepSchema, Bool.and_eq_true] at hwfUnf
              exact hwfUnf.1.1.1.1.1
          exact exprRel_getFieldDirect_openRec henv hunf hpw hlk hnm heRel
        · cases hrest
  case rowLit =>
    intro tvars ΓK ΓR Γ facts alloc fs1 fs2 _ ihF T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    cases alloc with
    | some _ => simp [checkInputAllocsWith] at halloc
    | none =>
      unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
      split at hsyn
      · rename_i hdist
        obtain ⟨fts, hsynF, hrest⟩ := bind_ok_ex' hsyn
        split at hrest
        · rename_i hnmFts
          injection hrest with hTeq; subst hTeq
          obtain ⟨hfst1, hinv⟩ := synthFieldList_inv hsynF
          have hdistFts : distinctStrings (fts.map Prod.fst) = true := hfst1 ▸ hdist
          have hfst2 : fs2.map Prod.fst = fts.map Prod.fst := ihF.1.symm.trans hfst1
          have hlen1 : fs1.length = fts.length := by have h := congrArg List.length hfst1; simpa using h
          have hlen2 : fs2.length = fts.length := by have h := congrArg List.length hfst2; simpa using h
          refine exprRel_rowLit hT hdistFts hnmFts
            ((dynSubstFields_eraseExprFields_fst Δ γ1 fs1).trans hfst1)
            ((dynSubstFields_eraseExprFields_fst Δ γ2 fs2).trans hfst2)
            (fun i ht h1 h2 j hjk w1 hkeep => ?_)
          have hf1 : i < fs1.length := hlen1.symm ▸ ht
          have hf2 : i < fs2.length := hlen2.symm ▸ ht
          rw [dynSubstFields_eraseExprFields_getElem_snd Δ γ1 fs1 i h1 hf1,
              dynSubstFields_eraseExprFields_getElem_snd Δ γ2 fs2 i h2 hf2]
          have hnmEq : (fs2[i]'hf2).1 = (fs1[i]'hf1).1 := by
            have h1m : (fs1.map Prod.fst)[i]? = some (fs1[i]'hf1).1 := by simp [List.getElem?_eq_getElem hf1]
            have h2m : (fs2.map Prod.fst)[i]? = some (fs2[i]'hf2).1 := by simp [List.getElem?_eq_getElem hf2]
            rw [ihF.1] at h1m
            exact Option.some.inj (h2m.symm.trans h1m)
          have hg1 : fs1[i]? = some ((fs1[i]'hf1).1, (fs1[i]'hf1).2) := List.getElem?_eq_getElem hf1
          have hg2 : fs2[i]? = some ((fs1[i]'hf1).1, (fs2[i]'hf2).2) := by
            rw [← hnmEq]; exact List.getElem?_eq_getElem hf2
          exact fund_at_keepDefs (ihF.2 i _ _ _ hg1 hg2) hctx
            (checkInputAllocsFields_getElem hf1 halloc) (hinv i hf1 ht)
            hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
        · cases hrest
      · cases hsyn
  case rowLit1 =>
    intro tvars ΓK ΓR Γ facts c1 c2 v1 v2 _ _ ihC ihV T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨colTy, hsynC, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨valTy, hsynV, hrest2⟩ := bind_ok_ex' hrest1
    split at hrest2
    · rename_i hnmVal
      have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      have hcRel := (ihC hctx halloc.1 hsynC k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs
      have hvRel := fund_at_keepDefs ihV hctx halloc.2 hsynV hlenT henv hT hR_env hL hF hG hdefs
      have hspec : (∃ ck, colTy = .singStr ck ∧ T = .row (.mk [(ck, valTy)] .closed false)) ∨
          (strictSubCheck subCheckFuel colTy .str = true ∧ T = .row (.mk [] (.slush valTy) false)) := by
        cases colTy with
        | singStr ck =>
          injection hrest2 with hTeq; exact Or.inl ⟨ck, rfl, hTeq.symm⟩
        | _ =>
          dsimp only at hrest2
          split at hrest2
          · rename_i hsub; injection hrest2 with hTeq; exact Or.inr ⟨hsub, hTeq.symm⟩
          · cases hrest2
      exact exprRel_rowLit1 hwfΔ hctx.wfK henv hT hR_env hnmVal hwfCol hspec hcRel hvRel
    · cases hrest2
  case rowGet =>
    intro tvars ΓK ΓR Γ facts r1 r2 c1 c2 _ _ ihR ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rowTy0, hsynR, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨colTy, hsynC, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    rename_i s
    dsimp only at hrest2
    obtain ⟨hsemR, hwfR⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynR
    have hwfUnf := (wfSubTy_unfoldRefineHead' hsemR hwfR).2
    rw [hunf] at hwfUnf
    have hwfSch := wfSubSchema_of_row hwfUnf
    have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
    have hrRel := (ihR hctx halloc.1 hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs
    have hcRel := fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs
    have hspec :
        (∃ ck, colTy = .singStr ck ∧ lookupColKey s.entries ck = some T) ∨
        (slushApartTy ΓK ΓR colTy s = some T) ∨
        (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
          T = schemaSlushRetTy s u) := by
      have hdyn : (match slushApartTy ΓK ΓR colTy s with
            | some u => Except.ok u
            | none =>
              if strictSubCheck subCheckFuel colTy .str = true then
                match s.tail with
                | .slush u => Except.ok (schemaSlushRetTy s u)
                | _ => Except.error "row-get dynamic lookup requires slush row"
              else Except.error "row-get column must be string") = .ok T →
          (slushApartTy ΓK ΓR colTy s = some T) ∨
          (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
            T = schemaSlushRetTy s u) := by
        intro hd
        cases hsap : slushApartTy ΓK ΓR colTy s with
        | some u =>
          rw [hsap] at hd; injection hd with hTeq; subst hTeq
          exact Or.inl rfl
        | none =>
          rw [hsap] at hd; dsimp only at hd
          split at hd
          · rename_i hsub
            cases htl : s.tail <;> rw [htl] at hd <;> try (cases hd; done)
            rename_i u; injection hd with hTeq
            exact Or.inr ⟨u, rfl, hsub, hTeq.symm⟩
          · cases hd
      cases colTy with
      | singStr ck =>
        dsimp only at hrest2
        cases hlk : lookupColKey s.entries ck with
        | some t =>
          rw [hlk] at hrest2; injection hrest2 with hTeq; subst hTeq
          exact Or.inl ⟨ck, rfl, hlk⟩
        | none =>
          rw [hlk] at hrest2
          exact Or.inr (hdyn hrest2)
      | _ =>
        exact Or.inr (hdyn hrest2)
    exact exprRel_rowGet hwfΔ hctx.wfK henv hT hR_env hunf hwfSch hwfCol hspec hrRel hcRel
  case rowHas =>
    intro tvars ΓK ΓR Γ facts r1 r2 c1 c2 _ _ ihR ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rowTy0, hsynR, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨colTy, hsynC, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      exact exprRel_rowHas hwfΔ hctx.wfK henv hT hR_env hunf hwfCol hsub
        ((ihR hctx halloc.1 hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case rowColCount =>
    intro tvars ΓK ΓR Γ facts r1 r2 _ ihR T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rowTy0, hsynR, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_rowColCount hunf
      ((ihR hctx halloc hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case rowColNameN =>
    intro tvars ΓK ΓR Γ facts r1 r2 i1 i2 _ _ ihR ihI T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rowTy0, hsynR, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨idxTy, hsynI, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      have hwfIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      exact exprRel_rowColNameN hwfΔ hctx.wfK henv hT hR_env hunf hwfIdx hsub
        ((ihR hctx halloc.1 hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihI hctx halloc.2 hsynI hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case tableLit =>
    intro tvars ΓK ΓR Γ facts alloc cols hintTys rs1 rs2 _ ihRs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    cases alloc with
    | some _ => simp [checkInputAllocsWith] at halloc
    | none =>
      unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
      split at hsyn
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨_, hchkRows, hret⟩ := bind_ok_ex' hsyn
        injection hret with hTeq; subst hTeq
        have hsepH := wfTyList_to_sepTyList hc.1.1.2
        have hexH := wfSemList_to_wfExtraList (wfTyList_wfRefineTyList_to_wfSemList hc.1.1.2 hc.1.2)
        refine exprRel_tableLit hT hc.1.1.1.1 hc.1.1.1.2 hc.2
          (((dynSubstRows_eraseExprRows_length Δ γ1 rs1).trans ihRs.1).trans
            (dynSubstRows_eraseExprRows_length Δ γ2 rs2).symm)
          (fun rIdx hr1 hr2 => ?_)
        have hrs1Lt : rIdx < rs1.length := (dynSubstRows_eraseExprRows_length Δ γ1 rs1) ▸ hr1
        have hrs2Lt : rIdx < rs2.length := (dynSubstRows_eraseExprRows_length Δ γ2 rs2) ▸ hr2
        rw [dynSubstRows_eraseExprRows_getElem Δ γ1 rs1 rIdx hr1 hrs1Lt,
            dynSubstRows_eraseExprRows_getElem Δ γ2 rs2 rIdx hr2 hrs2Lt]
        have hrowGoal := ihRs.2 rIdx _ _ (List.getElem?_eq_getElem hrs1Lt) (List.getElem?_eq_getElem hrs2Lt)
        have hrowAlloc := checkInputAllocsRows_getElem hrs1Lt halloc
        have hrowChk := checkTableRows_inv hchkRows rIdx hrs1Lt
        exact fundList_checkArgList hwfΔ hwfF hwfD hrowGoal hctx hrowAlloc hrowChk hsepH hexH
          hlenT henv hT hR_env hL hF hG hdefs
      · cases hsyn
  case tableEmpty1 =>
    intro tvars ΓK ΓR Γ facts c1 c2 valTy _ ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · obtain ⟨colTy, hsynC, hrest⟩ := bind_ok_ex' hsyn
      have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      have hspec :
          (∃ ck, colTy = .singStr ck ∧ T = .table (.mk [(ck, valTy)] .closed true)) ∨
          (strictSubCheck subCheckFuel colTy .str = true ∧ T = .table (.mk [] (.slush valTy) false)) := by
        cases colTy with
        | singStr ck => injection hrest with hTeq; exact Or.inl ⟨ck, rfl, hTeq.symm⟩
        | _ =>
          dsimp only at hrest
          split at hrest
          · rename_i hsub; injection hrest with hTeq; exact Or.inr ⟨hsub, hTeq.symm⟩
          · cases hrest
      exact exprRel_tableEmpty1 hwfΔ hctx.wfK henv hT hR_env hwfCol hspec
        ((ihC hctx halloc hsynC k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
    · cases hsyn
  case tableEmptyFromRow =>
    intro tvars ΓK ΓR Γ facts r1 r2 _ ihR T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rowTy0, hsynR, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead rowTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_tableEmptyFromRow hunf
      ((ihR hctx halloc hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case tableLen =>
    intro tvars ΓK ΓR Γ facts t1 t2 _ ihT T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_tableLen hunf
      ((ihT hctx halloc hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case tableColCount =>
    intro tvars ΓK ΓR Γ facts t1 t2 _ ihT T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_tableColCount hunf
      ((ihT hctx halloc hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case tableColNameN =>
    intro tvars ΓK ΓR Γ facts t1 t2 i1 i2 _ _ ihT ihI T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨idxTy, hsynI, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      have hwfIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      exact exprRel_tableColNameN hwfΔ hctx.wfK henv hT hR_env hunf hwfIdx hsub
        ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihI hctx halloc.2 hsynI hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case tableRowN =>
    intro tvars ΓK ΓR Γ facts t1 t2 i1 i2 _ _ ihT ihI T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨idxTy, hsynI, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      have hwfIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      exact exprRel_tableRowN hwfΔ hctx.wfK henv hT hR_env hunf hwfIdx hsub
        ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihI hctx halloc.2 hsynI hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case tableCell =>
    intro tvars ΓK ΓR Γ facts t1 t2 r1 r2 c1 c2 _ _ _ ihT ihR ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨rowIdxTy, hsynR, hrest2⟩ := bind_ok_ex' hrest1
    obtain ⟨colTy, hsynC, hrest3⟩ := bind_ok_ex' hrest2
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest3 <;> try (cases hrest3; done)
    rename_i s
    dsimp only at hrest3
    split at hrest3
    · rename_i hsubNum
      obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
      have hwfUnf := (wfSubTy_unfoldRefineHead' hsemT hwfT).2
      rw [hunf] at hwfUnf
      have hwfSch := wfSubSchema_of_table hwfUnf
      have hwfRowIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynR).2
      have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      have hspec :
          (∃ ck, colTy = .singStr ck ∧ lookupColKey s.entries ck = some T) ∨
          (slushApartTy ΓK ΓR colTy s = some T) ∨
          (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
            T = schemaSlushRetTy s u) := by
        have hdyn : (match slushApartTy ΓK ΓR colTy s with
              | some u => Except.ok u
              | none =>
                if strictSubCheck subCheckFuel colTy .str = true then
                  match s.tail with
                  | .slush u => Except.ok (schemaSlushRetTy s u)
                  | _ => Except.error "table-cell dynamic lookup requires slush table"
                else Except.error "table-cell column must be string") = .ok T →
            (slushApartTy ΓK ΓR colTy s = some T) ∨
            (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
              T = schemaSlushRetTy s u) := by
          intro hd
          cases hsap : slushApartTy ΓK ΓR colTy s with
          | some u =>
            rw [hsap] at hd; injection hd with hTeq; subst hTeq
            exact Or.inl rfl
          | none =>
            rw [hsap] at hd; dsimp only at hd
            split at hd
            · rename_i hsubStr
              cases htl : s.tail <;> rw [htl] at hd <;> try (cases hd; done)
              rename_i u; injection hd with hTeq
              exact Or.inr ⟨u, rfl, hsubStr, hTeq.symm⟩
            · cases hd
        cases colTy with
        | singStr ck =>
          dsimp only at hrest3
          cases hlk : lookupColKey s.entries ck with
          | some t =>
            rw [hlk] at hrest3; injection hrest3 with hTeq; subst hTeq
            exact Or.inl ⟨ck, rfl, hlk⟩
          | none =>
            rw [hlk] at hrest3
            exact Or.inr (hdyn hrest3)
        | _ =>
          exact Or.inr (hdyn hrest3)
      exact exprRel_tableCell hwfΔ hctx.wfK henv hT hR_env hunf hwfSch hwfRowIdx hwfCol hsubNum hspec
        ((ihT hctx halloc.1.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihR hctx halloc.1.2 hsynR hlenT henv hT hR_env hL hF hG hdefs)
        (fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest3
  case tableCellIndex =>
    intro tvars ΓK ΓR Γ facts t1 t2 r1 r2 c1 c2 _ _ _ ihT ihR ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨rowIdxTy, hsynR, hrest2⟩ := bind_ok_ex' hrest1
    obtain ⟨colIdxTy, hsynC, hrest3⟩ := bind_ok_ex' hrest2
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest3 <;> try (cases hrest3; done)
    rename_i s
    dsimp only at hrest3
    split at hrest3
    · rename_i hsubs
      simp only [Bool.and_eq_true] at hsubs
      injection hrest3 with hTeq; subst hTeq
      obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
      have hwfUnf := (wfSubTy_unfoldRefineHead' hsemT hwfT).2
      rw [hunf] at hwfUnf
      have hwfSch := wfSubSchema_of_table hwfUnf
      have hwfRow := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynR).2
      have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      exact exprRel_tableCellIndex hwfΔ hctx.wfK henv hT hR_env hunf hwfSch hwfRow hwfCol hsubs.1 hsubs.2
        ((ihT hctx halloc.1.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihR hctx halloc.1.2 hsynR hlenT henv hT hR_env hL hF hG hdefs)
        (fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest3
  case tableRow =>
    intro tvars ΓK ΓR Γ facts t1 t2 as1 as2 _ _ ihT ihAs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    rename_i s
    cases s with
    | mk es tl ord =>
      cases tl <;> cases ord <;> try (cases hrest; done)
      dsimp only at hrest
      obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hrest
      injection hret with hTeq; subst hTeq
      obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
      obtain ⟨hsemUnf, hwfUnf⟩ := wfSubTy_unfoldRefineHead' hsemT hwfT
      rw [hunf] at hsemUnf hwfUnf
      have hwfSch := wfSubSchema_of_table hwfUnf
      have hsepEs : SepTyList ΓK ΓR (es.map Prod.snd) = true := by
        simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch
        exact sepKeyFields_map_snd hwfSch.1.1.1.2
      have hexEs : WfExtraList Δ (es.map Prod.snd) = true :=
        wfSemList_to_wfExtraList (wfSemList_of_keyFields (ar := []) (by
          simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesSchema,
            wfDataAritiesRowTail, wfMuClosed, wfMuClosedSchema, wfMuClosedRowTail,
            wfRecDistinct, wfRecDistinctSchema, wfRecDistinctRowTail,
            wfArrowParams, wfArrowParamsSchema, wfArrowParamsRowTail,
            wfMuValClosed, wfMuValClosedSchema, wfMuValClosedRowTail, Bool.and_eq_true] at hsemUnf
          simp only [WfSemKeyFields, WfSemPreKeyFields, WfExtraKeyFields, Bool.and_eq_true]
          exact ⟨⟨⟨⟨hsemUnf.1.1.1.1.1, hsemUnf.1.1.1.2.1⟩, hsemUnf.1.1.2.1⟩, hsemUnf.1.2.1⟩, hsemUnf.2.1⟩))
      obtain ⟨hlen1, hlen2, hasRel⟩ := fundList_checkArgList hwfΔ hwfF hwfD ihAs hctx halloc.2 hchkAs
        hsepEs hexEs hlenT henv hT hR_env hL hF hG hdefs
      have heL : (es.map Prod.snd).length = es.length := List.length_map _
      exact exprRel_tableRow henv hT hunf hwfSch
        ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (hlen1.trans heL) (hlen2.trans heL)
        (fun i he h1 h2 j hjk w1 hkeep => by
          have ht : i < (es.map Prod.snd).length := heL.symm ▸ he
          simpa using hasRel i ht h1 h2 j hjk w1 hkeep)
  case tableEmpty =>
    intro tvars ΓK ΓR Γ facts t1 t2 _ ihT T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_tableEmpty hunf
      ((ihT hctx halloc hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case tableAddRow =>
    intro tvars ΓK ΓR Γ facts t1 t2 r1 r2 _ _ ihT ihR T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨rowTy, hsynR, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    rename_i s
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
      have hwfUnf := (wfSubTy_unfoldRefineHead' hsemT hwfT).2
      rw [hunf] at hwfUnf
      have hwfSch := wfSubSchema_of_table hwfUnf
      have hwfRow := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynR).2
      exact exprRel_tableAddRow hwfΔ hctx.wfK henv hT hR_env hunf hwfSch hwfRow hsub
        ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihR hctx halloc.2 hsynR hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case tableStack =>
    intro tvars ΓK ΓR Γ facts a1 a2 b1 b2 _ _ ihA ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨ty1_0, hsyn1, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨ty2_0, hsyn2, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf1 : unfoldRefineHead ty1_0 <;> rw [hunf1] at hrest2 <;> try (cases hrest2; done)
    rename_i s1
    cases hunf2 : unfoldRefineHead ty2_0 <;> rw [hunf2] at hrest2 <;> try (cases hrest2; done)
    rename_i s2
    dsimp only at hrest2
    obtain ⟨hsem1, hwf1⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsyn1
    obtain ⟨hsem2, hwf2⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsyn2
    have hwfU1 := (wfSubTy_unfoldRefineHead' hsem1 hwf1).2; rw [hunf1] at hwfU1
    have hwfU2 := (wfSubTy_unfoldRefineHead' hsem2 hwf2).2; rw [hunf2] at hwfU2
    by_cases hsub1 : strictSubCheck subCheckFuel (.table s2) (.table s1) = true
    · simp only [hsub1, ↓reduceIte] at hrest2
      injection hrest2 with hTeq; subst hTeq
      exact exprRel_tableStack hwfΔ hctx.wfK henv hT hR_env hunf1 hunf2
        (wfSubSchema_of_table hwfU1) (wfSubSchema_of_table hwfU2) (Or.inl ⟨hsub1, rfl⟩)
        ((ihA hctx halloc.1 hsyn1 k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihB hctx halloc.2 hsyn2 hlenT henv hT hR_env hL hF hG hdefs)
    · simp only [hsub1, Bool.false_eq_true, ↓reduceIte] at hrest2
      split at hrest2
      · rename_i hsub2
        injection hrest2 with hTeq; subst hTeq
        exact exprRel_tableStack hwfΔ hctx.wfK henv hT hR_env hunf1 hunf2
          (wfSubSchema_of_table hwfU1) (wfSubSchema_of_table hwfU2) (Or.inr ⟨hsub2, rfl⟩)
          ((ihA hctx halloc.1 hsyn1 k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
          (fund_at_keepDefs ihB hctx halloc.2 hsyn2 hlenT henv hT hR_env hL hF hG hdefs)
      · cases hrest2
  case tableHConcat =>
    intro tvars ΓK ΓR Γ facts a1 a2 b1 b2 _ _ ihA ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨ty1_0, hsyn1, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨ty2_0, hsyn2, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf1 : unfoldRefineHead ty1_0 <;> rw [hunf1] at hrest2 <;> try (cases hrest2; done)
    rename_i s1
    cases hunf2 : unfoldRefineHead ty2_0 <;> rw [hunf2] at hrest2 <;> try (cases hrest2; done)
    rename_i s2
    dsimp only at hrest2
    obtain ⟨hsem1, hwf1⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsyn1
    obtain ⟨hsem2, hwf2⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsyn2
    have hwfU1 := (wfSubTy_unfoldRefineHead' hsem1 hwf1).2; rw [hunf1] at hwfU1
    have hwfU2 := (wfSubTy_unfoldRefineHead' hsem2 hwf2).2; rw [hunf2] at hwfU2
    obtain ⟨sOut, hTeq, hspec⟩ : ∃ sOut, T = .table sOut ∧
        ((∃ es2 ord2, s2 = .mk es2 .closed ord2 ∧
          isSlushTail s1.tail = false ∧
          es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) = true ∧
          sOut = .mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)) ∨
         (sOut = .mk s1.entries (.slush (joinTyList [schemaTailColsTy s1, schemaAllColsTy s2])) false)) := by
      cases s2 with
      | mk es2 tl2 ord2 =>
        cases tl2 with
        | closed =>
          dsimp only at hrest2
          by_cases hc1 : (!isSlushTail s1.tail && es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1)) = true
          · simp only [hc1, ↓reduceIte] at hrest2
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc1
            injection hrest2 with hEq
            exact ⟨_, hEq.symm, Or.inl ⟨es2, ord2, rfl, hc1.1, hc1.2, rfl⟩⟩
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hrest2
            split at hrest2
            · injection hrest2 with hEq; exact ⟨_, hEq.symm, Or.inr rfl⟩
            · cases hrest2
        | slush _ | rvar _ =>
          dsimp only at hrest2
          split at hrest2
          · injection hrest2 with hEq; exact ⟨_, hEq.symm, Or.inr rfl⟩
          · cases hrest2
    subst hTeq
    exact exprRel_tableHConcat hwfΔ hctx.wfK henv hT hR_env hunf1 hunf2
      (wfSubSchema_of_table hwfU1) (wfSubSchema_of_table hwfU2) hspec
      ((ihA hctx halloc.1 hsyn1 k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      (fund_at_keepDefs ihB hctx halloc.2 hsyn2 hlenT henv hT hR_env hL hF hG hdefs)
  case tableReplaceCol =>
    intro tvars ΓK ΓR Γ facts t1 t2 c1 c2 v1 v2 _ _ _ ihT ihC ihV T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨colTy, hsynC, hrest2⟩ := bind_ok_ex' hrest1
    obtain ⟨valsTy0, hsynV, hrest3⟩ := bind_ok_ex' hrest2
    cases hunfT : unfoldRefineHead tblTy0 <;> rw [hunfT] at hrest3 <;> try (cases hrest3; done)
    rename_i s
    cases hunfV : unfoldRefineHead valsTy0 <;> rw [hunfV] at hrest3 <;> try (cases hrest3; done)
    rename_i sv
    dsimp only at hrest3
    obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
    obtain ⟨hsemV, hwfV⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV
    have hwfUT := (wfSubTy_unfoldRefineHead' hsemT hwfT).2; rw [hunfT] at hwfUT
    have hwfUV := (wfSubTy_unfoldRefineHead' hsemV hwfV).2; rw [hunfV] at hwfUV
    have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
    obtain ⟨sOut, hTeq, hspec⟩ : ∃ sOut, T = .table sOut ∧
        ((∃ ck kv vTy ordV, colTy = .singStr ck ∧ sv = .mk [(kv, vTy)] .closed ordV ∧
          (lookupColKey s.entries ck).isSome = true ∧
          sOut = .mk (replaceColEntries ck vTy s.entries) s.tail s.ordered) ∨
         (∃ u, s.tail = .slush u ∧
          ((∃ ck, colTy = .singStr ck) ∨ strictSubCheck subCheckFuel colTy .str = true) ∧
          sOut = .mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false)) := by
      have hdyn : (if strictSubCheck subCheckFuel colTy .str then
            match s.tail with
            | .slush u => Except.ok (Ty.table (.mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false))
            | _ => Except.error "table-replace-col dynamic requires slush table"
          else Except.error "table-replace-col invalid column or vals table") = .ok T →
          ∃ sOut, T = .table sOut ∧
            ∃ u, s.tail = .slush u ∧
              ((∃ ck, colTy = .singStr ck) ∨ strictSubCheck subCheckFuel colTy .str = true) ∧
              sOut = .mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false := by
        intro hd
        split at hd
        · rename_i hsub
          cases htl : s.tail <;> rw [htl] at hd <;> try (cases hd; done)
          rename_i u; injection hd with hEq
          exact ⟨_, hEq.symm, u, rfl, Or.inr hsub, rfl⟩
        · cases hd
      cases colTy with
      | singStr ck =>
        cases sv with
        | mk esV tlV ordV =>
          cases esV with
          | nil => obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
          | cons p1 esRest =>
            rcases p1 with ⟨kv, vTy⟩
            cases esRest with
            | cons _ _ => obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
            | nil =>
              cases tlV with
              | slush _ | rvar _ => obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
              | closed =>
                dsimp only at hrest3
                by_cases hlk : (lookupColKey s.entries ck).isSome = true
                · simp only [hlk, ↓reduceIte] at hrest3
                  injection hrest3 with hEq
                  exact ⟨_, hEq.symm, Or.inl ⟨ck, kv, vTy, ordV, rfl, rfl, hlk, rfl⟩⟩
                · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hrest3
                  cases htl : s.tail <;> rw [htl] at hrest3 <;> try (cases hrest3; done)
                  rename_i u; injection hrest3 with hEq
                  have hsvEq : schemaAllColsTy (.mk [(kv, vTy)] .closed ordV) =
                      schemaAllColsTy (.mk [(kv, vTy)] .closed false) := rfl
                  exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inl ⟨ck, rfl⟩, by rw [hsvEq]⟩⟩
      | _ =>
        obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
    subst hTeq
    exact exprRel_tableReplaceCol hwfΔ hctx.wfK henv hT hR_env hunfT hunfV
      (wfSubSchema_of_table hwfUT) hwfCol (wfSubSchema_of_table hwfUV) hspec
      ((ihT hctx halloc.1.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      (fund_at_keepDefs ihC hctx halloc.1.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
      (fund_at_keepDefs ihV hctx halloc.2 hsynV hlenT henv hT hR_env hL hF hG hdefs)
  case tableDrop =>
    intro tvars ΓK ΓR Γ facts t1 t2 c1 c2 _ _ ihT ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨colTy, hsynC, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    rename_i s
    dsimp only at hrest2
    obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
    have hwfUT := (wfSubTy_unfoldRefineHead' hsemT hwfT).2; rw [hunf] at hwfUT
    have hwfCol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
    obtain ⟨sOut, hTeq, hspec⟩ : ∃ sOut, T = .table sOut ∧
        ((∃ ck, colTy = .singStr ck ∧ (lookupColKey s.entries ck).isSome = true ∧
          sOut = .mk (dropColEntries ck s.entries) s.tail s.ordered) ∨
         (∃ u, s.tail = .slush u ∧
          ((∃ ck, colTy = .singStr ck) ∨ strictSubCheck subCheckFuel colTy .str = true) ∧
          sOut = .mk [] (.slush (schemaSlushRetTy s u)) false)) := by
      cases colTy with
      | singStr ck =>
        dsimp only at hrest2
        by_cases hlk : (lookupColKey s.entries ck).isSome = true
        · simp only [hlk, ↓reduceIte] at hrest2
          injection hrest2 with hEq
          exact ⟨_, hEq.symm, Or.inl ⟨ck, rfl, hlk, rfl⟩⟩
        · simp only [hlk, Bool.false_eq_true, ↓reduceIte] at hrest2
          cases htl : s.tail <;> rw [htl] at hrest2 <;> try (cases hrest2; done)
          rename_i u; injection hrest2 with hEq
          exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inl ⟨ck, rfl⟩, rfl⟩⟩
      | _ =>
        dsimp only at hrest2
        split at hrest2
        · rename_i hsub
          cases htl : s.tail <;> rw [htl] at hrest2 <;> try (cases hrest2; done)
          rename_i u; injection hrest2 with hEq
          exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inr hsub, rfl⟩⟩
        · cases hrest2
    subst hTeq
    exact exprRel_tableDrop hwfΔ hctx.wfK henv hT hR_env hunf (wfSubSchema_of_table hwfUT) hwfCol hspec
      ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      (fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
  case tableRename =>
    intro tvars ΓK ΓR Γ facts t1 t2 o1 o2 n1 n2 _ _ _ ihT ihO ihN T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨oldTy, hsynO, hrest2⟩ := bind_ok_ex' hrest1
    obtain ⟨newTy, hsynN, hrest3⟩ := bind_ok_ex' hrest2
    cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest3 <;> try (cases hrest3; done)
    rename_i s
    dsimp only at hrest3
    obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
    have hwfUT := (wfSubTy_unfoldRefineHead' hsemT hwfT).2; rw [hunf] at hwfUT
    have hwfOld := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynO).2
    have hwfNew := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynN).2
    obtain ⟨sOut, hTeq, hspec⟩ : ∃ sOut, T = .table sOut ∧
        ((∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew ∧
          (lookupColKey s.entries kOld).isSome = true ∧
          KeyApartFromSchema ΓK ΓR kNew s = true ∧
          sOut = .mk (renameColEntries kOld kNew s.entries) s.tail s.ordered) ∨
         (∃ u, s.tail = .slush u ∧
          ((∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew) ∨
            (strictSubCheck subCheckFuel oldTy .str = true ∧ strictSubCheck subCheckFuel newTy .str = true)) ∧
          sOut = .mk [] (.slush (schemaSlushRetTy s u)) false)) := by
      have hdyn : (if strictSubCheck subCheckFuel oldTy .str && strictSubCheck subCheckFuel newTy .str then
            match s.tail with
            | .slush u => Except.ok (Ty.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => Except.error "table-rename dynamic requires slush table"
          else Except.error "table-rename columns must be string") = .ok T →
          ∃ sOut, T = .table sOut ∧
            ∃ u, s.tail = .slush u ∧
              ((∃ kOld kNew, oldTy = .singStr kOld ∧ newTy = .singStr kNew) ∨
                (strictSubCheck subCheckFuel oldTy .str = true ∧ strictSubCheck subCheckFuel newTy .str = true)) ∧
              sOut = .mk [] (.slush (schemaSlushRetTy s u)) false := by
        intro hd
        split at hd
        · rename_i hsubs
          simp only [Bool.and_eq_true] at hsubs
          cases htl : s.tail <;> rw [htl] at hd <;> try (cases hd; done)
          rename_i u; injection hd with hEq
          exact ⟨_, hEq.symm, u, rfl, Or.inr hsubs, rfl⟩
        · cases hd
      cases oldTy with
      | singStr kOld =>
        cases newTy with
        | singStr kNew =>
          dsimp only at hrest3
          by_cases hcond : ((lookupColKey s.entries kOld).isSome && KeyApartFromSchema ΓK ΓR kNew s) = true
          · simp only [hcond, ↓reduceIte] at hrest3
            simp only [Bool.and_eq_true] at hcond
            injection hrest3 with hEq
            exact ⟨_, hEq.symm, Or.inl ⟨kOld, kNew, rfl, rfl, hcond.1, hcond.2, rfl⟩⟩
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hrest3
            cases htl : s.tail <;> rw [htl] at hrest3 <;> try (cases hrest3; done)
            rename_i u; injection hrest3 with hEq
            exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inl ⟨kOld, kNew, rfl, rfl⟩, rfl⟩⟩
        | _ => obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
      | _ => obtain ⟨sOut, hEq, hr⟩ := hdyn hrest3; exact ⟨sOut, hEq, Or.inr hr⟩
    subst hTeq
    exact exprRel_tableRename hwfΔ hctx.wfK henv hT hR_env hunf (wfSubSchema_of_table hwfUT) hwfOld hwfNew hspec
      ((ihT hctx halloc.1.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      (fund_at_keepDefs ihO hctx halloc.1.2 hsynO hlenT henv hT hR_env hL hF hG hdefs)
      (fund_at_keepDefs ihN hctx halloc.2 hsynN hlenT henv hT hR_env hL hF hG hdefs)
  case tableSelect =>
    intro tvars ΓK ΓR Γ facts t1 t2 cs1 cs2 _ _ ihT ihCs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · obtain ⟨tblTy0, hsynT, hrest1⟩ := bind_ok_ex' hsyn
      obtain ⟨colTys, hsynCs, hrest2⟩ := bind_ok_ex' hrest1
      cases hunf : unfoldRefineHead tblTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
      rename_i s
      dsimp only at hrest2
      obtain ⟨hsemT, hwfT⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT
      have hwfUT := (wfSubTy_unfoldRefineHead' hsemT hwfT).2; rw [hunf] at hwfUT
      obtain ⟨hlen1, hinvCs⟩ := synthTupleList_inv hsynCs
      have hlen2 : cs2.length = colTys.length := ihCs.1.symm.trans hlen1
      have hwfColTys : ∀ ct ∈ colTys, WfSubTy Δ ΓK ΓR ct = true := by
        intro ct hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        exact (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx (hinvCs i (hlen1.symm ▸ hi) hi)).2
      obtain ⟨sOut, hTeq, hspec⟩ : ∃ sOut, T = .table sOut ∧
          ((∃ ks outEs, extractSingKeys colTys = some ks ∧ selectLookupCols s.entries ks = some outEs ∧
            sOut = .mk outEs .closed true) ∨
           (∃ u, s.tail = .slush u ∧
            ((∃ ks, extractSingKeys colTys = some ks) ∨ allSubStr colTys = true) ∧
            sOut = .mk [] (.slush (schemaSlushRetTy s u)) false)) :=
        match hex : extractSingKeys colTys with
        | some ks => by
          rw [hex] at hrest2; dsimp only at hrest2
          exact match hsl : selectLookupCols s.entries ks with
          | some outEs => by
            rw [hsl] at hrest2; dsimp only at hrest2
            split at hrest2
            · injection hrest2 with hEq
              exact ⟨_, hEq.symm, Or.inl ⟨ks, outEs, rfl, hsl, rfl⟩⟩
            · cases hrest2
          | none => by
            rw [hsl] at hrest2; dsimp only at hrest2
            exact match htl : s.tail with
            | .slush u => by
              rw [htl] at hrest2
              injection hrest2 with hEq
              exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inl ⟨ks, rfl⟩, rfl⟩⟩
            | .closed | .rvar _ => by rw [htl] at hrest2; cases hrest2
        | none => by
          rw [hex] at hrest2; dsimp only at hrest2
          split at hrest2
          · rename_i hallStr
            exact match htl : s.tail with
            | .slush u => by
              rw [htl] at hrest2
              injection hrest2 with hEq
              exact ⟨_, hEq.symm, Or.inr ⟨u, rfl, Or.inr hallStr, rfl⟩⟩
            | .closed | .rvar _ => by rw [htl] at hrest2; cases hrest2
          · cases hrest2
      subst hTeq
      refine exprRel_tableSelect hwfΔ hctx.wfK henv hT hR_env hunf (wfSubSchema_of_table hwfUT) hwfColTys hspec
        ((ihT hctx halloc.1 hsynT k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        ((dynSubstExprs_eraseExprList_length Δ γ1 cs1).trans hlen1)
        ((dynSubstExprs_eraseExprList_length Δ γ2 cs2).trans hlen2)
        (fun i ht h1 h2 j hjk w1 hkeep => ?_)
      have hc1 : i < cs1.length := hlen1.symm ▸ ht
      have hc2 : i < cs2.length := hlen2.symm ▸ ht
      rw [dynSubstExprs_eraseExprList_getElem Δ γ1 cs1 i h1 hc1,
          dynSubstExprs_eraseExprList_getElem Δ γ2 cs2 i h2 hc2]
      exact fund_at_keepDefs
        (ihCs.2 i _ _ (List.getElem?_eq_getElem hc1) (List.getElem?_eq_getElem hc2))
        hctx (checkInputAllocsList_getElem hc1 halloc.2) (hinvCs i hc1 ht)
        hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
    · cases hsyn
  case allocRef =>
    intro tvars ΓK ΓR Γ facts ty i1 i2 _ ihI T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨initTy, hsynI, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · rename_i hsub
        injection hrest with hTeq; subst hTeq
        have hwfInit := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
        have hwfTy := wfTy_wfSubTy hc.1.1 hc.1.2
        exact exprRel_allocRef hwfΔ hctx.wfK henv hT hR_env hc.2 hwfInit hwfTy hsub
          ((ihI hctx halloc hsynI k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      · cases hrest
    · cases hsyn
  case allocUninit =>
    intro _ _ _ _ _ ty T _ _ hsyn _ _ _ _ _ _ _ _ _ hT _ _ _
    refine mkFund_nonVal rfl rfl hsyn (fun _ _ => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      injection hsyn with hTeq; subst hTeq
      exact exprRel_allocUninit hT hc.2
    · cases hsyn
  case deref =>
    intro tvars ΓK ΓR Γ facts e1 e2 _ ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy0, hsynE, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead eTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_deref hunf
      ((ihE hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case setRef =>
    intro tvars ΓK ΓR Γ facts r1 r2 v1 v2 _ _ ihR ihV T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨rTy0, hsynR, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨vTy, hsynV, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead rTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    rename_i ty
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      obtain ⟨hsemR, hwfR⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynR
      have hwfUR := (wfSubTy_unfoldRefineHead' hsemR hwfR).2; rw [hunf] at hwfUR
      have hwfTy : WfSubTy Δ ΓK ΓR ty = true := hwfUR
      have hwfV := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV).2
      exact exprRel_setRef hwfΔ hctx.wfK henv hT hR_env hunf hwfV hwfTy hsub
        ((ihR hctx halloc.1 hsynR k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihV hctx halloc.2 hsynV hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case rawArrayLit =>
    intro tvars ΓK ΓR Γ facts elemTy es1 es2 _ ihEs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨_, hchkEs, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      have hsepRep : SepTyList ΓK ΓR (List.replicate es1.length elemTy) = true := by
        have hs := wfTy_to_sepTy hc.1.1
        induction es1.length with
        | zero => rfl
        | succ _ ih => simp [List.replicate, SepTyList, hs, ih]
      have hexRep : WfExtraList Δ (List.replicate es1.length elemTy) = true := by
        have he := wfSemTy_to_wfExtraTy (wfTy_wfRefineTy_to_wfSemTy hc.1.1 hc.1.2)
        simp only [WfExtraTy, Bool.and_eq_true] at he
        induction es1.length with
        | zero => rfl
        | succ _ ih =>
          simp only [WfExtraList, Bool.and_eq_true] at ih
          simp [List.replicate, WfExtraList, wfDataAritiesList, wfMuClosedList, he.1, he.2, ih.1, ih.2]
      obtain ⟨hlen1, hlen2, hesRel⟩ := fundList_checkArgList hwfΔ hwfF hwfD ihEs hctx halloc hchkEs
        hsepRep hexRep hlenT henv hT hR_env hL hF hG hdefs
      refine exprRel_rawArrayLit hT hc.2 (hlen1.trans hlen2.symm) (fun i h1 h2 j hjk w1 hkeep => ?_)
      have ht : i < (List.replicate es1.length elemTy).length := hlen1 ▸ h1
      have hrepEq : (List.replicate es1.length elemTy)[i]'ht = elemTy := List.getElem_replicate ht
      have hr := hesRel i ht h1 h2 j hjk w1 hkeep
      rwa [hrepEq] at hr
    · cases hsyn
  case rawArrayOf =>
    intro tvars ΓK ΓR Γ facts elemTy i1 i2 c1 c2 _ _ ihI ihC T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨initTy, hsynI, hrest1⟩ := bind_ok_ex' hsyn
      obtain ⟨countTy, hsynC, hrest2⟩ := bind_ok_ex' hrest1
      split at hrest2
      · rename_i hsubs
        simp only [Bool.and_eq_true] at hsubs
        injection hrest2 with hTeq; subst hTeq
        have hwfElem := wfTy_wfSubTy hc.1.1 hc.1.2
        have hwfInit := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
        have hwfCnt := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
        exact exprRel_rawArrayOf hwfΔ hctx.wfK henv hT hR_env hc.2 hwfElem hwfInit hwfCnt hsubs.1 hsubs.2
          ((ihI hctx halloc.1 hsynI k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
          (fund_at_keepDefs ihC hctx halloc.2 hsynC hlenT henv hT hR_env hL hF hG hdefs)
      · cases hrest2
    · cases hsyn
  case rawArrayGet =>
    intro tvars ΓK ΓR Γ facts a1 a2 i1 i2 _ _ ihA ihI T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨arrTy0, hsynA, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨idxTy, hsynI, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    dsimp only at hrest2
    split at hrest2
    · rename_i hsub
      injection hrest2 with hTeq; subst hTeq
      have hwfIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      exact exprRel_rawArrayGet hwfΔ hctx.wfK henv hT hR_env hunf hwfIdx hsub
        ((ihA hctx halloc.1 hsynA k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihI hctx halloc.2 hsynI hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest2
  case rawArraySet =>
    intro tvars ΓK ΓR Γ facts a1 a2 i1 i2 v1 v2 _ _ _ ihA ihI ihV T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨arrTy0, hsynA, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨idxTy, hsynI, hrest2⟩ := bind_ok_ex' hrest1
    obtain ⟨valTy, hsynV, hrest3⟩ := bind_ok_ex' hrest2
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hrest3 <;> try (cases hrest3; done)
    rename_i elemTy
    dsimp only at hrest3
    split at hrest3
    · rename_i hsubs
      simp only [Bool.and_eq_true] at hsubs
      injection hrest3 with hTeq; subst hTeq
      obtain ⟨hsemA, hwfA⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynA
      have hwfUA := (wfSubTy_unfoldRefineHead' hsemA hwfA).2; rw [hunf] at hwfUA
      have hwfElem : WfSubTy Δ ΓK ΓR elemTy = true := hwfUA
      have hwfIdx := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      have hwfVal := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV).2
      exact exprRel_rawArraySet' hwfΔ hctx.wfK henv hT hR_env hunf hwfElem hwfIdx hwfVal hsubs.1 hsubs.2
        ((ihA hctx halloc.1.1 hsynA k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fund_at_keepDefs ihI hctx halloc.1.2 hsynI hlenT henv hT hR_env hL hF hG hdefs)
        (fund_at_keepDefs ihV hctx halloc.2 hsynV hlenT henv hT hR_env hL hF hG hdefs)
    · cases hrest3
  case rawArrayLen =>
    intro tvars ΓK ΓR Γ facts a1 a2 _ ihA T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨arrTy0, hsynA, hrest⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead arrTy0 <;> rw [hunf] at hrest <;> try (cases hrest; done)
    injection hrest with hTeq; subst hTeq
    exact exprRel_rawArrayLen hunf
      ((ihA hctx halloc hsynA k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
  case adtCtor =>
    intro tvars ΓK ΓR Γ facts adtId varIdx tyArgs alloc as1 as2 _ ihAs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    have hsynOrig := hsyn
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at hsyn; cases hsyn
    | some adt =>
      rw [hadt] at hsyn; dsimp only at hsyn
      cases hvar : adt.variants[varIdx]? with
      | none => rw [hvar] at hsyn; cases hsyn
      | some vdecl =>
        rw [hvar] at hsyn; dsimp only at hsyn
        split at hsyn
        · rename_i hlenTyB
          have hlenTy : tyArgs.length = adt.variances.length := beq_iff_eq.mp hlenTyB
          split at hsyn
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hsyn
            injection hret with hTeq; subst hTeq
            have hrefFullArgs := wfRefineTyList_prefixDefTys hpreD hc.1.1.2
            cases alloc with
            | some id =>
              simp only [checkInputAllocsWith, hadt, hvar, Option.bind, Option.map,
                Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at halloc
              rcases halloc with ⟨⟨rfl, rfl⟩, hsingOpt⟩
              injection hsingOpt with hsing
              have has2Nil : as2 = [] := List.eq_nil_of_length_eq_zero ihAs.1.symm
              subst has2Nil
              exact mkFund_both rfl hsynOrig
                (fun _ _ => exprRelWith_val rfl rfl (interpSlice_adtCtor_singleton hwfΔ hadt hvar hsing))
                (fun _ _ => interpSlice_adtCtor_singleton hwfΔ hadt hvar hsing)
            | none =>
              refine mkFund_nonVal rfl rfl hsynOrig (fun hG hdefs => ?_)
              have hvwf := checkVariantWf_of_getElem hwfΔ hadt hvar
              simp only [checkVariantWf, Bool.and_eq_true] at hvwf
              have hsepInst : SepTyList ΓK ΓR (instantiateVariantFields vdecl tyArgs) = true :=
                (instantiateVariantFields_sep_and_free hctx.wfK hlenTy hc.1.1.1 hc.1.2 hvwf.2).1
              have hexInst : WfExtraList Δ (instantiateVariantFields vdecl tyArgs) = true := by
                have hp := wfSemPreList_instantiateVariantFields hwfF hadt (List.mem_of_getElem? hvar)
                  (wfSemPreArgs_of_wf hc.1.1.1 hc.1.1.2)
                simp only [WfSemPreList, Bool.and_eq_true] at hp
                exact hp.1.1
              obtain ⟨hlen1, hlen2, hasRel⟩ := fundList_checkArgList hwfΔ hwfF hwfD ihAs hctx halloc hchkAs
                hsepInst hexInst hlenT henv hT hR_env hL hF hG hdefs
              exact exprRel_adtCtor hwfΔ hwfRefFull hT hadt hvar hlenTy hrefFullArgs hc.1.2
                (Or.inl rfl) hlen1 hlen2 hasRel
          · cases hsyn
        · cases hsyn
  case cases_ =>
    intro tvars ΓK ΓR Γ facts adtId tyArgs retTy s1 s2 brs1 brs2 eb1 eb2 _ _ _ ihS ihBrs ihEb T
      hctx halloc hsyn k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at hsyn; cases hsyn
    | some adt =>
      rw [hadt] at hsyn; dsimp only at hsyn
      split at hsyn
      · rename_i hlenTyB
        have hlenTy : tyArgs.length = adt.variances.length := beq_iff_eq.mp hlenTyB
        split at hsyn
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          obtain ⟨sTy, hsynS, hrest1⟩ := bind_ok_ex' hsyn
          split at hrest1
          · rename_i hsubScrut
            obtain ⟨_, hchkBrs, hrest2⟩ := bind_ok_ex' hrest1
            obtain ⟨_, hchkElse, hret⟩ := bind_ok_ex' hrest2
            injection hret with hTeq; subst hTeq
            have hrefFullArgs := wfRefineTyList_prefixDefTys hpreD hc.1.1.1.1.2
            have hsemRet := wfTy_wfRefineTy_to_wfSemTy hc.1.1.2 hc.1.2
            have hwfSTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynS).2
            have hwfData : WfSubTy Δ ΓK ΓR (.data adtId (adt.variances.zip tyArgs)) = true := by
              have hwfVars : WfTyVars Δ tvars ΓK ΓR (adt.variances.zip tyArgs) = true := by
                have hargs := hc.1.1.1.1.1
                have haux : ∀ (vs : List Variance) (ts : List Ty),
                    WfTyList Δ tvars ΓK ΓR ts = true → WfTyVars Δ tvars ΓK ΓR (vs.zip ts) = true := by
                  intro vs
                  induction vs with
                  | nil => intros; rfl
                  | cons v vs' ih =>
                    intro ts ha
                    cases ts with
                    | nil => rfl
                    | cons t ts' =>
                      simp only [WfTyList, List.zip_cons_cons, WfTyVars, Bool.and_eq_true] at ha ⊢
                      exact ⟨ha.1, ih ts' ha.2⟩
                exact haux adt.variances tyArgs hargs
              have hfstEq : (adt.variances.zip tyArgs).map Prod.fst = adt.variances := by
                have haux : ∀ (vs : List Variance) (ts : List Ty),
                    ts.length = vs.length → (vs.zip ts).map Prod.fst = vs := by
                  intro vs
                  induction vs with
                  | nil => intros; rfl
                  | cons v vs' ih =>
                    intro ts hl
                    cases ts with
                    | nil => simp at hl
                    | cons t ts' => exact congrArg (v :: ·) (ih ts' (Nat.succ.inj hl))
                exact haux adt.variances tyArgs hlenTy
              have hwfDataTy : WfTy Δ tvars ΓK ΓR (.data adtId (adt.variances.zip tyArgs)) = true := by
                simp [WfTy, hadt, hfstEq, hwfVars]
              have hrefDataTy : WfRefineTy R D Γ.length [] true (.data adtId (adt.variances.zip tyArgs)) = true := hc.2.1
              exact wfTy_wfSubTy hwfDataTy hrefDataTy
            have hsemPreArgs := wfSemPreArgs_of_wf hc.1.1.1.1.1 hc.1.1.1.1.2
            refine exprRel_cases_ hwfΔ hwfRefFull hctx.wfK henv hT hR_env hadt hlenTy hrefFullArgs
              hsemRet hc.2.2 hsemPreArgs hwfSTy hwfData hsubScrut ihBrs.1
              ((ihS hctx halloc.1.1 hsynS k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
              (fun bIdx varIdx vdecl b1 b2 hbr1 hbr2 hvar j' hj wj vs1 vs2 hkeep hvs1 hvs2 hvsVal1 hvsVal2 hvsRel hcaseFact => ?_)
              ?_
            · let inst := instantiateVariantFields vdecl tyArgs
              let m := inst.length
              have hvwf := checkVariantWf_of_getElem hwfΔ hadt hvar
              simp only [checkVariantWf, Bool.and_eq_true] at hvwf
              obtain ⟨hsepInst, hfreeInst⟩ :=
                instantiateVariantFields_sep_and_free hctx.wfK hlenTy hc.1.1.1.1.1 hc.1.1.1.2 hvwf.2
              have hmcInst : wfMuValClosedList inst = true :=
                List.all_eq_true.mp hc.2.2 vdecl (List.mem_of_getElem? hvar)
              have hsemInst : WfSemList Δ [] inst = true :=
                wfSemList_instantiateVariantFields hwfF hadt (List.mem_of_getElem? hvar) hsemPreArgs hmcInst
              have hctxBr : CtxWf Δ tvars ΓK ΓR (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m)) :=
                hctx.prependShift (sepTyList_map_shiftValTy' m hsepInst)
                  (freeFromList_map_shiftValTy' m hfreeInst)
                  (wfSemList_map_shiftValTy m hsemInst) m
              obtain ⟨bTy, hsynB, hsubB⟩ := checkCasesBranches_inv hchkBrs hbr1 hvar
              have hfgB : FundGoal Δ R D canonDefs tvars ΓK ΓR
                  (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
                  (facts.map (shiftLocalFact Δ m) ++
                    [.casesMatch (vcShiftExpr Δ m s1) adtId varIdx (List.range m)])
                  b1 b2 := by
                have h0 : (let inst := match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
                    | some vd => instantiateVariantFields vd tyArgs
                    | none => []
                  let m := inst.length
                  FundGoal Δ R D canonDefs tvars ΓK ΓR
                    (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
                    (facts.map (shiftLocalFact Δ m) ++
                      [.casesMatch (vcShiftExpr Δ m s1) adtId varIdx (List.range m)])
                    b1 b2) := ihBrs.2 bIdx varIdx b1 b2 hbr1 hbr2
                dsimp only at h0
                rw [hadt, Option.bind, hvar] at h0
                dsimp only at h0
                intro T' h1 h2 h3
                exact h0 h1 h2 h3
              have hallocB := checkInputAllocsBranches_getElem halloc.1.2 hbr1
              have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
              have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
              have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR wj γ1 γ2 := (hL.antitone_le (Nat.le_of_lt hj)).mono hkeep.1
              have hinstShLen : (inst.map (shiftValTy m)).length = m := by simp [m]
              have hLBr : LocalEnvRel Δ R (inst.map (shiftValTy m) ++ Γ.map (shiftValTy m))
                  j' ρT ρK ρR wj (vs1 ++ γ1) (vs2 ++ γ2) := by
                have hLBr0 := hLj.prepend hwfΔ hctx.semΓ (hvs1.trans hinstShLen.symm) (hvs2.trans hinstShLen.symm) (by
                  intro i tSh htSh
                  obtain ⟨ft, hft, rfl⟩ := List.getElem?_map_some_inv htSh
                  have hi : i < m :=
                    Nat.lt_of_not_le (fun hge => by rw [List.getElem?_eq_none hge] at hft; cases hft)
                  have hftEq : inst[i]'hi = ft := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hft)
                  subst hftEq
                  have hv1 : i < vs1.length := hvs1.symm ▸ hi
                  have hv2 : i < vs2.length := hvs2.symm ▸ hi
                  exact ⟨vs1[i]'hv1, vs2[i]'hv2, List.getElem?_eq_getElem hv1, List.getElem?_eq_getElem hv2,
                    hvsVal1 _ (List.getElem_mem hv1), hvsVal2 _ (List.getElem_mem hv2), hvsRel i hi hv1 hv2⟩)
                rwa [hinstShLen] at hLBr0
              have hdEq : (wBase wj).defs1 = (wBase w).defs1 := by simpa only [wBase_truncLe] using hkeep.2.1
              have hFBr : LocalFactsHold Δ (wBase wj).defs1 (vs1 ++ γ1)
                  (facts.map (shiftLocalFact Δ m) ++
                    [.casesMatch (vcShiftExpr Δ m s1) adtId varIdx (List.range m)]) := by
                intro f hf
                rcases List.mem_append.mp hf with hfl | hfr
                · have h0 : LocalFactsHold Δ (wBase wj).defs1 γ1 facts := hdEq ▸ hF
                  have hsh := h0.shiftVal vs1
                  rw [hvs1] at hsh
                  exact hsh f hfl
                · rcases List.mem_singleton.mp hfr with rfl
                  exact hcaseFact
              have hGj : GlobalEnvRel Δ R D canonDefs j' wj := (hG.antitone_le (Nat.le_of_lt hj)).mono hkeep.1
              have hdefsj : WorldDefsWf Δ R j' wj := (hdefs.antiLe (Nat.le_of_lt hj)).mono_keepDefs hkeep
              have hexprB := (hfgB hctxBr hallocB hsynB j' ρT ρK ρR (vs1 ++ γ1) (vs2 ++ γ2) wj
                hlenT henv hTj hRj hLBr hFBr).1 hGj hdefsj
              have hwfBTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxBr hsynB).2
              have hwfRetSh : WfSubTy Δ ΓK ΓR (shiftValTy m retTy) = true := by
                simp [WfSubTy, sepTy_shiftValTy' m (wfTy_to_sepTy hc.1.1.2),
                  wfSemTy_to_wfExtraTy (wfSemTy_shiftValTy m hsemRet)]
              refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn wn u1 u2 hu => ?_) hexprB
              exact strictSubCheck_semSub hwfΔ hctx.wfK hwfBTy hwfRetSh hsubB henv
                (fun F hF => (hTj F hF).mono_le hn)
                (fun rs hrs => (hRj rs hrs).mono_le hn)
                hu
            · rcases ihEb with ⟨rfl, rfl⟩ | ⟨e1, e2, rfl, rfl, ihE⟩
              · unfold checkCasesElse at hchkElse
                split at hchkElse
                · rename_i hcov; exact Or.inl ⟨rfl, rfl, hcov⟩
                · cases hchkElse
              · unfold checkCasesElse at hchkElse
                obtain ⟨eTy, hsynE, hsubE⟩ := bind_ok_ex' hchkElse
                split at hsubE
                · rename_i hsubOk
                  refine Or.inr ⟨e1, e2, rfl, rfl, fun j' hj wj hkeep => ?_⟩
                  have hexprE := fund_at_keepDefs ihE hctx halloc.2 hsynE hlenT henv hT hR_env hL hF hG hdefs
                    j' (Nat.le_of_lt hj) wj hkeep
                  have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2
                  have hwfRet := wfTy_wfSubTy hc.1.1.2 hc.1.2
                  refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn wn u1 u2 hu => ?_) hexprE
                  exact strictSubCheck_semSub hwfΔ hctx.wfK hwfETy hwfRet hsubOk henv
                    (fun F hF => (hT F hF).mono_le (Nat.le_trans hn (Nat.le_of_lt hj)))
                    (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hn (Nat.le_of_lt hj)))
                    hu
                · cases hsubE
          · cases hrest1
        · cases hsyn
      · cases hsyn
  case isAdt =>
    intro tvars ΓK ΓR Γ facts adtId e1 e2 _ ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · obtain ⟨eTy, hsynE, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · injection hrest with hTeq; subst hTeq
        exact exprRel_isAdt adtId
          ((ihE hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      · cases hrest
    · cases hsyn
  case isVariant =>
    intro tvars ΓK ΓR Γ facts adtId varIdx e1 e2 _ ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases hadt : Δ[adtId]? with
    | none => rw [hadt] at hsyn; cases hsyn
    | some adt =>
      rw [hadt] at hsyn; dsimp only at hsyn
      split at hsyn
      · obtain ⟨eTy, hsynE, hrest⟩ := bind_ok_ex' hsyn
        split at hrest
        · injection hrest with hTeq; subst hTeq
          exact exprRel_isVariant adtId varIdx
            ((ihE hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        · cases hrest
      · cases hsyn
  case asTag =>
    intro tvars ΓK ΓR Γ facts tag s1 s2 e1 e2 _ _ ihS ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hvalid
      obtain ⟨sTy, hsynS, hrest1⟩ := bind_ok_ex' hsyn
      obtain ⟨eTy, hsynE, hrest2⟩ := bind_ok_ex' hrest1
      split at hrest2
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        injection hrest2 with hTeq; subst hTeq
        have hwfE := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2
        exact exprRel_asTag hwfΔ hctx.wfK henv hT hR_env hvalid hc.1 hwfE hc.2
          ((ihS hctx halloc.1 hsynS k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
          (fund_at_keepDefs ihE hctx halloc.2 hsynE hlenT henv hT hR_env hL hF hG hdefs)
      · cases hrest2
    · cases hsyn
  case app =>
    intro tvars ΓK ΓR Γ facts f1 f2 as1 as2 _ _ ihF ihAs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨fnTy0, hsynF, hrest1⟩ := bind_ok_ex' hsyn
    cases hunf : unfoldRefineHead fnTy0 <;> rw [hunf] at hrest1 <;> try (cases hrest1; done)
    rename_i paramTys retTy
    dsimp only at hrest1
    split at hrest1
    · rename_i hnun
      simp only [Bool.and_eq_true] at hnun
      obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hrest1
      injection hret with hTeq; subst hTeq
      obtain ⟨hsemFn, hwfFn⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynF
      obtain ⟨hsemUnf, hwfUnf⟩ := wfSubTy_unfoldRefineHead' hsemFn hwfFn
      rw [hunf] at hsemUnf hwfUnf
      have hsemPs : WfSemList Δ [paramTys.length] paramTys = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed,
          wfRecDistinct, wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsemUnf
        simp [WfSemList, WfSemPreList, WfExtraList,
          hsemUnf.1.1.1.1.1, hsemUnf.1.1.1.2.1, hsemUnf.1.1.2.1, hsemUnf.1.2.1, hsemUnf.2.1]
      have hsemRet : WfSemTy Δ [paramTys.length] retTy = true := by
        simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfMuClosed,
          wfRecDistinct, wfArrowParams, wfMuValClosed, Bool.and_eq_true] at hsemUnf
        simp [WfSemTy, WfSemPreTy, WfExtraTy,
          hsemUnf.1.1.1.1.2, hsemUnf.1.1.1.2.2, hsemUnf.1.1.2.2, hsemUnf.1.2.2, hsemUnf.2.2]
      let actuals := as1.map extractArgValIdx
      let instPs := substArrowParamsInTyList actuals 0 .contra paramTys
      have hinstLen : instPs.length = paramTys.length :=
        substArrowParamsInTyList_length actuals 0 .contra paramTys
      obtain ⟨hlenAs1, hinvAs⟩ := checkArgList_inv hchkAs
      have hlen1 : as1.length = paramTys.length := hlenAs1.trans hinstLen
      have hlen2 : as2.length = paramTys.length := ihAs.1.symm.trans hlen1
      have hsepPs : SepTyList ΓK ΓR paramTys = true := by
        simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf; exact hwfUnf.1.1
      have hexPs : WfExtraList Δ paramTys = true := wfSemList_to_wfExtraList hsemPs
      refine exprRel_app hwfΔ (localEnvRel_all_vals' hL) hdefs hunf hsemPs hsemRet hnun.1 hnun.2 hlen1 hlen2
        ((ihF hctx halloc.1 hsynF k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fun i hi h1 h2 j hjk w1 hkeep => ?_)
      obtain ⟨eTy, hsynI, hsubI⟩ := hinvAs i h1 hi
      have hfgI : FundGoal Δ R D canonDefs tvars ΓK ΓR Γ facts (as1[i]'h1) (as2[i]'h2) :=
        ihAs.2 i _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
      have hexprI := fund_at_keepDefs hfgI hctx (checkInputAllocsList_getElem h1 halloc.2) hsynI
        hlenT henv hT hR_env hL hF hG hdefs j hjk w1 hkeep
      have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynI).2
      have hwfInstI := wfSubTy_substArrowParamsList_getElem actuals 0 .contra i hi hsepPs hexPs
      refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun n hn wn u1 u2 hu => ?_) hexprI
      exact strictSubCheck_semSub hwfΔ hctx.wfK hwfETy hwfInstI hsubI henv
        (fun F hF => (hT F hF).mono_le (Nat.le_trans hn hjk))
        (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_trans hn hjk))
        hu
    · cases hrest1
  case primApp =>
    intro tvars ΓK ΓR Γ facts p as1 as2 _ ihAs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases heq2 : isStructEq2Prim p with
    | some isNow =>
      rw [heq2] at hsyn; dsimp only at hsyn
      cases as1 with
      | nil => cases hsyn
      | cons x1 r1 =>
        cases r1 with
        | nil => cases hsyn
        | cons y1 r2 =>
          cases r2 with
          | cons _ _ => cases hsyn
          | nil =>
            cases as2 with
            | nil => cases ihAs.1
            | cons x2 s1 =>
              cases s1 with
              | nil => cases ihAs.1
              | cons y2 s2 =>
                cases s2 with
                | cons _ _ => cases ihAs.1
                | nil =>
                  obtain ⟨t1, hsynX, hrest1⟩ := bind_ok_ex' hsyn
                  obtain ⟨t2, hsynY, hrest2⟩ := bind_ok_ex' hrest1
                  split at hrest2
                  · injection hrest2 with hTeq; subst hTeq
                    simp only [checkInputAllocsWith, checkInputAllocsListWith, Bool.and_eq_true] at halloc
                    exact exprRel_primApp_structEq2 heq2
                      (fund_at_keepDefs (ihAs.2 0 x1 x2 rfl rfl) hctx halloc.1 hsynX hlenT henv hT hR_env hL hF hG hdefs)
                      (fund_at_keepDefs (ihAs.2 1 y1 y2 rfl rfl) hctx halloc.2.1 hsynY hlenT henv hT hR_env hL hF hG hdefs)
                  · cases hrest2
    | none =>
      rw [heq2] at hsyn; dsimp only at hsyn
      cases hw3 : isStructWithin3Prim p with
      | some isNow =>
        rw [hw3] at hsyn; dsimp only at hsyn
        cases as1 with
        | nil => cases hsyn
        | cons tol1 r1 =>
          cases r1 with
          | nil => cases hsyn
          | cons x1 r2 =>
            cases r2 with
            | nil => cases hsyn
            | cons y1 r3 =>
              cases r3 with
              | cons _ _ => cases hsyn
              | nil =>
                cases as2 with
                | nil => cases ihAs.1
                | cons tol2 s1 =>
                  cases s1 with
                  | nil => cases ihAs.1
                  | cons x2 s2 =>
                    cases s2 with
                    | nil => cases ihAs.1
                    | cons y2 s3 =>
                      cases s3 with
                      | cons _ _ => cases ihAs.1
                      | nil =>
                        obtain ⟨tolTy, hsynTol, hrest1⟩ := bind_ok_ex' hsyn
                        obtain ⟨t1, hsynX, hrest2⟩ := bind_ok_ex' hrest1
                        obtain ⟨t2, hsynY, hrest3⟩ := bind_ok_ex' hrest2
                        split at hrest3
                        · rename_i hc
                          simp only [Bool.and_eq_true] at hc
                          injection hrest3 with hTeq; subst hTeq
                          simp only [checkInputAllocsWith, checkInputAllocsListWith, Bool.and_eq_true] at halloc
                          have hwfTol := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynTol).2
                          exact exprRel_primApp_structWithin3 hwfΔ hctx.wfK henv hT hR_env hw3 hwfTol hc.1.1.1
                            (fund_at_keepDefs (ihAs.2 0 tol1 tol2 rfl rfl) hctx halloc.1 hsynTol hlenT henv hT hR_env hL hF hG hdefs)
                            (fund_at_keepDefs (ihAs.2 1 x1 x2 rfl rfl) hctx halloc.2.1 hsynX hlenT henv hT hR_env hL hF hG hdefs)
                            (fund_at_keepDefs (ihAs.2 2 y1 y2 rfl rfl) hctx halloc.2.2.1 hsynY hlenT henv hT hR_env hL hF hG hdefs)
                        · cases hrest3
      | none =>
        rw [hw3] at hsyn; dsimp only at hsyn
        obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hsyn
        injection hret with hTeq; subst hTeq
        have hsepD : SepTyList ΓK ΓR (δ_ty p).1 = true := by cases p <;> rfl
        have hexD : WfExtraList Δ (δ_ty p).1 = true := wfSemList_to_wfExtraList (wfSemList_delta_args Δ p)
        obtain ⟨hlen1, hlen2, hasRel⟩ := fundList_checkArgList hwfΔ hwfF hwfD ihAs hctx halloc hchkAs
          hsepD hexD hlenT henv hT hR_env hL hF hG hdefs
        exact exprRel_primApp_std p hlen1 hlen2 hasRel
  case eqStep =>
    intro tvars ΓK ΓR Γ facts sId rId mId as1 as2 _ ihAs T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i heqAdt
      obtain ⟨_, hchkAs, hret⟩ := bind_ok_ex' hsyn
      injection hret with hTeq; subst hTeq
      obtain ⟨hlen1, hlen2, hasRel⟩ := fundList_checkArgList hwfΔ hwfF hwfD ihAs hctx halloc hchkAs
        rfl rfl hlenT henv hT hR_env hL hF hG hdefs
      exact exprRel_eqStep hwfΔ hdefs heqAdt hlen1 hlen2 hasRel
    · cases hsyn
  case let_ =>
    intro tvars ΓK ΓR Γ facts ty val1 val2 b1 b2 _ _ ihV ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    rw [synthExpr_let_eq_pub] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨valTy, hsynV, hrest1⟩ := bind_ok_ex' hsyn
      split at hrest1
      · rename_i hsub
        obtain ⟨bodyTyInner, hsynB, hrest2⟩ := bind_ok_ex' hrest1
        change (if noInvUnresTy false (exitValBindersInTy 1 .cov bodyTyInner) = true then
            Except.ok (exitValBindersInTy 1 .cov bodyTyInner)
          else Except.error "invariant refinement value dependency escapes scope") = .ok T at hrest2
        split at hrest2
        · rename_i hnun
          injection hrest2 with hTeq; subst hTeq
          have hwfTy := wfTy_wfSubTy hc.1 hc.2
          have hsemTy := wfTy_wfRefineTy_to_wfSemTy hc.1 hc.2
          have hwfValTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV).2
          have hctxIn : CtxWf Δ tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) :=
            hctx.prependShift (Γ_pre := [shiftValTy 1 ty])
              (by simp [SepTyList, sepTy_shiftValTy' 1 (wfTy_to_sepTy hc.1)])
              (by simp [freeFromList, freeFrom_shiftValTy' 1 (wfTy_freeFrom hc.1)])
              (by simp [wfSemList_cons, wfSemTy_shiftValTy 1 hsemTy]; rfl)
              1
          have hsemBody := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxIn hsynB).1
          refine exprRel_let_ hwfΔ hctx.wfK henv hT hR_env hwfTy hsemTy hwfValTy hsub hsemBody hnun
            ((ihV hctx halloc.1 hsynV k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
            (fun j' hj wj v1 v2 hkeep hv1 hv2 hrelV hfact0 => ?_)
          have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F := fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj)
          have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j' rs := fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj)
          have hLj : LocalEnvRel Δ R Γ j' ρT ρK ρR wj γ1 γ2 := (hL.antitone_le (Nat.le_of_lt hj)).mono hkeep.1
          have hLIn : LocalEnvRel Δ R (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) j' ρT ρK ρR wj
              (v1 :: γ1) (v2 :: γ2) := by
            refine hLj.prepend (Γ_pre := [shiftValTy 1 ty]) (γ1_pre := [v1]) (γ2_pre := [v2])
              hwfΔ hctx.semΓ rfl rfl (fun i t0 ht0 => ?_)
            cases i with
            | zero => rcases Option.some.inj ht0 with rfl; exact ⟨v1, v2, rfl, rfl, hv1, hv2, hrelV⟩
            | succ _ => simp at ht0
          have hdEq : (wBase wj).defs1 = (wBase w).defs1 := by simpa only [wBase_truncLe] using hkeep.2.1
          have hFIn : LocalFactsHold Δ (wBase wj).defs1 (v1 :: γ1)
              (.letBound 0 (vcShiftExpr Δ 1 val1) :: facts.map (shiftLocalFact Δ 1)) := by
            intro f hf
            rcases List.mem_cons.mp hf with rfl | htl
            · exact hfact0
            · have h0 : LocalFactsHold Δ (wBase wj).defs1 γ1 facts := hdEq ▸ hF
              exact h0.shiftVal [v1] f htl
          have hGj : GlobalEnvRel Δ R D canonDefs j' wj := (hG.antitone_le (Nat.le_of_lt hj)).mono hkeep.1
          have hdefsj : WorldDefsWf Δ R j' wj := (hdefs.antiLe (Nat.le_of_lt hj)).mono_keepDefs hkeep
          exact (ihB hctxIn halloc.2 hsynB j' ρT ρK ρR (v1 :: γ1) (v2 :: γ2) wj
            hlenT henv hTj hRj hLIn hFIn).1 hGj hdefsj
        · cases hrest2
      · cases hrest1
    · cases hsyn
  case if_ =>
    intro tvars ΓK ΓR Γ facts c1 c2 t1 t2 e1 e2 _ _ _ ihC ihT ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨cTy, hsynC, hrest1⟩ := bind_ok_ex' hsyn
    split at hrest1
    · rename_i hsubC
      obtain ⟨tTy, hsynT, hrest2⟩ := bind_ok_ex' hrest1
      obtain ⟨eTy, hsynE, hrest3⟩ := bind_ok_ex' hrest2
      have hwfCTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynC).2
      have hwfTTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynT).2
      have hwfETy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2
      have htOut_heOut :
          (∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
            interpSlice Δ R n ρT ρK ρR γ1 [] tTy wn u1 u2 →
            interpSlice Δ R n ρT ρK ρR γ1 [] T wn u1 u2) ∧
          (∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
            interpSlice Δ R n ρT ρK ρR γ1 [] eTy wn u1 u2 →
            interpSlice Δ R n ρT ρK ρR γ1 [] T wn u1 u2) := by
        by_cases hs1 : strictSubCheck subCheckFuel tTy eTy = true
        · simp only [hs1, ↓reduceIte] at hrest3
          injection hrest3 with hTeq; subst hTeq
          exact ⟨fun n hn _ _ _ hu => strictSubCheck_semSub hwfΔ hctx.wfK hwfTTy hwfETy hs1 henv
            (fun F hF => (hT F hF).mono_le hn) (fun rs hrs => (hR_env rs hrs).mono_le hn) hu,
            fun _ _ _ _ _ hu => hu⟩
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hrest3
          by_cases hs2 : strictSubCheck subCheckFuel eTy tTy = true
          · simp only [hs2, ↓reduceIte] at hrest3
            injection hrest3 with hTeq; subst hTeq
            exact ⟨fun _ _ _ _ _ hu => hu,
              fun n hn _ _ _ hu => strictSubCheck_semSub hwfΔ hctx.wfK hwfETy hwfTTy hs2 henv
                (fun F hF => (hT F hF).mono_le hn) (fun rs hrs => (hR_env rs hrs).mono_le hn) hu⟩
          · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hrest3
            injection hrest3 with hTeq; subst hTeq
            refine ⟨fun _ _ _ _ _ hu => ?_, fun _ _ _ _ _ hu => ?_⟩
            · dsimp only [interpSlice, interpFam] at hu ⊢; rw [rawInterp_union]; exact Or.inl hu
            · dsimp only [interpSlice, interpFam] at hu ⊢; rw [rawInterp_union]; exact Or.inr hu
      refine exprRel_if_ hwfΔ hctx.wfK henv hT hR_env hwfCTy hsubC htOut_heOut.1 htOut_heOut.2
        ((ihC hctx halloc.1.1 hsynC k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
        (fun j' hj wj hkeep hfactT => ?_)
        (fun j' hj wj hkeep hfactE => ?_)
      · have hdEq : (wBase wj).defs1 = (wBase w).defs1 := by simpa only [wBase_truncLe] using hkeep.2.1
        have hFT : LocalFactsHold Δ (wBase wj).defs1 γ1 (facts ++ [.ifCond true c1]) := by
          intro f hf
          rcases List.mem_append.mp hf with hfl | hfr
          · exact hdEq ▸ hF f hfl
          · rcases List.mem_singleton.mp hfr with rfl; exact hfactT
        exact (ihT hctx halloc.1.2 hsynT j' ρT ρK ρR γ1 γ2 wj hlenT henv
          (fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj))
          (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj))
          ((hL.antitone_le (Nat.le_of_lt hj)).mono hkeep.1) hFT).1
          ((hG.antitone_le (Nat.le_of_lt hj)).mono hkeep.1)
          ((hdefs.antiLe (Nat.le_of_lt hj)).mono_keepDefs hkeep)
      · have hdEq : (wBase wj).defs1 = (wBase w).defs1 := by simpa only [wBase_truncLe] using hkeep.2.1
        have hFE : LocalFactsHold Δ (wBase wj).defs1 γ1 (facts ++ [.ifCond false c1]) := by
          intro f hf
          rcases List.mem_append.mp hf with hfl | hfr
          · exact hdEq ▸ hF f hfl
          · rcases List.mem_singleton.mp hfr with rfl; exact hfactE
        exact (ihE hctx halloc.2 hsynE j' ρT ρK ρR γ1 γ2 wj hlenT henv
          (fun F hF => (hT F hF).mono_le (Nat.le_of_lt hj))
          (fun rs hrs => (hR_env rs hrs).mono_le (Nat.le_of_lt hj))
          ((hL.antitone_le (Nat.le_of_lt hj)).mono hkeep.1) hFE).1
          ((hG.antitone_le (Nat.le_of_lt hj)).mono hkeep.1)
          ((hdefs.antiLe (Nat.le_of_lt hj)).mono_keepDefs hkeep)
    · cases hrest1
  case seq =>
    intro tvars ΓK ΓR Γ facts a1 a2 b1 b2 _ _ ihA ihB T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    rw [synthExpr_seq_eq_pub] at hsyn
    obtain ⟨t1, hsynA, hsynB⟩ := bind_ok_ex' hsyn
    exact exprRel_seq
      ((ihA hctx halloc.1 hsynA k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
      (fun j' hj wj hkeep =>
        fund_at_keepDefs ihB hctx halloc.2 hsynB hlenT henv hT hR_env hL hF hG hdefs
          j' (Nat.le_of_lt hj) wj hkeep)
  case sub =>
    intro tvars ΓK ΓR Γ facts e1 e2 ty _ ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨S, hsynE, hrest⟩ := bind_ok_ex' hsyn
      split at hrest
      · rename_i hsub
        injection hrest with hTeq; subst hTeq
        have hwfS := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynE).2
        have hwfT := wfTy_wfSubTy hc.1 hc.2
        have hih := ihE hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
        refine ⟨fun hG hdefs => exprRel_sub hwfΔ hctx.wfK henv hT hR_env hwfS hwfT hsub (hih.1 hG hdefs),
          fun hGLt hvw => interpSlice_sub hwfΔ hctx.wfK henv hT hR_env hwfS hwfT hsub (hih.2.1 hGLt hvw),
          ⟨S, hsynE, fun hG hdefs => ?_⟩⟩
        refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun j hj _ _ _ hS => ⟨hS, ?_⟩) (hih.1 hG hdefs)
        exact strictSubCheck_semSub hwfΔ hctx.wfK hwfS hwfT hsub henv
          (fun F hF => (hT F hF).mono_le hj)
          (fun rs hrs => (hR_env rs hrs).mono_le hj)
          hS
      · cases hrest
    · cases hsyn
  case tryCatch =>
    intro tvars ΓK ΓR Γ facts b1 b2 h1 h2 _ _ ihB ihH T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨bTy, hsynB, hrest1⟩ := bind_ok_ex' hsyn
    obtain ⟨hTy0, hsynH, hrest2⟩ := bind_ok_ex' hrest1
    cases hunf : unfoldRefineHead hTy0 <;> rw [hunf] at hrest2 <;> try (cases hrest2; done)
    rename_i ps rTy
    cases ps with
    | nil => cases hrest2
    | cons p1 psRest =>
      cases psRest with
      | nil => cases hrest2
      | cons p2 psRest2 =>
        cases psRest2 with
        | cons _ _ => cases hrest2
        | nil =>
          dsimp only at hrest2
          split at hrest2
          · rename_i hnun
            simp only [Bool.and_eq_true] at hnun
            split at hrest2
            · rename_i hsubParams
              simp only [Bool.and_eq_true] at hsubParams
              obtain ⟨hsemH, hwfH⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynH
              obtain ⟨hsemUnf, hwfUnf⟩ := wfSubTy_unfoldRefineHead' hsemH hwfH
              rw [hunf] at hsemUnf hwfUnf
              have hsemP1P2R : WfSemTy Δ [2] p1 = true ∧ WfSemTy Δ [2] p2 = true ∧ WfSemTy Δ [2] rTy = true := by
                simp only [WfSemTy, WfSemPreTy, WfExtraTy, wfDataArities, wfDataAritiesList,
                  wfMuClosed, wfMuClosedList, wfRecDistinct, wfRecDistinctList,
                  wfArrowParams, wfArrowParamsList, wfMuValClosed, wfMuValClosedList,
                  List.length_cons, List.length_nil, Bool.and_eq_true] at hsemUnf
                refine ⟨?_, ?_, ?_⟩
                · simp [WfSemTy, WfSemPreTy, WfExtraTy,
                    hsemUnf.1.1.1.1.1.1, hsemUnf.1.1.1.2.1.1, hsemUnf.1.1.2.1.1, hsemUnf.1.2.1.1, hsemUnf.2.1.1]
                · simp [WfSemTy, WfSemPreTy, WfExtraTy,
                    hsemUnf.1.1.1.1.1.2.1, hsemUnf.1.1.1.2.1.2.1, hsemUnf.1.1.2.1.2.1,
                    hsemUnf.1.2.1.2.1, hsemUnf.2.1.2.1]
                · simp [WfSemTy, WfSemPreTy, WfExtraTy,
                    hsemUnf.1.1.1.1.2, hsemUnf.1.1.1.2.2, hsemUnf.1.1.2.2, hsemUnf.1.2.2, hsemUnf.2.2]
              have hwfP1 : WfSubTy Δ ΓK ΓR p1 = true := by
                simp only [WfSubTy, SepTy, SepTyList, Bool.and_eq_true] at hwfUnf
                simp [WfSubTy, hwfUnf.1.1.1, wfSemTy_to_wfExtraTy hsemP1P2R.1]
              have hwfP2 : WfSubTy Δ ΓK ΓR p2 = true := by
                simp only [WfSubTy, SepTy, SepTyList, Bool.and_eq_true] at hwfUnf
                simp [WfSubTy, hwfUnf.1.1.2.1, wfSemTy_to_wfExtraTy hsemP1P2R.2.1]
              have hwfR0 : WfSubTy Δ ΓK ΓR rTy = true := by
                simp only [WfSubTy, SepTy, Bool.and_eq_true] at hwfUnf
                simp [WfSubTy, hwfUnf.1.2, wfSemTy_to_wfExtraTy hsemP1P2R.2.2]
              have hwfIp1 := wfSubTy_substArrowParams [none, none] 0 .contra hwfP1
              have hwfIp2 := wfSubTy_substArrowParams [none, none] 0 .contra hwfP2
              have hwfOutR := wfSubTy_substArrowParams [none, none] 0 .cov hwfR0
              have hwfBTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynB).2
              let outRTy := substArrowParamsInTy [none, none] 0 .cov rTy
              have hbOut_hrOut :
                  (∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
                    interpSlice Δ R n ρT ρK ρR γ1 [] bTy wn u1 u2 →
                    interpSlice Δ R n ρT ρK ρR γ1 [] T wn u1 u2) ∧
                  (∀ (n : Nat) (_ : n ≤ k) (wn : World n) (u1 u2 : DynExpr),
                    interpSlice Δ R n ρT ρK ρR γ1 [] outRTy wn u1 u2 →
                    interpSlice Δ R n ρT ρK ρR γ1 [] T wn u1 u2) := by
                change (if strictSubCheck subCheckFuel bTy outRTy = true then Except.ok outRTy
                  else if strictSubCheck subCheckFuel outRTy bTy = true then Except.ok bTy
                  else Except.ok (.union bTy outRTy)) = .ok T at hrest2
                by_cases hs1 : strictSubCheck subCheckFuel bTy outRTy = true
                · simp only [hs1, ↓reduceIte] at hrest2
                  injection hrest2 with hTeq; subst hTeq
                  exact ⟨fun n hn _ _ _ hu => strictSubCheck_semSub hwfΔ hctx.wfK hwfBTy hwfOutR hs1 henv
                    (fun F hF => (hT F hF).mono_le hn) (fun rs hrs => (hR_env rs hrs).mono_le hn) hu,
                    fun _ _ _ _ _ hu => hu⟩
                · simp only [hs1, Bool.false_eq_true, ↓reduceIte] at hrest2
                  by_cases hs2 : strictSubCheck subCheckFuel outRTy bTy = true
                  · simp only [hs2, ↓reduceIte] at hrest2
                    injection hrest2 with hTeq; subst hTeq
                    exact ⟨fun _ _ _ _ _ hu => hu,
                      fun n hn _ _ _ hu => strictSubCheck_semSub hwfΔ hctx.wfK hwfOutR hwfBTy hs2 henv
                        (fun F hF => (hT F hF).mono_le hn) (fun rs hrs => (hR_env rs hrs).mono_le hn) hu⟩
                  · simp only [hs2, Bool.false_eq_true, ↓reduceIte] at hrest2
                    injection hrest2 with hTeq; subst hTeq
                    refine ⟨fun _ _ _ _ _ hu => ?_, fun _ _ _ _ _ hu => ?_⟩
                    · dsimp only [interpSlice, interpFam] at hu ⊢; rw [rawInterp_union]; exact Or.inl hu
                    · dsimp only [interpSlice, interpFam] at hu ⊢; rw [rawInterp_union]; exact Or.inr hu
              exact exprRel_tryCatch hwfΔ hctx.wfK henv hT hR_env hdefs hunf
                hsemP1P2R.1 hsemP1P2R.2.1 hsemP1P2R.2.2 hwfIp1 hwfIp2
                hnun.1.1 hnun.1.2 hnun.2 hsubParams.1 hsubParams.2 hbOut_hrOut.1 hbOut_hrOut.2
                ((ihB hctx halloc.1 hsynB k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
                (fun j hj wj hkeep =>
                  fund_at_keepDefs ihH hctx halloc.2 hsynH hlenT henv hT hR_env hL hF hG hdefs
                    j (Nat.le_of_lt hj) wj hkeep)
            · cases hrest2
          · cases hrest2
  case raise =>
    intro tvars ΓK ΓR Γ facts e1 e2 _ ihE T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    obtain ⟨eTy, hsynE, hrest⟩ := bind_ok_ex' hsyn
    split at hrest
    · rename_i hnm
      injection hrest with hTeq; subst hTeq
      exact exprRel_raise hT hnm
        ((ihE hctx halloc hsynE k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
    · cases hrest
  case unverifiedCast =>
    intro tvars ΓK ΓR Γ facts ty lbl val1 val2 cond _ ihV T hctx halloc hsyn k ρT ρK ρR γ1 γ2 w
      hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    cases ty <;> try (cases hsyn; done)
    rename_i rId args valArgs unfolded
    dsimp only at hsyn
    split at hsyn
    · rename_i hwfCast
      simp only [Bool.and_eq_true] at hwfCast
      cases hR_lk : R[rId]? with
      | none => rw [hR_lk] at hsyn; cases hsyn
      | some rd =>
        rw [hR_lk] at hsyn; dsimp only at hsyn
        split at hsyn
        · rename_i hchkCond
          obtain ⟨valTy, hsynV, hrest1⟩ := bind_ok_ex' hsyn
          split at hrest1
          · rename_i hsubVal
            obtain ⟨condTy, hsynCond, hrest2⟩ := bind_ok_ex' hrest1
            split at hrest2
            · rename_i hsubCond
              injection hrest2 with hTeq; subst hTeq
              have hwfValTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV).2
              have hwfUnfTy : WfTy Δ tvars ΓK ΓR unfolded = true := by
                have hw := hwfCast.1; simp only [WfTy, Bool.and_eq_true] at hw; exact hw.2
              have hrefUnfTy : WfRefineTy R D Γ.length [] false unfolded = true := by
                have hr := hwfCast.2; simp only [WfRefineTy, Bool.and_eq_true] at hr; exact hr.2
              have hsemUnf := wfTy_wfRefineTy_to_wfSemTy hwfUnfTy hrefUnfTy
              have hctxCond : CtxWf Δ tvars ΓK ΓR (shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)) :=
                hctx.prependShift (Γ_pre := [shiftValTy 1 unfolded])
                  (by simp [SepTyList, sepTy_shiftValTy' 1 (wfTy_to_sepTy hwfUnfTy)])
                  (by simp [freeFromList, freeFrom_shiftValTy' 1 (wfTy_freeFrom hwfUnfTy)])
                  (by simp [wfSemList_cons, wfSemTy_shiftValTy 1 hsemUnf]; rfl)
                  1
              have hwfCondTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctxCond hsynCond).2
              have hcastCond := isCastCondExpr_of_checkRefineCastCond hchkCond
              refine exprRel_unverifiedCast hwfΔ hctx.wfK hdefs.2.1 henv hT hR_env hG hL
                hwfCast.1 hwfCast.2 hR_lk hchkCond hwfValTy hsubVal hwfCondTy hsubCond
                ((ihV hctx halloc.1 hsynV k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).1 hG hdefs)
                (fun j hjk w1 v1 v2 hkeep hv1 hv2 hunfRel => ?_)
              have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
              have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
              have hLj : LocalEnvRel Δ R Γ j ρT ρK ρR w1 γ1 γ2 := (hL.antitone_le hjk).mono hkeep.1
              have hwfUnfMap := wfSemTy_to_wfValMapTy_none 0 hsemUnf
              have hunfSh : interpSlice Δ R j ρT ρK ρR (v1 :: γ1) [] (shiftValTy 1 unfolded) w1 v1 v2 :=
                (interpSlice_shiftValTy_iff hwfΔ [v1] hwfUnfMap).mp hunfRel
              have hLCond : LocalEnvRel Δ R (shiftValTy 1 unfolded :: Γ.map (shiftValTy 1))
                  j ρT ρK ρR w1 (v1 :: γ1) (v2 :: γ2) := by
                refine hLj.prepend (Γ_pre := [shiftValTy 1 unfolded]) (γ1_pre := [v1]) (γ2_pre := [v2])
                  hwfΔ hctx.semΓ rfl rfl (fun i t0 ht0 => ?_)
                cases i with
                | zero => rcases Option.some.inj ht0 with rfl; exact ⟨v1, v2, rfl, rfl, hv1, hv2, hunfSh⟩
                | succ _ => simp at ht0
              exact isCastCondExpr_exprRel hwfΔ hwfF hwfD hnlD hctxCond hcastCond hsynCond
                j ρT ρK ρR (v1 :: γ1) (v2 :: γ2) w1 henv hTj hRj hLCond
                ((hG.antitone_le hjk).mono hkeep.1)
                ((hdefs.antiLe hjk).mono_keepDefs hkeep)
            · cases hrest2
          · cases hrest1
        · cases hsyn
    · cases hsyn
  case elideCast =>
    intro tvars ΓK ΓR Γ facts rId args valArgs unfolded lbl val1 val2 cond vc prf hSound _ ihV T
      hctx halloc hsyn k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF
    refine mkFund_nonVal rfl rfl hsyn (fun hG hdefs => ?_)
    simp only [checkInputAllocsWith, Bool.and_eq_true] at halloc
    unfold synthExpr synthExprTR at hsyn; dsimp only [applyLetExitExcept] at hsyn
    split at hsyn
    · rename_i hwfCast
      simp only [Bool.and_eq_true] at hwfCast
      cases hR_lk : R[rId]? with
      | none => rw [hR_lk] at hsyn; cases hsyn
      | some rd =>
        rw [hR_lk] at hsyn; dsimp only at hsyn
        split at hsyn
        · rename_i hchkCond
          obtain ⟨valTy, hsynV, hrest1⟩ := bind_ok_ex' hsyn
          split at hrest1
          · rename_i hsubVal
            obtain ⟨_, _, hrest2⟩ := bind_ok_ex' hrest1
            split at hrest2
            · injection hrest2 with hTeq; subst hTeq
              have hwfValTy := (synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynV).2
              have hwUnf : WfTy Δ tvars ΓK ΓR unfolded = true := by
                have hw := hwfCast.1; simp only [WfTy, Bool.and_eq_true] at hw; exact hw.2
              have hrUnf : WfRefineTy R D Γ.length [] false unfolded = true := by
                have hr := hwfCast.2; simp only [WfRefineTy, Bool.and_eq_true] at hr; exact hr.2
              have hwfUnfTy : WfSubTy Δ ΓK ΓR unfolded = true := wfTy_wfSubTy hwUnf hrUnf
              have hsemUnf : WfSemTy Δ [] unfolded = true := wfTy_wfRefineTy_to_wfSemTy hwUnf hrUnf
              obtain ⟨t_peel, hsynPeel, hexprPeel0⟩ :=
                (ihV hctx halloc.1 hsynV k ρT ρK ρR γ1 γ2 w hlenT henv hT hR_env hL hF).2.2
              obtain ⟨hsemPeel, hsubPeel⟩ := synthExpr_wfAndSub hwfΔ hwfF hwfD hctx hsynPeel
              have hsepUnf : SepTy ΓK ΓR unfolded = true := by
                simp only [WfSubTy, Bool.and_eq_true] at hwfUnfTy; exact hwfUnfTy.1
              have hsepPeel : SepTy ΓK ΓR t_peel = true := by
                simp only [WfSubTy, Bool.and_eq_true] at hsubPeel; exact hsubPeel.1
              have hexprPeel : exprRel Δ R k w
                  (fun j wj u1 u2 =>
                    interpSlice Δ R j ρT ρK ρR γ1 [] t_peel wj u1 u2 ∧
                    interpSlice Δ R j ρT ρK ρR γ1 [] unfolded wj u1 u2)
                  (dynSubstList Δ γ1 (eraseExpr val1))
                  (dynSubstList Δ γ2 (eraseExpr val2)) := by
                refine exprRelWith_congr_full (fun _ _ _ _ _ h => h) (fun j hj _ _ _ hp => ⟨hp.1, ?_⟩)
                  (hexprPeel0 hG hdefs)
                exact strictSubCheck_semSub hwfΔ hctx.wfK hwfValTy hwfUnfTy hsubVal henv
                  (fun F hF => (hT F hF).mono_le hj)
                  (fun rs hrs => (hR_env rs hrs).mono_le hj)
                  hp.2
              exact exprRel_elideCast hwfΔ hctx.sepΓ hctx.semΓ hsepUnf hsemUnf hsepPeel hsemPeel
                hdefs hlenT henv hT hR_env hG hL hF
                hwfCast.2 hR_lk hchkCond (hSound prf) hsynPeel hexprPeel
            · cases hrest2
          · cases hrest1
        · cases hsyn
    · cases hsyn
  exact hup

end StaticPyretVerify
