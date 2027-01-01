import StaticPyretVerify.VerifiedElisionCompatData

namespace StaticPyretVerify

open StaticPyret

theorem valShapeSimRows_of_getElem {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)} (_ : rs1.length = rs2.length),
      (∀ (r : Nat) (hr1 : r < rs1.length) (hr2 : r < rs2.length),
        (rs1[r]'hr1).length = (rs2[r]'hr2).length ∧
        ∀ (c : Nat) (hc1 : c < (rs1[r]'hr1).length) (hc2 : c < (rs2[r]'hr2).length),
          ValShapeSim abij lbij ((rs1[r]'hr1)[c]'hc1) ((rs2[r]'hr2)[c]'hc2)) →
      ValShapeSimRows abij lbij rs1 rs2
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | _ :: rs1, _ :: rs2, h, hget =>
    let h0 := hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    .cons (valShapeSimList_of_getElem h0.1 h0.2)
      (valShapeSimRows_of_getElem (Nat.succ.inj h)
        (fun r hr1 hr2 => hget (r + 1) (Nat.succ_lt_succ hr1) (Nat.succ_lt_succ hr2)))

theorem valShapeSimFields_of_getElem {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)} (_ : fs1.map Prod.fst = fs2.map Prod.fst),
      (∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
        ValShapeSim abij lbij (fs1[i]'h1).2 (fs2[i]'h2).2) →
      ValShapeSimFields abij lbij fs1 fs2
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | (k1, _) :: fs1, (k2, _) :: fs2, h, hget => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨rfl, htl⟩
    exact .cons k1 (hget 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (valShapeSimFields_of_getElem htl
        (fun i h1 h2 => hget (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)))

theorem isDynValRows_of_forall :
    ∀ {rs : List (List DynExpr)}, (∀ r ∈ rs, ∀ v ∈ r, isDynVal v = true) → isDynValRows rs = true
  | [], _ => rfl
  | r :: rs, h => by
    simp only [isDynValRows, Bool.and_eq_true]
    exact ⟨isDynValList_of_forall (h r List.mem_cons_self),
      isDynValRows_of_forall (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))⟩

theorem interpSlice_tableLit_mk {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool}
    {id1 id2 : Nat} {cols : List PString} {rs1 rs2 : List (List DynExpr)}
    (hidRel : (wBase w).allocBij.Rel id1 id2)
    (hdist : distinctStrings cols = true)
    (hlenR : rs1.length = rs2.length)
    (htopC : ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
      (rs1[rIdx]'hr1).length = cols.length ∧
      (rs2[rIdx]'hr2).length = cols.length ∧
      ∀ (cIdx : Nat) (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
        rawInterp Δ R k [] [] [] [] [] .top w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2))
    (hord : ord = true →
      tl = .closed ∧ cols = es.map (fun (ck, _) => evalColKey ρK ck) ∧
      ∀ (cIdx : Nat) (_ : cIdx < cols.length) (he : cIdx < es.length)
        (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
        (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
        interpSlice Δ R k ρT ρK ρR γ1 [] (es[cIdx]'he).2 w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2))
    (hexp : ∀ (col : PString) (ft : Ty),
      lookupKeyFieldSyntax ρK es col = some ft →
      ∃ (cIdx : Nat) (hc : cIdx < cols.length),
        (cols[cIdx]'hc) = col ∧
        ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
          (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
          interpSlice Δ R k ρT ρK ρR γ1 [] ft w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2))
    (htail :
      match tl with
      | .closed =>
        ∀ (cIdx : Nat) (hc : cIdx < cols.length),
          (lookupKeyFieldSyntax ρK es (cols[cIdx]'hc)).isSome = true
      | .slush ut =>
        ∀ (cIdx : Nat) (hc : cIdx < cols.length),
          lookupKeyFieldSyntax ρK es (cols[cIdx]'hc) = none →
          ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
            (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
            interpSlice Δ R k ρT ρK ρR γ1 [] ut w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2)
      | .rvar r =>
        match (ρR.map SemSchema.toRaw)[r]? with
        | none =>
          ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            (lookupKeyFieldSyntax ρK es (cols[cIdx]'hc)).isSome = true
        | some rs =>
          (∀ (col : PString) (rf : RawFam),
            lookupKeyFieldSyntax ρK es col = none →
            lookupRawKey rs.entries col = some rf →
            ∃ (cIdx : Nat) (hc : cIdx < cols.length),
              (cols[cIdx]'hc) = col ∧
              ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
                rf k w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2)) ∧
          match rs.tail with
          | .closed =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              (lookupKeyFieldSyntax ρK es (cols[cIdx]'hc)).isSome = true ∨
              (lookupRawKey rs.entries (cols[cIdx]'hc)).isSome = true
          | .slush rSlush =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              lookupKeyFieldSyntax ρK es (cols[cIdx]'hc) = none →
              lookupRawKey rs.entries (cols[cIdx]'hc) = none →
              ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
                rSlush k w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2)) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w
      (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) ∧
    isDynVal (.tableLit (some id1) cols rs1) = true ∧
    isDynVal (.tableLit (some id2) cols rs2) = true := by
  have hshRows : ValShapeSimRows (wBase w).allocBij (wBase w).locBij rs1 rs2 := by
    refine valShapeSimRows_of_getElem hlenR (fun r hr1 hr2 => ?_)
    obtain ⟨hl1, hl2, htc⟩ := htopC r hr1 hr2
    exact ⟨hl1.trans hl2.symm, fun c hc1 hc2 => (topFam Δ R).shape (htc c hc1 hc2)⟩
  have hsh : ValShapeSim (wBase w).allocBij (wBase w).locBij
      (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
    .tableLit cols hidRel hshRows
  refine ⟨?_, hsh.isDynVal_left, hsh.isDynVal_right⟩
  exact Eq.mpr rawInterp_table
    ⟨hsh, id1, id2, cols, rs1, rs2, rfl, rfl, hdist, hlenR, htopC, hord, hexp,
      by cases tl <;> exact htail⟩

theorem interpSlice_tableLit_slush0 {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {slushTy : Ty} {id1 id2 : Nat} {cols : List PString} {rs1 rs2 : List (List DynExpr)}
    (hidRel : (wBase w).allocBij.Rel id1 id2)
    (hdist : distinctStrings cols = true)
    (hlenR : rs1.length = rs2.length)
    (htopC : ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
      (rs1[rIdx]'hr1).length = cols.length ∧
      (rs2[rIdx]'hr2).length = cols.length ∧
      ∀ (cIdx : Nat) (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
        rawInterp Δ R k [] [] [] [] [] .top w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2))
    (hslC : ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
      (cIdx : Nat) (_ : cIdx < cols.length) (hc1 : cIdx < (rs1[rIdx]'hr1).length) (hc2 : cIdx < (rs2[rIdx]'hr2).length),
      interpSlice Δ R k ρT ρK ρR γ1 [] slushTy w ((rs1[rIdx]'hr1)[cIdx]'hc1) ((rs2[rIdx]'hr2)[cIdx]'hc2)) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.table (.mk [] (.slush slushTy) false)) w
      (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) ∧
    isDynVal (.tableLit (some id1) cols rs1) = true ∧
    isDynVal (.tableLit (some id2) cols rs2) = true :=
  interpSlice_tableLit_mk hidRel hdist hlenR htopC
    (fun h => nomatch h)
    (fun _ _ h => nomatch h)
    (fun cIdx hc _ rIdx hr1 hr2 hc1 hc2 => hslC rIdx hr1 hr2 cIdx hc hc1 hc2)

theorem checkExactIndex_lt {nv : NumVal} {n i : Nat}
    (h : checkExactIndex nv n = .ok i) : i < n := by
  unfold checkExactIndex at h
  cases nv with
  | rough _ => cases h
  | exact num den =>
    by_cases hd : (den != 1) = true
    · simp [hd] at h
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn : num < 0
      · simp [hn] at h
      · simp only [hn, ↓reduceIte] at h
        by_cases hlt : num.toNat < n
        · simp only [hlt, ↓reduceIte, Except.ok.injEq] at h; omega
        · simp [hlt] at h

theorem findColIdx_some_spec :
    ∀ {cols : List PString} {k : PString} {j : Nat},
      findColIdx cols k = some j → ∃ (hj : j < cols.length), cols[j]'hj = k
  | [], _, _, h => by cases h
  | c :: cs, k, j, h => by
    dsimp only [findColIdx] at h
    by_cases heq : (c == k) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.zero_lt_succ _, LawfulBEq.eq_of_beq heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findColIdx cs k with
      | none => rw [hrec] at h; cases h
      | some j0 =>
        rw [hrec] at h
        injection h with hjEq
        subst hjEq
        obtain ⟨hj0, hcol0⟩ := findColIdx_some_spec hrec
        exact ⟨Nat.succ_lt_succ hj0, hcol0⟩

theorem getElem_ne_of_contains_false {cols : List PString} {k : PString}
    (hc : cols.contains k = false) {i : Nat} (hi : i < cols.length) :
    cols[i] ≠ k := by
  intro heq
  have hmem : k ∈ cols := heq ▸ List.getElem_mem hi
  have hct : cols.contains k = true := List.contains_iff_mem.mpr hmem
  rw [hc] at hct; cases hct

theorem lookupDynFieldExpr_of_distinct_getElem :
    ∀ {vfs : List (PString × DynExpr)} {i : Nat} (hi : i < vfs.length),
      distinctStrings (vfs.map Prod.fst) = true →
      lookupDynFieldExpr vfs vfs[i].1 = some vfs[i].2
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | (c, v) :: rest, 0, _, _ => by
    dsimp only [List.getElem_cons_zero, lookupDynFieldExpr]
    simp
  | (c, v) :: rest, i + 1, hi, hdist => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hmem : rest[i].1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[i], List.getElem_mem hi', rfl⟩
    have hne : (c == rest[i].1) = false := by
      cases hb : (c == rest[i].1) with
      | false => rfl
      | true =>
        have hcEq : c = rest[i].1 := LawfulBEq.eq_of_beq hb
        rw [hcEq] at hdist
        have hct : (rest.map Prod.fst).contains rest[i].1 = true := List.contains_iff_mem.mpr hmem
        rw [hct] at hdist; cases hdist.1
    dsimp only [List.getElem_cons_succ, lookupDynFieldExpr]
    rw [hne]
    exact lookupDynFieldExpr_of_distinct_getElem hi' hdist.2

theorem lookupDynFieldExpr_some_idx :
    ∀ {vfs : List (PString × DynExpr)} {col : PString} {v : DynExpr},
      lookupDynFieldExpr vfs col = some v →
      ∃ (i : Nat) (hi : i < vfs.length), vfs[i].1 = col ∧ vfs[i].2 = v
  | [], _, _, h => by cases h
  | (c, u) :: rest, col, v, h => by
    dsimp only [lookupDynFieldExpr] at h
    by_cases heq : (c == col) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨0, Nat.zero_lt_succ _, LawfulBEq.eq_of_beq heq, rfl⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨i0, hi0, hk0, hv0⟩ := lookupDynFieldExpr_some_idx h
      exact ⟨i0 + 1, Nat.succ_lt_succ hi0, hk0, hv0⟩

theorem zip_map_fst_eq :
    ∀ (xs : List PString) (ys : List DynExpr), xs.length = ys.length →
      (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, _ :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons]
    exact congrArg (x :: ·) (zip_map_fst_eq xs ys (Nat.succ.inj h))

theorem zip_map_fst_ty_eq :
    ∀ (xs : List PString) (ys : List Ty), xs.length = ys.length →
      ((xs.zip ys).map (fun (c, t) => (ColKey.lit c, t))).map (fun (ck, _) => evalColKey ρK ck) = xs
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, _ :: ys, h => by
    simp only [List.zip_cons_cons, List.map_cons, evalColKey]
    exact congrArg (x :: ·) (zip_map_fst_ty_eq xs ys (Nat.succ.inj h))

theorem evalTableColIdxs_spec :
    ∀ {cols targets : List PString} {idxs : List Nat},
      evalTableColIdxs cols targets = some idxs →
      idxs.length = targets.length ∧
      ∀ (i : Nat) (hi : i < idxs.length) (ht : i < targets.length),
        ∃ (hj : idxs[i] < cols.length), cols[idxs[i]]'hj = targets[i]
  | _, [], _, h => by
    simp only [evalTableColIdxs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi _ => absurd hi (Nat.not_lt_zero _)⟩
  | cols, t :: ts, idxs, h => by
    dsimp only [evalTableColIdxs] at h
    cases hf : findColIdx cols t with
    | none => rw [hf] at h; cases h
    | some j =>
      rw [hf] at h
      cases hr : evalTableColIdxs cols ts with
      | none => rw [hr] at h; cases h
      | some js =>
        rw [hr] at h
        injection h with hEq
        subst hEq
        obtain ⟨hj, hcj⟩ := findColIdx_some_spec hf
        obtain ⟨hlen, hrest⟩ := evalTableColIdxs_spec hr
        refine ⟨by simp [hlen], fun i hi ht => ?_⟩
        cases i with
        | zero => exact ⟨hj, hcj⟩
        | succ i0 =>
          exact hrest i0 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ ht)

theorem projectDynRow_of_bounds (row : List DynExpr) :
    ∀ (idxs : List Nat) (hb : ∀ (i : Nat) (hi : i < idxs.length), idxs[i] < row.length),
      ∃ outRow, projectDynRow row idxs = some outRow ∧
        outRow.length = idxs.length ∧
        ∀ (i : Nat) (ho : i < outRow.length) (hi : i < idxs.length),
          outRow[i]'ho = row[idxs[i]'hi]'(hb i hi)
  | [], _ => ⟨[], rfl, rfl, fun _ ho _ => absurd ho (Nat.not_lt_zero _)⟩
  | j :: js, hb => by
    have hj : j < row.length := hb 0 (Nat.zero_lt_succ _)
    obtain ⟨outRest, hpr, hlen, hget⟩ := projectDynRow_of_bounds row js
      (fun i hi => hb (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨row[j]'hj :: outRest, ?_, by simp [hlen], fun i ho hi => ?_⟩
    · simp [projectDynRow, List.getElem?_eq_getElem hj, hpr]
    · cases i with
      | zero => rfl
      | succ i0 => exact hget i0 (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hi)

theorem projectDynRows_of_bounds {n : Nat} :
    ∀ (rs : List (List DynExpr)) (idxs : List Nat)
      (hrLen : ∀ (r : Nat) (hr : r < rs.length), rs[r].length = n)
      (hiBnd : ∀ (i : Nat) (hi : i < idxs.length), idxs[i] < n),
      ∃ outRs, projectDynRows rs idxs = some outRs ∧
        outRs.length = rs.length ∧
        ∀ (r : Nat) (ho : r < outRs.length) (hr : r < rs.length),
          outRs[r].length = idxs.length ∧
          ∀ (i : Nat) (hci : i < outRs[r].length) (hi : i < idxs.length),
            (outRs[r]'ho)[i]'hci = (rs[r]'hr)[idxs[i]'hi]'((hrLen r hr).symm ▸ hiBnd i hi)
  | [], _, _, _ => ⟨[], rfl, rfl, fun _ ho _ => absurd ho (Nat.not_lt_zero _)⟩
  | row :: rest, idxs, hrLen, hiBnd => by
    have hrow0 : row.length = n := hrLen 0 (Nat.zero_lt_succ _)
    obtain ⟨outRow, hpRow, hlRow, hgRow⟩ := projectDynRow_of_bounds row idxs
      (fun i hi => hrow0 ▸ hiBnd i hi)
    obtain ⟨outRest, hpRest, hlRest, hgRest⟩ := projectDynRows_of_bounds rest idxs
      (fun r hr => hrLen (r + 1) (Nat.succ_lt_succ hr)) hiBnd
    refine ⟨outRow :: outRest, ?_, by simp [hlRest], fun r ho hr => ?_⟩
    · simp [projectDynRows, hpRow, hpRest]
    · cases r with
      | zero => exact ⟨hlRow, fun i hci hi => hgRow i hci hi⟩
      | succ r0 => exact hgRest r0 (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hr)

theorem hconcatDynRows_none_of_ne :
    ∀ {rs1 rs2 : List (List DynExpr)}, rs1.length ≠ rs2.length → hconcatDynRows rs1 rs2 = none
  | [], [], h => absurd rfl h
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: rs1, _ :: rs2, h => by
    have hrec := hconcatDynRows_none_of_ne (rs1 := rs1) (rs2 := rs2) (by simp at h; exact h)
    simp [hconcatDynRows, hrec]

theorem hconcatDynRows_of_eq :
    ∀ (rs1 rs2 : List (List DynExpr)), rs1.length = rs2.length →
      ∃ outRs, hconcatDynRows rs1 rs2 = some outRs ∧
        outRs.length = rs1.length ∧
        ∀ (r : Nat) (ho : r < outRs.length) (h1 : r < rs1.length) (h2 : r < rs2.length),
          outRs[r]'ho = rs1[r]'h1 ++ rs2[r]'h2
  | [], [], _ => ⟨[], rfl, rfl, fun _ ho _ _ => absurd ho (Nat.not_lt_zero _)⟩
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | r1 :: rs1, r2 :: rs2, h => by
    obtain ⟨outRest, hhc, hlen, hget⟩ := hconcatDynRows_of_eq rs1 rs2 (Nat.succ.inj h)
    refine ⟨(r1 ++ r2) :: outRest, ?_, by simp [hlen], fun r ho h1 h2 => ?_⟩
    · simp [hconcatDynRows, hhc]
    · cases r with
      | zero => rfl
      | succ r0 =>
        exact hget r0 (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

theorem replaceColInDynRow_spec :
    ∀ (j : Nat) (v : DynExpr) (r : List DynExpr), j < r.length →
      ∃ r', replaceColInDynRow j v r = some r' ∧
        r'.length = r.length ∧
        ∀ (c : Nat) (hc' : c < r'.length) (hc : c < r.length),
          r'[c]'hc' = if c = j then v else r[c]'hc
  | _, _, [], hj => absurd hj (Nat.not_lt_zero _)
  | 0, v, _ :: cs, _ =>
    ⟨v :: cs, rfl, rfl, fun c _ _ => by cases c <;> simp⟩
  | j + 1, v, x :: cs, hj => by
    obtain ⟨cs', hrep, hlen, hget⟩ := replaceColInDynRow_spec j v cs (Nat.lt_of_succ_lt_succ hj)
    refine ⟨x :: cs', ?_, by simp [hlen], fun c hc' hc => ?_⟩
    · simp [replaceColInDynRow, hrep]
    · cases c with
      | zero => simp
      | succ c0 =>
        have hg := hget c0 (Nat.lt_of_succ_lt_succ hc') (Nat.lt_of_succ_lt_succ hc)
        simpa [Nat.succ.injEq] using hg

theorem replaceColInDynRows_none_of_ne (j : Nat) :
    ∀ {rs vrs : List (List DynExpr)}, rs.length ≠ vrs.length → replaceColInDynRows j rs vrs = none
  | [], [], h => absurd rfl h
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: rs, vr :: vrs, h => by
    cases vr with
    | nil => rfl
    | cons v vrRest =>
      cases vrRest with
      | cons _ _ => rfl
      | nil =>
        have hrec := replaceColInDynRows_none_of_ne j (rs := rs) (vrs := vrs) (by simp at h; exact h)
        dsimp only [replaceColInDynRows]
        rw [hrec]
        cases replaceColInDynRow j v _ <;> rfl

theorem replaceColInDynRows_of_eq {n j : Nat} (hj : j < n) :
    ∀ (rs vrs : List (List DynExpr))
      (_ : rs.length = vrs.length)
      (_ : ∀ (r : Nat) (hr : r < rs.length), rs[r].length = n)
      (hvLen : ∀ (r : Nat) (hv : r < vrs.length), vrs[r].length = 1),
      ∃ outRs, replaceColInDynRows j rs vrs = some outRs ∧
        outRs.length = rs.length ∧
        ∀ (r : Nat) (ho : r < outRs.length) (hr : r < rs.length) (hv : r < vrs.length),
          outRs[r].length = n ∧
          ∀ (c : Nat) (hco : c < outRs[r].length) (hcr : c < rs[r].length),
            (outRs[r]'ho)[c]'hco =
              if c = j then (vrs[r]'hv)[0]'((hvLen r hv).symm ▸ Nat.zero_lt_one)
              else (rs[r]'hr)[c]'hcr
  | [], [], _, _, _ => ⟨[], rfl, rfl, fun _ ho _ _ => absurd ho (Nat.not_lt_zero _)⟩
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | row :: rs, vr :: vrs, hlen, hrLen, hvLen => by
    have hvr0 : vr.length = 1 := hvLen 0 (Nat.zero_lt_succ _)
    rcases vr with _ | ⟨v0, _ | _⟩ <;> try (simp at hvr0)
    have hrow0 : row.length = n := hrLen 0 (Nat.zero_lt_succ _)
    obtain ⟨row', hrep0, hlen0, hget0⟩ := replaceColInDynRow_spec j v0 row (hrow0 ▸ hj)
    obtain ⟨outRest, hrepRest, hlenRest, hgetRest⟩ := replaceColInDynRows_of_eq hj rs vrs
      (Nat.succ.inj hlen)
      (fun r hr => hrLen (r + 1) (Nat.succ_lt_succ hr))
      (fun r hv => hvLen (r + 1) (Nat.succ_lt_succ hv))
    refine ⟨row' :: outRest, ?_, by simp [hlenRest], fun r ho hr hv => ?_⟩
    · simp [replaceColInDynRows, hrep0, hrepRest]
    · cases r with
      | zero => exact ⟨hlen0.trans hrow0, fun c hco hcr => hget0 c hco hcr⟩
      | succ r0 =>
        exact hgetRest r0 (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hv)

theorem dropIdxList_length {α : Type} :
    ∀ {j : Nat} {xs : List α}, j < xs.length → (dropIdxList j xs).length = xs.length - 1
  | _, [], hj => absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _, _ => by simp [dropIdxList]
  | j + 1, _ :: xs, hj => by
    have hj' : j < xs.length := by simp at hj; omega
    have ih := dropIdxList_length hj'
    dsimp only [dropIdxList, List.length_cons]
    omega

theorem dropIdxList_getElem {α : Type} :
    ∀ {j : Nat} {xs : List α} (hj : j < xs.length) (i : Nat) (hi : i < (dropIdxList j xs).length),
      (dropIdxList j xs)[i]'hi = xs[if i < j then i else i + 1]'(by
        have := dropIdxList_length hj; split <;> omega)
  | _, [], hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | 0, _ :: _, _, i, _ => by simp [dropIdxList]
  | j + 1, x :: xs, hj, i, hi => by
    cases i with
    | zero => simp [dropIdxList]
    | succ i0 =>
      have hj' : j < xs.length := by simp at hj; omega
      have hi' : i0 < (dropIdxList j xs).length := by
        dsimp only [dropIdxList, List.length_cons] at hi; omega
      have ih := dropIdxList_getElem hj' i0 hi'
      change (dropIdxList j xs)[i0]'hi' =
        (x :: xs)[if i0 + 1 < j + 1 then i0 + 1 else i0 + 1 + 1]'(by
          have := dropIdxList_length hj; split <;> omega)
      rw [ih]
      by_cases hlt : i0 < j
      · have hltS : i0 + 1 < j + 1 := Nat.succ_lt_succ hlt
        simp [hlt, hltS]
      · have hltS : ¬ (i0 + 1 < j + 1) := by omega
        simp [hlt, hltS]

theorem mem_dropIdxList {α : Type} {y : α} :
    ∀ {j : Nat} {xs : List α}, y ∈ dropIdxList j xs → y ∈ xs
  | j, [], h => by cases j <;> nomatch h
  | 0, _ :: _, h => List.mem_cons_of_mem _ h
  | j + 1, _ :: xs, h => by
    dsimp only [dropIdxList] at h
    rcases List.mem_cons.mp h with rfl | htl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_dropIdxList htl)

theorem distinctStrings_dropIdxList :
    ∀ (j : Nat) {cols : List PString}, distinctStrings cols = true → distinctStrings (dropIdxList j cols) = true
  | j, [], _ => by cases j <;> rfl
  | 0, _ :: cs, h => by
    simp only [distinctStrings, Bool.and_eq_true] at h
    exact h.2
  | j + 1, c :: cs, h => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at h
    dsimp only [dropIdxList, distinctStrings]
    rw [Bool.and_eq_true]
    refine ⟨?_, distinctStrings_dropIdxList j h.2⟩
    cases hct : (dropIdxList j cs).contains c with
    | false => rfl
    | true =>
      have hmem := mem_dropIdxList (List.contains_iff_mem.mp hct)
      have hct0 : cs.contains c = true := List.contains_iff_mem.mpr hmem
      rw [h.1] at hct0; cases hct0

theorem renameColNames_length (kOld kNew : PString) :
    ∀ (cols : List PString), (renameColNames kOld kNew cols).length = cols.length
  | [] => rfl
  | _ :: cs => by simp [renameColNames, renameColNames_length kOld kNew cs]

theorem renameColNames_getElem (kOld kNew : PString) :
    ∀ (cols : List PString) (i : Nat) (hi : i < (renameColNames kOld kNew cols).length) (hc : i < cols.length),
      (renameColNames kOld kNew cols)[i]'hi = if cols[i]'hc == kOld then kNew else cols[i]'hc
  | [], _, _, hc => absurd hc (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: cs, i + 1, hi, hc =>
    renameColNames_getElem kOld kNew cs i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

theorem mem_renameColNames {kOld kNew x : PString} :
    ∀ {cols : List PString}, x ∈ renameColNames kOld kNew cols → x = kNew ∨ (x ∈ cols ∧ x ≠ kOld)
  | [], h => nomatch h
  | c :: cs, h => by
    dsimp only [renameColNames] at h
    rcases List.mem_cons.mp h with hhd | htl
    · by_cases heq : (c == kOld) = true
      · simp [heq] at hhd; exact Or.inl hhd
      · simp [heq] at hhd
        subst hhd
        exact Or.inr ⟨List.mem_cons_self, fun hcEq => by subst hcEq; simp at heq⟩
    · rcases mem_renameColNames htl with rfl | ⟨hm, hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, hne⟩

theorem distinctStrings_renameColNames (kOld kNew : PString) :
    ∀ {cols : List PString},
      distinctStrings cols = true →
      cols.contains kNew = false →
      distinctStrings (renameColNames kOld kNew cols) = true
  | [], _, _ => rfl
  | c :: cs, hdist, hnotNew => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    simp only [List.contains_cons, Bool.or_eq_false_iff] at hnotNew
    dsimp only [renameColNames, distinctStrings]
    rw [Bool.and_eq_true]
    refine ⟨?_, distinctStrings_renameColNames kOld kNew hdist.2 hnotNew.2⟩
    let hd := if c == kOld then kNew else c
    cases hct : (renameColNames kOld kNew cs).contains hd with
    | false => rfl
    | true =>
      have hmem := List.contains_iff_mem.mp hct
      by_cases hcOld : (c == kOld) = true
      · have hhd : hd = kNew := by simp [hd, hcOld]
        rw [hhd] at hmem
        have hkEq : c = kOld := LawfulBEq.eq_of_beq hcOld
        subst hkEq
        rcases mem_renameColNames hmem with _ | ⟨hmCs, _⟩
        · have hcsOld : cs.contains c = false := hdist.1
          have hmemOldOrNew : ∀ {ys : List PString},
              kNew ∈ renameColNames c kNew ys → ys.contains c = true ∨ ys.contains kNew = true := by
            intro ys
            induction ys with
            | nil => intro hm; nomatch hm
            | cons y ys ih =>
              intro hm
              dsimp only [renameColNames] at hm
              rcases List.mem_cons.mp hm with hy | hytl
              · by_cases hyc : (y == c) = true
                · exact Or.inl (List.contains_iff_mem.mpr (List.mem_cons.mpr (Or.inl (LawfulBEq.eq_of_beq hyc).symm)))
                · simp only [hyc, Bool.false_eq_true, ↓reduceIte] at hy
                  subst hy
                  exact Or.inr (List.contains_iff_mem.mpr List.mem_cons_self)
              · rcases ih hytl with h1 | h2
                · exact Or.inl (List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp h1)))
                · exact Or.inr (List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp h2)))
          rcases hmemOldOrNew hmem with h1 | h2
          · rw [hcsOld] at h1; cases h1
          · rw [hnotNew.2] at h2; cases h2
        · have hctCs : cs.contains kNew = true := List.contains_iff_mem.mpr hmCs
          rw [hnotNew.2] at hctCs; cases hctCs
      · have hhd : hd = c := by simp [hd, hcOld]
        rw [hhd] at hmem
        rcases mem_renameColNames hmem with hcNew | ⟨hmCs, _⟩
        · subst hcNew; simp at hnotNew
        · have hctCs : cs.contains c = true := List.contains_iff_mem.mpr hmCs
          rw [hdist.1] at hctCs; cases hctCs

theorem lookupKeyFieldSyntax_of_getElem_pairwise
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) :
    ∀ {es : List (ColKey × Ty)} (_ : pairwiseKeyApart ΓK (es.map Prod.fst) = true)
      (i : Nat) (hi : i < es.length),
      lookupKeyFieldSyntax ρK es (evalColKey ρK es[i].1) = some es[i].2
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | (ck, ft) :: _, _, 0, _ => by
    dsimp only [List.getElem_cons_zero, lookupKeyFieldSyntax]
    simp
  | (ck, ft) :: rest, hpw, i + 1, hi => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    have hi' : i < rest.length := Nat.lt_of_succ_lt_succ hi
    have hmem : rest[i].1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[i], List.getElem_mem hi', rfl⟩
    have hne := henv.keyApart_ne (List.all_eq_true.mp hpw.1 rest[i].1 hmem)
    dsimp only [List.getElem_cons_succ, lookupKeyFieldSyntax]
    rw [beq_eq_false_iff_ne.mpr hne]
    exact lookupKeyFieldSyntax_of_getElem_pairwise henv hpw.2 i hi'

theorem noSurfaceMeth_of_keyFields :
    ∀ {es : List (ColKey × Ty)}, noSurfaceMethKeyFields es = true → ∀ p ∈ es, noSurfaceMeth p.2 = true
  | [], _, _, hm => nomatch hm
  | (ck, ft) :: rest, h, p, hm => by
    simp only [noSurfaceMethKeyFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact noSurfaceMeth_of_keyFields h.2 p htl

theorem noSurfaceMeth_of_list :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → ∀ t ∈ ts, noSurfaceMeth t = true
  | [], _, _, hm => nomatch hm
  | t0 :: rest, h, t, hm => by
    simp only [noSurfaceMethList, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | htl
    · exact h.1
    · exact noSurfaceMeth_of_list h.2 t htl

theorem lookupKeyFieldSyntax_zip_lit (ρK : List PString) :
    ∀ {cols : List PString} {tys : List Ty} {col : PString},
      cols.length = tys.length →
      distinctStrings cols = true →
      ((∀ (i : Nat) (hc : i < cols.length) (ht : i < tys.length),
        lookupKeyFieldSyntax ρK ((cols.zip tys).map (fun (c, t) => (ColKey.lit c, t))) cols[i] = some tys[i]) ∧
       (∀ {ft : Ty},
        lookupKeyFieldSyntax ρK ((cols.zip tys).map (fun (c, t) => (ColKey.lit c, t))) col = some ft →
        ∃ (i : Nat) (hc : i < cols.length) (ht : i < tys.length), cols[i] = col ∧ tys[i] = ft))
  | [], [], _, _, _ =>
    ⟨fun _ hc _ => absurd hc (Nat.not_lt_zero _), fun h => by cases h⟩
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | c :: cs, t :: ts, col, hlen, hdist => by
    simp only [distinctStrings, Bool.and_eq_true, Bool.not_eq_true'] at hdist
    have hlen' : cs.length = ts.length := Nat.succ.inj hlen
    refine ⟨fun i hc ht => ?_, fun {ft} hlk => ?_⟩
    · cases i with
      | zero =>
        simp [lookupKeyFieldSyntax, evalColKey]
      | succ i0 =>
        have hc' : i0 < cs.length := Nat.lt_of_succ_lt_succ hc
        have ht' : i0 < ts.length := Nat.lt_of_succ_lt_succ ht
        have hne : (c == cs[i0]) = false :=
          beq_eq_false_iff_ne.mpr (fun heq => (getElem_ne_of_contains_false hdist.1 hc') heq.symm)
        simp only [List.zip_cons_cons, List.map_cons, List.getElem_cons_succ, lookupKeyFieldSyntax, evalColKey, hne,
          Bool.false_eq_true, ↓reduceIte]
        exact (lookupKeyFieldSyntax_zip_lit ρK (col := cs[i0]) hlen' hdist.2).1 i0 hc' ht'
    · simp only [List.zip_cons_cons, List.map_cons, lookupKeyFieldSyntax, evalColKey] at hlk
      by_cases heq : (c == col) = true
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hlk
        subst hlk
        exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, LawfulBEq.eq_of_beq heq, rfl⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlk
        obtain ⟨i0, hc0, ht0, hce0, hte0⟩ := (lookupKeyFieldSyntax_zip_lit ρK hlen' hdist.2).2 hlk
        exact ⟨i0 + 1, Nat.succ_lt_succ hc0, Nat.succ_lt_succ ht0, hce0, hte0⟩

theorem replaceColEntries_length (ck : ColKey) (vTy : Ty) :
    ∀ (es : List (ColKey × Ty)), (replaceColEntries ck vTy es).length = es.length
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [replaceColEntries]
    split <;> simp [replaceColEntries_length ck vTy rest]

theorem replaceColEntries_map_eval (ρK : List PString) (ck : ColKey) (vTy : Ty) :
    ∀ (es : List (ColKey × Ty)),
      (replaceColEntries ck vTy es).map (fun (ek, _) => evalColKey ρK ek) =
        es.map (fun (ek, _) => evalColKey ρK ek)
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [replaceColEntries]
    split <;> simp [replaceColEntries_map_eval ρK ck vTy rest]

theorem replaceColEntries_getElem_snd
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (ck : ColKey) (vTy : Ty) :
    ∀ {es : List (ColKey × Ty)} (_ : pairwiseKeyApart ΓK (es.map Prod.fst) = true)
      (_ : (lookupColKey es ck).isSome = true)
      (i : Nat) (hr : i < (replaceColEntries ck vTy es).length) (he : i < es.length),
      ((replaceColEntries ck vTy es)[i]'hr).2 =
        if evalColKey ρK es[i].1 = evalColKey ρK ck then vTy else es[i].2
  | [], _, hlk, _, _, _ => by cases hlk
  | (ek, et) :: rest, hpw, hlk, i, hr, he => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupColKey] at hlk
    by_cases heqCk : (ek == ck) = true
    · have hkEq : ek = ck := LawfulBEq.eq_of_beq heqCk
      subst hkEq
      cases i with
      | zero => simp [replaceColEntries]
      | succ i0 =>
        have hi0 : i0 < rest.length := Nat.lt_of_succ_lt_succ he
        have hmem : rest[i0].1 ∈ rest.map Prod.fst :=
          List.mem_map.mpr ⟨rest[i0], List.getElem_mem hi0, rfl⟩
        have hneEval : evalColKey ρK rest[i0].1 ≠ evalColKey ρK ek :=
          Ne.symm (henv.keyApart_ne (List.all_eq_true.mp hpw.1 rest[i0].1 hmem))
        have hnoRest : replaceColEntries ek vTy rest = rest := by
          have hall := hpw.1
          clear hpw hlk hr he hi0 hmem hneEval
          induction rest with
          | nil => rfl
          | cons p rs ih =>
            rcases p with ⟨rk, rt⟩
            simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
            have hneRk : (rk == ek) = false := by
              cases hb : (rk == ek) with
              | false => rfl
              | true =>
                have hrkEq : rk = ek := LawfulBEq.eq_of_beq hb
                subst hrkEq
                exact False.elim (henv.keyApart_ne hall.1 rfl)
            simp [replaceColEntries, hneRk, ih hall.2]
        dsimp only [replaceColEntries, List.getElem_cons_succ]
        simp [hnoRest, hneEval]
    · simp only [heqCk, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftCk, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemCk : ck ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(ck, ftCk), lookupColKey_mem hlkFt, rfl⟩
      have hneEk : evalColKey ρK ek ≠ evalColKey ρK ck :=
        henv.keyApart_ne (List.all_eq_true.mp hpw.1 ck hmemCk)
      cases i with
      | zero => simp [replaceColEntries, heqCk, hneEk]
      | succ i0 =>
        have hr' : i0 < (replaceColEntries ck vTy rest).length := by
          simp only [replaceColEntries, heqCk, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hr
          exact Nat.lt_of_succ_lt_succ hr
        simp only [replaceColEntries, heqCk, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
        exact replaceColEntries_getElem_snd henv ck vTy hpw.2 hlk i0
          hr' (Nat.lt_of_succ_lt_succ he)

theorem lookupKeyFieldSyntax_replaceColEntries
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (ck : ColKey) (vTy : Ty) (col : PString) :
    ∀ {es : List (ColKey × Ty)} (_ : pairwiseKeyApart ΓK (es.map Prod.fst) = true)
      (_ : (lookupColKey es ck).isSome = true),
      lookupKeyFieldSyntax ρK (replaceColEntries ck vTy es) col =
        if col = evalColKey ρK ck then some vTy else lookupKeyFieldSyntax ρK es col
  | [], _, hlk => by cases hlk
  | (ek, et) :: rest, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupColKey] at hlk
    by_cases heqCk : (ek == ck) = true
    · have hkEq : ek = ck := LawfulBEq.eq_of_beq heqCk
      subst hkEq
      have hnoRest : replaceColEntries ek vTy rest = rest := by
        have hall := hpw.1
        clear hpw hlk heqCk
        induction rest with
        | nil => rfl
        | cons p rs ih =>
          rcases p with ⟨rk, rt⟩
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hneRk : (rk == ek) = false := by
            cases hb : (rk == ek) with
            | false => rfl
            | true =>
              have hrkEq : rk = ek := LawfulBEq.eq_of_beq hb
              subst hrkEq
              exact False.elim (henv.keyApart_ne hall.1 rfl)
          simp [replaceColEntries, hneRk, ih hall.2]
      dsimp only [replaceColEntries]
      simp only [beq_self_eq_true, ↓reduceIte, hnoRest, lookupKeyFieldSyntax]
      by_cases hcol : col = evalColKey ρK ek
      · subst hcol; simp
      · have hbeq : (evalColKey ρK ek == col) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcol)
        simp [hcol, hbeq]
    · simp only [heqCk, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftCk, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemCk : ck ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(ck, ftCk), lookupColKey_mem hlkFt, rfl⟩
      have hneEk : evalColKey ρK ek ≠ evalColKey ρK ck :=
        henv.keyApart_ne (List.all_eq_true.mp hpw.1 ck hmemCk)
      dsimp only [replaceColEntries]
      simp only [heqCk, Bool.false_eq_true, ↓reduceIte, lookupKeyFieldSyntax]
      rw [lookupKeyFieldSyntax_replaceColEntries henv ck vTy col hpw.2 hlk]
      by_cases hcol : col = evalColKey ρK ck
      · subst hcol
        simp [beq_eq_false_iff_ne.mpr hneEk]
      · simp [hcol]

theorem dropColEntries_noop_of_apart
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (ck : ColKey) :
    ∀ {es : List (ColKey × Ty)},
      (es.map Prod.fst).all (KeyApart ΓK ck) = true →
      dropColEntries ck es = es
  | [], _ => rfl
  | (rk, rt) :: rs, hall => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
    have hne : (rk == ck) = false := by
      cases hb : (rk == ck) with
      | false => rfl
      | true =>
        have hrkEq : rk = ck := LawfulBEq.eq_of_beq hb
        subst hrkEq
        exact False.elim (henv.keyApart_ne hall.1 rfl)
    simp [dropColEntries, hne, dropColEntries_noop_of_apart henv ck hall.2]

theorem lookupKeyFieldSyntax_dropColEntries
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (ck : ColKey) (col : PString) :
    ∀ {es : List (ColKey × Ty)} (_ : pairwiseKeyApart ΓK (es.map Prod.fst) = true)
      (_ : (lookupColKey es ck).isSome = true),
      lookupKeyFieldSyntax ρK (dropColEntries ck es) col =
        if col = evalColKey ρK ck then none else lookupKeyFieldSyntax ρK es col
  | [], _, hlk => by cases hlk
  | (ek, et) :: rest, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupColKey] at hlk
    by_cases heqCk : (ek == ck) = true
    · have hkEq : ek = ck := LawfulBEq.eq_of_beq heqCk
      subst hkEq
      dsimp only [dropColEntries]
      simp only [beq_self_eq_true, ↓reduceIte, dropColEntries_noop_of_apart henv ek hpw.1]
      by_cases hcol : col = evalColKey ρK ek
      · subst hcol
        simp only [↓reduceIte]
        have hall := hpw.1
        clear hpw hlk heqCk
        induction rest with
        | nil => rfl
        | cons p rs ih =>
          rcases p with ⟨rk, rt⟩
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hne : (evalColKey ρK rk == evalColKey ρK ek) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm (henv.keyApart_ne hall.1))
          simp [lookupKeyFieldSyntax, hne, ih hall.2]
      · have hbeq : (evalColKey ρK ek == col) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcol)
        simp [hcol, lookupKeyFieldSyntax, hbeq]
    · simp only [heqCk, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftCk, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemCk : ck ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(ck, ftCk), lookupColKey_mem hlkFt, rfl⟩
      have hneEk : evalColKey ρK ek ≠ evalColKey ρK ck :=
        henv.keyApart_ne (List.all_eq_true.mp hpw.1 ck hmemCk)
      dsimp only [dropColEntries]
      simp only [heqCk, Bool.false_eq_true, ↓reduceIte, lookupKeyFieldSyntax]
      rw [lookupKeyFieldSyntax_dropColEntries henv ck col hpw.2 hlk]
      by_cases hcol : col = evalColKey ρK ck
      · subst hcol; simp [beq_eq_false_iff_ne.mpr hneEk]
      · simp [hcol]

theorem dropColEntries_eq_dropIdxList
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (ck : ColKey) :
    ∀ {es : List (ColKey × Ty)} {j : Nat} (hj : j < es.length),
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      (lookupColKey es ck).isSome = true →
      evalColKey ρK es[j].1 = evalColKey ρK ck →
      dropColEntries ck es = dropIdxList j es
  | [], _, hj, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | (ek, et) :: rest, 0, _, hpw, hlk, hevEq => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [List.getElem_cons_zero] at hevEq
    dsimp only [lookupColKey] at hlk
    by_cases heqCk : (ek == ck) = true
    · have hkEq : ek = ck := LawfulBEq.eq_of_beq heqCk
      subst hkEq
      simp [dropColEntries, dropIdxList, dropColEntries_noop_of_apart henv ek hpw.1]
    · simp only [heqCk, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftCk, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemCk : ck ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(ck, ftCk), lookupColKey_mem hlkFt, rfl⟩
      exact absurd hevEq (henv.keyApart_ne (List.all_eq_true.mp hpw.1 ck hmemCk))
  | (ek, et) :: rest, j + 1, hj, hpw, hlk, hevEq => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    have hj' : j < rest.length := Nat.lt_of_succ_lt_succ hj
    dsimp only [List.getElem_cons_succ] at hevEq
    have hmemJ : rest[j].1 ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨rest[j], List.getElem_mem hj', rfl⟩
    have hneEkJ : evalColKey ρK ek ≠ evalColKey ρK rest[j].1 :=
      henv.keyApart_ne (List.all_eq_true.mp hpw.1 rest[j].1 hmemJ)
    have hneCk : (ek == ck) = false := by
      cases hb : (ek == ck) with
      | false => rfl
      | true =>
        have hkEq : ek = ck := LawfulBEq.eq_of_beq hb
        subst hkEq
        exact False.elim (hneEkJ hevEq.symm)
    dsimp only [lookupColKey] at hlk
    simp only [hneCk, Bool.false_eq_true, ↓reduceIte] at hlk
    simp [dropColEntries, dropIdxList, hneCk,
      dropColEntries_eq_dropIdxList henv ck hj' hpw.2 hlk hevEq]

theorem renameColEntries_length (kOld kNew : ColKey) :
    ∀ (es : List (ColKey × Ty)), (renameColEntries kOld kNew es).length = es.length
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [renameColEntries]
    split <;> simp [renameColEntries_length kOld kNew rest]

theorem renameColEntries_getElem_snd (kOld kNew : ColKey) :
    ∀ (es : List (ColKey × Ty)) (i : Nat) (hr : i < (renameColEntries kOld kNew es).length) (he : i < es.length),
      ((renameColEntries kOld kNew es)[i]'hr).2 = es[i].2
  | [], _, _, he => absurd he (Nat.not_lt_zero _)
  | (_, _) :: _, 0, _, _ => by dsimp only [renameColEntries]; split <;> rfl
  | (ek, _) :: rest, i + 1, hr, he => by
    by_cases hcond : (ek == kOld) = true
    · have hr' : i < (renameColEntries kOld kNew rest).length := by
        simp only [renameColEntries, hcond, ↓reduceIte, List.length_cons] at hr
        exact Nat.lt_of_succ_lt_succ hr
      simp only [renameColEntries, hcond, ↓reduceIte, List.getElem_cons_succ]
      exact renameColEntries_getElem_snd kOld kNew rest i hr' (Nat.lt_of_succ_lt_succ he)
    · have hr' : i < (renameColEntries kOld kNew rest).length := by
        simp only [renameColEntries, hcond, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hr
        exact Nat.lt_of_succ_lt_succ hr
      simp only [renameColEntries, hcond, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
      exact renameColEntries_getElem_snd kOld kNew rest i hr' (Nat.lt_of_succ_lt_succ he)

theorem renameColEntries_noop_of_apart
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (kOld kNew : ColKey) :
    ∀ {es : List (ColKey × Ty)},
      (es.map Prod.fst).all (KeyApart ΓK kOld) = true →
      renameColEntries kOld kNew es = es
  | [], _ => rfl
  | (rk, rt) :: rs, hall => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
    have hne : (rk == kOld) = false := by
      cases hb : (rk == kOld) with
      | false => rfl
      | true =>
        have hrkEq : rk = kOld := LawfulBEq.eq_of_beq hb
        subst hrkEq
        exact False.elim (henv.keyApart_ne hall.1 rfl)
    simp [renameColEntries, hne, renameColEntries_noop_of_apart henv kOld kNew hall.2]

theorem renameColEntries_map_eval
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (kOld kNew : ColKey) :
    ∀ {es : List (ColKey × Ty)},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      (lookupColKey es kOld).isSome = true →
      (renameColEntries kOld kNew es).map (fun (ek, _) => evalColKey ρK ek) =
        renameColNames (evalColKey ρK kOld) (evalColKey ρK kNew) (es.map (fun (ek, _) => evalColKey ρK ek))
  | [], _, hlk => by cases hlk
  | (ek, et) :: rest, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true] at hpw
    dsimp only [lookupColKey] at hlk
    by_cases heqOld : (ek == kOld) = true
    · have hkEq : ek = kOld := LawfulBEq.eq_of_beq heqOld
      subst hkEq
      have hnoop := renameColEntries_noop_of_apart henv ek kNew hpw.1
      have hnoopNames : renameColNames (evalColKey ρK ek) (evalColKey ρK kNew)
          (rest.map (fun (rk, _) => evalColKey ρK rk)) = rest.map (fun (rk, _) => evalColKey ρK rk) := by
        have hall := hpw.1
        clear hpw hlk heqOld hnoop
        induction rest with
        | nil => rfl
        | cons p rs ih =>
          rcases p with ⟨rk, rt⟩
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hne : (evalColKey ρK rk == evalColKey ρK ek) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm (henv.keyApart_ne hall.1))
          simp [renameColNames, hne, ih hall.2]
      simp [renameColEntries, renameColNames, hnoop, hnoopNames]
    · simp only [heqOld, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftOld, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemOld : kOld ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(kOld, ftOld), lookupColKey_mem hlkFt, rfl⟩
      have hneEval : (evalColKey ρK ek == evalColKey ρK kOld) = false :=
        beq_eq_false_iff_ne.mpr (henv.keyApart_ne (List.all_eq_true.mp hpw.1 kOld hmemOld))
      simp [renameColEntries, renameColNames, heqOld, hneEval,
        renameColEntries_map_eval henv kOld kNew hpw.2 hlk]

theorem lookupKeyFieldSyntax_renameColEntries
    {ΓK ΓR : List (List ColKey)} {ρK : List PString} {ρR : List SemSchema}
    (henv : EnvApart ΓK ΓR ρK ρR) (kOld kNew : ColKey) (col : PString) :
    ∀ {es : List (ColKey × Ty)},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      (lookupColKey es kOld).isSome = true →
      es.all (fun (ek, _) => KeyApart ΓK kNew ek) = true →
      lookupKeyFieldSyntax ρK (renameColEntries kOld kNew es) col =
        if col = evalColKey ρK kNew then lookupKeyFieldSyntax ρK es (evalColKey ρK kOld)
        else if col = evalColKey ρK kOld then none
        else lookupKeyFieldSyntax ρK es col
  | [], _, hlk, _ => by cases hlk
  | (ek, et) :: rest, hpw, hlk, hapNew => by
    simp only [List.map_cons, pairwiseKeyApart, List.all_cons, Bool.and_eq_true] at hpw hapNew
    dsimp only [lookupColKey] at hlk
    have hneNewEk : evalColKey ρK kNew ≠ evalColKey ρK ek := henv.keyApart_ne hapNew.1
    by_cases heqOld : (ek == kOld) = true
    · have hkEq : ek = kOld := LawfulBEq.eq_of_beq heqOld
      subst hkEq
      have hnoop := renameColEntries_noop_of_apart henv ek kNew hpw.1
      have hrestOldNone : lookupKeyFieldSyntax ρK rest (evalColKey ρK ek) = none := by
        have hall := hpw.1
        clear hpw hlk hapNew heqOld hneNewEk hnoop
        induction rest with
        | nil => rfl
        | cons p rs ih =>
          rcases p with ⟨rk, rt⟩
          simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hall
          have hne : (evalColKey ρK rk == evalColKey ρK ek) = false :=
            beq_eq_false_iff_ne.mpr (Ne.symm (henv.keyApart_ne hall.1))
          simp [lookupKeyFieldSyntax, hne, ih hall.2]
      dsimp only [renameColEntries]
      simp only [beq_self_eq_true, ↓reduceIte, hnoop, lookupKeyFieldSyntax]
      by_cases hcNew : col = evalColKey ρK kNew
      · subst hcNew; simp
      · have hbNew : (evalColKey ρK kNew == col) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcNew)
        simp only [hcNew, ↓reduceIte, hbNew, Bool.false_eq_true]
        by_cases hcOld : col = evalColKey ρK ek
        · subst hcOld; simp [hrestOldNone]
        · have hbOld : (evalColKey ρK ek == col) = false := beq_eq_false_iff_ne.mpr (Ne.symm hcOld)
          simp [hcOld, hbOld]
    · simp only [heqOld, Bool.false_eq_true, ↓reduceIte] at hlk
      obtain ⟨ftOld, hlkFt⟩ := Option.isSome_iff_exists.mp hlk
      have hmemOld : kOld ∈ rest.map Prod.fst :=
        List.mem_map.mpr ⟨(kOld, ftOld), lookupColKey_mem hlkFt, rfl⟩
      have hneEkOld : evalColKey ρK ek ≠ evalColKey ρK kOld :=
        henv.keyApart_ne (List.all_eq_true.mp hpw.1 kOld hmemOld)
      dsimp only [renameColEntries]
      simp only [heqOld, Bool.false_eq_true, ↓reduceIte, lookupKeyFieldSyntax]
      rw [lookupKeyFieldSyntax_renameColEntries henv kOld kNew col hpw.2 hlk hapNew.2]
      by_cases hcNew : col = evalColKey ρK kNew
      · subst hcNew
        simp [beq_eq_false_iff_ne.mpr (Ne.symm hneNewEk), beq_eq_false_iff_ne.mpr hneEkOld]
      · simp only [hcNew, ↓reduceIte]
        by_cases hcOld : col = evalColKey ρK kOld
        · subst hcOld; simp [beq_eq_false_iff_ne.mpr hneEkOld]
        · simp [hcOld]

theorem selectLookupCols_spec (es : List (ColKey × Ty)) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols es ks = some outEs →
      outEs.length = ks.length ∧
      outEs.map Prod.fst = ks ∧
      ∀ (i : Nat) (ho : i < outEs.length) (hk : i < ks.length),
        lookupColKey es ks[i] = some (outEs[i]'ho).2
  | [], _, h => by
    simp only [selectLookupCols, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ ho _ => absurd ho (Nat.not_lt_zero _)⟩
  | k :: ks, _, h => by
    dsimp only [selectLookupCols] at h
    cases hlk : lookupColKey es k with
    | none => rw [hlk] at h; cases h
    | some ft =>
      rw [hlk] at h
      cases hrest : selectLookupCols es ks with
      | none => rw [hrest] at h; cases h
      | some restOut =>
        rw [hrest] at h
        injection h with hEq
        subst hEq
        obtain ⟨hlen, hfst, hget⟩ := selectLookupCols_spec es hrest
        refine ⟨by simp [hlen], by simp [hfst], fun i ho hk => ?_⟩
        cases i with
        | zero => exact hlk
        | succ i0 => exact hget i0 (Nat.lt_of_succ_lt_succ ho) (Nat.lt_of_succ_lt_succ hk)

theorem extractSingKeys_spec :
    ∀ {ts : List Ty} {ks : List ColKey},
      extractSingKeys ts = some ks →
      ks.length = ts.length ∧
      ∀ (i : Nat) (ht : i < ts.length) (hk : i < ks.length), ts[i]'ht = .singStr (ks[i]'hk)
  | [], _, h => by
    simp only [extractSingKeys, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ ht _ => absurd ht (Nat.not_lt_zero _)⟩
  | t :: ts, _, h => by
    unfold extractSingKeys at h
    cases t <;> try cases h
    rename_i ck
    dsimp only at h
    cases hrest : extractSingKeys ts with
    | none => rw [hrest] at h; cases h
    | some ksRest =>
      rw [hrest] at h
      injection h with hEq
      subst hEq
      obtain ⟨hlen, hget⟩ := extractSingKeys_spec hrest
      refine ⟨by simp [hlen], fun i ht hk => ?_⟩
      cases i with
      | zero => rfl
      | succ i0 => exact hget i0 (Nat.lt_of_succ_lt_succ ht) (Nat.lt_of_succ_lt_succ hk)

theorem allSubStr_getElem :
    ∀ {ts : List Ty} (_ : allSubStr ts = true) (i : Nat) (hi : i < ts.length),
      strictSubCheck subCheckFuel (ts[i]'hi) .str = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, h, 0, _ => by simp only [allSubStr, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, i + 1, hi => by
    simp only [allSubStr, Bool.and_eq_true] at h
    exact allSubStr_getElem h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem extractDynStrList_of_all_str :
    ∀ {vs1 vs2 : List DynExpr} (_ : vs1.length = vs2.length),
      (∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
        ∃ s, vs1[i]'h1 = .lit (.str s) ∧ vs2[i]'h2 = .lit (.str s)) →
      ∃ cs, vs1 = vs2 ∧ extractDynStrList vs1 = some cs ∧ cs.length = vs1.length ∧
        ∀ (i : Nat) (hc : i < cs.length) (h1 : i < vs1.length), vs1[i]'h1 = .lit (.str (cs[i]'hc))
  | [], [], _, _ => ⟨[], rfl, rfl, rfl, fun _ hc _ => absurd hc (Nat.not_lt_zero _)⟩
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | _ :: rest1, _ :: rest2, hlen, hstr => by
    obtain ⟨s0, hv0_1, hv0_2⟩ := hstr 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    dsimp only [List.getElem_cons_zero] at hv0_1 hv0_2
    subst hv0_1; subst hv0_2
    obtain ⟨csRest, hEqRest, hexRest, hlenRest, hgetRest⟩ :=
      extractDynStrList_of_all_str (Nat.succ.inj hlen)
        (fun i h1 h2 => hstr (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    subst hEqRest
    refine ⟨s0 :: csRest, rfl, ?_, by simp [hlenRest], fun i hc h1 => ?_⟩
    · simp [extractDynStrList, hexRest]
    · cases i with
      | zero => rfl
      | succ i0 => exact hgetRest i0 (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ h1)

theorem wfSubSchema_withOrdered_false {Δ : Adts} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : WfSubSchema Δ ΓK ΓR s = true) :
    WfSubSchema Δ ΓK ΓR (s.withOrdered false) = true := by
  cases s with
  | mk es tl ord =>
    simp only [Schema.withOrdered, WfSubSchema, SepSchema, WfExtraSchema,
      wfDataAritiesSchema, wfMuClosedSchema, Bool.and_eq_true] at hs ⊢
    refine ⟨⟨⟨⟨⟨hs.1.1.1.1.1, hs.1.1.1.1.2⟩, hs.1.1.1.2⟩, hs.1.1.2⟩, ?_⟩, hs.2⟩
    cases tl with
    | closed | slush _ => rfl
    | rvar _ =>
      have htl := hs.1.2
      simp only [Bool.and_eq_true] at htl ⊢
      exact ⟨rfl, htl.2⟩

theorem interpSlice_table_to_withOrdered_false {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k} {s : Schema} {v1 v2 : DynExpr}
    (h : interpSlice Δ R k ρT ρK ρR γ1 [] (.table s) w v1 v2) :
    interpSlice Δ R k ρT ρK ρR γ1 [] (.table (s.withOrdered false)) w v1 v2 := by
  cases s with
  | mk es tl ord =>
    dsimp only [Schema.withOrdered, interpSlice, interpFam] at h ⊢
    rw [rawInterp_table] at h ⊢
    rcases h with ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hlen, htopC, _, hexp, htail⟩
    exact ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hlen, htopC, (fun h => nomatch h), hexp, htail⟩

theorem exprRel_tableLit {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {cols : List PString} {hintTys : List Ty} {rows1 rows2 : List (List DynExpr)}
    (hdist : distinctStrings cols = true)
    (hcolsLen : cols.length = hintTys.length)
    (hnm : noSurfaceMethList hintTys = true)
    (hlenR : rows1.length = rows2.length)
    (hrows : ∀ (rIdx : Nat) (hr1 : rIdx < rows1.length) (hr2 : rIdx < rows2.length),
      (rows1[rIdx]'hr1).length = hintTys.length ∧
      (rows2[rIdx]'hr2).length = hintTys.length ∧
      ∀ (cIdx : Nat) (hc : cIdx < hintTys.length)
        (hc1 : cIdx < (rows1[rIdx]'hr1).length) (hc2 : cIdx < (rows2[rIdx]'hr2).length)
        (j : Nat) (hjk : j ≤ k) (w1 : World j),
        WExtKeepDefs j (truncLe hjk w) w1 →
        exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] (hintTys[cIdx]'hc)).rel
          ((rows1[rIdx]'hr1)[cIdx]'hc1) ((rows2[rIdx]'hr2)[cIdx]'hc2)) :
    exprRel Δ R k w
      (fun j wj u1 u2 =>
        interpSlice Δ R j ρT ρK ρR γ1 []
          (.table (.mk ((cols.zip hintTys).map (fun (c, t) => (.lit c, t))) .closed true)) wj u1 u2)
      (.tableLit none cols rows1) (.tableLit none cols rows2) := by
  let Rs : List SemTypeFam := hintTys.map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs.length = hintTys.length := List.length_map _
  refine exprRel_tableRows cols Rs hlenR
    (fun rIdx hr1 hr2 => by
      obtain ⟨hl1, hl2, hcell⟩ := hrows rIdx hr1 hr2
      refine ⟨by simpa [hRsLen] using hl1, by simpa [hRsLen] using hl2, ?_⟩
      intro cIdx hc hc1 hc2 j hjk w1 hkeep
      have hcT : cIdx < hintTys.length := hRsLen ▸ hc
      have hRsEq : Rs[cIdx]'hc = interpFam Δ R ρT ρK ρR γ1 [] (hintTys[cIdx]'hcT) := by simp [Rs]
      rw [hRsEq]
      exact hcell cIdx hcT hc1 hc2 j hjk w1 hkeep) ?_
  intro j hjk w1 vrows1 vrows2 _ hv1Len hv2Len hv1Val hv2Val hvRel
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have hvr1 : isDynValRows vrows1 = true := isDynValRows_of_forall (fun r hr => (hv1Val r hr).2)
    have hvr2 : isDynValRows vrows2 = true := isDynValRows_of_forall (fun r hr => (hv2Val r hr).2)
    have hall1 := dynStepRowList_allVals_of_isDynValRows Δ (wBase w1).defs1 σ1 a1 hvr1
    have hall2 := dynStepRowList_allVals_of_isDynValRows Δ (wBase w1).defs2 σ2 a2 hvr2
    obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hTj' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j' F :=
      fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ j') hjk)
    have hCellTy : ∀ (rIdx : Nat) (hr1 : rIdx < vrows1.length) (hr2 : rIdx < vrows2.length)
        (cIdx : Nat) (ht : cIdx < hintTys.length)
        (hc1 : cIdx < (vrows1[rIdx]'hr1).length) (hc2 : cIdx < (vrows2[rIdx]'hr2).length),
        interpSlice Δ R j' ρT ρK ρR γ1 [] (hintTys[cIdx]'ht) w'
          ((vrows1[rIdx]'hr1)[cIdx]'hc1) ((vrows2[rIdx]'hr2)[cIdx]'hc2) := by
      intro rIdx hr1 hr2 cIdx ht hc1 hc2
      have hcRs : cIdx < Rs.length := hRsLen.symm ▸ ht
      have h0 := hvRel rIdx hr1 hr2 cIdx hcRs hc1 hc2
      have hRsEq : Rs[cIdx]'hcRs = interpFam Δ R ρT ρK ρR γ1 [] (hintTys[cIdx]'ht) := by simp [Rs]
      rw [hRsEq] at h0
      exact (interpFam Δ R ρT ρK ρR γ1 [] (hintTys[cIdx]'ht)).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (hintTys[cIdx]'ht)).anti h0)
    let es := (cols.zip hintTys).map (fun (c, t) => (ColKey.lit c, t))
    have hesLen : es.length = cols.length := by simp [es, hcolsLen]
    obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk (es := es) (tl := .closed) (ord := true)
      hidRel hdist (hv1Len.trans (hlenR.trans hv2Len.symm))
      (fun rIdx hr1 hr2 => by
        have hl1 : vrows1[rIdx].length = cols.length := by
          rw [(hv1Val _ (List.getElem_mem hr1)).1, hRsLen, hcolsLen]
        have hl2 : vrows2[rIdx].length = cols.length := by
          rw [(hv2Val _ (List.getElem_mem hr2)).1, hRsLen, hcolsLen]
        refine ⟨hl1, hl2, fun cIdx hc1 hc2 => ?_⟩
        have ht : cIdx < hintTys.length := by omega
        have hnmC := noSurfaceMeth_of_list hnm (hintTys[cIdx]'ht) (List.getElem_mem ht)
        exact noSurfaceMeth_semTop hnmC hTj' (hCellTy rIdx hr1 hr2 cIdx ht hc1 hc2))
      (fun _ => ⟨rfl, (zip_map_fst_ty_eq cols hintTys hcolsLen).symm, fun cIdx _ he rIdx hr1 hr2 hc1 hc2 => by
        have ht : cIdx < hintTys.length := by omega
        have hesGet : (es[cIdx]'he).2 = hintTys[cIdx]'ht := by
          simp [es, List.getElem_zip]
        rw [hesGet]
        exact hCellTy rIdx hr1 hr2 cIdx ht hc1 hc2⟩)
      (fun col ft hlk => by
        obtain ⟨cIdx, hc, ht, hce, hte⟩ := (lookupKeyFieldSyntax_zip_lit ρK hcolsLen hdist).2 hlk
        subst hte
        exact ⟨cIdx, hc, hce, fun rIdx hr1 hr2 hc1 hc2 => hCellTy rIdx hr1 hr2 cIdx ht hc1 hc2⟩)
      (fun cIdx hc => by
        have ht : cIdx < hintTys.length := hcolsLen ▸ hc
        rw [(lookupKeyFieldSyntax_zip_lit ρK (col := cols[cIdx]) hcolsLen hdist).1 cIdx hc ht]
        rfl)
    have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableLit none cols vrows2) =
        some (σ2, a2 + 1, .step (.tableLit (some a2) cols vrows2)) := by
      simp [dynStepFn, hall2]
    have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableLit none cols vrows1) =
        some (σ1, a1 + 1, .step (.tableLit (some a1) cols vrows1)) := by
      simp [dynStepFn, hall1]
    exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
      (exprRelWith_val hVal1 hVal2 hOut)

def tableEmpty1Ctx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.tableEmpty1
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tableEmpty1 {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {colTy valTy outTy : Ty} {col1 col2 : DynExpr}
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hspec :
      (∃ ck, colTy = .singStr ck ∧ outTy = .table (.mk [(ck, valTy)] .closed true)) ∨
      (strictSubCheck subCheckFuel colTy .str = true ∧ outTy = .table (.mk [] (.slush valTy) false)))
    (hcol : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel col1 col2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.tableEmpty1 col1) (.tableEmpty1 col2) := by
  refine exprRelWith_bind (tableEmpty1Ctx Δ) (tableEmpty1Ctx Δ) hcol ?_
  intro j hjk w1 vc1 vc2 _ _ _ hcRel
  dsimp only [tableEmpty1Ctx]
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    rcases hspec with ⟨ck, rfl, rfl⟩ | ⟨hsubStr, rfl⟩
    · dsimp only [interpFam] at hcRel
      rw [rawInterp_singStr] at hcRel
      rcases hcRel with ⟨rfl, rfl⟩
      let s := evalColKey ρK ck
      obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
        (es := [(ck, valTy)]) (tl := .closed) (ord := true) (cols := [s]) (rs1 := []) (rs2 := [])
        hidRel rfl rfl (fun _ hr _ => nomatch hr)
        (fun _ => ⟨rfl, rfl, fun _ _ _ _ hr _ _ _ => nomatch hr⟩)
        (fun col ft hlk => by
          dsimp only [lookupKeyFieldSyntax] at hlk
          by_cases heq : (s == col) = true
          · exact ⟨0, Nat.zero_lt_succ _, LawfulBEq.eq_of_beq heq, fun _ hr _ _ _ => nomatch hr⟩
          · simp [s, heq] at hlk)
        (fun cIdx hc => by
          cases cIdx with
          | zero => simp [lookupKeyFieldSyntax, s]
          | succ c0 => simp at hc)
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableEmpty1 (.lit (.str s))) =
          some (σ2, a2 + 1, .step (.tableLit (some a2) [s] [])) := rfl
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableEmpty1 (.lit (.str s))) =
          some (σ1, a1 + 1, .step (.tableLit (some a1) [s] [])) := rfl
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hVal1 hVal2 hOut)
    · have hstr : interpSlice Δ R (j' + 1) ρT ρK ρR γ1 [] .str w1 vc1 vc2 :=
        strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
      dsimp only [interpSlice, interpFam] at hstr
      rw [rawInterp_str] at hstr
      rcases hstr with ⟨s, rfl, rfl⟩
      obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_slush0
        (slushTy := valTy) (cols := [s]) (rs1 := []) (rs2 := [])
        hidRel rfl rfl (fun _ hr _ => nomatch hr) (fun _ hr _ _ _ _ _ => nomatch hr)
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableEmpty1 (.lit (.str s))) =
          some (σ2, a2 + 1, .step (.tableLit (some a2) [s] [])) := rfl
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableEmpty1 (.lit (.str s))) =
          some (σ1, a1 + 1, .step (.tableLit (some a1) [s] [])) := rfl
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hVal1 hVal2 hOut)

def tableEmptyFromRowCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.tableEmptyFromRow
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tableEmptyFromRow {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {rowTy0 : Ty} {s : Schema} {r1 r2 : DynExpr}
    (hunf : unfoldRefineHead rowTy0 = .row s)
    (hr : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] rowTy0).rel r1 r2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table (s.withOrdered false)) wj u1 u2)
      (.tableEmptyFromRow r1) (.tableEmptyFromRow r2) := by
  refine exprRelWith_bind (tableEmptyFromRowCtx Δ) (tableEmptyFromRowCtx Δ) hr ?_
  intro j _ w1 vr1 vr2 _ hvr1 hvr2 hrRel0
  dsimp only [tableEmptyFromRowCtx]
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row s) w1 vr1 vr2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub hrRel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hrow' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.row s) w' vr1 vr2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] (.row s)).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (.row s)).anti hrow)
    cases s with
    | mk es tl ord =>
      dsimp only [interpSlice, interpFam] at hrow'
      rw [rawInterp_row] at hrow'
      rcases hrow' with ⟨_, rid1, rid2, vfs1, vfs2, rfl, rfl, hdist, hkeys, _, hexpR, htailR⟩
      have hvf1 : isDynValFields vfs1 = true := hvr1
      have hvf2 : isDynValFields vfs2 = true := hvr2
      let cols := vfs1.map Prod.fst
      have hcolsLen : cols.length = vfs1.length := List.length_map _
      have hexCol : ∀ (col : PString) (fv1 : DynExpr),
          lookupDynFieldExpr vfs1 col = some fv1 →
          ∃ (cIdx : Nat) (hc : cIdx < cols.length), cols[cIdx] = col := by
        intro col fv1 hlk
        obtain ⟨idx, hidx, hkEq, _⟩ := lookupDynFieldExpr_some_idx hlk
        exact ⟨idx, by simpa [hcolsLen] using hidx, by simpa [cols] using hkEq⟩
      obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
        (es := es) (tl := tl) (ord := false) (cols := cols) (rs1 := []) (rs2 := [])
        hidRel hdist rfl (fun _ hr _ => nomatch hr)
        (fun h => nomatch h)
        (fun col ft hlk => by
          obtain ⟨fv1, _, hfv1, _, _⟩ := hexpR col ft hlk
          obtain ⟨cIdx, hc, hce⟩ := hexCol col fv1 hfv1
          exact ⟨cIdx, hc, hce, fun _ hr _ _ _ => nomatch hr⟩)
        (by
          cases tl with
          | closed =>
            dsimp only at htailR
            intro cIdx hc
            have hi : cIdx < vfs1.length := hcolsLen ▸ hc
            have hlk := lookupDynFieldExpr_of_distinct_getElem hi hdist
            have hcolEq : (cols[cIdx]'hc) = (vfs1[cIdx]'hi).1 := by simp [cols]
            rw [hcolEq]
            exact htailR (vfs1[cIdx]'hi).1 (vfs1[cIdx]'hi).2 hlk
          | slush _ =>
            intro _ _ _ _ hr _ _ _; nomatch hr
          | rvar r =>
            dsimp only at htailR ⊢
            cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
            | none =>
              rw [hmapR] at htailR
              dsimp only at htailR
              intro cIdx hc
              have hi : cIdx < vfs1.length := hcolsLen ▸ hc
              have hlk := lookupDynFieldExpr_of_distinct_getElem hi hdist
              have hcolEq : (cols[cIdx]'hc) = (vfs1[cIdx]'hi).1 := by simp [cols]
              rw [hcolEq]
              exact htailR (vfs1[cIdx]'hi).1 (vfs1[cIdx]'hi).2 hlk
            | some rsRaw =>
              rw [hmapR] at htailR
              dsimp only at htailR
              refine ⟨fun col rf hnone hrf => ?_, ?_⟩
              · obtain ⟨fv1, _, hfv1, _, _⟩ := htailR.1 col rf hnone hrf
                obtain ⟨cIdx, hc, hce⟩ := hexCol col fv1 hfv1
                exact ⟨cIdx, hc, hce, fun _ hr _ _ _ => nomatch hr⟩
              · have htailR2 := htailR.2
                cases hrt : rsRaw.tail with
                | closed =>
                  rw [hrt] at htailR2
                  dsimp only at htailR2
                  intro cIdx hc
                  have hi : cIdx < vfs1.length := hcolsLen ▸ hc
                  have hlk := lookupDynFieldExpr_of_distinct_getElem hi hdist
                  have hcolEq : (cols[cIdx]'hc) = (vfs1[cIdx]'hi).1 := by simp [cols]
                  rw [hcolEq]
                  exact htailR2 (vfs1[cIdx]'hi).1 (vfs1[cIdx]'hi).2 hlk
                | slush _ =>
                  intro _ _ _ _ _ hr _ _ _; nomatch hr)
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableEmptyFromRow (.rowLit (some rid2) vfs2)) =
          some (σ2, a2 + 1, .step (.tableLit (some a2) cols [])) := by
        simp [dynStepFn, isDynVal, hvf2, cols, hkeys]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableEmptyFromRow (.rowLit (some rid1) vfs1)) =
          some (σ1, a1 + 1, .step (.tableLit (some a1) cols [])) := by
        simp [dynStepFn, isDynVal, hvf1, cols]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hVal1 hVal2 hOut)

def tableLenCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.tableLen
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tableLen {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {tblTy0 : Ty} {s : Schema} {t1 t2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .num wj u1 u2)
      (.tableLen t1) (.tableLen t2) := by
  refine exprRelWith_bind (tableLenCtx Δ) (tableLenCtx Δ) ht ?_
  intro j _ w1 vt1 vt2 _ hvt1 hvt2 htRel0
  dsimp only [tableLenCtx]
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w1 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at htbl
    rw [rawInterp_table] at htbl
    rcases htbl with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlen, _, _, _, _⟩
    have hvr1 : isDynValRows rs1 = true := hvt1
    have hvr2 : isDynValRows rs2 = true := hvt2
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      intro σ1 σ2 a1 a2 hsat ha1 ha2
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableLen (.tableLit (some id2) cols rs2)) =
          some (σ2, a2, .step (.lit (.num (mkExact (Int.ofNat rs1.length) 1)))) := by
        rw [hlen]; simp [dynStepFn, isDynVal, hvr2]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableLen (.tableLit (some id1) cols rs1)) =
          some (σ1, a1, .step (.lit (.num (mkExact (Int.ofNat rs1.length) 1)))) := by
        simp [dynStepFn, isDynVal, hvr1]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨_, rfl, rfl⟩))

def tableColCountCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.tableColCount
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tableColCount {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {tblTy0 : Ty} {s : Schema} {t1 t2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .num wj u1 u2)
      (.tableColCount t1) (.tableColCount t2) := by
  refine exprRelWith_bind (tableColCountCtx Δ) (tableColCountCtx Δ) ht ?_
  intro j _ w1 vt1 vt2 _ hvt1 hvt2 htRel0
  dsimp only [tableColCountCtx]
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w1 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at htbl
    rw [rawInterp_table] at htbl
    rcases htbl with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, _, _, _, _, _⟩
    have hvr1 : isDynValRows rs1 = true := hvt1
    have hvr2 : isDynValRows rs2 = true := hvt2
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      intro σ1 σ2 a1 a2 hsat ha1 ha2
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableColCount (.tableLit (some id2) cols rs2)) =
          some (σ2, a2, .step (.lit (.num (mkExact (Int.ofNat cols.length) 1)))) := by
        simp [dynStepFn, isDynVal, hvr2]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableColCount (.tableLit (some id1) cols rs1)) =
          some (σ1, a1, .step (.lit (.num (mkExact (Int.ofNat cols.length) 1)))) := by
        simp [dynStepFn, isDynVal, hvr1]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
        (WExtKeepDefs.refl j' (trunc1 w1)) hsat.trunc1
        (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        (exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_num]; exact ⟨_, rfl, rfl⟩))

theorem exprRel_tableColNameN {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 idxTy : Ty} {s : Schema} {t1 t2 i1 i2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hi : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel i1 i2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] .str wj u1 u2)
      (.tableColNameN t1 i1) (.tableColNameN t2 i2) := by
  refine exprRel_bind2 DynExpr.tableColNameN DynExpr.tableColNameN
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy) ht hi ?_
  intro j hjk w2 vt1 vt2 vi1 vi2 _ hvt1 hvt2 _ _ htRel0 hiRel
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w2 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w2 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hiRel
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases s with
  | mk es tl ord =>
    dsimp only [interpSlice, interpFam] at htbl
    rw [rawInterp_table] at htbl
    rcases htbl with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, _, _, _, _, _⟩
    have hvr1 : isDynValRows rs1 = true := hvt1
    have hvr2 : isDynValRows rs2 = true := hvt2
    cases j with
    | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
    | succ j' =>
      intro σ1 σ2 a1 a2 hsat ha1 ha2
      cases hev : evalTableColNameN cols nv with
      | error err =>
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableColNameN (.tableLit (some id2) cols rs2) (.lit (.num nv))) =
            some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev]
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableColNameN (.tableLit (some id1) cols rs1) (.lit (.num nv))) =
            some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | ok c =>
        have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableColNameN (.tableLit (some id2) cols rs2) (.lit (.num nv))) =
            some (σ2, a2, .step (.lit (.str c))) := by simp [dynStepFn, isDynVal, hvr2, hev]
        have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableColNameN (.tableLit (some id1) cols rs1) (.lit (.num nv))) =
            some (σ1, a1, .step (.lit (.str c))) := by simp [dynStepFn, isDynVal, hvr1, hev]
        exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
          (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
          (exprRelWith_val rfl rfl (by dsimp [interpSlice, interpFam]; rw [rawInterp_str]; exact ⟨c, rfl, rfl⟩))

theorem exprRel_tableRowN {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 idxTy : Ty} {s : Schema} {t1 t2 i1 i2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfIdx : WfSubTy Δ ΓK ΓR idxTy = true)
    (hsubNum : strictSubCheck subCheckFuel idxTy .num = true)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hi : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] idxTy).rel i1 i2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.row (s.withOrdered false)) wj u1 u2)
      (.tableRowN t1 i1) (.tableRowN t2 i2) := by
  refine exprRel_bind2 DynExpr.tableRowN DynExpr.tableRowN
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] idxTy) ht hi ?_
  intro j hjk w2 vt1 vt2 vi1 vi2 _ hvt1 hvt2 _ _ htRel0 hiRel
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w2 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w2 vi1 vi2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfIdx rfl hsubNum henv
      (fun F hF => (hT F hF).mono_le hjk) (fun rs hrs => (hR_env rs hrs).mono_le hjk) hiRel
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    cases s with
    | mk es tl ord =>
      dsimp only [interpSlice, interpFam] at htbl0
      rw [rawInterp_table] at htbl0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlenR, _, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      cases hchk : checkExactIndex nv rs1.length with
      | error err =>
        have hchk2 : checkExactIndex nv rs2.length = .error err := hlenR ▸ hchk
        have hev1 : evalDynTableRowN cols rs1 nv = .error err := by simp [evalDynTableRowN, hchk]
        have hev2 : evalDynTableRowN cols rs2 nv = .error err := by simp [evalDynTableRowN, hchk2]
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableRowN (.tableLit (some id2) cols rs2) (.lit (.num nv))) =
            some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableRowN (.tableLit (some id1) cols rs1) (.lit (.num nv))) =
            some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | ok rIdx =>
        have hchk2 : checkExactIndex nv rs2.length = .ok rIdx := hlenR ▸ hchk
        have hr1 : rIdx < rs1.length := checkExactIndex_lt hchk
        have hr2 : rIdx < rs2.length := hlenR ▸ hr1
        have hev1 : evalDynTableRowN cols rs1 nv = .ok (cols.zip (rs1[rIdx]'hr1)) := by
          simp [evalDynTableRowN, hchk, List.getElem?_eq_getElem hr1]
        have hev2 : evalDynTableRowN cols rs2 nv = .ok (cols.zip (rs2[rIdx]'hr2)) := by
          simp [evalDynTableRowN, hchk2, List.getElem?_eq_getElem hr2]
        obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
          stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w'
            (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
          (interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).mono hkeep'.1
            ((interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).anti htbl)
        dsimp only [interpSlice, interpFam] at htbl'
        rw [rawInterp_table] at htbl'
        rcases htbl' with ⟨_, _, _, cols', rs1', rs2', hv1, hv2, hdist, _, htopC, _, hexp, htail⟩
        injection hv1 with _ hcols1 hrs1
        injection hv2 with _ _ hrs2
        subst hcols1; subst hrs1; subst hrs2
        obtain ⟨hl1, hl2, htopRow⟩ := htopC rIdx hr1 hr2
        let vfs1 := cols.zip (rs1[rIdx]'hr1)
        let vfs2 := cols.zip (rs2[rIdx]'hr2)
        have hfst1 : vfs1.map Prod.fst = cols := zip_map_fst_eq cols _ hl1.symm
        have hfst2 : vfs2.map Prod.fst = cols := zip_map_fst_eq cols _ hl2.symm
        have hvfs1Len : vfs1.length = cols.length := by simp [vfs1, hl1]
        have hvfs2Len : vfs2.length = cols.length := by simp [vfs2, hl2]
        have hlk1At : ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            lookupDynFieldExpr vfs1 cols[cIdx] = some ((rs1[rIdx]'hr1)[cIdx]'(hl1 ▸ hc)) := by
          intro cIdx hc
          have hi : cIdx < vfs1.length := hvfs1Len.symm ▸ hc
          have h0 := lookupDynFieldExpr_of_distinct_getElem hi (hfst1.symm ▸ hdist)
          have hfstI : (vfs1[cIdx]'hi).1 = cols[cIdx] := by simp [vfs1, List.getElem_zip]
          have hsndI : (vfs1[cIdx]'hi).2 = (rs1[rIdx]'hr1)[cIdx]'(hl1 ▸ hc) := by simp [vfs1, List.getElem_zip]
          rwa [hfstI, hsndI] at h0
        have hlk2At : ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            lookupDynFieldExpr vfs2 cols[cIdx] = some ((rs2[rIdx]'hr2)[cIdx]'(hl2 ▸ hc)) := by
          intro cIdx hc
          have hi : cIdx < vfs2.length := hvfs2Len.symm ▸ hc
          have h0 := lookupDynFieldExpr_of_distinct_getElem hi (hfst2.symm ▸ hdist)
          have hfstI : (vfs2[cIdx]'hi).1 = cols[cIdx] := by simp [vfs2, List.getElem_zip]
          have hsndI : (vfs2[cIdx]'hi).2 = (rs2[rIdx]'hr2)[cIdx]'(hl2 ▸ hc) := by simp [vfs2, List.getElem_zip]
          rwa [hfstI, hsndI] at h0
        have hlk1Inv : ∀ {col : PString} {fv1 : DynExpr},
            lookupDynFieldExpr vfs1 col = some fv1 →
            ∃ (cIdx : Nat) (hc : cIdx < cols.length),
              cols[cIdx] = col ∧ fv1 = (rs1[rIdx]'hr1)[cIdx]'(hl1 ▸ hc) := by
          intro col fv1 hlk
          obtain ⟨cIdx, hi, hkEq, hvEq⟩ := lookupDynFieldExpr_some_idx hlk
          have hc : cIdx < cols.length := hvfs1Len ▸ hi
          refine ⟨cIdx, hc, ?_, ?_⟩
          · simpa [vfs1, List.getElem_zip] using hkEq
          · simpa [vfs1, List.getElem_zip] using hvEq.symm
        have hshFields : ValShapeSimFields (wBase w').allocBij (wBase w').locBij vfs1 vfs2 :=
          valShapeSimFields_of_getElem (hfst1.trans hfst2.symm) (fun i h1 h2 => by
            have hc1 : i < rs1[rIdx].length := by omega
            have hc2 : i < rs2[rIdx].length := by omega
            have hs1 : (vfs1[i]'h1).2 = (rs1[rIdx]'hr1)[i]'hc1 := by simp [vfs1, List.getElem_zip]
            have hs2 : (vfs2[i]'h2).2 = (rs2[rIdx]'hr2)[i]'hc2 := by simp [vfs2, List.getElem_zip]
            rw [hs1, hs2]
            exact (topFam Δ R).shape (htopRow i hc1 hc2))
        have hshOut : ValShapeSim (wBase w').allocBij (wBase w').locBij
            (.rowLit (some a1) vfs1) (.rowLit (some a2) vfs2) :=
          .rowLit hidRel hshFields
        have hRowOut : interpSlice Δ R j' ρT ρK ρR γ1 [] (.row (.mk es tl false)) w'
            (.rowLit (some a1) vfs1) (.rowLit (some a2) vfs2) := by
          dsimp only [interpSlice, interpFam]
          rw [rawInterp_row]
          refine ⟨hshOut, a1, a2, vfs1, vfs2, rfl, rfl, hfst1.symm ▸ hdist, hfst1.trans hfst2.symm,
            ?_, ?_, ?_⟩
          · intro i h1 h2
            have hc1 : i < rs1[rIdx].length := by omega
            have hc2 : i < rs2[rIdx].length := by omega
            have hs1 : (vfs1[i]'h1).2 = (rs1[rIdx]'hr1)[i]'hc1 := by simp [vfs1, List.getElem_zip]
            have hs2 : (vfs2[i]'h2).2 = (rs2[rIdx]'hr2)[i]'hc2 := by simp [vfs2, List.getElem_zip]
            rw [hs1, hs2]
            exact htopRow i hc1 hc2
          · intro col ft hsyn
            obtain ⟨cIdx, hc, hce, hcells⟩ := hexp col ft hsyn
            refine ⟨_, _, hce ▸ hlk1At cIdx hc, hce ▸ hlk2At cIdx hc,
              hcells rIdx hr1 hr2 (hl1 ▸ hc) (hl2 ▸ hc)⟩
          · cases tl with
            | closed =>
              intro col fv1 hlk1
              obtain ⟨cIdx, hc, rfl, _⟩ := hlk1Inv hlk1
              exact htail cIdx hc
            | slush ut =>
              intro col fv1 fv2 hnone hlk1 hlk2
              obtain ⟨cIdx, hc, rfl, rfl⟩ := hlk1Inv hlk1
              have h2Eq := (hlk2At cIdx hc).symm.trans hlk2
              injection h2Eq with hfv2Eq
              subst hfv2Eq
              exact htail cIdx hc hnone rIdx hr1 hr2 (hl1 ▸ hc) (hl2 ▸ hc)
            | rvar r =>
              dsimp only at htail ⊢
              cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
              | none =>
                rw [hmapR] at htail; dsimp only at htail
                intro col fv1 hlk1
                obtain ⟨cIdx, hc, rfl, _⟩ := hlk1Inv hlk1
                exact htail cIdx hc
              | some rsRaw =>
                rw [hmapR] at htail; dsimp only at htail
                refine ⟨fun col rf hnone hrf => ?_, ?_⟩
                · obtain ⟨cIdx, hc, hce, hcells⟩ := htail.1 col rf hnone hrf
                  exact ⟨_, _, hce ▸ hlk1At cIdx hc, hce ▸ hlk2At cIdx hc,
                    hcells rIdx hr1 hr2 (hl1 ▸ hc) (hl2 ▸ hc)⟩
                · have htail2 := htail.2
                  cases hrt : rsRaw.tail with
                  | closed =>
                    rw [hrt] at htail2; dsimp only at htail2
                    intro col fv1 hlk1
                    obtain ⟨cIdx, hc, rfl, _⟩ := hlk1Inv hlk1
                    exact htail2 cIdx hc
                  | slush rSlush =>
                    rw [hrt] at htail2; dsimp only at htail2
                    intro col fv1 fv2 hnone hrawNone hlk1 hlk2
                    obtain ⟨cIdx, hc, rfl, rfl⟩ := hlk1Inv hlk1
                    have h2Eq := (hlk2At cIdx hc).symm.trans hlk2
                    injection h2Eq with hfv2Eq
                    subst hfv2Eq
                    exact htail2 cIdx hc hnone hrawNone rIdx hr1 hr2 (hl1 ▸ hc) (hl2 ▸ hc)
        have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableRowN (.tableLit (some id2) cols rs2) (.lit (.num nv))) =
            some (σ2, a2 + 1, .step (.rowLit (some a2) vfs2)) := by
          simp [dynStepFn, isDynVal, hvr2, hev2, vfs2]
        have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableRowN (.tableLit (some id1) cols rs1) (.lit (.num nv))) =
            some (σ1, a1 + 1, .step (.rowLit (some a1) vfs1)) := by
          simp [dynStepFn, isDynVal, hvr1, hev1, vfs1]
        exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
          (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hRowOut)

theorem exprRel_tableCell {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 rowIdxTy colTy outTy : Ty} {s : Schema}
    {t1 t2 ri1 ri2 c1 c2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfSch : WfSubSchema Δ ΓK ΓR s = true)
    (hwfRowIdx : WfSubTy Δ ΓK ΓR rowIdxTy = true)
    (hwfCol : WfSubTy Δ ΓK ΓR colTy = true)
    (hsubNum : strictSubCheck subCheckFuel rowIdxTy .num = true)
    (hspec :
      (∃ ck, colTy = .singStr ck ∧ lookupColKey s.entries ck = some outTy) ∨
      (slushApartTy ΓK ΓR colTy s = some outTy) ∨
      (∃ u, s.tail = .slush u ∧ strictSubCheck subCheckFuel colTy .str = true ∧
        outTy = schemaSlushRetTy s u))
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hri : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] rowIdxTy).rel ri1 ri2)
    (hc : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colTy).rel c1 c2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] outTy wj u1 u2)
      (.tableCell t1 ri1 c1) (.tableCell t2 ri2 c2) := by
  refine exprRel_bind3 DynExpr.tableCell DynExpr.tableCell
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
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] rowIdxTy)
    (interpFam Δ R ρT ρK ρR γ1 [] colTy) ht hri hc ?_
  intro j hjk w3 vt1 vt2 vri1 vri2 vc1 vc2 _ hvt1 hvt2 _ _ _ _ htRel0 hriRel hcRel
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w3 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w3 vri1 vri2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfRowIdx rfl hsubNum henv hTj hRj hriRel
  dsimp only [interpSlice, interpFam] at hnum
  rw [rawInterp_num] at hnum
  rcases hnum with ⟨nv, rfl, rfl⟩
  have hcolStr : ∃ colS, vc1 = .lit (.str colS) ∧ vc2 = .lit (.str colS) ∧
      (∀ (id1 id2 : Nat) (cols : List PString) (rs1 rs2 : List (List DynExpr)),
        vt1 = .tableLit (some id1) cols rs1 →
        vt2 = .tableLit (some id2) cols rs2 →
        ∀ (rIdx cIdx : Nat) (hcIdx : cIdx < cols.length)
          (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
          (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
          cols[cIdx] = colS →
          interpSlice Δ R j ρT ρK ρR γ1 [] outTy w3 rs1[rIdx][cIdx] rs2[rIdx][cIdx]) := by
    cases s with
    | mk es tl ord =>
      have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
        simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch; exact hwfSch.1.1.1.1.1
      rcases hspec with ⟨ck, rfl, hlkCk⟩ | hslAp | ⟨u, htlEq, hsubStr, rfl⟩
      · dsimp only [interpFam] at hcRel
        rw [rawInterp_singStr] at hcRel
        rcases hcRel with ⟨rfl, rfl⟩
        refine ⟨evalColKey ρK ck, rfl, rfl, fun id1 id2 cols rs1 rs2 hv1 hv2 rIdx cIdx hcIdx hr1 hr2 hc1 hc2 hcolEq => ?_⟩
        subst hv1; subst hv2
        have hsyn := henv.lookupColKey_to_syntax hpw hlkCk
        dsimp only [interpSlice, interpFam] at htbl ⊢
        rw [rawInterp_table] at htbl
        rcases htbl with ⟨_, _, _, cols', rs1', rs2', he1, he2, hdist, _, _, _, hexp, _⟩
        injection he1 with _ hcols1 hrs1; injection he2 with _ _ hrs2
        subst hcols1; subst hrs1; subst hrs2
        obtain ⟨cIdx1, hc1', hce1, hcells⟩ := hexp (evalColKey ρK ck) outTy hsyn
        have hIdxEq : cIdx1 = cIdx := distinctStrings_idx_unique hc1' hcIdx hdist (hce1.trans hcolEq.symm)
        subst hIdxEq
        exact hcells rIdx hr1 hr2 hc1 hc2
      · obtain ⟨ck, rfl, htlSl, hapCk⟩ := slushApartTy_some hslAp
        dsimp only [Schema.tail, Schema.entries] at htlSl hapCk
        subst htlSl
        dsimp only [interpFam] at hcRel
        rw [rawInterp_singStr] at hcRel
        rcases hcRel with ⟨rfl, rfl⟩
        refine ⟨evalColKey ρK ck, rfl, rfl, fun id1 id2 cols rs1 rs2 hv1 hv2 rIdx cIdx hcIdx hr1 hr2 hc1 hc2 hcolEq => ?_⟩
        subst hv1; subst hv2
        have hsynNone := henv.keyApartFromSchema_none hapCk
        dsimp only [interpSlice, interpFam] at htbl ⊢
        rw [rawInterp_table] at htbl
        rcases htbl with ⟨_, _, _, cols', rs1', rs2', he1, he2, _, _, _, _, _, htail⟩
        injection he1 with _ hcols1 hrs1; injection he2 with _ _ hrs2
        subst hcols1; subst hrs1; subst hrs2
        exact htail cIdx hcIdx (hcolEq ▸ hsynNone) rIdx hr1 hr2 hc1 hc2
      · dsimp only [Schema.tail] at htlEq
        subst htlEq
        have hstr : interpSlice Δ R j ρT ρK ρR γ1 [] .str w3 vc1 vc2 :=
          strictSubCheck_semSub hwfΔ hwfK hwfCol rfl hsubStr henv hTj hRj hcRel
        dsimp only [interpSlice, interpFam] at hstr
        rw [rawInterp_str] at hstr
        rcases hstr with ⟨colS, rfl, rfl⟩
        refine ⟨colS, rfl, rfl, fun id1 id2 cols rs1 rs2 hv1 hv2 rIdx cIdx hcIdx hr1 hr2 hc1 hc2 _ => ?_⟩
        subst hv1; subst hv2
        exact table_cell_schemaSlushRetTy hwfΔ hwfK hwfSch henv hTj hRj htbl hcIdx hr1 hr2 hc1 hc2
  rcases hcolStr with ⟨colS, rfl, rfl, hcellTy⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    cases s with
    | mk es tl ord =>
      dsimp only [interpSlice, interpFam] at htbl0
      rw [rawInterp_table] at htbl0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlenR, htopC, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      cases hchk : checkExactIndex nv rs1.length with
      | error err =>
        have hchk2 : checkExactIndex nv rs2.length = .error err := hlenR ▸ hchk
        have hev1 : evalDynTableCell cols rs1 nv colS = .error err := by simp [evalDynTableCell, hchk]
        have hev2 : evalDynTableCell cols rs2 nv colS = .error err := by simp [evalDynTableCell, hchk2]
        have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
            (.tableCell (.tableLit (some id2) cols rs2) (.lit (.num nv)) (.lit (.str colS))) =
            some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
        have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
            (.tableCell (.tableLit (some id1) cols rs1) (.lit (.num nv)) (.lit (.str colS))) =
            some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | ok rIdx =>
        have hchk2 : checkExactIndex nv rs2.length = .ok rIdx := hlenR ▸ hchk
        have hr1 : rIdx < rs1.length := checkExactIndex_lt hchk
        have hr2 : rIdx < rs2.length := hlenR ▸ hr1
        cases hf : findColIdx cols colS with
        | none =>
          have hev1 : evalDynTableCell cols rs1 nv colS = .error .columnNotFound := by
            simp [evalDynTableCell, hchk, List.getElem?_eq_getElem hr1, hf]
          have hev2 : evalDynTableCell cols rs2 nv colS = .error .columnNotFound := by
            simp [evalDynTableCell, hchk2, List.getElem?_eq_getElem hr2, hf]
          have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
              (.tableCell (.tableLit (some id2) cols rs2) (.lit (.num nv)) (.lit (.str colS))) =
              some (σ2, a2, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
          have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
              (.tableCell (.tableLit (some id1) cols rs1) (.lit (.num nv)) (.lit (.str colS))) =
              some (σ1, a1, .err .columnNotFound none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        | some cIdx =>
          obtain ⟨hcIdx, hcolEq⟩ := findColIdx_some_spec hf
          obtain ⟨hl1, hl2, _⟩ := htopC rIdx hr1 hr2
          have hc1 : cIdx < rs1[rIdx].length := hl1 ▸ hcIdx
          have hc2 : cIdx < rs2[rIdx].length := hl2 ▸ hcIdx
          have hev1 : evalDynTableCell cols rs1 nv colS = .ok ((rs1[rIdx]'hr1)[cIdx]'hc1) := by
            simp [evalDynTableCell, hchk, List.getElem?_eq_getElem hr1, hf, List.getElem?_eq_getElem hc1]
          have hev2 : evalDynTableCell cols rs2 nv colS = .ok ((rs2[rIdx]'hr2)[cIdx]'hc2) := by
            simp [evalDynTableCell, hchk2, List.getElem?_eq_getElem hr2, hf, List.getElem?_eq_getElem hc2]
          have hOut := (interpFam Δ R ρT ρK ρR γ1 [] outTy).anti
            (hcellTy id1 id2 cols rs1 rs2 rfl rfl rIdx cIdx hcIdx hr1 hr2 hc1 hc2 hcolEq)
          have hSh := (interpFam Δ R ρT ρK ρR γ1 [] outTy).shape hOut
          have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
              (.tableCell (.tableLit (some id2) cols rs2) (.lit (.num nv)) (.lit (.str colS))) =
              some (σ2, a2, .step ((rs2[rIdx]'hr2)[cIdx]'hc2)) := by
            simp [dynStepFn, isDynVal, hvr2, hev2]
          have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
              (.tableCell (.tableLit (some id1) cols rs1) (.lit (.num nv)) (.lit (.str colS))) =
              some (σ1, a1, .step ((rs1[rIdx]'hr1)[cIdx]'hc1)) := by
            simp [dynStepFn, isDynVal, hvr1, hev1]
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val hSh.isDynVal_left hSh.isDynVal_right hOut)

theorem exprRel_tableCellIndex {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 rowIdxTy colIdxTy : Ty} {s : Schema}
    {t1 t2 ri1 ri2 ci1 ci2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfSch : WfSubSchema Δ ΓK ΓR s = true)
    (hwfRowIdx : WfSubTy Δ ΓK ΓR rowIdxTy = true)
    (hwfColIdx : WfSubTy Δ ΓK ΓR colIdxTy = true)
    (hsubRow : strictSubCheck subCheckFuel rowIdxTy .num = true)
    (hsubCol : strictSubCheck subCheckFuel colIdxTy .num = true)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hri : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] rowIdxTy).rel ri1 ri2)
    (hci : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] colIdxTy).rel ci1 ci2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (schemaAllColsTy s) wj u1 u2)
      (.tableCellIndex t1 ri1 ci1) (.tableCellIndex t2 ri2 ci2) := by
  refine exprRel_bind3 DynExpr.tableCellIndex DynExpr.tableCellIndex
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
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] rowIdxTy)
    (interpFam Δ R ρT ρK ρR γ1 [] colIdxTy) ht hri hci ?_
  intro j hjk w3 vt1 vt2 vri1 vri2 vci1 vci2 _ hvt1 hvt2 _ _ _ _ htRel0 hriRel hciRel
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w3 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hrnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w3 vri1 vri2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfRowIdx rfl hsubRow henv hTj hRj hriRel
  have hcnum : interpSlice Δ R j ρT ρK ρR γ1 [] .num w3 vci1 vci2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfColIdx rfl hsubCol henv hTj hRj hciRel
  dsimp only [interpSlice, interpFam] at hrnum hcnum
  rw [rawInterp_num] at hrnum; rw [rawInterp_num] at hcnum
  rcases hrnum with ⟨rnv, rfl, rfl⟩
  rcases hcnum with ⟨cnv, rfl, rfl⟩
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    cases hsEq : s with
    | mk es tl ord =>
      rw [hsEq] at htbl0
      dsimp only [interpSlice, interpFam] at htbl0
      rw [rawInterp_table] at htbl0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, hlenR, htopC, _, _, _⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      cases hchkR : checkExactIndex rnv rs1.length with
      | error err =>
        have hchkR2 : checkExactIndex rnv rs2.length = .error err := hlenR ▸ hchkR
        have hev1 : evalDynTableCellIndex cols rs1 rnv cnv = .error err := by simp [evalDynTableCellIndex, hchkR]
        have hev2 : evalDynTableCellIndex cols rs2 rnv cnv = .error err := by simp [evalDynTableCellIndex, hchkR2]
        have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
            (.tableCellIndex (.tableLit (some id2) cols rs2) (.lit (.num rnv)) (.lit (.num cnv))) =
            some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
        have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
            (.tableCellIndex (.tableLit (some id1) cols rs1) (.lit (.num rnv)) (.lit (.num cnv))) =
            some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
      | ok rIdx =>
        have hchkR2 : checkExactIndex rnv rs2.length = .ok rIdx := hlenR ▸ hchkR
        have hr1 : rIdx < rs1.length := checkExactIndex_lt hchkR
        have hr2 : rIdx < rs2.length := hlenR ▸ hr1
        cases hchkC : checkExactIndex cnv cols.length with
        | error err =>
          have hev1 : evalDynTableCellIndex cols rs1 rnv cnv = .error err := by
            simp [evalDynTableCellIndex, hchkR, hchkC]
          have hev2 : evalDynTableCellIndex cols rs2 rnv cnv = .error err := by
            simp [evalDynTableCellIndex, hchkR2, hchkC]
          have herr2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
              (.tableCellIndex (.tableLit (some id2) cols rs2) (.lit (.num rnv)) (.lit (.num cnv))) =
              some (σ2, a2, .err err none) := by simp [dynStepFn, isDynVal, hvr2, hev2]
          have herr1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
              (.tableCellIndex (.tableLit (some id1) cols rs1) (.lit (.num rnv)) (.lit (.num cnv))) =
              some (σ1, a1, .err err none) := by simp [dynStepFn, isDynVal, hvr1, hev1]
          exact stepSimWith_err_pair rfl rfl herr2 herr1
            (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial
        | ok cIdx =>
          have hcIdx : cIdx < cols.length := checkExactIndex_lt hchkC
          obtain ⟨hl1, hl2, _⟩ := htopC rIdx hr1 hr2
          have hc1 : cIdx < rs1[rIdx].length := hl1 ▸ hcIdx
          have hc2 : cIdx < rs2[rIdx].length := hl2 ▸ hcIdx
          have hev1 : evalDynTableCellIndex cols rs1 rnv cnv = .ok ((rs1[rIdx]'hr1)[cIdx]'hc1) := by
            simp [evalDynTableCellIndex, hchkR, hchkC, List.getElem?_eq_getElem hr1, List.getElem?_eq_getElem hc1]
          have hev2 : evalDynTableCellIndex cols rs2 rnv cnv = .ok ((rs2[rIdx]'hr2)[cIdx]'hc2) := by
            simp [evalDynTableCellIndex, hchkR2, hchkC, List.getElem?_eq_getElem hr2, List.getElem?_eq_getElem hc2]
          have hCell := table_cell_schemaAllColsTy hwfΔ hwfK hwfSch henv hTj hRj htbl hcIdx hr1 hr2 hc1 hc2
          have hOut := (interpFam Δ R ρT ρK ρR γ1 [] (schemaAllColsTy s)).anti hCell
          have hSh := (interpFam Δ R ρT ρK ρR γ1 [] (schemaAllColsTy s)).shape hOut
          have hst2 : dynStepFn Δ (wBase w3).defs2 σ2 a2
              (.tableCellIndex (.tableLit (some id2) cols rs2) (.lit (.num rnv)) (.lit (.num cnv))) =
              some (σ2, a2, .step ((rs2[rIdx]'hr2)[cIdx]'hc2)) := by
            simp [dynStepFn, isDynVal, hvr2, hev2]
          have hst1 : dynStepFn Δ (wBase w3).defs1 σ1 a1
              (.tableCellIndex (.tableLit (some id1) cols rs1) (.lit (.num rnv)) (.lit (.num cnv))) =
              some (σ1, a1, .step ((rs1[rIdx]'hr1)[cIdx]'hc1)) := by
            simp [dynStepFn, isDynVal, hvr1, hev1]
          rw [← hsEq]
          exact stepSimWith_step_pair rfl hst2 (.single rfl hst1)
            (WExtKeepDefs.refl j' (trunc1 w3)) hsat.trunc1
            (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
            (exprRelWith_val hSh.isDynVal_left hSh.isDynVal_right hOut)

def tableRowTblCtx (Δ : Adts) (args : List DynExpr) : DynEvalCtx Δ where
  K := fun t => .tableRow t args
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

def tableRowArgsCtx (Δ : Adts) (vt : DynExpr) (hvt : isDynVal vt = true) : ArgListCtx Δ where
  K := DynExpr.tableRow vt
  nonVal := fun _ => rfl
  mapStep := fun _ _ hs => by simp [dynStepFn, hvt, hs]
  mapErr := fun _ _ hs => by simp [dynStepFn, hvt, hs]

theorem exprRel_tableRow {Δ : Adts} {R : Refines}
    {ΓK ΓR : List (List ColKey)}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    {tblTy0 : Ty} {es : List (ColKey × Ty)} {t1 t2 : DynExpr} {args1 args2 : List DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table (.mk es .closed true))
    (hwfSch : WfSubSchema Δ ΓK ΓR (.mk es .closed true) = true)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hlen1 : args1.length = es.length)
    (hlen2 : args2.length = es.length)
    (hargs : ∀ (i : Nat) (he : i < es.length) (h1 : i < args1.length) (h2 : i < args2.length)
      (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] es[i].2).rel args1[i] args2[i]) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.row (.mk es .closed false)) wj u1 u2)
      (.tableRow t1 args1) (.tableRow t2 args2) := by
  refine exprRelWith_bind (tableRowTblCtx Δ args1) (tableRowTblCtx Δ args2) ht ?_
  intro j hjk w1 vt1 vt2 hkeep1 hvt1 hvt2 htRel0
  dsimp only [tableRowTblCtx]
  let Rs : List SemTypeFam := (es.map Prod.snd).map (interpFam Δ R ρT ρK ρR γ1 [])
  have hRsLen : Rs.length = es.length := by simp [Rs]
  refine exprRel_argList (tableRowArgsCtx Δ vt1 hvt1) (tableRowArgsCtx Δ vt2 hvt2) Rs
    (hlen1.trans hRsLen.symm) (hlen2.trans hRsLen.symm)
    (fun i hi h1 h2 m hmj w2 hkeep2 => by
      have he : i < es.length := hRsLen ▸ hi
      have hRsEq : Rs[i]'hi = interpFam Δ R ρT ρK ρR γ1 [] es[i].2 := by simp [Rs]
      rw [hRsEq]
      have hkeepTot : WExtKeepDefs m (truncLe (Nat.le_trans hmj hjk) w) w2 := by
        rw [← truncLe_trans hmj hjk w]
        exact (truncLe_mono_keepDefs hmj hkeep1).trans hkeep2
      exact hargs i he h1 h2 m (Nat.le_trans hmj hjk) w2 hkeepTot) ?_
  intro m hmj w2 vs1 vs2 hkeep2 hvs1Len hvs2Len hvs1Val hvs2Val hvsRel
  dsimp only [tableRowArgsCtx]
  have htbl0 : interpSlice Δ R j ρT ρK ρR γ1 [] (.table (.mk es .closed true)) w1 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have htbl : interpSlice Δ R m ρT ρK ρR γ1 [] (.table (.mk es .closed true)) w2 vt1 vt2 :=
    (interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es .closed true))).mono hkeep2.1
      ((interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es .closed true))).antiLe hmj htbl0)
  cases m with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ m' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    dsimp only [interpSlice, interpFam] at htbl
    rw [rawInterp_table] at htbl
    rcases htbl with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, hdist, _, _, hord, _, _⟩
    have hvr1 : isDynValRows rs1 = true := hvt1
    have hvr2 : isDynValRows rs2 = true := hvt2
    obtain ⟨_, hcolsEq, _⟩ := hord rfl
    have hcolsLen : cols.length = es.length := by simp [hcolsEq]
    have hv1L : vs1.length = cols.length := by rw [hvs1Len, hRsLen, hcolsLen]
    have hv2L : vs2.length = cols.length := by rw [hvs2Len, hRsLen, hcolsLen]
    have hall1 := dynStepArgList_allVals (Δ := Δ) (D := (wBase w2).defs1) (σ := σ1) (a := a1) hvs1Val
    have hall2 := dynStepArgList_allVals (Δ := Δ) (D := (wBase w2).defs2) (σ := σ2) (a := a2) hvs2Val
    have hev1 : evalDynTableRow cols vs1 = .ok (cols.zip vs1) := by simp [evalDynTableRow, hv1L]
    have hev2 : evalDynTableRow cols vs2 = .ok (cols.zip vs2) := by simp [evalDynTableRow, hv2L]
    obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have hTm' : ∀ F ∈ ρT, BoundedByTopUpTo Δ R m' F :=
      fun F hF => (hT F hF).mono_le (Nat.le_trans (Nat.le_succ m') (Nat.le_trans hmj hjk))
    have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
      simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch; exact hwfSch.1.1.1.1.1
    have hnmEs : noSurfaceMethKeyFields es = true := by
      simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch; exact hwfSch.1.1.1.1.2
    have hArgTy : ∀ (i : Nat) (he : i < es.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
        interpSlice Δ R m' ρT ρK ρR γ1 [] es[i].2 w' vs1[i] vs2[i] := by
      intro i he h1 h2
      have hiRs : i < Rs.length := hRsLen.symm ▸ he
      have h0 := hvsRel i hiRs h1 h2
      have hRsEq : Rs[i]'hiRs = interpFam Δ R ρT ρK ρR γ1 [] es[i].2 := by simp [Rs]
      rw [hRsEq] at h0
      exact (interpFam Δ R ρT ρK ρR γ1 [] es[i].2).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] es[i].2).anti h0)
    let vfs1 := cols.zip vs1
    let vfs2 := cols.zip vs2
    have hfst1 : vfs1.map Prod.fst = cols := zip_map_fst_eq cols vs1 hv1L.symm
    have hfst2 : vfs2.map Prod.fst = cols := zip_map_fst_eq cols vs2 hv2L.symm
    have hvfs1Len : vfs1.length = cols.length := by simp [vfs1, hv1L]
    have hvfs2Len : vfs2.length = cols.length := by simp [vfs2, hv2L]
    have hshFields : ValShapeSimFields (wBase w').allocBij (wBase w').locBij vfs1 vfs2 :=
      valShapeSimFields_of_getElem (hfst1.trans hfst2.symm) (fun i h1 h2 => by
        have he : i < es.length := by omega
        have hi1 : i < vs1.length := by omega
        have hi2 : i < vs2.length := by omega
        have hs1 : (vfs1[i]'h1).2 = vs1[i]'hi1 := by simp [vfs1, List.getElem_zip]
        have hs2 : (vfs2[i]'h2).2 = vs2[i]'hi2 := by simp [vfs2, List.getElem_zip]
        rw [hs1, hs2]
        exact (interpFam Δ R ρT ρK ρR γ1 [] es[i].2).shape (hArgTy i he hi1 hi2))
    have hshOut : ValShapeSim (wBase w').allocBij (wBase w').locBij
        (.rowLit (some a1) vfs1) (.rowLit (some a2) vfs2) :=
      .rowLit hidRel hshFields
    have hOut : interpSlice Δ R m' ρT ρK ρR γ1 [] (.row (.mk es .closed false)) w'
        (.rowLit (some a1) vfs1) (.rowLit (some a2) vfs2) := by
      dsimp only [interpSlice, interpFam]
      rw [rawInterp_row]
      refine ⟨hshOut, a1, a2, vfs1, vfs2, rfl, rfl, hfst1.symm ▸ hdist, hfst1.trans hfst2.symm,
        ?_, ?_, ?_⟩
      · intro i h1 h2
        have he : i < es.length := by omega
        have hi1 : i < vs1.length := by omega
        have hi2 : i < vs2.length := by omega
        have hs1 : (vfs1[i]'h1).2 = vs1[i]'hi1 := by simp [vfs1, List.getElem_zip]
        have hs2 : (vfs2[i]'h2).2 = vs2[i]'hi2 := by simp [vfs2, List.getElem_zip]
        rw [hs1, hs2]
        have hnmI := noSurfaceMeth_of_keyFields hnmEs es[i] (List.getElem_mem he)
        exact noSurfaceMeth_semTop hnmI hTm' (hArgTy i he hi1 hi2)
      · intro col ft hsyn
        obtain ⟨ck, hkEval, hlkCk⟩ := henv.lookupSyntax_to_colKey hpw hsyn
        obtain ⟨idx, hidxEs, hgetEs⟩ := List.getElem_of_mem (lookupColKey_mem hlkCk)
        have hcIdx : idx < cols.length := hcolsLen.symm ▸ hidxEs
        have hcolAt : cols[idx]'hcIdx = col := by
          rw [← hkEval]
          have : cols[idx]'hcIdx = evalColKey ρK es[idx].1 := by simp [hcolsEq]
          rw [this, hgetEs]
        have hftEq : es[idx].2 = ft := by rw [hgetEs]
        subst hftEq
        have hi1 : idx < vs1.length := hv1L.symm ▸ hcIdx
        have hi2 : idx < vs2.length := hv2L.symm ▸ hcIdx
        have hlk1 : lookupDynFieldExpr vfs1 col = some (vs1[idx]'hi1) := by
          rw [← hcolAt]
          have hvIdx : idx < vfs1.length := hvfs1Len.symm ▸ hcIdx
          have h0 := lookupDynFieldExpr_of_distinct_getElem hvIdx (hfst1.symm ▸ hdist)
          have hfI : (vfs1[idx]'hvIdx).1 = cols[idx]'hcIdx := by simp [vfs1, List.getElem_zip]
          have hsI : (vfs1[idx]'hvIdx).2 = vs1[idx]'hi1 := by simp [vfs1, List.getElem_zip]
          rwa [hfI, hsI] at h0
        have hlk2 : lookupDynFieldExpr vfs2 col = some (vs2[idx]'hi2) := by
          rw [← hcolAt]
          have hvIdx : idx < vfs2.length := hvfs2Len.symm ▸ hcIdx
          have h0 := lookupDynFieldExpr_of_distinct_getElem hvIdx (hfst2.symm ▸ hdist)
          have hfI : (vfs2[idx]'hvIdx).1 = cols[idx]'hcIdx := by simp [vfs2, List.getElem_zip]
          have hsI : (vfs2[idx]'hvIdx).2 = vs2[idx]'hi2 := by simp [vfs2, List.getElem_zip]
          rwa [hfI, hsI] at h0
        exact ⟨_, _, hlk1, hlk2, hArgTy idx hidxEs hi1 hi2⟩
      · intro col fv1 hlk1
        obtain ⟨idx, hidxV, hkEq, _⟩ := lookupDynFieldExpr_some_idx hlk1
        have heIdx : idx < es.length := by omega
        have hcIdx : idx < cols.length := hcolsLen.symm ▸ heIdx
        have hcolEq : col = evalColKey ρK es[idx].1 := by
          have hfI : (vfs1[idx]'hidxV).1 = cols[idx]'hcIdx := by simp [vfs1, List.getElem_zip]
          rw [← hkEq, hfI]
          simp [hcolsEq]
        rw [hcolEq, lookupKeyFieldSyntax_of_getElem_pairwise henv hpw idx heIdx]
        rfl
    have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2 (.tableRow (.tableLit (some id2) cols rs2) vs2) =
        some (σ2, a2 + 1, .step (.rowLit (some a2) vfs2)) := by
      simp [dynStepFn, isDynVal, hvr2, hall2, hev2, vfs2]
    have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1 (.tableRow (.tableLit (some id1) cols rs1) vs1) =
        some (σ1, a1 + 1, .step (.rowLit (some a1) vfs1)) := by
      simp [dynStepFn, isDynVal, hvr1, hall1, hev1, vfs1]
    exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
      (exprRelWith_val hshOut.isDynVal_left hshOut.isDynVal_right hOut)
  where
    dynStepArgList_allVals {Δ : Adts} {D : DynDefs} {σ : DynStore} {a : Nat} :
        ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → dynStepArgList Δ D σ a vs = .allVals
      | [], _ => rfl
      | v :: rest, h => by
        simp [dynStepArgList, h v List.mem_cons_self,
          dynStepArgList_allVals (fun u hu => h u (List.mem_cons_of_mem _ hu))]

def tableEmptyCtx (Δ : Adts) : DynEvalCtx Δ where
  K := DynExpr.tableEmpty
  nonVal := fun _ => rfl
  mapStep := fun hnv hs => by simp [dynStepFn, hnv, hs]
  mapErr := fun hnv hs => by simp [dynStepFn, hnv, hs]

theorem exprRel_tableEmpty {Δ : Adts} {R : Refines}
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    {tblTy0 : Ty} {s : Schema} {t1 t2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) wj u1 u2)
      (.tableEmpty t1) (.tableEmpty t2) := by
  refine exprRelWith_bind (tableEmptyCtx Δ) (tableEmptyCtx Δ) ht ?_
  intro j _ w1 vt1 vt2 _ hvt1 hvt2 htRel0
  dsimp only [tableEmptyCtx]
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w1 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
      stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
    have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table s) w' vt1 vt2 :=
      (interpFam Δ R ρT ρK ρR γ1 [] (.table s)).mono hkeep'.1
        ((interpFam Δ R ρT ρK ρR γ1 [] (.table s)).anti htbl)
    cases s with
    | mk es tl ord =>
      dsimp only [interpSlice, interpFam] at htbl'
      rw [rawInterp_table] at htbl'
      rcases htbl' with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, hdist, _, _, hord, hexp, htail⟩
      have hvr1 : isDynValRows rs1 = true := hvt1
      have hvr2 : isDynValRows rs2 = true := hvt2
      obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
        (es := es) (tl := tl) (ord := ord) (cols := cols) (rs1 := []) (rs2 := [])
        hidRel hdist rfl (fun _ hr _ => nomatch hr)
        (fun ho => ⟨(hord ho).1, (hord ho).2.1, fun _ _ _ _ hr _ _ _ => nomatch hr⟩)
        (fun col ft hlk => by
          obtain ⟨cIdx, hc, hce, _⟩ := hexp col ft hlk
          exact ⟨cIdx, hc, hce, fun _ hr _ _ _ => nomatch hr⟩)
        (by
          cases tl with
          | closed => dsimp only at htail; exact htail
          | slush _ => intro _ _ _ _ hr _ _ _; nomatch hr
          | rvar r =>
            dsimp only at htail ⊢
            cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
            | none => rw [hmapR] at htail; dsimp only at htail; exact htail
            | some rsRaw =>
              rw [hmapR] at htail; dsimp only at htail
              refine ⟨fun col rf hnone hrf => ?_, ?_⟩
              · obtain ⟨cIdx, hc, hce, _⟩ := htail.1 col rf hnone hrf
                exact ⟨cIdx, hc, hce, fun _ hr _ _ _ => nomatch hr⟩
              · have htail2 := htail.2
                cases hrt : rsRaw.tail with
                | closed => rw [hrt] at htail2; dsimp only at htail2; exact htail2
                | slush _ => intro _ _ _ _ _ hr _ _ _; nomatch hr)
      have hst2 : dynStepFn Δ (wBase w1).defs2 σ2 a2 (.tableEmpty (.tableLit (some id2) cols rs2)) =
          some (σ2, a2 + 1, .step (.tableLit (some a2) cols [])) := by
        simp [dynStepFn, isDynVal, hvr2]
      have hst1 : dynStepFn Δ (wBase w1).defs1 σ1 a1 (.tableEmpty (.tableLit (some id1) cols rs1)) =
          some (σ1, a1 + 1, .step (.tableLit (some a1) cols [])) := by
        simp [dynStepFn, isDynVal, hvr1]
      exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
        (exprRelWith_val hVal1 hVal2 hOut)

theorem exprRel_tableAddRow {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ)
    {ΓK ΓR : List (List ColKey)} (hwfK : WfKeyCtx ΓK = true)
    {k : Nat} {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {w : World k}
    (henv : EnvApart ΓK ΓR ρK ρR)
    (hT : ∀ F ∈ ρT, BoundedByTopUpTo Δ R k F)
    (hR_env : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R k rs)
    {tblTy0 rowTy : Ty} {s : Schema} {t1 t2 r1 r2 : DynExpr}
    (hunf : unfoldRefineHead tblTy0 = .table s)
    (hwfSch : WfSubSchema Δ ΓK ΓR s = true)
    (hwfRow : WfSubTy Δ ΓK ΓR rowTy = true)
    (hsubRow : strictSubCheck subCheckFuel rowTy (.row (s.withOrdered false)) = true)
    (ht : exprRel Δ R k w (interpFam Δ R ρT ρK ρR γ1 [] tblTy0).rel t1 t2)
    (hr : ∀ (j : Nat) (hjk : j ≤ k) (w1 : World j),
      WExtKeepDefs j (truncLe hjk w) w1 →
      exprRel Δ R j w1 (interpFam Δ R ρT ρK ρR γ1 [] rowTy).rel r1 r2) :
    exprRel Δ R k w
      (fun j wj u1 u2 => interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) wj u1 u2)
      (.tableAddRow t1 r1) (.tableAddRow t2 r2) := by
  refine exprRel_bind2 DynExpr.tableAddRow DynExpr.tableAddRow
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hnv hs => by simp [dynStepFn, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (fun hv hnv hs => by simp [dynStepFn, hv, hnv, hs])
    (interpFam Δ R ρT ρK ρR γ1 [] tblTy0)
    (interpFam Δ R ρT ρK ρR γ1 [] rowTy) ht hr ?_
  intro j hjk w2 vt1 vt2 vr1 vr2 _ hvt1 hvt2 hvr1 hvr2 htRel0 hrRel0
  have hTj : ∀ F ∈ ρT, BoundedByTopUpTo Δ R j F := fun F hF => (hT F hF).mono_le hjk
  have hRj : ∀ rs ∈ ρR, WfSemSchemaUpTo Δ R j rs := fun rs hrs => (hR_env rs hrs).mono_le hjk
  have htbl : interpSlice Δ R j ρT ρK ρR γ1 [] (.table s) w2 vt1 vt2 := by
    rw [← hunf]; exact unfoldRefineHead_semSub htRel0
  have hwfTargetRow : WfSubTy Δ ΓK ΓR (.row (s.withOrdered false)) = true := by
    have hws := wfSubSchema_withOrdered_false hwfSch
    cases s with | mk es tl ord => exact hws
  have hrow : interpSlice Δ R j ρT ρK ρR γ1 [] (.row (s.withOrdered false)) w2 vr1 vr2 :=
    strictSubCheck_semSub hwfΔ hwfK hwfRow hwfTargetRow hsubRow henv hTj hRj hrRel0
  cases j with
  | zero => exact exprRelWith_step_pair rfl (fun _ h => nomatch h)
  | succ j' =>
    intro σ1 σ2 a1 a2 hsat ha1 ha2
    have htbl0 := htbl
    have hrow0 := hrow
    cases hsEq : s with
    | mk es tl ord =>
      rw [hsEq] at htbl0 hrow0 hwfSch
      dsimp only [Schema.withOrdered, interpSlice, interpFam] at htbl0 hrow0
      rw [rawInterp_table] at htbl0
      rw [rawInterp_row] at hrow0
      rcases htbl0 with ⟨_, id1, id2, cols, rs1, rs2, rfl, rfl, _, _, _, _, _, _⟩
      rcases hrow0 with ⟨_, rid1, rid2, vfs1, vfs2, rfl, rfl, _, hkeys, _, _, _⟩
      have hvRows1 : isDynValRows rs1 = true := hvt1
      have hvRows2 : isDynValRows rs2 = true := hvt2
      have hvFlds1 : isDynValFields vfs1 = true := hvr1
      have hvFlds2 : isDynValFields vfs2 = true := hvr2
      by_cases hmatch : (vfs2.map Prod.fst == cols) = true
      · have hmatch1 : (vfs1.map Prod.fst == cols) = true := hkeys ▸ hmatch
        have hfst2 : vfs2.map Prod.fst = cols := LawfulBEq.eq_of_beq hmatch
        have hfst1 : vfs1.map Prod.fst = cols := hkeys.trans hfst2
        have hvfs1Len : vfs1.length = cols.length := by have := congrArg List.length hfst1; simpa using this
        have hvfs2Len : vfs2.length = cols.length := by have := congrArg List.length hfst2; simpa using this
        obtain ⟨w', hkeep', hsat', _, _, hidRel⟩ :=
          stepAllocPair hsat.trunc1 (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2)
        have htblMk : interpSlice Δ R (j' + 1) ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w2
            (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) := hsEq ▸ htbl
        have hrowMk : interpSlice Δ R (j' + 1) ρT ρK ρR γ1 [] (.row (.mk es tl false)) w2
            (.rowLit (some rid1) vfs1) (.rowLit (some rid2) vfs2) := by
          simpa [hsEq, Schema.withOrdered] using hrow
        have htbl' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.table (.mk es tl ord)) w'
            (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2) :=
          (interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).mono hkeep'.1
            ((interpFam Δ R ρT ρK ρR γ1 [] (.table (.mk es tl ord))).anti htblMk)
        have hrow' : interpSlice Δ R j' ρT ρK ρR γ1 [] (.row (.mk es tl false)) w'
            (.rowLit (some rid1) vfs1) (.rowLit (some rid2) vfs2) :=
          (interpFam Δ R ρT ρK ρR γ1 [] (.row (.mk es tl false))).mono hkeep'.1
            ((interpFam Δ R ρT ρK ρR γ1 [] (.row (.mk es tl false))).anti hrowMk)
        dsimp only [interpSlice, interpFam] at htbl' hrow'
        rw [rawInterp_table] at htbl'
        rw [rawInterp_row] at hrow'
        rcases htbl' with ⟨_, _, _, cols', rs1', rs2', heT1, heT2, hdist, hlenR, htopT, hordT, hexpT, htailT⟩
        injection heT1 with _ hcT1 hrT1; injection heT2 with _ _ hrT2
        subst hcT1; subst hrT1; subst hrT2
        rcases hrow' with ⟨_, _, _, vfs1', vfs2', heR1, heR2, _, _, htopR, hexpR, htailR⟩
        injection heR1 with _ hfR1; injection heR2 with _ hfR2
        subst hfR1; subst hfR2
        have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
          simp only [WfSubSchema, SepSchema, Bool.and_eq_true] at hwfSch; exact hwfSch.1.1.1.1.1
        let nr1 := vfs1.map Prod.snd
        let nr2 := vfs2.map Prod.snd
        have hlk1At : ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            lookupDynFieldExpr vfs1 cols[cIdx] = some (vfs1[cIdx]'(hvfs1Len.symm ▸ hc)).2 := by
          intro cIdx hc
          have hi : cIdx < vfs1.length := hvfs1Len.symm ▸ hc
          have h0 := lookupDynFieldExpr_of_distinct_getElem hi (hfst1.symm ▸ hdist)
          have hfi : (vfs1[cIdx]'hi).1 = cols[cIdx] := by
            have := congrArg (·[cIdx]?) hfst1
            simp [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hc] at this
            exact this
          rwa [hfi] at h0
        have hlk2At : ∀ (cIdx : Nat) (hc : cIdx < cols.length),
            lookupDynFieldExpr vfs2 cols[cIdx] = some (vfs2[cIdx]'(hvfs2Len.symm ▸ hc)).2 := by
          intro cIdx hc
          have hi : cIdx < vfs2.length := hvfs2Len.symm ▸ hc
          have h0 := lookupDynFieldExpr_of_distinct_getElem hi (hfst2.symm ▸ hdist)
          have hfi : (vfs2[cIdx]'hi).1 = cols[cIdx] := by
            have := congrArg (·[cIdx]?) hfst2
            simp [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hc] at this
            exact this
          rwa [hfi] at h0
        let outRs1 := rs1 ++ [nr1]
        let outRs2 := rs2 ++ [nr2]
        have hsplitRow : ∀ {P : DynExpr → DynExpr → Prop} (cIdx : Nat) (hc : cIdx < cols.length),
            (∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
              (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
              P rs1[rIdx][cIdx] rs2[rIdx][cIdx]) →
            P (vfs1[cIdx]'(hvfs1Len.symm ▸ hc)).2 (vfs2[cIdx]'(hvfs2Len.symm ▸ hc)).2 →
            ∀ (rIdx : Nat) (hr1 : rIdx < outRs1.length) (hr2 : rIdx < outRs2.length)
              (hc1 : cIdx < outRs1[rIdx].length) (hc2 : cIdx < outRs2[rIdx].length),
              P outRs1[rIdx][cIdx] outRs2[rIdx][cIdx] := by
          intro P cIdx hc hOld hNew rIdx hr1 hr2 hc1 hc2
          by_cases hlt : rIdx < rs1.length
          · have hlt2 : rIdx < rs2.length := hlenR ▸ hlt
            have h1Eq : outRs1[rIdx]'hr1 = rs1[rIdx]'hlt := List.getElem_append_left hlt
            have h2Eq : outRs2[rIdx]'hr2 = rs2[rIdx]'hlt2 := List.getElem_append_left hlt2
            have hc1' : cIdx < (rs1[rIdx]'hlt).length := h1Eq ▸ hc1
            have hc2' : cIdx < (rs2[rIdx]'hlt2).length := h2Eq ▸ hc2
            have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (rs1[rIdx]'hlt)[cIdx]'hc1' := by simp [h1Eq]
            have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (rs2[rIdx]'hlt2)[cIdx]'hc2' := by simp [h2Eq]
            rw [he1, he2]
            exact hOld rIdx hlt hlt2 hc1' hc2'
          · have hEq1 : rIdx = rs1.length := by simp [outRs1] at hr1; omega
            have hEq2 : rIdx = rs2.length := by omega
            have h1Eq : outRs1[rIdx]'hr1 = nr1 := by
              dsimp only [outRs1]; rw [List.getElem_append_right (by omega)]; simp [hEq1]
            have h2Eq : outRs2[rIdx]'hr2 = nr2 := by
              dsimp only [outRs2]; rw [List.getElem_append_right (by omega)]; simp [hEq2]
            have he1 : (outRs1[rIdx]'hr1)[cIdx]'hc1 = (vfs1[cIdx]'(hvfs1Len.symm ▸ hc)).2 := by
              simp [h1Eq, nr1]
            have he2 : (outRs2[rIdx]'hr2)[cIdx]'hc2 = (vfs2[cIdx]'(hvfs2Len.symm ▸ hc)).2 := by
              simp [h2Eq, nr2]
            rw [he1, he2]
            exact hNew
        obtain ⟨hOut, hVal1, hVal2⟩ := interpSlice_tableLit_mk
          (es := es) (tl := tl) (ord := ord) (cols := cols) (rs1 := outRs1) (rs2 := outRs2)
          hidRel hdist (by simp [outRs1, outRs2, hlenR])
          (fun rIdx hr1 hr2 => by
            have hl1 : outRs1[rIdx].length = cols.length := by
              by_cases hlt : rIdx < rs1.length
              · have hlt2 : rIdx < rs2.length := hlenR ▸ hlt
                rw [show outRs1[rIdx]'hr1 = rs1[rIdx]'hlt from List.getElem_append_left hlt]
                exact (htopT rIdx hlt hlt2).1
              · have hEq1 : rIdx = rs1.length := by simp [outRs1] at hr1; omega
                have h1Eq : outRs1[rIdx]'hr1 = nr1 := by
                  dsimp only [outRs1]; rw [List.getElem_append_right (by omega)]; simp [hEq1]
                simp [h1Eq, nr1, hvfs1Len]
            have hl2 : outRs2[rIdx].length = cols.length := by
              by_cases hlt : rIdx < rs1.length
              · have hlt2 : rIdx < rs2.length := hlenR ▸ hlt
                rw [show outRs2[rIdx]'hr2 = rs2[rIdx]'hlt2 from List.getElem_append_left hlt2]
                exact (htopT rIdx hlt hlt2).2.1
              · have hEq2 : rIdx = rs2.length := by simp [outRs2] at hr2; omega
                have h2Eq : outRs2[rIdx]'hr2 = nr2 := by
                  dsimp only [outRs2]; rw [List.getElem_append_right (by omega)]; simp [hEq2]
                simp [h2Eq, nr2, hvfs2Len]
            refine ⟨hl1, hl2, fun cIdx hc1 hc2 => ?_⟩
            have hc : cIdx < cols.length := hl1 ▸ hc1
            exact hsplitRow cIdx hc (fun r hr1' hr2' h1' h2' => (htopT r hr1' hr2').2.2 cIdx h1' h2')
              (htopR cIdx (hvfs1Len.symm ▸ hc) (hvfs2Len.symm ▸ hc)) rIdx hr1 hr2 hc1 hc2)
          (fun ho => by
            obtain ⟨htlC, hcolsEq, hordCells⟩ := hordT ho
            refine ⟨htlC, hcolsEq, fun cIdx hc he => hsplitRow cIdx hc (hordCells cIdx hc he) ?_⟩
            have hcolAt : cols[cIdx] = evalColKey ρK es[cIdx].1 := by simp [hcolsEq]
            have hsyn := hcolAt ▸ lookupKeyFieldSyntax_of_getElem_pairwise henv hpw cIdx he
            obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hexpR cols[cIdx] es[cIdx].2 hsyn
            have he1 := (hlk1At cIdx hc).symm.trans hfv1
            have he2 := (hlk2At cIdx hc).symm.trans hfv2
            injection he1 with he1'; injection he2 with he2'
            rwa [← he1', ← he2'] at hfvRel)
          (fun col ft hsyn => by
            obtain ⟨cIdx, hc, hce, hcells⟩ := hexpT col ft hsyn
            refine ⟨cIdx, hc, hce, hsplitRow cIdx hc hcells ?_⟩
            obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := hexpR col ft hsyn
            have he1 := (hce ▸ hlk1At cIdx hc).symm.trans hfv1
            have he2 := (hce ▸ hlk2At cIdx hc).symm.trans hfv2
            injection he1 with he1'; injection he2 with he2'
            rwa [← he1', ← he2'] at hfvRel)
          (by
            cases tl with
            | closed => exact htailT
            | slush ut =>
              intro cIdx hc hnone
              exact hsplitRow cIdx hc (htailT cIdx hc hnone)
                (htailR cols[cIdx] _ _ hnone (hlk1At cIdx hc) (hlk2At cIdx hc))
            | rvar r =>
              dsimp only at htailT htailR ⊢
              cases hmapR : (ρR.map SemSchema.toRaw)[r]? with
              | none =>
                rw [hmapR] at htailT; dsimp only at htailT
                exact htailT
              | some rsRaw =>
                rw [hmapR] at htailT htailR; dsimp only at htailT htailR
                refine ⟨fun col rf hnone hrf => ?_, ?_⟩
                · obtain ⟨cIdx, hc, hce, hcells⟩ := htailT.1 col rf hnone hrf
                  refine ⟨cIdx, hc, hce, hsplitRow cIdx hc hcells ?_⟩
                  obtain ⟨fv1, fv2, hfv1, hfv2, hfvRel⟩ := htailR.1 col rf hnone hrf
                  have he1 := (hce ▸ hlk1At cIdx hc).symm.trans hfv1
                  have he2 := (hce ▸ hlk2At cIdx hc).symm.trans hfv2
                  injection he1 with he1'; injection he2 with he2'
                  rwa [← he1', ← he2'] at hfvRel
                · have htailT2 := htailT.2
                  have htailR2 := htailR.2
                  cases hrt : rsRaw.tail with
                  | closed =>
                    rw [hrt] at htailT2; dsimp only at htailT2
                    exact htailT2
                  | slush rSlush =>
                    rw [hrt] at htailT2 htailR2; dsimp only at htailT2 htailR2
                    intro cIdx hc hnone hrawNone
                    exact hsplitRow cIdx hc (htailT2 cIdx hc hnone hrawNone)
                      (htailR2 cols[cIdx] _ _ hnone hrawNone (hlk1At cIdx hc) (hlk2At cIdx hc)))
        have hev1 : evalDynTableAddRow cols rs1 vfs1 = .ok outRs1 := by
          simp [evalDynTableAddRow, hmatch1, outRs1, nr1]
        have hev2 : evalDynTableAddRow cols rs2 vfs2 = .ok outRs2 := by
          simp [evalDynTableAddRow, hmatch, outRs2, nr2]
        have hst2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
            (.tableAddRow (.tableLit (some id2) cols rs2) (.rowLit (some rid2) vfs2)) =
            some (σ2, a2 + 1, .step (.tableLit (some a2) cols outRs2)) := by
          simp [dynStepFn, isDynVal, hvRows2, hvFlds2, hev2]
        have hst1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
            (.tableAddRow (.tableLit (some id1) cols rs1) (.rowLit (some rid1) vfs1)) =
            some (σ1, a1 + 1, .step (.tableLit (some a1) cols outRs1)) := by
          simp [dynStepFn, isDynVal, hvRows1, hvFlds1, hev1]
        exact stepSimWith_step_pair rfl hst2 (.single rfl hst1) hkeep' hsat' (by omega) (by omega)
          (exprRelWith_val hVal1 hVal2 hOut)
      · have hmatch2 : (vfs2.map Prod.fst == cols) = false := Bool.eq_false_iff.mpr hmatch
        have hmatch1 : (vfs1.map Prod.fst == cols) = false := hkeys ▸ hmatch2
        have hev1 : evalDynTableAddRow cols rs1 vfs1 = .error .domainError := by
          simp [evalDynTableAddRow, hmatch1]
        have hev2 : evalDynTableAddRow cols rs2 vfs2 = .error .domainError := by
          simp [evalDynTableAddRow, hmatch2]
        have herr2 : dynStepFn Δ (wBase w2).defs2 σ2 a2
            (.tableAddRow (.tableLit (some id2) cols rs2) (.rowLit (some rid2) vfs2)) =
            some (σ2, a2, .err .domainError none) := by
          simp [dynStepFn, isDynVal, hvRows2, hvFlds2, hev2]
        have herr1 : dynStepFn Δ (wBase w2).defs1 σ1 a1
            (.tableAddRow (.tableLit (some id1) cols rs1) (.rowLit (some rid1) vfs1)) =
            some (σ1, a1, .err .domainError none) := by
          simp [dynStepFn, isDynVal, hvRows1, hvFlds1, hev1]
        exact stepSimWith_err_pair rfl rfl herr2 herr1
          (WExtKeepDefs.refl j' (trunc1 w2)) hsat.trunc1
          (by simpa [wBase_trunc1] using ha1) (by simpa [wBase_trunc1] using ha2) trivial


end StaticPyretVerify
