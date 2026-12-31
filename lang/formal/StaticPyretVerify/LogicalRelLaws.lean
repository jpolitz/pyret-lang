import StaticPyretVerify.LogicalRelCore

namespace StaticPyretVerify

open StaticPyret

theorem HasRefInvRaw.locRel {n : Nat} {w : World n} {l1 l2 : Nat} {r : RawFam}
    (h : HasRefInvRaw n w l1 l2 r) : (wBase w).locBij.Rel l1 l2 := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem HasArrInvRaw.locRel {n : Nat} {w : World n} {l1 l2 : Nat} {r : RawFam}
    (h : HasArrInvRaw n w l1 l2 r) : (wBase w).locBij.Rel l1 l2 := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

def openRecFieldAt (Δ : Adts) (R : Refines) (ρT : List RawFam) (ρK : List PString)
    (ρR : List RawSchema) (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail)
    (m : Nat) (wm : World m) (col : PString) : Option (DynExpr → DynExpr → Prop) :=
  match lookupKeyFieldSyntax ρK es col with
  | some ft => some (rawInterp Δ R m ρT ρK ρR γ1 α1 ft wm)
  | none =>
    match tl with
    | .rvar r =>
      match ρR[r]? with
      | some rs => (lookupRawKey rs.entries col).map (fun rf => rf m wm)
      | none => none
    | _ => none

theorem isSome_openRecFieldAt_indep (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail)
    (m1 : Nat) (w1 : World m1) (m2 : Nat) (w2 : World m2) (col : PString) :
    (openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl m1 w1 col).isSome =
    (openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl m2 w2 col).isSome := by
  unfold openRecFieldAt
  cases lookupKeyFieldSyntax ρK es col with
  | some _ => rfl
  | none =>
    dsimp only
    cases tl with
    | closed | slush _ => rfl
    | rvar r =>
      dsimp only
      cases ρR[r]? with
      | none => rfl
      | some rs => dsimp only; simp [Option.isSome_map]

def world0WithDefs1 (w0 : World 0) (defs1' : DynDefs) : World 0 :=
  ⟨{ wBase w0 with defs1 := defs1' }⟩

@[simp] theorem world0WithDefs1_defs1 (w0 : World 0) (defs1' : DynDefs) :
    (wBase (world0WithDefs1 w0 defs1')).defs1 = defs1' := rfl

theorem world0WithDefs1_wext (w0 : World 0) {defs1' : DynDefs}
    (hpre : (wBase w0).defs1 <+: defs1') :
    WExt 0 w0 (world0WithDefs1 w0 defs1') :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   PartialBij.Sub.refl _, PartialBij.Sub.refl _,
   hpre, List.prefix_refl _, rfl⟩

def openRecCanBeMeth (Δ : Adts) (R : Refines) (ρT : List RawFam) (ρK : List PString)
    (ρR : List RawSchema) (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail) (defs1 : DynDefs) (col : PString) : Prop :=
  match lookupKeyFieldSyntax ρK es col with
  | some ft =>
    ∃ (w0 : World 0) (ar : Nat) (d1 d2 : DynExpr),
      (wBase w0).defs1 = defs1 ∧
      rawInterp Δ R 0 ρT ρK ρR γ1 α1 ft w0 (.lam ar d1) (.lam ar d2)
  | none =>
    match tl with
    | .rvar r =>
      match ρR[r]? with
      | some rs =>
        match lookupRawKey rs.entries col with
        | some rf => SemFieldCanBeMethAtRaw defs1 rf
        | none => False
      | none => False
    | _ => False

def openRecRel (Δ : Adts) (R : Refines) (k : Nat) (ρT : List RawFam) (ρK : List PString)
    (ρR : List RawSchema) (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail) (ord : Bool)
    (w : World k) (v1 v2 : DynExpr) : Prop :=
  ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
  ∃ (id1 id2 : Nat) (vfs1 vfs2 : List (PString × DynExpr)),
    v1 = .record (some id1) vfs1 ∧
    v2 = .record (some id2) vfs2 ∧
    distinctStrings (vfs1.map Prod.fst) = true ∧
    vfs1.map Prod.fst = vfs2.map Prod.fst ∧
    (match k, w with
     | 0, _ => True
     | k' + 1, w =>
       ∀ (i : Nat) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
         isDynMethVal vfs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vfs1[i].2 vfs2[i].2) ∧
    (∀ (col : PString) (P_col : DynExpr → DynExpr → Prop),
      openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl k w col = some P_col →
      ∃ fv1 fv2,
        lookupDynFieldExpr vfs1 col = some fv1 ∧
        lookupDynFieldExpr vfs2 col = some fv2 ∧
        ((isDynMethVal fv1 = false ∧ isDynMethVal fv2 = false ∧ P_col fv1 fv2) ∨
         (∃ ar b1 b2, fv1 = .methVal (.lam ar b1) ∧ fv2 = .methVal (.lam ar b2) ∧
           openRecCanBeMeth Δ R ρT ρK ρR γ1 α1 es tl (wBase w).defs1 col))) ∧
    (match k, w with
     | 0, _ => True
     | k' + 1, w =>
       ∀ (j' : Nat) (hj : j' ≤ k') (wj : World j'),
         WExt j' (truncLe hj (trunc1 w)) wj →
         ∀ (id1' id2' : Nat) (uvs1 uvs2 : List (PString × DynExpr)),
           (wBase wj).allocBij.Rel id1' id2' →
           distinctStrings (uvs1.map Prod.fst) = true →
           uvs1.map Prod.fst = uvs2.map Prod.fst →
           ValShapeSimFields (wBase wj).allocBij (wBase wj).locBij uvs1 uvs2 →
           (∀ (uIdx : Nat) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
             ∃ P_u,
               openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl j' wj uvs1[uIdx].1 = some P_u ∧
               ((isDynMethVal uvs1[uIdx].2 = false ∧ isDynMethVal uvs2[uIdx].2 = false ∧
                 P_u uvs1[uIdx].2 uvs2[uIdx].2) ∨
                (∃ ar ub1 ub2,
                  uvs1[uIdx].2 = .methVal (.lam ar ub1) ∧
                  uvs2[uIdx].2 = .methVal (.lam ar ub2) ∧
                  openRecCanBeMeth Δ R ρT ρK ρR γ1 α1 es tl (wBase wj).defs1 uvs1[uIdx].1 ∧
                  ∀ (i' : Nat) (hi : i' ≤ j') (wi : World i'),
                    WExt i' (truncLe hi wj) wi →
                    ∀ (s1 s2 : DynExpr),
                      rawInterp Δ R i' ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) wi s1 s2 →
                      ∀ P_ui, openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl i' wi uvs1[uIdx].1 = some P_ui →
                        P_ui (bindDynMethodSelf Δ s1 (.lam ar ub1))
                          (bindDynMethodSelf Δ s2 (.lam ar ub2))))) →
           ∀ (col : PString) (P_j : DynExpr → DynExpr → Prop) (fn1 fn2 : DynExpr),
             openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl j' wj col = some P_j →
             lookupDynFieldExpr (replaceDynRecExtendFields uvs1 vfs1) col = some (.methVal fn1) →
             lookupDynFieldExpr (replaceDynRecExtendFields uvs2 vfs2) col = some (.methVal fn2) →
             P_j (bindDynMethodSelf Δ (.record (some id1') (replaceDynRecExtendFields uvs1 vfs1)) fn1)
               (bindDynMethodSelf Δ (.record (some id2') (replaceDynRecExtendFields uvs2 vfs2)) fn2))

private theorem openRecFieldAt_dep_eq (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail)
    {m : Nat} (hm : m ≤ k) (wm : World m) (col : PString) :
    (match _ : lookupKeyFieldSyntax ρK es col with
     | some ft =>
       if _ : m ≤ k then
         some (rawInterp Δ R m ρT ρK ρR γ1 α1 ft wm)
       else none
     | none =>
       match tl with
       | .rvar r =>
         match ρR[r]? with
         | some rs => (lookupRawKey rs.entries col).map (fun rf => rf m wm)
         | none => none
       | _ => none) =
    openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl m wm col := by
  unfold openRecFieldAt
  cases hlk : lookupKeyFieldSyntax ρK es col
  · rfl
  · simp [hm]

private theorem openRecCanBeMeth_dep_eq (Δ : Adts) (R : Refines)
    (ρT : List RawFam) (ρK : List PString) (ρR : List RawSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr))
    (es : List (ColKey × Ty)) (tl : RowTail) (defs1 : DynDefs) (col : PString) :
    (match _ : lookupKeyFieldSyntax ρK es col with
     | some ft =>
       ∃ (w0 : World 0) (ar : Nat) (d1 d2 : DynExpr),
         (wBase w0).defs1 = defs1 ∧
         rawInterp Δ R 0 ρT ρK ρR γ1 α1 ft w0 (.lam ar d1) (.lam ar d2)
     | none =>
       match tl with
       | .rvar r =>
         match ρR[r]? with
         | some rs =>
           match lookupRawKey rs.entries col with
           | some rf => SemFieldCanBeMethAtRaw defs1 rf
           | none => False
         | none => False
       | _ => False) =
    openRecCanBeMeth Δ R ρT ρK ρR γ1 α1 es tl defs1 col := by
  unfold openRecCanBeMeth
  cases lookupKeyFieldSyntax ρK es col <;> rfl

theorem rawInterp_bot {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .bot w v1 v2 = False := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_num {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .num w v1 v2 =
      (∃ n : NumVal, v1 = .lit (.num n) ∧ v2 = .lit (.num n)) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_str {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .str w v1 v2 =
      (∃ s : PString, v1 = .lit (.str s) ∧ v2 = .lit (.str s)) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_singStr {Δ R k ρT ρK ρR γ1 α1 ck w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.singStr ck) w v1 v2 =
      (v1 = .lit (.str (evalColKey ρK ck)) ∧ v2 = .lit (.str (evalColKey ρK ck))) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_bool {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .bool w v1 v2 =
      (∃ b : Bool, v1 = .lit (.bool b) ∧ v2 = .lit (.bool b)) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_nothing {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .nothing w v1 v2 =
      (v1 = .lit .nothing ∧ v2 = .lit .nothing) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_tvar {Δ R k ρT ρK ρR γ1 α1 i w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.tvar i) w v1 v2 =
      (ρT.getD i botRawFam) k w v1 v2 := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_top_env {Δ R k ρT ρK ρR γ1 α1 w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 .top w v1 v2 =
      rawInterp Δ R k [] [] [] [] [] .top w v1 v2 := by
  conv => lhs; rw [rawInterp.eq_def]
  conv => rhs; rw [rawInterp.eq_def]

theorem rawInterp_arrow {Δ R k ρT ρK ρR γ1 α1 ps r w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.arrow ps r) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       isDynFuncVal v1 = true ∧
       isDynFuncVal v2 = true ∧
       match k, w with
       | 0, _ => True
       | k' + 1, w =>
         ∀ (j' : Nat) (hj : j' ≤ k') (wj : World (j' + 1)),
           WExt (j' + 1) (truncLe (Nat.succ_le_succ hj) w) wj →
           WorldDefsWf Δ R j' (trunc1 wj) →
           ∀ (vs1 vs2 : List DynExpr),
             vs1.length = ps.length →
             vs2.length = ps.length →
             (∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R j' ρT ρK ρR γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i]) →
             exprRelWith
               (fun m wm u1 u2 => if _ : m < k' + 1 then rawInterp Δ R m [] [] [] [] [] .top wm u1 u2 else False)
               Δ (j' + 1) wj
               (fun m wm u1 u2 => if _ : m ≤ k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 (vs1 :: α1) r wm u1 u2 else False)
               (.app v1 vs1) (.app v2 vs2)) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_meth {Δ R k ρT ρK ρR γ1 α1 s fn w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.meth s fn) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       (∃ ar b1 b2, v1 = .methVal (.lam ar b1) ∧ v2 = .methVal (.lam ar b2)) ∧
       match k, w with
       | 0, _ => True
       | k' + 1, w =>
         ∀ (ar : Nat) (b1 b2 : DynExpr),
           v1 = .methVal (.lam ar b1) →
           v2 = .methVal (.lam ar b2) →
           ∀ (j' : Nat) (hj : j' ≤ k') (wj : World j'),
             WExt j' (truncLe hj (trunc1 w)) wj →
             ∀ (self1 self2 : DynExpr),
               rawInterp Δ R j' ρT ρK ρR γ1 α1 s wj self1 self2 →
               rawInterp Δ R j' ρT ρK ρR γ1 α1 fn wj
                 (bindDynMethodSelf Δ self1 (.lam ar b1))
                 (bindDynMethodSelf Δ self2 (.lam ar b2))) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_forall {Δ R k ρT ρK ρR γ1 α1 b w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.forall_ b) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∀ (Rf : SemTypeFam),
         (∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
           Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
         rawInterp Δ R k (Rf.rel :: ρT) ρK ρR γ1 α1 b w v1 v2) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_forallKey {Δ R k ρT ρK ρR γ1 α1 avoid b w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.forallKey avoid b) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∀ (s : PString),
         (evalColKeyList ρK avoid).all (fun ak => s != ak) = true →
         rawInterp Δ R k ρT (s :: ρK) ρR γ1 α1 b w v1 v2) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_forallRow {Δ R k ρT ρK ρR γ1 α1 avoid b w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.forallRow avoid b) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∀ (rs : SemSchema),
         rs.ordered = false →
         distinctStrings (rs.entries.map Prod.fst) = true →
         (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs) = true →
         (∀ (p : PString × SemTypeFam), p ∈ rs.entries →
           ∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
             p.2.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
         (∀ (Rt : SemTypeFam), rs.tail = .slush Rt →
           ∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
             Rt.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) →
         rawInterp Δ R k ρT ρK (rs.toRaw :: ρR) γ1 α1 b w v1 v2) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_mu {Δ R k ρT ρK ρR γ1 α1 body w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.mu body) w v1 v2 =
      (let prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop :=
         fun j _ wj u1 u2 => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body) wj u1 u2
       rawInterp Δ R k [] [] [] [] [] .top w v1 v2 ∧
       ∀ (P : World k → DynExpr → DynExpr → Prop),
         (∀ (wk : World k) (u1 u2 : DynExpr),
           rawInterp Δ R k [] [] [] [] [] .top wk u1 u2 →
           rawInterp Δ R k (extMuRaw k prev P :: ρT) ρK ρR γ1 α1 body wk u1 u2 → P wk u1 u2) →
         P w v1 v2) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_tuple {Δ R k ρT ρK ρR γ1 α1 ts w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.tuple ts) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∃ (id1 id2 : Nat) (vs1 vs2 : List DynExpr),
         v1 = .tuple (some id1) vs1 ∧
         v2 = .tuple (some id2) vs2 ∧
         vs1.length = ts.length ∧
         vs2.length = ts.length ∧
         ∀ (i : Nat) (ht : i < ts.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
           rawInterp Δ R k ρT ρK ρR γ1 α1 ts[i] w vs1[i] vs2[i]) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_record {Δ R k ρT ρK ρR γ1 α1 fs w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.record fs) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∃ (id1 id2 : Nat) (vfs1 vfs2 : List (PString × DynExpr)),
         v1 = .record (some id1) vfs1 ∧
         v2 = .record (some id2) vfs2 ∧
         distinctStrings (vfs1.map Prod.fst) = true ∧
         vfs1.map Prod.fst = vfs2.map Prod.fst ∧
         (match k, w with
          | 0, _ => True
          | k' + 1, w =>
            ∀ (i : Nat) (h1 : i < vfs1.length) (h2 : i < vfs2.length),
              isDynMethVal vfs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vfs1[i].2 vfs2[i].2) ∧
         ∀ (col : PString) (ft : Ty),
           lookupField fs col = some ft →
           ∃ fv1 fv2,
             lookupDynFieldExpr vfs1 col = some fv1 ∧
             lookupDynFieldExpr vfs2 col = some fv2 ∧
             rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_openRec_iff {Δ R k ρT ρK ρR γ1 α1 es tl ord w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.openRec (.mk es tl ord)) w v1 v2 ↔
      openRecRel Δ R k ρT ρK ρR γ1 α1 es tl ord w v1 v2 := by
  conv => lhs; rw [rawInterp.eq_def]
  dsimp only [openRecRel]
  cases k with
  | zero =>
    have hf := openRecFieldAt_dep_eq Δ R 0 ρT ρK ρR γ1 α1 es tl (Nat.le_refl 0) w
    have hc := openRecCanBeMeth_dep_eq Δ R ρT ρK ρR γ1 α1 es tl (wBase w).defs1
    constructor
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hself⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, hself⟩
      intro col P_col hfa
      obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata col P_col ((hf col).trans hfa)
      refine ⟨fv1, fv2, h1, h2, ?_⟩
      rcases hdisj with hdat | ⟨ar, b1, b2, e1, e2, hcm⟩
      · exact Or.inl hdat
      · exact Or.inr ⟨ar, b1, b2, e1, e2, Eq.mp (hc col) hcm⟩
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hself⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, hself⟩
      intro col P_col hfa
      obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata col P_col ((hf col).symm.trans hfa)
      refine ⟨fv1, fv2, h1, h2, ?_⟩
      rcases hdisj with hdat | ⟨ar, b1, b2, e1, e2, hcm⟩
      · exact Or.inl hdat
      · exact Or.inr ⟨ar, b1, b2, e1, e2, Eq.mpr (hc col) hcm⟩
  | succ k' =>
    have hf1 : ∀ {m : Nat} (hm : m ≤ k' + 1) (wm : World m) (col : PString), _ =
        openRecFieldAt Δ R ρT ρK ρR γ1 α1 es tl m wm col :=
      fun hm wm col => openRecFieldAt_dep_eq Δ R (k' + 1) ρT ρK ρR γ1 α1 es tl hm wm col
    have hc := openRecCanBeMeth_dep_eq Δ R ρT ρK ρR γ1 α1 es tl
    constructor
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hself⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
      · intro col P_col hfa
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata col P_col ((hf1 (Nat.le_refl (k' + 1)) w col).trans hfa)
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with hdat | ⟨ar, b1, b2, e1, e2, hcm⟩
        · exact Or.inl hdat
        · exact Or.inr ⟨ar, b1, b2, e1, e2, Eq.mp (hc (wBase w).defs1 col) hcm⟩
      · intro j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU huvs
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        intro col Pj fn1 fn2 hfaJ hlk1 hlk2
        refine hself j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU ?_
          col Pj fn1 fn2 ((hf1 hj1 wj col).trans hfaJ) hlk1 hlk2
        intro uIdx hu1 hu2
        obtain ⟨Pu, hfa, hdisj⟩ := huvs uIdx hu1 hu2
        refine ⟨Pu, (hf1 hj1 wj uvs1[uIdx].1).trans hfa, ?_⟩
        rcases hdisj with hdat | ⟨ar, ub1, ub2, he1, he2, hcm, hcb⟩
        · exact Or.inl hdat
        · refine Or.inr ⟨ar, ub1, ub2, he1, he2, Eq.mpr (hc (wBase wj).defs1 uvs1[uIdx].1) hcm, ?_⟩
          intro i' hi wi hwi s1 s2 hs Pui hfaI
          exact hcb i' hi wi hwi s1 s2 hs Pui ((hf1 (Nat.le_trans hi hj1) wi uvs1[uIdx].1).symm.trans hfaI)
    · rintro ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hself⟩
      refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
      · intro col P_col hfa
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ := hdata col P_col ((hf1 (Nat.le_refl (k' + 1)) w col).symm.trans hfa)
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with hdat | ⟨ar, b1, b2, e1, e2, hcm⟩
        · exact Or.inl hdat
        · exact Or.inr ⟨ar, b1, b2, e1, e2, Eq.mpr (hc (wBase w).defs1 col) hcm⟩
      · intro j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU huvs
        have hj1 : j' ≤ k' + 1 := Nat.le_succ_of_le hj
        intro col Pj fn1 fn2 hfaJ hlk1 hlk2
        refine hself j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU ?_
          col Pj fn1 fn2 ((hf1 hj1 wj col).symm.trans hfaJ) hlk1 hlk2
        intro uIdx hu1 hu2
        obtain ⟨Pu, hfa, hdisj⟩ := huvs uIdx hu1 hu2
        refine ⟨Pu, (hf1 hj1 wj uvs1[uIdx].1).symm.trans hfa, ?_⟩
        rcases hdisj with hdat | ⟨ar, ub1, ub2, he1, he2, hcm, hcb⟩
        · exact Or.inl hdat
        · refine Or.inr ⟨ar, ub1, ub2, he1, he2, Eq.mp (hc (wBase wj).defs1 uvs1[uIdx].1) hcm, ?_⟩
          intro i' hi wi hwi s1 s2 hs Pui hfaI
          exact hcb i' hi wi hwi s1 s2 hs Pui ((hf1 (Nat.le_trans hi hj1) wi uvs1[uIdx].1).trans hfaI)

theorem rawInterp_row {Δ R k ρT ρK ρR γ1 α1 es tl ord w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.row (.mk es tl ord)) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∃ (id1 id2 : Nat) (fs1 fs2 : List (PString × DynExpr)),
         v1 = .rowLit (some id1) fs1 ∧
         v2 = .rowLit (some id2) fs2 ∧
         distinctStrings (fs1.map Prod.fst) = true ∧
         fs1.map Prod.fst = fs2.map Prod.fst ∧
         (∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
           rawInterp Δ R k [] [] [] [] [] .top w fs1[i].2 fs2[i].2) ∧
         (∀ (col : PString) (ft : Ty),
           lookupKeyFieldSyntax ρK es col = some ft →
           ∃ fv1 fv2,
             lookupDynFieldExpr fs1 col = some fv1 ∧
             lookupDynFieldExpr fs2 col = some fv2 ∧
             rawInterp Δ R k ρT ρK ρR γ1 α1 ft w fv1 fv2) ∧
         (match tl with
          | .closed =>
            ∀ (col : PString) (fv1 : DynExpr),
              lookupDynFieldExpr fs1 col = some fv1 →
              (lookupKeyFieldSyntax ρK es col).isSome = true
          | .slush ut =>
            ∀ (col : PString) (fv1 fv2 : DynExpr),
              lookupKeyFieldSyntax ρK es col = none →
              lookupDynFieldExpr fs1 col = some fv1 →
              lookupDynFieldExpr fs2 col = some fv2 →
              rawInterp Δ R k ρT ρK ρR γ1 α1 ut w fv1 fv2
          | .rvar r =>
            match ρR[r]? with
            | none =>
              ∀ (col : PString) (fv1 : DynExpr),
                lookupDynFieldExpr fs1 col = some fv1 →
                (lookupKeyFieldSyntax ρK es col).isSome = true
            | some rs =>
              (∀ (col : PString) (rf : RawFam),
                lookupKeyFieldSyntax ρK es col = none →
                lookupRawKey rs.entries col = some rf →
                ∃ fv1 fv2,
                  lookupDynFieldExpr fs1 col = some fv1 ∧
                  lookupDynFieldExpr fs2 col = some fv2 ∧
                  rf k w fv1 fv2) ∧
              match rs.tail with
              | .closed =>
                ∀ (col : PString) (fv1 : DynExpr),
                  lookupDynFieldExpr fs1 col = some fv1 →
                  (lookupKeyFieldSyntax ρK es col).isSome = true ∨
                  (lookupRawKey rs.entries col).isSome = true
              | .slush rSlush =>
                ∀ (col : PString) (fv1 fv2 : DynExpr),
                  lookupKeyFieldSyntax ρK es col = none →
                  lookupRawKey rs.entries col = none →
                  lookupDynFieldExpr fs1 col = some fv1 →
                  lookupDynFieldExpr fs2 col = some fv2 →
                  rSlush k w fv1 fv2)) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_table {Δ R k ρT ρK ρR γ1 α1 es tl ord w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.table (.mk es tl ord)) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∃ (id1 id2 : Nat) (cols : List PString) (rs1 rs2 : List (List DynExpr)),
         v1 = .tableLit (some id1) cols rs1 ∧
         v2 = .tableLit (some id2) cols rs2 ∧
         distinctStrings cols = true ∧
         rs1.length = rs2.length ∧
         (∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
           rs1[rIdx].length = cols.length ∧
           rs2[rIdx].length = cols.length ∧
           ∀ (cIdx : Nat) (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
             rawInterp Δ R k [] [] [] [] [] .top w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
         (ord = true →
           tl = .closed ∧ cols = es.map (fun (ck, _) => evalColKey ρK ck) ∧
           ∀ (cIdx : Nat) (_ : cIdx < cols.length) (he : cIdx < es.length)
             (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
             (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
             rawInterp Δ R k ρT ρK ρR γ1 α1 es[cIdx].2 w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
         (∀ (col : PString) (ft : Ty),
           lookupKeyFieldSyntax ρK es col = some ft →
           ∃ (cIdx : Nat) (hc : cIdx < cols.length),
             cols[cIdx] = col ∧
             ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
               (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
               rawInterp Δ R k ρT ρK ρR γ1 α1 ft w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
         (match tl with
          | .closed =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true
          | .slush ut =>
            ∀ (cIdx : Nat) (hc : cIdx < cols.length),
              lookupKeyFieldSyntax ρK es cols[cIdx] = none →
              ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                rawInterp Δ R k ρT ρK ρR γ1 α1 ut w rs1[rIdx][cIdx] rs2[rIdx][cIdx]
          | .rvar r =>
            match ρR[r]? with
            | none =>
              ∀ (cIdx : Nat) (hc : cIdx < cols.length),
                (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true
            | some rs =>
              (∀ (col : PString) (rf : RawFam),
                lookupKeyFieldSyntax ρK es col = none →
                lookupRawKey rs.entries col = some rf →
                ∃ (cIdx : Nat) (hc : cIdx < cols.length),
                  cols[cIdx] = col ∧
                  ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                    rf k w rs1[rIdx][cIdx] rs2[rIdx][cIdx]) ∧
              match rs.tail with
              | .closed =>
                ∀ (cIdx : Nat) (hc : cIdx < cols.length),
                  (lookupKeyFieldSyntax ρK es cols[cIdx]).isSome = true ∨
                  (lookupRawKey rs.entries cols[cIdx]).isSome = true
              | .slush rSlush =>
                ∀ (cIdx : Nat) (hc : cIdx < cols.length),
                  lookupKeyFieldSyntax ρK es cols[cIdx] = none →
                  lookupRawKey rs.entries cols[cIdx] = none →
                  ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length)
                    (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
                    rSlush k w rs1[rIdx][cIdx] rs2[rIdx][cIdx])) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_ref {Δ R k ρT ρK ρR γ1 α1 elemTy w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.ref elemTy) w v1 v2 =
      (∃ l1 l2 : Nat,
         v1 = .refVal l1 ∧
         v2 = .refVal l2 ∧
         HasRefInvRaw k w l1 l2
           (fun m wm u1 u2 =>
             if _ : m < k then rawInterp Δ R m ρT ρK ρR γ1 α1 elemTy wm u1 u2 else False) ∧
         match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∃ Rf : SemTypeFam,
             (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             HasRefInv (k' + 1) w l1 l2 Rf) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_rawArray {Δ R k ρT ρK ρR γ1 α1 elemTy w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.rawArray elemTy) w v1 v2 =
      (∃ l1 l2 : Nat,
         v1 = .arrVal l1 ∧
         v2 = .arrVal l2 ∧
         HasArrInvRaw k w l1 l2
           (fun m wm u1 u2 =>
             if _ : m < k then rawInterp Δ R m ρT ρK ρR γ1 α1 elemTy wm u1 u2 else False) ∧
         match k, w with
         | 0, _ => True
         | k' + 1, w =>
           ∃ Rf : SemTypeFam,
             (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             HasArrInv (k' + 1) w l1 l2 Rf) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_data {Δ R k ρT ρK ρR γ1 α1 adtId args w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.data adtId args) w v1 v2 =
      (ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 ∧
       ∃ (adt : AdtDecl) (varIdx id1 id2 : Nat) (vdecl : VariantDecl) (vs1 vs2 : List DynExpr),
         Δ[adtId]? = some adt ∧
         adt.variants[varIdx]? = some vdecl ∧
         v1 = .adtCtor adtId varIdx (some id1) vs1 ∧
         v2 = .adtCtor adtId varIdx (some id2) vs2 ∧
         vs1.length = vdecl.fields.length ∧
         vs2.length = vdecl.fields.length ∧
         (match args with
          | [(vr, elemTy)] =>
            (isListLikeAdt Δ adtId = true ∧ (vr == .cov || vr == .inv) = true) →
            ∃ pairs,
              extractDynListPairs adtId (wBase w).allocBij v1 v2 = some pairs ∧
              ∀ p ∈ pairs, rawInterp Δ R k ρT ρK ρR γ1 α1 elemTy w p.1 p.2
          | _ => True) ∧
         match k, w with
         | 0, _ => True
         | k' + 1, w =>
           let argRaws : List RawFam :=
             args.map (fun (_, argTy) =>
               fun m wm u1 u2 =>
                 if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)
           (∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
             rawInterp Δ R k' argRaws [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) ∧
           ∃ (Rs : List SemTypeFam),
             Rs.length = adt.variances.length ∧
             (∀ Rf ∈ Rs, ∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             ∀ (i : Nat) (hf : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k' (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]) := by
  conv => lhs; rw [rawInterp.eq_def]
  rfl

theorem rawInterp_refine {Δ R k ρT ρK ρR γ1 α1 rId tyArgs valArgs u w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.refine rId tyArgs valArgs u) w v1 v2 =
      (rawInterp Δ R k ρT ρK ρR γ1 α1 u w v1 v2 ∧
       RefineSide1Holds Δ R rId valArgs γ1 α1 (wBase w).defs1 v1) := by
  conv => lhs; rw [rawInterp.eq_def]

theorem rawInterp_union {Δ R k ρT ρK ρR γ1 α1 a b w v1 v2} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.union a b) w v1 v2 =
      (rawInterp Δ R k ρT ρK ρR γ1 α1 a w v1 v2 ∨
       rawInterp Δ R k ρT ρK ρR γ1 α1 b w v1 v2) := by
  conv => lhs; rw [rawInterp.eq_def]

def RawFamOrdAt (k : Nat) (r1 r2 : RawFam) : Prop :=
  (∀ (j : Nat), j < k → ∀ (wj : World j) (u1 u2 : DynExpr), r1 j wj u1 u2 ↔ r2 j wj u1 u2) ∧
  (∀ (wk : World k) (u1 u2 : DynExpr), r1 k wk u1 u2 → r2 k wk u1 u2)

def RawFamEqUpTo (k : Nat) (r1 r2 : RawFam) : Prop :=
  ∀ (j : Nat), j ≤ k → ∀ (wj : World j) (u1 u2 : DynExpr), r1 j wj u1 u2 ↔ r2 j wj u1 u2

theorem RawFamOrdAt.refl (k : Nat) (r : RawFam) : RawFamOrdAt k r r :=
  ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ h => h⟩

theorem RawFamEqUpTo.refl (k : Nat) (r : RawFam) : RawFamEqUpTo k r r :=
  fun _ _ _ _ _ => Iff.rfl

theorem RawFamEqUpTo.symm {k : Nat} {r1 r2 : RawFam} (h : RawFamEqUpTo k r1 r2) :
    RawFamEqUpTo k r2 r1 :=
  fun j hj wj u1 u2 => (h j hj wj u1 u2).symm

theorem RawFamEqUpTo.trans {k : Nat} {r1 r2 r3 : RawFam}
    (h12 : RawFamEqUpTo k r1 r2) (h23 : RawFamEqUpTo k r2 r3) :
    RawFamEqUpTo k r1 r3 :=
  fun j hj wj u1 u2 => (h12 j hj wj u1 u2).trans (h23 j hj wj u1 u2)

theorem RawFamEqUpTo.toOrd {k : Nat} {r1 r2 : RawFam} (h : RawFamEqUpTo k r1 r2) :
    RawFamOrdAt k r1 r2 :=
  ⟨fun j hj => h j (Nat.le_of_lt hj), fun wk u1 u2 => (h k (Nat.le_refl k) wk u1 u2).mp⟩

theorem RawFamOrdAt.toEqLt {j k : Nat} {r1 r2 : RawFam} (hjk : j < k)
    (h : RawFamOrdAt k r1 r2) : RawFamEqUpTo j r1 r2 :=
  fun m hm => h.1 m (Nat.lt_of_le_of_lt hm hjk)

theorem RawFamEqUpTo.antiLe {j k : Nat} {r1 r2 : RawFam} (hjk : j ≤ k)
    (h : RawFamEqUpTo k r1 r2) : RawFamEqUpTo j r1 r2 :=
  fun m hm => h m (Nat.le_trans hm hjk)

theorem RawFamOrdAt.semCanBeMeth {k : Nat} {r1 r2 : RawFam} {defs1 : DynDefs}
    (h : RawFamOrdAt k r1 r2) (hm : SemFieldCanBeMethAtRaw defs1 r1) :
    SemFieldCanBeMethAtRaw defs1 r2 := by
  rcases hm with ⟨w0, ar, d1, d2, hd, hr1⟩
  cases k with
  | zero => exact ⟨w0, ar, d1, d2, hd, h.2 w0 _ _ hr1⟩
  | succ k' => exact ⟨w0, ar, d1, d2, hd, (h.1 0 (Nat.zero_lt_succ k') w0 _ _).mp hr1⟩

theorem RawFamOrdAt.semCanBeMeth_iff_of_pos {k' : Nat} {r1 r2 : RawFam} {defs1 : DynDefs}
    (h : RawFamOrdAt (k' + 1) r1 r2) :
    SemFieldCanBeMethAtRaw defs1 r1 ↔ SemFieldCanBeMethAtRaw defs1 r2 := by
  constructor
  · exact h.semCanBeMeth
  · rintro ⟨w0, ar, d1, d2, hd, hr2⟩
    exact ⟨w0, ar, d1, d2, hd, (h.1 0 (Nat.zero_lt_succ k') w0 _ _).mpr hr2⟩

def RawOptFamOrdAt (k : Nat) : Option RawFam → Option RawFam → Prop
  | none, none => True
  | some r1, some r2 => RawFamOrdAt k r1 r2
  | _, _ => False

def RawOptFamEqUpTo (k : Nat) : Option RawFam → Option RawFam → Prop
  | none, none => True
  | some r1, some r2 => RawFamEqUpTo k r1 r2
  | _, _ => False

def RawSchemaOrdAt (k : Nat) (s1 s2 : RawSchema) : Prop :=
  (∀ col, RawOptFamOrdAt k (lookupRawKey s1.entries col) (lookupRawKey s2.entries col)) ∧
  match s1.tail, s2.tail with
  | .closed, .closed => True
  | .slush r1, .slush r2 => RawFamOrdAt k r1 r2
  | _, _ => False

def RawSchemaEqUpTo (k : Nat) (s1 s2 : RawSchema) : Prop :=
  (∀ col, RawOptFamEqUpTo k (lookupRawKey s1.entries col) (lookupRawKey s2.entries col)) ∧
  match s1.tail, s2.tail with
  | .closed, .closed => True
  | .slush r1, .slush r2 => RawFamEqUpTo k r1 r2
  | _, _ => False

theorem RawSchemaOrdAt.refl (k : Nat) (s : RawSchema) : RawSchemaOrdAt k s s := by
  refine ⟨fun col => ?_, ?_⟩
  · cases lookupRawKey s.entries col
    · trivial
    · exact RawFamOrdAt.refl k _
  · cases s.tail
    · trivial
    · exact RawFamOrdAt.refl k _

theorem RawSchemaEqUpTo.refl (k : Nat) (s : RawSchema) : RawSchemaEqUpTo k s s := by
  refine ⟨fun col => ?_, ?_⟩
  · cases lookupRawKey s.entries col
    · trivial
    · exact RawFamEqUpTo.refl k _
  · cases s.tail
    · trivial
    · exact RawFamEqUpTo.refl k _

theorem RawSchemaEqUpTo.symm {k : Nat} {s1 s2 : RawSchema} (h : RawSchemaEqUpTo k s1 s2) :
    RawSchemaEqUpTo k s2 s1 := by
  refine ⟨fun col => ?_, ?_⟩
  · have hc := h.1 col
    cases h1 : lookupRawKey s1.entries col <;> cases h2 : lookupRawKey s2.entries col
    · trivial
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp only [RawOptFamEqUpTo, h1, h2] at hc ⊢
      exact hc.symm
  · have ht := h.2
    cases h1 : s1.tail <;> cases h2 : s2.tail
    · trivial
    · simp [h1, h2] at ht
    · simp [h1, h2] at ht
    · simp only [h1, h2] at ht ⊢
      exact ht.symm

theorem RawSchemaEqUpTo.toOrd {k : Nat} {s1 s2 : RawSchema} (h : RawSchemaEqUpTo k s1 s2) :
    RawSchemaOrdAt k s1 s2 := by
  refine ⟨fun col => ?_, ?_⟩
  · have hc := h.1 col
    cases h1 : lookupRawKey s1.entries col <;> cases h2 : lookupRawKey s2.entries col
    · trivial
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp only [RawOptFamEqUpTo, RawOptFamOrdAt, h1, h2] at hc ⊢
      exact hc.toOrd
  · have ht := h.2
    cases h1 : s1.tail <;> cases h2 : s2.tail
    · trivial
    · simp [h1, h2] at ht
    · simp [h1, h2] at ht
    · simp only [h1, h2] at ht ⊢
      exact ht.toOrd

theorem RawSchemaOrdAt.toEqLt {j k : Nat} {s1 s2 : RawSchema} (hjk : j < k)
    (h : RawSchemaOrdAt k s1 s2) : RawSchemaEqUpTo j s1 s2 := by
  refine ⟨fun col => ?_, ?_⟩
  · have hc := h.1 col
    cases h1 : lookupRawKey s1.entries col <;> cases h2 : lookupRawKey s2.entries col
    · trivial
    · simp [RawOptFamOrdAt, h1, h2] at hc
    · simp [RawOptFamOrdAt, h1, h2] at hc
    · simp only [RawOptFamOrdAt, RawOptFamEqUpTo, h1, h2] at hc ⊢
      exact hc.toEqLt hjk
  · have ht := h.2
    cases h1 : s1.tail <;> cases h2 : s2.tail
    · trivial
    · simp [h1, h2] at ht
    · simp [h1, h2] at ht
    · simp only [h1, h2] at ht ⊢
      exact ht.toEqLt hjk

theorem RawSchemaEqUpTo.antiLe {j k : Nat} {s1 s2 : RawSchema} (hjk : j ≤ k)
    (h : RawSchemaEqUpTo k s1 s2) : RawSchemaEqUpTo j s1 s2 := by
  refine ⟨fun col => ?_, ?_⟩
  · have hc := h.1 col
    cases h1 : lookupRawKey s1.entries col <;> cases h2 : lookupRawKey s2.entries col
    · trivial
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp [RawOptFamEqUpTo, h1, h2] at hc
    · simp only [RawOptFamEqUpTo, h1, h2] at hc ⊢
      exact hc.antiLe hjk
  · have ht := h.2
    cases h1 : s1.tail <;> cases h2 : s2.tail
    · trivial
    · simp [h1, h2] at ht
    · simp [h1, h2] at ht
    · simp only [h1, h2] at ht ⊢
      exact ht.antiLe hjk

def RawEnvOrdAt (k : Nat) (ρT1 ρT2 : List RawFam) : Prop :=
  ∀ (i : Nat), RawFamOrdAt k (ρT1.getD i botRawFam) (ρT2.getD i botRawFam)

def RawEnvEqUpTo (k : Nat) (ρT1 ρT2 : List RawFam) : Prop :=
  ∀ (i : Nat), RawFamEqUpTo k (ρT1.getD i botRawFam) (ρT2.getD i botRawFam)

theorem RawEnvOrdAt.refl (k : Nat) (ρT : List RawFam) : RawEnvOrdAt k ρT ρT :=
  fun i => RawFamOrdAt.refl k (ρT.getD i botRawFam)

theorem RawEnvEqUpTo.refl (k : Nat) (ρT : List RawFam) : RawEnvEqUpTo k ρT ρT :=
  fun i => RawFamEqUpTo.refl k (ρT.getD i botRawFam)

theorem RawEnvEqUpTo.symm {k : Nat} {ρT1 ρT2 : List RawFam} (h : RawEnvEqUpTo k ρT1 ρT2) :
    RawEnvEqUpTo k ρT2 ρT1 :=
  fun i => (h i).symm

theorem RawEnvEqUpTo.toOrd {k : Nat} {ρT1 ρT2 : List RawFam} (h : RawEnvEqUpTo k ρT1 ρT2) :
    RawEnvOrdAt k ρT1 ρT2 :=
  fun i => (h i).toOrd

theorem RawEnvOrdAt.toEqLt {j k : Nat} {ρT1 ρT2 : List RawFam} (hjk : j < k)
    (h : RawEnvOrdAt k ρT1 ρT2) : RawEnvEqUpTo j ρT1 ρT2 :=
  fun i => (h i).toEqLt hjk

theorem RawEnvEqUpTo.antiLe {j k : Nat} {ρT1 ρT2 : List RawFam} (hjk : j ≤ k)
    (h : RawEnvEqUpTo k ρT1 ρT2) : RawEnvEqUpTo j ρT1 ρT2 :=
  fun i => (h i).antiLe hjk

theorem RawEnvOrdAt.cons {k : Nat} {r1 r2 : RawFam} {ρT1 ρT2 : List RawFam}
    (hr : RawFamOrdAt k r1 r2) (henv : RawEnvOrdAt k ρT1 ρT2) :
    RawEnvOrdAt k (r1 :: ρT1) (r2 :: ρT2)
  | 0 => hr
  | i + 1 => henv i

theorem RawEnvEqUpTo.cons {k : Nat} {r1 r2 : RawFam} {ρT1 ρT2 : List RawFam}
    (hr : RawFamEqUpTo k r1 r2) (henv : RawEnvEqUpTo k ρT1 ρT2) :
    RawEnvEqUpTo k (r1 :: ρT1) (r2 :: ρT2)
  | 0 => hr
  | i + 1 => henv i

def RawRowEnvOrdAt (k : Nat) (ρR1 ρR2 : List RawSchema) : Prop :=
  ∀ (r : Nat),
    match ρR1[r]?, ρR2[r]? with
    | none, none => True
    | some s1, some s2 => RawSchemaOrdAt k s1 s2
    | _, _ => False

def RawRowEnvEqUpTo (k : Nat) (ρR1 ρR2 : List RawSchema) : Prop :=
  ∀ (r : Nat),
    match ρR1[r]?, ρR2[r]? with
    | none, none => True
    | some s1, some s2 => RawSchemaEqUpTo k s1 s2
    | _, _ => False

theorem RawRowEnvOrdAt.refl (k : Nat) (ρR : List RawSchema) : RawRowEnvOrdAt k ρR ρR := by
  intro r
  cases ρR[r]?
  · trivial
  · exact RawSchemaOrdAt.refl k _

theorem RawRowEnvEqUpTo.refl (k : Nat) (ρR : List RawSchema) : RawRowEnvEqUpTo k ρR ρR := by
  intro r
  cases ρR[r]?
  · trivial
  · exact RawSchemaEqUpTo.refl k _

theorem RawRowEnvEqUpTo.symm {k : Nat} {ρR1 ρR2 : List RawSchema}
    (h : RawRowEnvEqUpTo k ρR1 ρR2) : RawRowEnvEqUpTo k ρR2 ρR1 := by
  intro r
  have hr := h r
  cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
  · trivial
  · simp [h1, h2] at hr
  · simp [h1, h2] at hr
  · simp only [h1, h2] at hr ⊢
    exact hr.symm

theorem RawRowEnvEqUpTo.toOrd {k : Nat} {ρR1 ρR2 : List RawSchema}
    (h : RawRowEnvEqUpTo k ρR1 ρR2) : RawRowEnvOrdAt k ρR1 ρR2 := by
  intro r
  have hr := h r
  cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
  · trivial
  · simp [h1, h2] at hr
  · simp [h1, h2] at hr
  · simp only [h1, h2] at hr ⊢
    exact hr.toOrd

theorem RawRowEnvOrdAt.toEqLt {j k : Nat} {ρR1 ρR2 : List RawSchema} (hjk : j < k)
    (h : RawRowEnvOrdAt k ρR1 ρR2) : RawRowEnvEqUpTo j ρR1 ρR2 := by
  intro r
  have hr := h r
  cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
  · trivial
  · simp [h1, h2] at hr
  · simp [h1, h2] at hr
  · simp only [h1, h2] at hr ⊢
    exact hr.toEqLt hjk

theorem RawRowEnvEqUpTo.antiLe {j k : Nat} {ρR1 ρR2 : List RawSchema} (hjk : j ≤ k)
    (h : RawRowEnvEqUpTo k ρR1 ρR2) : RawRowEnvEqUpTo j ρR1 ρR2 := by
  intro r
  have hr := h r
  cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
  · trivial
  · simp [h1, h2] at hr
  · simp [h1, h2] at hr
  · simp only [h1, h2] at hr ⊢
    exact hr.antiLe hjk

theorem RawRowEnvOrdAt.cons {k : Nat} {s1 s2 : RawSchema} {ρR1 ρR2 : List RawSchema}
    (hs : RawSchemaOrdAt k s1 s2) (henv : RawRowEnvOrdAt k ρR1 ρR2) :
    RawRowEnvOrdAt k (s1 :: ρR1) (s2 :: ρR2)
  | 0 => hs
  | r + 1 => henv r

theorem RawRowEnvEqUpTo.cons {k : Nat} {s1 s2 : RawSchema} {ρR1 ρR2 : List RawSchema}
    (hs : RawSchemaEqUpTo k s1 s2) (henv : RawRowEnvEqUpTo k ρR1 ρR2) :
    RawRowEnvEqUpTo k (s1 :: ρR1) (s2 :: ρR2)
  | 0 => hs
  | r + 1 => henv r

private theorem lex2_lt_k {j k b1 b2 : Nat} (hj : j < k) :
    Prod.Lex Nat.lt Nat.lt (j, b1) (k, b2) :=
  .left _ _ hj

private theorem lex2_le_sub {j k : Nat} {t' t : Ty} (hj : j ≤ k) (hm : tyMeasure t' < tyMeasure t) :
    Prod.Lex Nat.lt Nat.lt (j, tyMeasure t') (k, tyMeasure t) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    exact .right _ hm

private theorem lex3_lt_k' {j k a1 b1 a2 b2 : Nat} (hj : j < k) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, a1, b1) (k, a2, b2) :=
  .left _ _ hj

private theorem lex3_top' {j k : Nat} {t : Ty} (hnot : t ≠ .top) (hj : j ≤ k) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, topBit .top, tyMeasure .top) (k, topBit t, tyMeasure t) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    have htb : topBit t = 1 := by cases t <;> first | contradiction | rfl
    rw [htb]
    exact .right _ (.left _ _ Nat.zero_lt_one)

private theorem lex3_le_sub' {j k : Nat} {t' t : Ty} (hnot : t ≠ .top) (hj : j ≤ k)
    (hm : tyMeasure t' < tyMeasure t) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (j, topBit t', tyMeasure t') (k, topBit t, tyMeasure t) := by
  by_cases hlt : j < k
  · exact .left _ _ hlt
  · have heq : j = k := by omega
    subst heq
    have htb : topBit t = 1 := by cases t <;> first | contradiction | rfl
    rw [htb]
    by_cases htop' : t' = .top
    · subst htop'
      exact .right _ (.left _ _ Nat.zero_lt_one)
    · have htb' : topBit t' = 1 := by cases t' <;> first | contradiction | rfl
      rw [htb']
      exact .right _ (.right _ hm)

theorem rawInterp_mono_env {Δ : Adts} {R : Refines}
    (k : Nat) {ρT1 ρT2 : List RawFam} {ρK : List PString} {ρR1 ρR2 : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hT : RawEnvOrdAt k ρT1 ρT2)
    (hR : RawRowEnvOrdAt k ρR1 ρR2)
    (h : rawInterp Δ R k ρT1 ρK ρR1 γ1 α1 t w v1 v2) :
    rawInterp Δ R k ρT2 ρK ρR2 γ1 α1 t w v1 v2 :=
  match t with
  | .bot => by rw [rawInterp_bot] at h; exact False.elim h
  | .num => by rw [rawInterp_num] at h ⊢; exact h
  | .str => by rw [rawInterp_str] at h ⊢; exact h
  | .singStr ck => by rw [rawInterp_singStr] at h ⊢; exact h
  | .bool => by rw [rawInterp_bool] at h ⊢; exact h
  | .nothing => by rw [rawInterp_nothing] at h ⊢; exact h
  | .top => by rw [rawInterp_top_env] at h ⊢; exact h
  | .tvar i => by
    rw [rawInterp_tvar] at h ⊢
    exact (hT i).2 w v1 v2 h
  | .arrow ps r => by
    rw [rawInterp_arrow] at h ⊢
    rcases h with ⟨hsh, hf1, hf2, hbody⟩
    refine ⟨hsh, hf1, hf2, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs
      have hlt : j' < k' + 1 := Nat.lt_succ_of_le hj
      have hTeq : RawEnvEqUpTo j' ρT1 ρT2 := hT.toEqLt hlt
      have hReq : RawRowEnvEqUpTo j' ρR1 ρR2 := hR.toEqLt hlt
      have hargs1 : ∀ (i : Nat) (hp : i < ps.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
          rawInterp Δ R j' ρT1 ρK ρR1 γ1 (vs1 :: α1) ps[i] (trunc1 wj) vs1[i] vs2[i] := by
        intro i hp h1 h2
        exact rawInterp_mono_env j' ps[i] hTeq.symm.toOrd hReq.symm.toOrd (hargs i hp h1 h2)
      have hexpr := hbody j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs1
      refine exprRelWith_congr_full (fun _ _ _ _ _ he => he) ?_ hexpr
      intro m hm wm u1 u2 hr1
      have hmle : m ≤ k' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
      simp only [hmle, ↓reduceDIte] at hr1 ⊢
      by_cases hmlt : m < k' + 1
      · exact rawInterp_mono_env m r (hT.toEqLt hmlt).toOrd (hR.toEqLt hmlt).toOrd hr1
      · have hmeq : m = k' + 1 := by omega
        subst hmeq
        exact rawInterp_mono_env (k' + 1) r hT hR hr1
  | .meth s fn => by
    rw [rawInterp_meth] at h ⊢
    rcases h with ⟨hsh, hmv, hbody⟩
    refine ⟨hsh, hmv, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself2
      have hlt : j' < k' + 1 := Nat.lt_succ_of_le hj
      have hTeq : RawEnvEqUpTo j' ρT1 ρT2 := hT.toEqLt hlt
      have hReq : RawRowEnvEqUpTo j' ρR1 ρR2 := hR.toEqLt hlt
      have hself1 := rawInterp_mono_env j' s hTeq.symm.toOrd hReq.symm.toOrd hself2
      have hfn1 := hbody ar b1 b2 hv1 hv2 j' hj wj hwj self1 self2 hself1
      exact rawInterp_mono_env j' fn hTeq.toOrd hReq.toOrd hfn1
  | .forall_ b => by
    rw [rawInterp_forall] at h ⊢
    exact ⟨h.1, fun Rf htop =>
      rawInterp_mono_env k b (RawEnvOrdAt.cons (RawFamOrdAt.refl k Rf.rel) hT) hR (h.2 Rf htop)⟩
  | .forallKey avoid b => by
    rw [rawInterp_forallKey] at h ⊢
    exact ⟨h.1, fun s hap => rawInterp_mono_env k b hT hR (h.2 s hap)⟩
  | .forallRow avoid b => by
    rw [rawInterp_forallRow] at h ⊢
    exact ⟨h.1, fun rs hord hdist hap htopE htopT =>
      rawInterp_mono_env k b hT (RawRowEnvOrdAt.cons (RawSchemaOrdAt.refl k rs.toRaw) hR)
        (h.2 rs hord hdist hap htopE htopT)⟩
  | .mu body => by
    rw [rawInterp_mu] at h ⊢
    rcases h with ⟨htop0, hlfp⟩
    refine ⟨htop0, fun P hclosed2 => hlfp P (fun wk u1 u2 htopK hbody1 => ?_)⟩
    have hPrevEq : ∀ (j : Nat) (hj : j < k) (wj : World j) (x1 x2 : DynExpr),
        rawInterp Δ R j ρT1 ρK ρR1 γ1 α1 (.mu body) wj x1 x2 ↔
        rawInterp Δ R j ρT2 ρK ρR2 γ1 α1 (.mu body) wj x1 x2 := by
      intro j hj wj x1 x2
      have hTeq := hT.toEqLt hj
      have hReq := hR.toEqLt hj
      exact ⟨rawInterp_mono_env j (.mu body) hTeq.toOrd hReq.toOrd,
             rawInterp_mono_env j (.mu body) hTeq.symm.toOrd hReq.symm.toOrd⟩
    have hExtOrd : RawFamOrdAt k
        (extMuRaw k (fun j _ => rawInterp Δ R j ρT1 ρK ρR1 γ1 α1 (.mu body)) P)
        (extMuRaw k (fun j _ => rawInterp Δ R j ρT2 ρK ρR2 γ1 α1 (.mu body)) P) := by
      refine ⟨fun j hj wj x1 x2 => ?_, fun wk' x1 x2 hx => ?_⟩
      · simp only [extMuRaw_lt _ _ hj]
        exact hPrevEq j hj wj x1 x2
      · simpa only [extMuRaw_eq] using hx
    exact hclosed2 wk u1 u2 htopK (rawInterp_mono_env k body (RawEnvOrdAt.cons hExtOrd hT) hR hbody1)
  | .tuple ts => by
    rw [rawInterp_tuple] at h ⊢
    rcases h with ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
    exact ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2,
      fun i ht h1 h2 => rawInterp_mono_env k ts[i] hT hR (helems i ht h1 h2)⟩
  | .record fs => by
    rw [rawInterp_record] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, fun col ft hlk => ?_⟩
    obtain ⟨fv1, fv2, hlk1, hlk2, hft⟩ := hfields col ft hlk
    have _ := tyMeasure_lt_of_lookupField hlk
    exact ⟨fv1, fv2, hlk1, hlk2, rawInterp_mono_env k ft hT hR hft⟩
  | .openRec (.mk es tl ord) => by
    rw [rawInterp_openRec_iff] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hselfCl⟩
    have hCanMethImp : ∀ defs1 col,
        openRecCanBeMeth Δ R ρT1 ρK ρR1 γ1 α1 es tl defs1 col →
        openRecCanBeMeth Δ R ρT2 ρK ρR2 γ1 α1 es tl defs1 col := by
      intro defs1 col hcm
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        simp only [openRecCanBeMeth, hlk] at hcm ⊢
        rcases hcm with ⟨w0, ar, d1, d2, hd, hr0⟩
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        cases k with
        | zero =>
          exact ⟨w0, ar, d1, d2, hd, rawInterp_mono_env 0 ft hT hR hr0⟩
        | succ k' =>
          exact ⟨w0, ar, d1, d2, hd,
            rawInterp_mono_env 0 ft (hT.toEqLt (Nat.zero_lt_succ k')).toOrd
              (hR.toEqLt (Nat.zero_lt_succ k')).toOrd hr0⟩
      | none =>
        simp only [openRecCanBeMeth, hlk] at hcm ⊢
        cases tl with
        | closed | slush _ => exact hcm
        | rvar r =>
          have hrr := hR r
          cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
          · simp [h1] at hcm
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr hcm ⊢
            have hcol := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col <;>
              cases hlk2 : lookupRawKey s2.entries col
            · simp [hlk1] at hcm
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · simp only [RawOptFamOrdAt, hlk1, hlk2] at hcol hcm ⊢
              exact hcol.semCanBeMeth hcm
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, ?_, ?_⟩
    · intro col P2 hfa2
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        simp only [openRecFieldAt, hlk] at hfa2
        rcases Option.some.inj hfa2 with rfl
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        obtain ⟨fv1, fv2, hlk1, hlk2, hdisj⟩ :=
          hdata col (rawInterp Δ R k ρT1 ρK ρR1 γ1 α1 ft w) (by simp [openRecFieldAt, hlk])
        refine ⟨fv1, fv2, hlk1, hlk2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, hp1⟩ | ⟨ar, b1, b2, hf1, hf2, hcm⟩
        · exact Or.inl ⟨hm1, hm2, rawInterp_mono_env k ft hT hR hp1⟩
        · exact Or.inr ⟨ar, b1, b2, hf1, hf2, hCanMethImp (wBase w).defs1 col hcm⟩
      | none =>
        cases tl with
        | closed | slush _ => simp [openRecFieldAt, hlk] at hfa2
        | rvar r =>
          simp only [openRecFieldAt, hlk] at hfa2
          have hrr := hR r
          cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
          · simp [h2] at hfa2
          · simp [h1, h2] at hrr
          · simp [h1, h2] at hrr
          · rename_i s1 s2
            simp only [h1, h2] at hrr hfa2
            have hcol := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col <;>
              cases hlk2 : lookupRawKey s2.entries col
            · simp [hlk2] at hfa2
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · simp only [RawOptFamOrdAt, hlk1, hlk2, Option.map] at hcol hfa2
              rcases Option.some.inj hfa2 with rfl
              rename_i rf1 rf2
              obtain ⟨fv1, fv2, hf1, hf2, hdisj⟩ :=
                hdata col (rf1 k w) (by simp [openRecFieldAt, hlk, h1, hlk1])
              refine ⟨fv1, fv2, hf1, hf2, ?_⟩
              rcases hdisj with ⟨hm1, hm2, hp1⟩ | ⟨ar, b1, b2, he1, he2, hcm⟩
              · exact Or.inl ⟨hm1, hm2, hcol.2 w fv1 fv2 hp1⟩
              · exact Or.inr ⟨ar, b1, b2, he1, he2, hCanMethImp (wBase w).defs1 col hcm⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        have hTeq0 : RawEnvEqUpTo k' ρT1 ρT2 := hT.toEqLt (Nat.lt_succ_self k')
        have hReq0 : RawRowEnvEqUpTo k' ρR1 ρR2 := hR.toEqLt (Nat.lt_succ_self k')
        have hCanMethBwd : ∀ defs1 col,
            openRecCanBeMeth Δ R ρT2 ρK ρR2 γ1 α1 es tl defs1 col →
            openRecCanBeMeth Δ R ρT1 ρK ρR1 γ1 α1 es tl defs1 col := by
          intro defs1 col hcm2
          cases hlk : lookupKeyFieldSyntax ρK es col with
          | some ft =>
            simp only [openRecCanBeMeth, hlk] at hcm2 ⊢
            rcases hcm2 with ⟨w0, ar, d1, d2, hd, hr2⟩
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            exact ⟨w0, ar, d1, d2, hd,
              rawInterp_mono_env 0 ft (hTeq0.antiLe (Nat.zero_le k')).symm.toOrd
                (hReq0.antiLe (Nat.zero_le k')).symm.toOrd hr2⟩
          | none =>
            simp only [openRecCanBeMeth, hlk] at hcm2 ⊢
            cases tl with
            | closed | slush _ => exact hcm2
            | rvar r =>
              have hrr := hR r
              cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
              · simp [h2] at hcm2
              · simp [h1, h2] at hrr
              · simp [h1, h2] at hrr
              · rename_i s1 s2
                simp only [h1, h2] at hrr hcm2 ⊢
                have hcol := hrr.1 col
                cases hlk1 : lookupRawKey s1.entries col <;>
                  cases hlk2 : lookupRawKey s2.entries col
                · simp [hlk2] at hcm2
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · simp only [RawOptFamOrdAt, hlk1, hlk2] at hcol hcm2 ⊢
                  exact (hcol.semCanBeMeth_iff_of_pos).mpr hcm2
        have hFieldEq : ∀ (m : Nat) (hm : m ≤ k') (wm : World m) (col : PString),
            (∀ P2, openRecFieldAt Δ R ρT2 ρK ρR2 γ1 α1 es tl m wm col = some P2 →
              ∃ P1, openRecFieldAt Δ R ρT1 ρK ρR1 γ1 α1 es tl m wm col = some P1 ∧
                (∀ x1 x2, P1 x1 x2 ↔ P2 x1 x2)) ∧
            (∀ P1, openRecFieldAt Δ R ρT1 ρK ρR1 γ1 α1 es tl m wm col = some P1 →
              ∃ P2, openRecFieldAt Δ R ρT2 ρK ρR2 γ1 α1 es tl m wm col = some P2 ∧
                (∀ x1 x2, P1 x1 x2 ↔ P2 x1 x2)) := by
          intro m hm wm col
          have hTm := hTeq0.antiLe hm
          have hRm := hReq0.antiLe hm
          cases hlk : lookupKeyFieldSyntax ρK es col with
          | some ft =>
            simp only [openRecFieldAt, hlk]
            have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
            have hiff : ∀ x1 x2,
                rawInterp Δ R m ρT1 ρK ρR1 γ1 α1 ft wm x1 x2 ↔
                rawInterp Δ R m ρT2 ρK ρR2 γ1 α1 ft wm x1 x2 :=
              fun x1 x2 =>
                ⟨rawInterp_mono_env m ft hTm.toOrd hRm.toOrd,
                 rawInterp_mono_env m ft hTm.symm.toOrd hRm.symm.toOrd⟩
            constructor
            · intro P2 h2; rcases Option.some.inj h2 with rfl; exact ⟨_, rfl, hiff⟩
            · intro P1 h1; rcases Option.some.inj h1 with rfl; exact ⟨_, rfl, hiff⟩
          | none =>
            simp only [openRecFieldAt, hlk]
            cases tl with
            | closed | slush _ =>
              exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
            | rvar r =>
              have hrr := hRm r
              cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
              · exact ⟨fun _ h => by simp [h2] at h, fun _ h => by simp [h1] at h⟩
              · simp [h1, h2] at hrr
              · simp [h1, h2] at hrr
              · rename_i s1 s2
                simp only [h1, h2] at hrr ⊢
                have hcol := hrr.1 col
                cases hlk1 : lookupRawKey s1.entries col <;>
                  cases hlk2 : lookupRawKey s2.entries col
                · exact ⟨fun _ h => (by simp at h), fun _ h => (by simp at h)⟩
                · simp [RawOptFamEqUpTo, hlk1, hlk2] at hcol
                · simp [RawOptFamEqUpTo, hlk1, hlk2] at hcol
                · simp only [RawOptFamEqUpTo, hlk1, hlk2, Option.map] at hcol ⊢
                  rename_i rf1 rf2
                  have hiff : ∀ x1 x2, rf1 m wm x1 x2 ↔ rf2 m wm x1 x2 :=
                    fun x1 x2 => hcol m (Nat.le_refl m) wm x1 x2
                  constructor
                  · intro P2 h2; rcases Option.some.inj h2 with rfl; exact ⟨_, rfl, hiff⟩
                  · intro P1 h1; rcases Option.some.inj h1 with rfl; exact ⟨_, rfl, hiff⟩
        intro j' hj wj hwj id1' id2' uvs1 uvs2 hidRel hdistU hkeysU hshU huvs2
        have huvs1 : ∀ (uIdx : Nat) (hu1 : uIdx < uvs1.length) (hu2 : uIdx < uvs2.length),
            ∃ P_u,
              openRecFieldAt Δ R ρT1 ρK ρR1 γ1 α1 es tl j' wj uvs1[uIdx].1 = some P_u ∧
              ((isDynMethVal uvs1[uIdx].2 = false ∧ isDynMethVal uvs2[uIdx].2 = false ∧
                P_u uvs1[uIdx].2 uvs2[uIdx].2) ∨
               (∃ ar ub1 ub2,
                 uvs1[uIdx].2 = .methVal (.lam ar ub1) ∧
                 uvs2[uIdx].2 = .methVal (.lam ar ub2) ∧
                 openRecCanBeMeth Δ R ρT1 ρK ρR1 γ1 α1 es tl (wBase wj).defs1 uvs1[uIdx].1 ∧
                 ∀ (i' : Nat) (hi : i' ≤ j') (wi : World i'),
                   WExt i' (truncLe hi wj) wi →
                   ∀ (s1 s2 : DynExpr),
                     rawInterp Δ R i' ρT1 ρK ρR1 γ1 α1 (.openRec (.mk es tl ord)) wi s1 s2 →
                     ∀ P_ui, openRecFieldAt Δ R ρT1 ρK ρR1 γ1 α1 es tl i' wi uvs1[uIdx].1 = some P_ui →
                       P_ui (bindDynMethodSelf Δ s1 (.lam ar ub1))
                         (bindDynMethodSelf Δ s2 (.lam ar ub2)))) := by
          intro uIdx hu1 hu2
          obtain ⟨Pu2, hfaU2, hdisjU⟩ := huvs2 uIdx hu1 hu2
          obtain ⟨Pu1, hfaU1, hiffU⟩ := (hFieldEq j' hj wj uvs1[uIdx].1).1 Pu2 hfaU2
          refine ⟨Pu1, hfaU1, ?_⟩
          rcases hdisjU with ⟨hm1, hm2, hp2⟩ | ⟨ar, ub1, ub2, he1, he2, hcmU2, hcb2⟩
          · exact Or.inl ⟨hm1, hm2, (hiffU _ _).mpr hp2⟩
          · refine Or.inr ⟨ar, ub1, ub2, he1, he2, hCanMethBwd (wBase wj).defs1 _ hcmU2, ?_⟩
            intro i' hi wi hwi s1 s2 hs1 Pui1 hfaUi1
            have hiK : i' ≤ k' := Nat.le_trans hi hj
            have hs2 := rawInterp_mono_env i' (.openRec (.mk es tl ord))
              (hTeq0.antiLe hiK).toOrd (hReq0.antiLe hiK).toOrd hs1
            obtain ⟨Pui2, hfaUi2, hiffUi⟩ := (hFieldEq i' hiK wi uvs1[uIdx].1).2 Pui1 hfaUi1
            exact (hiffUi _ _).mpr (hcb2 i' hi wi hwi s1 s2 hs2 Pui2 hfaUi2)
        intro col Pj2 fn1 fn2 hfaJ2 hlkF1 hlkF2
        obtain ⟨Pj1, hfaJ1, hiffJ⟩ := (hFieldEq j' hj wj col).1 Pj2 hfaJ2
        exact (hiffJ _ _).mp
          (hselfCl j' hj wj hwj id1' id2' uvs1 uvs2
            hidRel hdistU hkeysU hshU huvs1 col Pj1 fn1 fn2 hfaJ1 hlkF1 hlkF2)
  | .row (.mk es tl ord) => by
    rw [rawInterp_row] at h ⊢
    rcases h with ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hent, htail⟩
    refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, ?_, ?_⟩
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hent col ft hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_mono_env k ft hT hR hft⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro col fv1 fv2 hnone h1 h2
        exact rawInterp_mono_env k ut hT hR (htail col fv1 fv2 hnone h1 h2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        have hrr := hR r
        cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
        · simp only [h1] at htail; exact htail
        · simp [h1, h2] at hrr
        · simp [h1, h2] at hrr
        · rename_i s1 s2
          dsimp only
          simp only [h1, h2] at hrr
          simp only [h1] at htail
          refine ⟨?_, ?_⟩
          · intro col rf2 hnone hlk2
            have hcol := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · rename_i rf1
              simp only [RawOptFamOrdAt, hlk1, hlk2] at hcol
              obtain ⟨fv1, fv2, hf1, hf2, hrf1⟩ := htail.1 col rf1 hnone hlk1
              exact ⟨fv1, fv2, hf1, hf2, hcol.2 w fv1 fv2 hrf1⟩
          · have ht := hrr.2
            cases ht1 : s1.tail <;> cases ht2 : s2.tail
            · simp only [ht1] at htail
              intro col fv1 hlkF
              rcases htail.2 col fv1 hlkF with hhit | hmiss
              · exact Or.inl hhit
              · refine Or.inr ?_
                have hcol := hrr.1 col
                cases hlk1 : lookupRawKey s1.entries col <;>
                  cases hlk2 : lookupRawKey s2.entries col
                · simp [hlk1] at hmiss
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · rfl
            · simp [ht1, ht2] at ht
            · simp [ht1, ht2] at ht
            · simp only [ht1, ht2] at ht
              simp only [ht1] at htail
              intro col fv1 fv2 hnone hnone2 hf1 hf2
              have hnone1 : lookupRawKey s1.entries col = none := by
                have hcol := hrr.1 col
                cases hlk1 : lookupRawKey s1.entries col
                · rfl
                · simp [RawOptFamOrdAt, hlk1, hnone2] at hcol
              exact ht.2 w fv1 fv2 (htail.2 col fv1 fv2 hnone hnone1 hf1 hf2)
  | .table (.mk es tl ord) => by
    rw [rawInterp_table] at h ⊢
    rcases h with ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hent, htail⟩
    refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, ?_, ?_, ?_⟩
    · intro ho
      obtain ⟨htlC, hcolsEq, hcells⟩ := hord ho
      refine ⟨htlC, hcolsEq, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
      have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
        tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
      exact rawInterp_mono_env k es[cIdx].2 hT hR (hcells cIdx hc he rIdx hr1 hr2 hc1 hc2)
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨cIdx, hc, hceq, hcells⟩ := hent col ft hlk
      exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
        rawInterp_mono_env k ft hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro cIdx hc hnone rIdx hr1 hr2 hc1 hc2
        exact rawInterp_mono_env k ut hT hR (htail cIdx hc hnone rIdx hr1 hr2 hc1 hc2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        have hrr := hR r
        cases h1 : ρR1[r]? <;> cases h2 : ρR2[r]?
        · simp only [h1] at htail; exact htail
        · simp [h1, h2] at hrr
        · simp [h1, h2] at hrr
        · rename_i s1 s2
          dsimp only
          simp only [h1, h2] at hrr
          simp only [h1] at htail
          refine ⟨?_, ?_⟩
          · intro col rf2 hnone hlk2
            have hcol := hrr.1 col
            cases hlk1 : lookupRawKey s1.entries col
            · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
            · rename_i rf1
              simp only [RawOptFamOrdAt, hlk1, hlk2] at hcol
              obtain ⟨cIdx, hc, hceq, hcells⟩ := htail.1 col rf1 hnone hlk1
              exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
                hcol.2 w _ _ (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · have ht := hrr.2
            cases ht1 : s1.tail <;> cases ht2 : s2.tail
            · simp only [ht1] at htail
              intro cIdx hc
              rcases htail.2 cIdx hc with hhit | hmiss
              · exact Or.inl hhit
              · refine Or.inr ?_
                have hcol := hrr.1 cols[cIdx]
                cases hlk1 : lookupRawKey s1.entries cols[cIdx] <;>
                  cases hlk2 : lookupRawKey s2.entries cols[cIdx]
                · simp [hlk1] at hmiss
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · simp [RawOptFamOrdAt, hlk1, hlk2] at hcol
                · rfl
            · simp [ht1, ht2] at ht
            · simp [ht1, ht2] at ht
            · simp only [ht1, ht2] at ht
              simp only [ht1] at htail
              intro cIdx hc hnone hnone2 rIdx hr1 hr2 hc1 hc2
              have hnone1 : lookupRawKey s1.entries cols[cIdx] = none := by
                have hcol := hrr.1 cols[cIdx]
                cases hlk1 : lookupRawKey s1.entries cols[cIdx]
                · rfl
                · simp [RawOptFamOrdAt, hlk1, hnone2] at hcol
              exact ht.2 w _ _ (htail.2 cIdx hc hnone hnone1 rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    rw [rawInterp_ref] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, href, htopR⟩
    refine ⟨l1, l2, hv1, hv2, HasRefInvRaw.congr ?_ href, htopR⟩
    intro j hj wj u1 u2
    simp only [hj, ↓reduceDIte]
    have hTeq := hT.toEqLt hj
    have hReq := hR.toEqLt hj
    exact ⟨rawInterp_mono_env j elemTy hTeq.toOrd hReq.toOrd,
           rawInterp_mono_env j elemTy hTeq.symm.toOrd hReq.symm.toOrd⟩
  | .rawArray elemTy => by
    rw [rawInterp_rawArray] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, harr, htopA⟩
    refine ⟨l1, l2, hv1, hv2, HasArrInvRaw.congr ?_ harr, htopA⟩
    intro j hj wj u1 u2
    simp only [hj, ↓reduceDIte]
    have hTeq := hT.toEqLt hj
    have hReq := hR.toEqLt hj
    exact ⟨rawInterp_mono_env j elemTy hTeq.toOrd hReq.toOrd,
           rawInterp_mono_env j elemTy hTeq.symm.toOrd hReq.symm.toOrd⟩
  | .data adtId args => by
    rw [rawInterp_data] at h ⊢
    rcases h with ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
    refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
    · cases hargs : args with
      | nil => trivial
      | cons hd tlA =>
        cases htlA : tlA with
        | cons _ _ => trivial
        | nil =>
          rcases hd with ⟨vr, elemTy⟩
          simp only [hargs, htlA] at hlist
          intro hcond
          obtain ⟨pairs, hpairs, hpRel⟩ := hlist hcond
          have _ : tyMeasure elemTy < 1 + tyVarsMeasure args := by
            simp [hargs, htlA, tyVarsMeasure]; omega
          exact ⟨pairs, hpairs, fun p hp =>
            rawInterp_mono_env k elemTy hT hR (hpRel p hp)⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        rcases hfields with ⟨hfRel, htopD⟩
        refine ⟨fun i hf h1 h2 => ?_, htopD⟩
        have hArgOrd : RawEnvOrdAt k'
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR1 γ1 α1 argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR2 γ1 α1 argTy wm u1 u2 else False)) := by
          intro idx
          by_cases hidx : idx < args.length
          · have hg1 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR1 γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR1 γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR2 γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR2 γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            refine ⟨fun j hj wj x1 x2 => ?_, fun wk x1 x2 hx => ?_⟩
            · have hlt : j < k' + 1 := Nat.lt_trans hj (Nat.lt_succ_self k')
              simp only [hlt, ↓reduceDIte]
              have hTj := hT.toEqLt hlt
              have hRj := hR.toEqLt hlt
              exact ⟨rawInterp_mono_env j args[idx].2 hTj.toOrd hRj.toOrd,
                     rawInterp_mono_env j args[idx].2 hTj.symm.toOrd hRj.symm.toOrd⟩
            · have hlt : k' < k' + 1 := Nat.lt_succ_self k'
              simp only [hlt, ↓reduceDIte] at hx ⊢
              exact rawInterp_mono_env k' args[idx].2 (hT.toEqLt hlt).toOrd (hR.toEqLt hlt).toOrd hx
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            have hg1 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT1 ρK ρR1 γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT2 ρK ρR2 γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg1, hg2]
            exact RawFamOrdAt.refl k' botRawFam
        exact rawInterp_mono_env k' vdecl.fields[i].2 hArgOrd (RawRowEnvOrdAt.refl k' []) (hfRel i hf h1 h2)
  | .refine rId _ valArgs u => by
    rw [rawInterp_refine] at h ⊢
    exact ⟨rawInterp_mono_env k u hT hR h.1, h.2⟩
  | .union a b => by
    rw [rawInterp_union] at h ⊢
    rcases h with ha | hb
    · exact Or.inl (rawInterp_mono_env k a hT hR ha)
    · exact Or.inr (rawInterp_mono_env k b hT hR hb)
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k; omega)
    | (apply lex2_le_sub (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       try (have := tyMeasure_lt_of_getElem_list (by assumption));
       omega)

theorem rawInterp_congr_env {Δ : Adts} {R : Refines} {k : Nat}
    {ρT1 ρT2 : List RawFam} {ρK : List PString} {ρR1 ρR2 : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hT : RawEnvEqUpTo k ρT1 ρT2)
    (hR : RawRowEnvEqUpTo k ρR1 ρR2) :
    rawInterp Δ R k ρT1 ρK ρR1 γ1 α1 t w v1 v2 ↔
    rawInterp Δ R k ρT2 ρK ρR2 γ1 α1 t w v1 v2 :=
  ⟨rawInterp_mono_env k t hT.toOrd hR.toOrd,
   rawInterp_mono_env k t hT.symm.toOrd hR.symm.toOrd⟩

def muRawFam (Δ : Adts) (R : Refines) (ρT : List RawFam) (ρK : List PString)
    (ρR : List RawSchema) (γ1 : List DynExpr) (α1 : List (List DynExpr)) (body : Ty) : RawFam :=
  fun m wm u1 u2 => rawInterp Δ R m ρT ρK ρR γ1 α1 (.mu body) wm u1 u2

theorem rawInterp_mu_unfold_iff {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {body : Ty}
    {w : World k} {v1 v2 : DynExpr} :
    rawInterp Δ R k ρT ρK ρR γ1 α1 (.mu body) w v1 v2 ↔
      (rawInterp Δ R k [] [] [] [] [] .top w v1 v2 ∧
       rawInterp Δ R k (muRawFam Δ R ρT ρK ρR γ1 α1 body :: ρT) ρK ρR γ1 α1 body w v1 v2) := by
  let prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop :=
    fun j _ wj u1 u2 => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body) wj u1 u2
  let L : World k → DynExpr → DynExpr → Prop :=
    fun wk u1 u2 => rawInterp Δ R k ρT ρK ρR γ1 α1 (.mu body) wk u1 u2
  have hExtEqL : RawFamEqUpTo k (extMuRaw k prev L) (muRawFam Δ R ρT ρK ρR γ1 α1 body) := by
    intro j hj wj u1 u2
    by_cases hlt : j < k
    · simp [extMuRaw_lt _ _ hlt, prev, muRawFam]
    · have heq : j = k := by omega
      subst heq
      simp [extMuRaw_eq, L, muRawFam]
  have hFoldL : ∀ (wk : World k) (u1 u2 : DynExpr),
      rawInterp Δ R k [] [] [] [] [] .top wk u1 u2 →
      rawInterp Δ R k (extMuRaw k prev L :: ρT) ρK ρR γ1 α1 body wk u1 u2 →
      L wk u1 u2 := by
    intro wk u1 u2 htopK hbodyL
    dsimp only [L]
    rw [rawInterp_mu]
    refine ⟨htopK, fun P hclosedP => ?_⟩
    have hLP : ∀ (wk' : World k) (x1 x2 : DynExpr), L wk' x1 x2 → P wk' x1 x2 := by
      intro wk' x1 x2 hL'
      dsimp only [L] at hL'
      rw [rawInterp_mu] at hL'
      exact hL'.2 P hclosedP
    have hOrdLP : RawFamOrdAt k (extMuRaw k prev L) (extMuRaw k prev P) := by
      refine ⟨fun j hj wj x1 x2 => ?_, fun wk' x1 x2 hx => ?_⟩
      · simp [extMuRaw_lt _ _ hj]
      · simp only [extMuRaw_eq] at hx ⊢
        exact hLP wk' x1 x2 hx
    exact hclosedP wk u1 u2 htopK
      (rawInterp_mono_env k body (RawEnvOrdAt.cons hOrdLP (RawEnvOrdAt.refl k ρT))
        (RawRowEnvOrdAt.refl k ρR) hbodyL)
  constructor
  · intro hmu
    rw [rawInterp_mu] at hmu
    refine ⟨hmu.1, ?_⟩
    let Q : World k → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 =>
        rawInterp Δ R k [] [] [] [] [] .top wk u1 u2 ∧
        rawInterp Δ R k (extMuRaw k prev L :: ρT) ρK ρR γ1 α1 body wk u1 u2
    have hQL : ∀ (wk : World k) (x1 x2 : DynExpr), Q wk x1 x2 → L wk x1 x2 :=
      fun wk x1 x2 hq => hFoldL wk x1 x2 hq.1 hq.2
    have hOrdQL : RawFamOrdAt k (extMuRaw k prev Q) (extMuRaw k prev L) := by
      refine ⟨fun j hj wj x1 x2 => ?_, fun wk x1 x2 hx => ?_⟩
      · simp [extMuRaw_lt _ _ hj]
      · simp only [extMuRaw_eq] at hx ⊢
        exact hQL wk x1 x2 hx
    have hQclosed : ∀ (wk : World k) (u1 u2 : DynExpr),
        rawInterp Δ R k [] [] [] [] [] .top wk u1 u2 →
        rawInterp Δ R k (extMuRaw k prev Q :: ρT) ρK ρR γ1 α1 body wk u1 u2 →
        Q wk u1 u2 := by
      intro wk u1 u2 htopK hbodyQ
      exact ⟨htopK, rawInterp_mono_env k body
        (RawEnvOrdAt.cons hOrdQL (RawEnvOrdAt.refl k ρT)) (RawRowEnvOrdAt.refl k ρR) hbodyQ⟩
    have hQw : Q w v1 v2 := hmu.2 Q hQclosed
    exact (rawInterp_congr_env
      (RawEnvEqUpTo.cons hExtEqL (RawEnvEqUpTo.refl k ρT))
      (RawRowEnvEqUpTo.refl k ρR)).mp hQw.2
  · rintro ⟨htop0, hbodyMu⟩
    have hbodyExt := (rawInterp_congr_env
      (RawEnvEqUpTo.cons hExtEqL.symm (RawEnvEqUpTo.refl k ρT))
      (RawRowEnvEqUpTo.refl k ρR)).mp hbodyMu
    exact hFoldL w v1 v2 htop0 hbodyExt

theorem rawInterp_shape {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} :
    ∀ (t : Ty) {w : World k} {v1 v2 : DynExpr},
      (∀ i, ∀ (wk : World k) (u1 u2 : DynExpr),
        (ρT.getD i botRawFam) k wk u1 u2 → ValShapeSim (wBase wk).allocBij (wBase wk).locBij u1 u2) →
      rawInterp Δ R k ρT ρK ρR γ1 α1 t w v1 v2 →
      ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2
  | .bot, _, _, _, _, h => by rw [rawInterp_bot] at h; exact False.elim h
  | .num, _, _, _, _, h => by rw [rawInterp_num] at h; rcases h with ⟨n, rfl, rfl⟩; exact .lit (.num n)
  | .str, _, _, _, _, h => by rw [rawInterp_str] at h; rcases h with ⟨s, rfl, rfl⟩; exact .lit (.str s)
  | .singStr _, _, _, _, _, h => by rw [rawInterp_singStr] at h; rcases h with ⟨rfl, rfl⟩; exact .lit (.str _)
  | .bool, _, _, _, _, h => by rw [rawInterp_bool] at h; rcases h with ⟨b, rfl, rfl⟩; exact .lit (.bool b)
  | .nothing, _, _, _, _, h => by rw [rawInterp_nothing] at h; rcases h with ⟨rfl, rfl⟩; exact .lit .nothing
  | .tvar i, w, v1, v2, hT, h => by rw [rawInterp_tvar] at h; exact hT i w v1 v2 h
  | .top, _, _, _, _, h => by rw [rawInterp.eq_def] at h; exact h.1
  | .arrow _ _, _, _, _, _, h => by rw [rawInterp_arrow] at h; exact h.1
  | .meth _ _, _, _, _, _, h => by rw [rawInterp_meth] at h; exact h.1
  | .forall_ _, _, _, _, _, h => by rw [rawInterp_forall] at h; exact h.1
  | .forallKey _ _, _, _, _, _, h => by rw [rawInterp_forallKey] at h; exact h.1
  | .forallRow _ _, _, _, _, _, h => by rw [rawInterp_forallRow] at h; exact h.1
  | .mu _, _, _, _, _, h => by rw [rawInterp_mu] at h; have ht := h.1; rw [rawInterp.eq_def] at ht; exact ht.1
  | .tuple _, _, _, _, _, h => by rw [rawInterp_tuple] at h; exact h.1
  | .record _, _, _, _, _, h => by rw [rawInterp_record] at h; exact h.1
  | .openRec (.mk _ _ _), _, _, _, _, h => by rw [rawInterp_openRec_iff] at h; exact h.1
  | .row (.mk _ _ _), _, _, _, _, h => by rw [rawInterp_row] at h; exact h.1
  | .table (.mk _ _ _), _, _, _, _, h => by rw [rawInterp_table] at h; exact h.1
  | .ref _, _, _, _, _, h => by
    rw [rawInterp_ref] at h
    rcases h with ⟨l1, l2, rfl, rfl, href, _⟩
    exact .refVal href.locRel
  | .rawArray _, _, _, _, _, h => by
    rw [rawInterp_rawArray] at h
    rcases h with ⟨l1, l2, rfl, rfl, harr, _⟩
    exact .arrVal harr.locRel
  | .data _ _, _, _, _, _, h => by rw [rawInterp_data] at h; exact h.1
  | .refine _ _ _ u, _, _, _, hT, h => by rw [rawInterp_refine] at h; exact rawInterp_shape u hT h.1
  | .union a b, _, _, _, hT, h => by
    rw [rawInterp_union] at h
    rcases h with ha | hb
    · exact rawInterp_shape a hT ha
    · exact rawInterp_shape b hT hb

def truncFamAt (k0 : Nat) (Rf : SemTypeFam) : SemTypeFam where
  rel m wm u1 u2 := if m ≤ k0 then Rf.rel m wm u1 u2 else False
  mono {m _ _ _ _} hext h := by
    by_cases hm : m ≤ k0
    · simp only [hm, ↓reduceIte] at h ⊢
      exact Rf.mono hext h
    · simp only [hm, ↓reduceIte] at h
  anti {m _ _ _} h := by
    by_cases hm1 : m + 1 ≤ k0
    · have hm0 : m ≤ k0 := Nat.le_of_succ_le hm1
      simp only [hm1, hm0, ↓reduceIte] at h ⊢
      exact Rf.anti h
    · simp only [hm1, ↓reduceIte] at h
  shape {m _ _ _} h := by
    by_cases hm : m ≤ k0
    · simp only [hm, ↓reduceIte] at h
      exact Rf.shape h
    · simp only [hm, ↓reduceIte] at h

theorem truncFamAt_eq_upTo (k0 : Nat) (Rf : SemTypeFam) :
    RawFamEqUpTo k0 (truncFamAt k0 Rf).rel Rf.rel := by
  intro j hj wj u1 u2
  simp [truncFamAt, hj]

def truncSemTailAt (k0 : Nat) : SemTail → SemTail
  | .closed => .closed
  | .slush Rt => .slush (truncFamAt k0 Rt)

def truncSemSchemaAt (k0 : Nat) (s : SemSchema) : SemSchema where
  entries := s.entries.map (fun (nm, Rf) => (nm, truncFamAt k0 Rf))
  tail := truncSemTailAt k0 s.tail
  ordered := s.ordered

theorem truncSemSchemaAt_fst (k0 : Nat) (s : SemSchema) :
    (truncSemSchemaAt k0 s).entries.map Prod.fst = s.entries.map Prod.fst := by
  dsimp only [truncSemSchemaAt]
  induction s.entries with
  | nil => rfl
  | cons p rest ih => dsimp only [List.map]; exact congrArg (p.1 :: ·) ih

theorem semKeyApart_truncSemSchemaAt (k0 : Nat) (ak : PString) (s : SemSchema) :
    semKeyApart ak (truncSemSchemaAt k0 s) = semKeyApart ak s := by
  unfold semKeyApart
  have h1 : (truncSemSchemaAt k0 s).entries.all (fun (ek, _) => ak != ek) =
      s.entries.all (fun (ek, _) => ak != ek) := by
    dsimp only [truncSemSchemaAt]
    induction s.entries with
    | nil => rfl
    | cons p rest ih => dsimp only [List.map, List.all]; rw [ih]
  rw [h1]
  dsimp only [truncSemSchemaAt, truncSemTailAt]
  cases s.tail <;> rfl

theorem truncSemSchemaAt_eq_upTo (k0 : Nat) (s : SemSchema) :
    RawSchemaEqUpTo k0 (truncSemSchemaAt k0 s).toRaw s.toRaw := by
  refine ⟨fun col => ?_, ?_⟩
  · dsimp only [SemSchema.toRaw, truncSemSchemaAt]
    induction s.entries with
    | nil => trivial
    | cons p rest ih =>
      rcases p with ⟨nm, Rf⟩
      dsimp only [List.map, lookupRawKey]
      by_cases heq : (nm == col) = true
      · simp only [heq, ↓reduceIte, RawOptFamEqUpTo]
        exact truncFamAt_eq_upTo k0 Rf
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact ih
  · dsimp only [SemSchema.toRaw, truncSemSchemaAt, SemTail.toRaw, truncSemTailAt]
    cases s.tail with
    | closed => trivial
    | slush Rt => exact truncFamAt_eq_upTo k0 Rt

def RawFamMonoUpTo (k : Nat) (r : RawFam) : Prop :=
  ∀ (j : Nat), j ≤ k → ∀ {w w' : World j} {v1 v2 : DynExpr},
    WExt j w w' → r j w v1 v2 → r j w' v1 v2

def RawSchemaMonoUpTo (k : Nat) (s : RawSchema) : Prop :=
  (∀ col rf, lookupRawKey s.entries col = some rf → RawFamMonoUpTo k rf) ∧
  (∀ rt, s.tail = .slush rt → RawFamMonoUpTo k rt)

theorem RawFamMonoUpTo.of_sem (k : Nat) (Rf : SemTypeFam) : RawFamMonoUpTo k Rf.rel := by
  intro j _ w w' v1 v2 hext h
  exact Rf.mono hext h

theorem RawFamMonoUpTo.bot (k : Nat) : RawFamMonoUpTo k botRawFam := by
  intro j _ w w' v1 v2 _ h
  exact False.elim h

theorem RawFamMonoUpTo.antiLe {j k : Nat} (hjk : j ≤ k) {r : RawFam}
    (h : RawFamMonoUpTo k r) : RawFamMonoUpTo j r :=
  fun m hm => h m (Nat.le_trans hm hjk)

theorem RawSchemaMonoUpTo.of_sem (k : Nat) (s : SemSchema) : RawSchemaMonoUpTo k s.toRaw := by
  refine ⟨fun col rf hlk => ?_, fun rt htl => ?_⟩
  · dsimp only [SemSchema.toRaw] at hlk
    rw [lookupRawKey_toRaw] at hlk
    cases hs : lookupSemKey s.entries col with
    | none => simp [hs] at hlk
    | some Rf =>
      rw [hs] at hlk
      rcases Option.some.inj hlk with rfl
      exact RawFamMonoUpTo.of_sem k Rf
  · dsimp only [SemSchema.toRaw, SemTail.toRaw] at htl
    cases hst : s.tail <;> rw [hst] at htl
    · cases htl
    · cases htl
      exact RawFamMonoUpTo.of_sem k _

theorem RawSchemaMonoUpTo.antiLe {j k : Nat} (hjk : j ≤ k) {s : RawSchema}
    (h : RawSchemaMonoUpTo k s) : RawSchemaMonoUpTo j s :=
  ⟨fun col rf hlk => (h.1 col rf hlk).antiLe hjk,
   fun rt htl => (h.2 rt htl).antiLe hjk⟩

theorem rawInterp_mono_wext {Δ : Adts} {R : Refines}
    (k : Nat) {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w w' : World k} {v1 v2 : DynExpr}
    (hT : ∀ i, RawFamMonoUpTo k (ρT.getD i botRawFam))
    (hR : ∀ (r : Nat) rs, ρR[r]? = some rs → RawSchemaMonoUpTo k rs)
    (hext : WExt k w w')
    (h : rawInterp Δ R k ρT ρK ρR γ1 α1 t w v1 v2) :
    rawInterp Δ R k ρT ρK ρR γ1 α1 t w' v1 v2 :=
  have hb := hext.base
  match t with
  | .bot => by rw [rawInterp_bot] at h; exact False.elim h
  | .num => by rw [rawInterp_num] at h ⊢; exact h
  | .str => by rw [rawInterp_str] at h ⊢; exact h
  | .singStr ck => by rw [rawInterp_singStr] at h ⊢; exact h
  | .bool => by rw [rawInterp_bool] at h ⊢; exact h
  | .nothing => by rw [rawInterp_nothing] at h ⊢; exact h
  | .tvar i => by
    rw [rawInterp_tvar] at h ⊢
    exact hT i k (Nat.le_refl k) hext h
  | .top => by
    conv at h => rw [rawInterp.eq_def]
    conv => rw [rawInterp.eq_def]
    dsimp only at h ⊢
    rcases h with ⟨hsh, hm1, hm2, hrest⟩
    have hsh' := hsh.mono hb.allocSub hb.locSub
    refine ⟨hsh', hm1, hm2, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      have htrExt : WExt k' (trunc1 w) (trunc1 w') := trunc1_mono hext
      have hEmptyT : ∀ i, RawFamMonoUpTo k' (([] : List RawFam).getD i botRawFam) :=
        fun _ => RawFamMonoUpTo.bot k'
      have hEmptyR : ∀ (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaMonoUpTo k' rs :=
        fun _ _ hc => by simp at hc
      cases hsh with
      | lit _ | lam _ _ _ | recLam _ _ _ _ | methVal _ _ => trivial
      | refVal _ =>
        rcases hrest with ⟨Rf, htopRf, href⟩
        exact ⟨Rf, htopRf, href.mono hext⟩
      | arrVal _ =>
        rcases hrest with ⟨Rf, htopRf, harr⟩
        exact ⟨Rf, htopRf, harr.mono hext⟩
      | tuple _ _ =>
        refine ⟨hrest.1, fun i h1 h2 => ?_⟩
        rcases hrest.2 i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_mono_wext k' .top hEmptyT hEmptyR htrExt htopI)
      | record _ _ =>
        refine ⟨hrest.1, hrest.2.1, fun i h1 h2 => ?_⟩
        rcases hrest.2.2 i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_mono_wext k' .top hEmptyT hEmptyR htrExt htopI)
      | rowLit _ _ =>
        exact ⟨hrest.1, hrest.2.1, fun i h1 h2 =>
          rawInterp_mono_wext k' .top hEmptyT hEmptyR htrExt (hrest.2.2 i h1 h2)⟩
      | tableLit _ _ _ =>
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, fun rIdx hr1 hr2 => ?_⟩
        obtain ⟨hc1, hc2, hcells⟩ := hrest.2.2.2 rIdx hr1 hr2
        exact ⟨hc1, hc2, fun cIdx h1 h2 =>
          rawInterp_mono_wext k' .top hEmptyT hEmptyR htrExt (hcells cIdx h1 h2)⟩
      | adtCtor _ _ _ _ =>
        rcases hrest with ⟨ha, hc, adt, vdecl, Rs, hadt, hvar, hlenR, hl1, hl2, htopRs, hfields⟩
        have hRsMono : ∀ i, RawFamMonoUpTo k' ((Rs.map SemTypeFam.rel).getD i botRawFam) := by
          intro i
          by_cases hi : i < Rs.length
          · have hg : (Rs.map SemTypeFam.rel).getD i botRawFam = Rs[i].rel := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
            rw [hg]
            exact RawFamMonoUpTo.of_sem k' Rs[i]
          · have hge : Rs.length ≤ i := Nat.le_of_not_lt hi
            have hg : (Rs.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamMonoUpTo.bot k'
        exact ⟨ha, hc, adt, vdecl, Rs, hadt, hvar, hlenR, hl1, hl2, htopRs,
          fun i hi h1 h2 => rawInterp_mono_wext k' vdecl.fields[i].2 hRsMono hEmptyR htrExt (hfields i hi h1 h2)⟩
  | .arrow ps r => by
    rw [rawInterp_arrow] at h ⊢
    rcases h with ⟨hsh, hf1, hf2, hbody⟩
    refine ⟨hsh.mono hb.allocSub hb.locSub, hf1, hf2, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro j' hj wj hwj hwfDefs
      exact hbody j' hj wj (WExt.trans (truncLe_mono (Nat.succ_le_succ hj) hext) hwj) hwfDefs
  | .meth s fn => by
    rw [rawInterp_meth] at h ⊢
    rcases h with ⟨hsh, hmv, hbody⟩
    refine ⟨hsh.mono hb.allocSub hb.locSub, hmv, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      intro ar b1 b2 hv1 hv2 j' hj wj hwj
      exact hbody ar b1 b2 hv1 hv2 j' hj wj
        (WExt.trans (truncLe_mono hj (trunc1_mono hext)) hwj)
  | .forall_ b => by
    rw [rawInterp_forall] at h ⊢
    refine ⟨h.1.mono hb.allocSub hb.locSub, fun Rf htop => ?_⟩
    have hT' : ∀ i, RawFamMonoUpTo k ((Rf.rel :: ρT).getD i botRawFam)
      | 0 => RawFamMonoUpTo.of_sem k Rf
      | i + 1 => hT i
    exact rawInterp_mono_wext k b hT' hR hext (h.2 Rf htop)
  | .forallKey avoid b => by
    rw [rawInterp_forallKey] at h ⊢
    exact ⟨h.1.mono hb.allocSub hb.locSub,
      fun s hap => rawInterp_mono_wext k b hT hR hext (h.2 s hap)⟩
  | .forallRow avoid b => by
    rw [rawInterp_forallRow] at h ⊢
    refine ⟨h.1.mono hb.allocSub hb.locSub, fun rs hord hdist hap htopE htopT => ?_⟩
    have hR' : ∀ (r : Nat) rs0, (rs.toRaw :: ρR)[r]? = some rs0 → RawSchemaMonoUpTo k rs0
      | 0, _, h0 => by rcases Option.some.inj h0 with rfl; exact RawSchemaMonoUpTo.of_sem k rs
      | r + 1, rs0, hr => hR r rs0 hr
    exact rawInterp_mono_wext k b hT hR' hext (h.2 rs hord hdist hap htopE htopT)
  | .mu body => by
    let prev : (j : Nat) → j < k → World j → DynExpr → DynExpr → Prop :=
      fun j _ wj u1 u2 => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body) wj u1 u2
    let L : World k → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 => rawInterp Δ R k ρT ρK ρR γ1 α1 (.mu body) wk u1 u2
    let P_mono : World k → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 => ∀ wk', WExt k wk wk' → L wk' u1 u2
    have hPL : ∀ (wk : World k) (x1 x2 : DynExpr), P_mono wk x1 x2 → L wk x1 x2 :=
      fun wk x1 x2 hp => hp wk (WExt.refl k wk)
    have hOrdPL : RawFamOrdAt k (extMuRaw k prev P_mono) (muRawFam Δ R ρT ρK ρR γ1 α1 body) := by
      refine ⟨fun j hj wj x1 x2 => ?_, fun wk x1 x2 hx => ?_⟩
      · simp [extMuRaw_lt _ _ hj, prev, muRawFam]
      · simp only [extMuRaw_eq] at hx
        exact hPL wk x1 x2 hx
    have hExtMono : RawFamMonoUpTo k (extMuRaw k prev P_mono) := by
      intro j hj w1 w2 x1 x2 hw12 hx
      by_cases hlt : j < k
      · simp only [extMuRaw_lt _ _ hlt] at hx ⊢
        exact rawInterp_mono_wext j (.mu body)
          (fun i => (hT i).antiLe hj) (fun r rs hr => (hR r rs hr).antiLe hj) hw12 hx
      · have heq : j = k := by omega
        subst heq
        simp only [extMuRaw_eq] at hx ⊢
        intro wk' hw2
        exact hx wk' (WExt.trans hw12 hw2)
    have hT_ext : ∀ i, RawFamMonoUpTo k ((extMuRaw k prev P_mono :: ρT).getD i botRawFam)
      | 0 => hExtMono
      | i + 1 => hT i
    have hEmptyT : ∀ i, RawFamMonoUpTo k (([] : List RawFam).getD i botRawFam) :=
      fun _ => RawFamMonoUpTo.bot k
    have hEmptyR : ∀ (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaMonoUpTo k rs :=
      fun _ _ hc => by simp at hc
    have hmu := h
    rw [rawInterp_mu] at hmu
    have hPm : P_mono w v1 v2 := by
      refine hmu.2 P_mono (fun wk u1 u2 htopK hbodyP => ?_)
      intro wk' hwk'
      have htopK' := rawInterp_mono_wext k .top hEmptyT hEmptyR hwk' htopK
      have hbodyP' := rawInterp_mono_wext k body hT_ext hR hwk' hbodyP
      have hbodyMu := rawInterp_mono_env k body
        (RawEnvOrdAt.cons hOrdPL (RawEnvOrdAt.refl k ρT)) (RawRowEnvOrdAt.refl k ρR) hbodyP'
      exact rawInterp_mu_unfold_iff.mpr ⟨htopK', hbodyMu⟩
    exact hPm w' hext
  | .tuple ts => by
    rw [rawInterp_tuple] at h ⊢
    rcases h with ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
    exact ⟨hsh.mono hb.allocSub hb.locSub, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2,
      fun i ht h1 h2 => rawInterp_mono_wext k ts[i] hT hR hext (helems i ht h1 h2)⟩
  | .record fs => by
    rw [rawInterp_record] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
    refine ⟨hsh.mono hb.allocSub hb.locSub, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, ?_, ?_⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro i h1 h2
        rcases htopF i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_mono_wext k' .top
            (fun _ => RawFamMonoUpTo.bot k') (fun _ _ hc => by simp at hc)
            (trunc1_mono hext) htopI)
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col ft hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_mono_wext k ft hT hR hext hft⟩
  | .openRec (.mk es tl ord) => by
    rw [rawInterp_openRec_iff] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hselfCl⟩
    refine ⟨hsh.mono hb.allocSub hb.locSub, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, ?_, ?_, ?_⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro i h1 h2
        rcases htopF i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_mono_wext k' .top
            (fun _ => RawFamMonoUpTo.bot k') (fun _ _ hc => by simp at hc)
            (trunc1_mono hext) htopI)
    · intro col P' hfa'
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        simp only [openRecFieldAt, hlk] at hfa'
        rcases Option.some.inj hfa' with rfl
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ :=
          hdata col (rawInterp Δ R k ρT ρK ρR γ1 α1 ft w) (by simp [openRecFieldAt, hlk])
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, hp⟩ | ⟨ar, b1, b2, e1, e2, hcm⟩
        · exact Or.inl ⟨hm1, hm2, rawInterp_mono_wext k ft hT hR hext hp⟩
        · simp only [openRecCanBeMeth, hlk] at hcm ⊢
          rcases hcm with ⟨w0, ar', d1, d2, hd0, hr0⟩
          refine Or.inr ⟨ar, b1, b2, e1, e2, world0WithDefs1 w0 (wBase w').defs1, ar', d1, d2, rfl, ?_⟩
          exact rawInterp_mono_wext 0 ft
            (fun i => (hT i).antiLe (Nat.zero_le k))
            (fun r0 rs0 hr0' => (hR r0 rs0 hr0').antiLe (Nat.zero_le k))
            (world0WithDefs1_wext w0 (hd0 ▸ hb.defs1Pre)) hr0
      | none =>
        cases tl with
        | closed | slush _ => simp [openRecFieldAt, hlk] at hfa'
        | rvar r =>
          simp only [openRecFieldAt, hlk] at hfa'
          revert hfa'
          cases hr : ρR[r]? with
          | none => intro hfa'; cases hfa'
          | some rs =>
            intro hfa'
            rcases Option.map_eq_some_iff.mp hfa' with ⟨rf, hlkR, rfl⟩
            obtain ⟨fv1, fv2, h1, h2, hdisj⟩ :=
              hdata col (rf k w) (by simp [openRecFieldAt, hlk, hr, hlkR])
            refine ⟨fv1, fv2, h1, h2, ?_⟩
            rcases hdisj with ⟨hm1, hm2, hp⟩ | ⟨ar, b1, b2, e1, e2, hcm⟩
            · exact Or.inl ⟨hm1, hm2, (hR r rs hr).1 col rf hlkR k (Nat.le_refl k) hext hp⟩
            · simp only [openRecCanBeMeth, hlk, hr, hlkR] at hcm ⊢
              rcases hcm with ⟨w0, ar', d1, d2, hd0, hr0⟩
              exact Or.inr ⟨ar, b1, b2, e1, e2, world0WithDefs1 w0 (wBase w').defs1, ar', d1, d2, rfl,
                (hR r rs hr).1 col rf hlkR 0 (Nat.zero_le k)
                  (world0WithDefs1_wext w0 (hd0 ▸ hb.defs1Pre)) hr0⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        intro j' hj wj hwj
        exact hselfCl j' hj wj
          (WExt.trans (truncLe_mono hj (trunc1_mono hext)) hwj)
  | .row (.mk es tl ord) => by
    rw [rawInterp_row] at h ⊢
    rcases h with ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hent, htail⟩
    have hEmptyT : ∀ i, RawFamMonoUpTo k (([] : List RawFam).getD i botRawFam) :=
      fun _ => RawFamMonoUpTo.bot k
    have hEmptyR : ∀ (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaMonoUpTo k rs :=
      fun _ _ hc => by simp at hc
    refine ⟨hsh.mono hb.allocSub hb.locSub, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys,
      fun i h1 h2 => rawInterp_mono_wext k .top hEmptyT hEmptyR hext (htopC i h1 h2), ?_, ?_⟩
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hent col ft hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_mono_wext k ft hT hR hext hft⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro col fv1 fv2 hnone h1 h2
        exact rawInterp_mono_wext k ut hT hR hext (htail col fv1 fv2 hnone h1 h2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        cases hr : ρR[r]? with
        | none => simp only [hr] at htail; exact htail
        | some rs =>
          dsimp only
          simp only [hr] at htail
          have hrsM := hR r rs hr
          refine ⟨fun col rf hnone hlk => ?_, ?_⟩
          · obtain ⟨fv1, fv2, h1, h2, hrf⟩ := htail.1 col rf hnone hlk
            exact ⟨fv1, fv2, h1, h2, hrsM.1 col rf hlk k (Nat.le_refl k) hext hrf⟩
          · cases ht : rs.tail with
            | closed => simp only [ht] at htail; exact htail.2
            | slush rSlush =>
              simp only [ht] at htail
              intro col fv1 fv2 hnone1 hnone2 h1 h2
              exact hrsM.2 rSlush ht k (Nat.le_refl k) hext
                (htail.2 col fv1 fv2 hnone1 hnone2 h1 h2)
  | .table (.mk es tl ord) => by
    rw [rawInterp_table] at h ⊢
    rcases h with ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hent, htail⟩
    have hEmptyT : ∀ i, RawFamMonoUpTo k (([] : List RawFam).getD i botRawFam) :=
      fun _ => RawFamMonoUpTo.bot k
    have hEmptyR : ∀ (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaMonoUpTo k rs :=
      fun _ _ hc => by simp at hc
    refine ⟨hsh.mono hb.allocSub hb.locSub, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen,
      fun rIdx hr1 hr2 =>
        let ⟨hc1, hc2, hcells⟩ := htopC rIdx hr1 hr2
        ⟨hc1, hc2, fun cIdx h1 h2 =>
          rawInterp_mono_wext k .top hEmptyT hEmptyR hext (hcells cIdx h1 h2)⟩,
      ?_, ?_, ?_⟩
    · intro ho
      obtain ⟨htlC, hcolsEq, hcells⟩ := hord ho
      refine ⟨htlC, hcolsEq, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
      have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
        tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
      exact rawInterp_mono_wext k es[cIdx].2 hT hR hext (hcells cIdx hc he rIdx hr1 hr2 hc1 hc2)
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨cIdx, hc, hceq, hcells⟩ := hent col ft hlk
      exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
        rawInterp_mono_wext k ft hT hR hext (hcells rIdx hr1 hr2 hc1 hc2)⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro cIdx hc hnone rIdx hr1 hr2 hc1 hc2
        exact rawInterp_mono_wext k ut hT hR hext (htail cIdx hc hnone rIdx hr1 hr2 hc1 hc2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        cases hr : ρR[r]? with
        | none => simp only [hr] at htail; exact htail
        | some rs =>
          dsimp only
          simp only [hr] at htail
          have hrsM := hR r rs hr
          refine ⟨fun col rf hnone hlk => ?_, ?_⟩
          · obtain ⟨cIdx, hc, hceq, hcells⟩ := htail.1 col rf hnone hlk
            exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
              hrsM.1 col rf hlk k (Nat.le_refl k) hext (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · cases ht : rs.tail with
            | closed => simp only [ht] at htail; exact htail.2
            | slush rSlush =>
              simp only [ht] at htail
              intro cIdx hc hnone1 hnone2 rIdx hr1 hr2 hc1 hc2
              exact hrsM.2 rSlush ht k (Nat.le_refl k) hext
                (htail.2 cIdx hc hnone1 hnone2 rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    rw [rawInterp_ref] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, href, htopR⟩
    refine ⟨l1, l2, hv1, hv2, href.mono hext, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      rcases htopR with ⟨Rf, htopRf, hrefS⟩
      exact ⟨Rf, htopRf, hrefS.mono hext⟩
  | .rawArray elemTy => by
    rw [rawInterp_rawArray] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, harr, htopA⟩
    refine ⟨l1, l2, hv1, hv2, harr.mono hext, ?_⟩
    cases k with
    | zero => trivial
    | succ k' =>
      rcases htopA with ⟨Rf, htopRf, harrS⟩
      exact ⟨Rf, htopRf, harrS.mono hext⟩
  | .data adtId args => by
    rw [rawInterp_data] at h ⊢
    rcases h with ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
    refine ⟨hsh.mono hb.allocSub hb.locSub, adt, varIdx, id1, id2, vdecl, vs1, vs2,
      hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
    · cases hargs : args with
      | nil => trivial
      | cons hd tlA =>
        cases htlA : tlA with
        | cons _ _ => trivial
        | nil =>
          rcases hd with ⟨vr, elemTy⟩
          simp only [hargs, htlA] at hlist
          intro hcond
          obtain ⟨pairs, hpairs, hpRel⟩ := hlist hcond
          have _ : tyMeasure elemTy < 1 + tyVarsMeasure args := by
            simp [hargs, htlA, tyVarsMeasure]; omega
          exact ⟨pairs, extractDynListPairs_mono hb.allocSub hpairs,
            fun p hp => rawInterp_mono_wext k elemTy hT hR hext (hpRel p hp)⟩
    · cases k with
      | zero => trivial
      | succ k' =>
        rcases hfields with ⟨hfRel, Rs, hlenRs, htopRs, hfTop⟩
        have htrExt : WExt k' (trunc1 w) (trunc1 w') := trunc1_mono hext
        have hEmptyR : ∀ (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaMonoUpTo k' rs :=
          fun _ _ hc => by simp at hc
        have hArgMono : ∀ idx, RawFamMonoUpTo k'
            ((args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam) := by
          intro idx
          by_cases hidx : idx < args.length
          · have hg : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg]
            intro j hj w1 w2 x1 x2 hw12 hx
            have hlt : j < k' + 1 := Nat.lt_succ_of_le hj
            simp only [hlt, ↓reduceDIte] at hx ⊢
            have hle : j ≤ k' + 1 := Nat.le_of_lt hlt
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_mono_wext j args[idx].2
              (fun i => (hT i).antiLe hle) (fun r rs hr => (hR r rs hr).antiLe hle) hw12 hx
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            have hg : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < k' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamMonoUpTo.bot k'
        have hRsMono : ∀ idx, RawFamMonoUpTo k' ((Rs.map SemTypeFam.rel).getD idx botRawFam) := by
          intro idx
          by_cases hidx : idx < Rs.length
          · have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = Rs[idx].rel := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg]
            exact RawFamMonoUpTo.of_sem k' Rs[idx]
          · have hge : Rs.length ≤ idx := Nat.le_of_not_lt hidx
            have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamMonoUpTo.bot k'
        exact ⟨fun i hf h1 h2 =>
            rawInterp_mono_wext k' vdecl.fields[i].2 hArgMono hEmptyR htrExt (hfRel i hf h1 h2),
          Rs, hlenRs, htopRs,
          fun i hf h1 h2 =>
            rawInterp_mono_wext k' vdecl.fields[i].2 hRsMono hEmptyR htrExt (hfTop i hf h1 h2)⟩
  | .refine rId _ valArgs u => by
    rw [rawInterp_refine] at h ⊢
    exact ⟨rawInterp_mono_wext k u hT hR hext h.1, h.2.mono_defs hb.defs1Pre⟩
  | .union a b => by
    rw [rawInterp_union] at h ⊢
    rcases h with ha | hb
    · exact Or.inl (rawInterp_mono_wext k a hT hR hext ha)
    · exact Or.inr (rawInterp_mono_wext k b hT hR hext hb)
termination_by (k, topBit t, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex3_lt_k'; omega)
    | (apply lex3_top' (by intro hc; cases hc); omega)
    | (apply lex3_le_sub' (by intro hc; cases hc) (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       try (have := tyMeasure_lt_of_getElem_list (by assumption));
       omega)

def RawFamAntiUpTo (k : Nat) (r : RawFam) : Prop :=
  ∀ (j : Nat), j + 1 ≤ k → ∀ {w : World (j + 1)} {v1 v2 : DynExpr},
    r (j + 1) w v1 v2 → r j (trunc1 w) v1 v2

def RawSchemaAntiUpTo (k : Nat) (s : RawSchema) : Prop :=
  (∀ col rf, lookupRawKey s.entries col = some rf → RawFamAntiUpTo k rf) ∧
  (∀ rt, s.tail = .slush rt → RawFamAntiUpTo k rt)

theorem RawFamAntiUpTo.of_sem (k : Nat) (Rf : SemTypeFam) : RawFamAntiUpTo k Rf.rel := by
  intro j _ w v1 v2 h
  exact Rf.anti h

theorem RawFamAntiUpTo.bot (k : Nat) : RawFamAntiUpTo k botRawFam := by
  intro j _ w v1 v2 h
  exact False.elim h

theorem RawFamAntiUpTo.antiLe {j k : Nat} (hjk : j ≤ k) {r : RawFam}
    (h : RawFamAntiUpTo k r) : RawFamAntiUpTo j r :=
  fun m hm => h m (Nat.le_trans hm hjk)

theorem RawSchemaAntiUpTo.of_sem (k : Nat) (s : SemSchema) : RawSchemaAntiUpTo k s.toRaw := by
  refine ⟨fun col rf hlk => ?_, fun rt htl => ?_⟩
  · dsimp only [SemSchema.toRaw] at hlk
    rw [lookupRawKey_toRaw] at hlk
    cases hs : lookupSemKey s.entries col with
    | none => simp [hs] at hlk
    | some Rf =>
      rw [hs] at hlk
      rcases Option.some.inj hlk with rfl
      exact RawFamAntiUpTo.of_sem k Rf
  · dsimp only [SemSchema.toRaw, SemTail.toRaw] at htl
    cases hst : s.tail <;> rw [hst] at htl
    · cases htl
    · cases htl
      exact RawFamAntiUpTo.of_sem k _

theorem RawSchemaAntiUpTo.antiLe {j k : Nat} (hjk : j ≤ k) {s : RawSchema}
    (h : RawSchemaAntiUpTo k s) : RawSchemaAntiUpTo j s :=
  ⟨fun col rf hlk => (h.1 col rf hlk).antiLe hjk,
   fun rt htl => (h.2 rt htl).antiLe hjk⟩

theorem rawInterp_anti {Δ : Adts} {R : Refines}
    (k' : Nat) {ρT : List RawFam} {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World (k' + 1)} {v1 v2 : DynExpr}
    (hT : ∀ i, RawFamAntiUpTo (k' + 1) (ρT.getD i botRawFam))
    (hR : ∀ (r : Nat) rs, ρR[r]? = some rs → RawSchemaAntiUpTo (k' + 1) rs)
    (h : rawInterp Δ R (k' + 1) ρT ρK ρR γ1 α1 t w v1 v2) :
    rawInterp Δ R k' ρT ρK ρR γ1 α1 t (trunc1 w) v1 v2 :=
  have hEmptyT : ∀ (m : Nat) i, RawFamAntiUpTo m (([] : List RawFam).getD i botRawFam) :=
    fun m _ => RawFamAntiUpTo.bot m
  have hEmptyR : ∀ (m : Nat) (r : Nat) rs, ([] : List RawSchema)[r]? = some rs → RawSchemaAntiUpTo m rs :=
    fun _ _ _ hc => by simp at hc
  match t with
  | .bot => by rw [rawInterp_bot] at h; exact False.elim h
  | .num => by rw [rawInterp_num] at h ⊢; exact h
  | .str => by rw [rawInterp_str] at h ⊢; exact h
  | .singStr ck => by rw [rawInterp_singStr] at h ⊢; exact h
  | .bool => by rw [rawInterp_bool] at h ⊢; exact h
  | .nothing => by rw [rawInterp_nothing] at h ⊢; exact h
  | .tvar i => by
    rw [rawInterp_tvar] at h ⊢
    exact hT i k' (Nat.le_refl (k' + 1)) h
  | .top => by
    conv at h => rw [rawInterp.eq_def]
    conv => rw [rawInterp.eq_def]
    dsimp only at h ⊢
    rcases h with ⟨hsh, hm1, hm2, hrest⟩
    rw [wBase_trunc1]
    refine ⟨hsh, hm1, hm2, ?_⟩
    cases k' with
    | zero => trivial
    | succ m' =>
      cases hsh with
      | lit _ | lam _ _ _ | recLam _ _ _ _ | methVal _ _ => trivial
      | refVal _ =>
        rcases hrest with ⟨Rf, htopRf, href⟩
        exact ⟨Rf, fun j hj => htopRf j (Nat.le_succ_of_le hj), href.anti⟩
      | arrVal _ =>
        rcases hrest with ⟨Rf, htopRf, harr⟩
        exact ⟨Rf, fun j hj => htopRf j (Nat.le_succ_of_le hj), harr.anti⟩
      | tuple _ _ =>
        refine ⟨hrest.1, fun i h1 h2 => ?_⟩
        rcases hrest.2 i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) htopI)
      | record _ _ =>
        refine ⟨hrest.1, hrest.2.1, fun i h1 h2 => ?_⟩
        rcases hrest.2.2 i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) htopI)
      | rowLit _ _ =>
        exact ⟨hrest.1, hrest.2.1, fun i h1 h2 =>
          rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) (hrest.2.2 i h1 h2)⟩
      | tableLit _ _ _ =>
        refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, fun rIdx hr1 hr2 => ?_⟩
        obtain ⟨hc1, hc2, hcells⟩ := hrest.2.2.2 rIdx hr1 hr2
        exact ⟨hc1, hc2, fun cIdx h1 h2 =>
          rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) (hcells cIdx h1 h2)⟩
      | adtCtor _ _ _ _ =>
        rcases hrest with ⟨ha, hc, adt, vdecl, Rs, hadt, hvar, hlenR, hl1, hl2, htopRs, hfields⟩
        have hRsAnti : ∀ idx, RawFamAntiUpTo (m' + 1) ((Rs.map SemTypeFam.rel).getD idx botRawFam) := by
          intro idx
          by_cases hidx : idx < Rs.length
          · have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = Rs[idx].rel := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg]
            exact RawFamAntiUpTo.of_sem (m' + 1) Rs[idx]
          · have hge : Rs.length ≤ idx := Nat.le_of_not_lt hidx
            have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamAntiUpTo.bot (m' + 1)
        exact ⟨ha, hc, adt, vdecl, Rs, hadt, hvar, hlenR, hl1, hl2,
          fun Rf hmem j hj => htopRs Rf hmem j (Nat.le_succ_of_le hj),
          fun i hi h1 h2 => rawInterp_anti m' vdecl.fields[i].2 hRsAnti (hEmptyR (m' + 1)) (hfields i hi h1 h2)⟩
  | .arrow ps r => by
    rw [rawInterp_arrow] at h ⊢
    rcases h with ⟨hsh, hf1, hf2, hbody⟩
    rw [wBase_trunc1]
    refine ⟨hsh, hf1, hf2, ?_⟩
    cases k' with
    | zero => trivial
    | succ m' =>
      intro j' hj wj hwj hwfDefs vs1 vs2 hl1 hl2 hargs
      have hj1 : j' ≤ m' + 1 := Nat.le_succ_of_le hj
      have htrEq : truncLe (Nat.succ_le_succ hj1) w = truncLe (Nat.succ_le_succ hj) (trunc1 w) :=
        truncLe_succ_right (Nat.succ_le_succ hj) w
      have hwj' : WExt (j' + 1) (truncLe (Nat.succ_le_succ hj1) w) wj := by
        rw [htrEq]; exact hwj
      have hexpr := hbody j' hj1 wj hwj' hwfDefs vs1 vs2 hl1 hl2 hargs
      refine exprRelWith_congr_full ?_ ?_ hexpr
      · intro m hm wm u1 u2 he
        have hm1 : m < m' + 1 := Nat.lt_of_lt_of_le hm (Nat.succ_le_succ hj)
        have hm2 : m < m' + 2 := Nat.lt_succ_of_lt hm1
        simp only [hm2, ↓reduceDIte] at he
        simp only [hm1, ↓reduceDIte]
        exact he
      · intro m hm wm u1 u2 hr1
        have hm1 : m ≤ m' + 1 := Nat.le_trans hm (Nat.succ_le_succ hj)
        have hm2 : m ≤ m' + 2 := Nat.le_succ_of_le hm1
        simp only [hm2, ↓reduceDIte] at hr1
        simp only [hm1, ↓reduceDIte]
        exact hr1
  | .meth s fn => by
    rw [rawInterp_meth] at h ⊢
    rcases h with ⟨hsh, hmv, hbody⟩
    rw [wBase_trunc1]
    refine ⟨hsh, hmv, ?_⟩
    cases k' with
    | zero => trivial
    | succ m' =>
      intro ar b1 b2 hv1 hv2 j' hj wj hwj
      have hj1 : j' ≤ m' + 1 := Nat.le_succ_of_le hj
      have hwj' : WExt j' (truncLe hj1 (trunc1 w)) wj := by
        rw [truncLe_succ_right hj (trunc1 w)]
        exact hwj
      exact hbody ar b1 b2 hv1 hv2 j' hj1 wj hwj'
  | .forall_ b => by
    rw [rawInterp_forall] at h ⊢
    rw [wBase_trunc1]
    refine ⟨h.1, fun Rf htop => ?_⟩
    let Rf' := truncFamAt k' Rf
    have htop' : ∀ (j : Nat) (_ : j ≤ k' + 1) (wj : World j) (u1 u2 : DynExpr),
        Rf'.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2 := by
      intro j _ wj u1 u2 hrf
      dsimp only [Rf', truncFamAt] at hrf
      split at hrf
      · rename_i hjk'
        exact htop j hjk' wj u1 u2 hrf
      · exact False.elim hrf
    have hb1 := h.2 Rf' htop'
    have hT' : ∀ i, RawFamAntiUpTo (k' + 1) ((Rf'.rel :: ρT).getD i botRawFam)
      | 0 => RawFamAntiUpTo.of_sem (k' + 1) Rf'
      | i + 1 => hT i
    have hb0 := rawInterp_anti k' b hT' hR hb1
    exact (rawInterp_congr_env
      (RawEnvEqUpTo.cons (truncFamAt_eq_upTo k' Rf) (RawEnvEqUpTo.refl k' ρT))
      (RawRowEnvEqUpTo.refl k' ρR)).mp hb0
  | .forallKey avoid b => by
    rw [rawInterp_forallKey] at h ⊢
    rw [wBase_trunc1]
    exact ⟨h.1, fun s hap => rawInterp_anti k' b hT hR (h.2 s hap)⟩
  | .forallRow avoid b => by
    rw [rawInterp_forallRow] at h ⊢
    rw [wBase_trunc1]
    refine ⟨h.1, fun rs hord hdist hap htopE htopT => ?_⟩
    let rs' := truncSemSchemaAt k' rs
    have hord' : rs'.ordered = false := hord
    have hdist' : distinctStrings (rs'.entries.map Prod.fst) = true := by
      rw [truncSemSchemaAt_fst]; exact hdist
    have hap' : (evalColKeyList ρK avoid).all (fun ak => semKeyApart ak rs') = true := by
      simpa only [rs', semKeyApart_truncSemSchemaAt] using hap
    have htopE' : ∀ (p : PString × SemTypeFam), p ∈ rs'.entries →
        ∀ (j : Nat) (_ : j ≤ k' + 1) (wj : World j) (u1 u2 : DynExpr),
          p.2.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2 := by
      intro p hp j _ wj u1 u2 hpr
      dsimp only [rs', truncSemSchemaAt] at hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      dsimp only [truncFamAt] at hpr
      split at hpr
      · rename_i hjk'
        exact htopE q hq j hjk' wj u1 u2 hpr
      · exact False.elim hpr
    have htopT' : ∀ (Rt : SemTypeFam), rs'.tail = .slush Rt →
        ∀ (j : Nat) (_ : j ≤ k' + 1) (wj : World j) (u1 u2 : DynExpr),
          Rt.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2 := by
      intro Rt htl j _ wj u1 u2 htr
      cases hst : rs.tail with
      | closed =>
        dsimp only [rs', truncSemSchemaAt, truncSemTailAt] at htl
        rw [hst] at htl; cases htl
      | slush Rt0 =>
        dsimp only [rs', truncSemSchemaAt, truncSemTailAt] at htl
        rw [hst] at htl
        cases htl
        dsimp only [truncFamAt] at htr
        split at htr
        · rename_i hjk'
          exact htopT Rt0 hst j hjk' wj u1 u2 htr
        · exact False.elim htr
    have hb1 := h.2 rs' hord' hdist' hap' htopE' htopT'
    have hR' : ∀ (r : Nat) rs0, (rs'.toRaw :: ρR)[r]? = some rs0 → RawSchemaAntiUpTo (k' + 1) rs0
      | 0, _, h0 => by rcases Option.some.inj h0 with rfl; exact RawSchemaAntiUpTo.of_sem (k' + 1) rs'
      | r + 1, rs0, hr => hR r rs0 hr
    have hb0 := rawInterp_anti k' b hT hR' hb1
    exact (rawInterp_congr_env
      (RawEnvEqUpTo.refl k' ρT)
      (RawRowEnvEqUpTo.cons (truncSemSchemaAt_eq_upTo k' rs) (RawRowEnvEqUpTo.refl k' ρR))).mp hb0
  | .mu body => by
    let prev : (j : Nat) → j < k' + 1 → World j → DynExpr → DynExpr → Prop :=
      fun j _ wj u1 u2 => rawInterp Δ R j ρT ρK ρR γ1 α1 (.mu body) wj u1 u2
    let L1 : World (k' + 1) → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 => rawInterp Δ R (k' + 1) ρT ρK ρR γ1 α1 (.mu body) wk u1 u2
    let L0 : World k' → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 => rawInterp Δ R k' ρT ρK ρR γ1 α1 (.mu body) wk u1 u2
    let P_anti : World (k' + 1) → DynExpr → DynExpr → Prop :=
      fun wk u1 u2 => L1 wk u1 u2 ∧ L0 (trunc1 wk) u1 u2
    have hOrdP : RawFamOrdAt (k' + 1) (extMuRaw (k' + 1) prev P_anti) (muRawFam Δ R ρT ρK ρR γ1 α1 body) := by
      refine ⟨fun j hj wj x1 x2 => ?_, fun wk x1 x2 hx => ?_⟩
      · simp [extMuRaw_lt _ _ hj, prev, muRawFam]
      · simp only [extMuRaw_eq] at hx
        exact hx.1
    have hExtAnti : RawFamAntiUpTo (k' + 1) (extMuRaw (k' + 1) prev P_anti) := by
      intro j hj w1 x1 x2 hx
      by_cases hlt : j + 1 < k' + 1
      · have hjlt : j < k' + 1 := Nat.lt_trans (Nat.lt_succ_self j) hlt
        simp only [extMuRaw_lt _ _ hlt, extMuRaw_lt _ _ hjlt] at hx ⊢
        exact rawInterp_anti j (.mu body)
          (fun i => (hT i).antiLe hj) (fun r rs hr => (hR r rs hr).antiLe hj) hx
      · have heq : j = k' := by omega
        subst heq
        simp only [extMuRaw_eq] at hx
        simp only [extMuRaw_lt _ _ (Nat.lt_succ_self _)]
        exact hx.2
    have hT_ext : ∀ i, RawFamAntiUpTo (k' + 1) ((extMuRaw (k' + 1) prev P_anti :: ρT).getD i botRawFam)
      | 0 => hExtAnti
      | i + 1 => hT i
    have hExtEq0 : RawFamEqUpTo k' (extMuRaw (k' + 1) prev P_anti) (muRawFam Δ R ρT ρK ρR γ1 α1 body) := by
      intro j hj wj x1 x2
      have hlt : j < k' + 1 := Nat.lt_succ_of_le hj
      simp [extMuRaw_lt _ _ hlt, prev, muRawFam]
    have hmu := h
    rw [rawInterp_mu] at hmu
    have hPa : P_anti w v1 v2 := by
      refine hmu.2 P_anti (fun wk u1 u2 htop1 hbodyP => ?_)
      have hbodyMu1 := rawInterp_mono_env (k' + 1) body
        (RawEnvOrdAt.cons hOrdP (RawEnvOrdAt.refl (k' + 1) ρT))
        (RawRowEnvOrdAt.refl (k' + 1) ρR) hbodyP
      have hL1 : L1 wk u1 u2 := rawInterp_mu_unfold_iff.mpr ⟨htop1, hbodyMu1⟩
      have htop0 := rawInterp_anti k' .top (hEmptyT (k' + 1)) (hEmptyR (k' + 1)) htop1
      have hbody0 := rawInterp_anti k' body hT_ext hR hbodyP
      have hbodyMu0 := (rawInterp_congr_env
        (RawEnvEqUpTo.cons hExtEq0 (RawEnvEqUpTo.refl k' ρT))
        (RawRowEnvEqUpTo.refl k' ρR)).mp hbody0
      have hL0 : L0 (trunc1 wk) u1 u2 := rawInterp_mu_unfold_iff.mpr ⟨htop0, hbodyMu0⟩
      exact ⟨hL1, hL0⟩
    exact hPa.2
  | .tuple ts => by
    rw [rawInterp_tuple] at h ⊢
    rw [wBase_trunc1]
    rcases h with ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2, helems⟩
    exact ⟨hsh, id1, id2, vs1, vs2, hv1, hv2, hl1, hl2,
      fun i ht h1 h2 => rawInterp_anti k' ts[i] hT hR (helems i ht h1 h2)⟩
  | .record fs => by
    rw [rawInterp_record] at h ⊢
    rw [wBase_trunc1]
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hfields⟩
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, ?_, ?_⟩
    · cases k' with
      | zero => trivial
      | succ m' =>
        intro i h1 h2
        rcases htopF i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) htopI)
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupField hlk
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hfields col ft hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_anti k' ft hT hR hft⟩
  | .openRec (.mk es tl ord) => by
    rw [rawInterp_openRec_iff] at h ⊢
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, htopF, hdata, hselfCl⟩
    rw [openRecRel, wBase_trunc1]
    refine ⟨hsh, id1, id2, vfs1, vfs2, hv1, hv2, hdist, hkeys, ?_, ?_, ?_⟩
    · cases k' with
      | zero => trivial
      | succ m' =>
        intro i h1 h2
        rcases htopF i h1 h2 with hmv | htopI
        · exact Or.inl hmv
        · exact Or.inr (rawInterp_anti m' .top (hEmptyT (m' + 1)) (hEmptyR (m' + 1)) htopI)
    · intro col P0 hfa0
      cases hlk : lookupKeyFieldSyntax ρK es col with
      | some ft =>
        simp only [openRecFieldAt, hlk] at hfa0
        rcases Option.some.inj hfa0 with rfl
        have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
        obtain ⟨fv1, fv2, h1, h2, hdisj⟩ :=
          hdata col (rawInterp Δ R (k' + 1) ρT ρK ρR γ1 α1 ft w) (by simp [openRecFieldAt, hlk])
        refine ⟨fv1, fv2, h1, h2, ?_⟩
        rcases hdisj with ⟨hm1, hm2, hp1⟩ | hmeth
        · exact Or.inl ⟨hm1, hm2, rawInterp_anti k' ft hT hR hp1⟩
        · exact Or.inr hmeth
      | none =>
        cases tl with
        | closed | slush _ => simp [openRecFieldAt, hlk] at hfa0
        | rvar r =>
          simp only [openRecFieldAt, hlk] at hfa0
          revert hfa0
          cases hr : ρR[r]? with
          | none => intro hfa0; cases hfa0
          | some rs =>
            intro hfa0
            rcases Option.map_eq_some_iff.mp hfa0 with ⟨rf, hlkR, rfl⟩
            obtain ⟨fv1, fv2, h1, h2, hdisj⟩ :=
              hdata col (rf (k' + 1) w) (by simp [openRecFieldAt, hlk, hr, hlkR])
            refine ⟨fv1, fv2, h1, h2, ?_⟩
            rcases hdisj with ⟨hm1, hm2, hp1⟩ | hmeth
            · exact Or.inl ⟨hm1, hm2, (hR r rs hr).1 col rf hlkR k' (Nat.le_refl (k' + 1)) hp1⟩
            · exact Or.inr hmeth
    · cases k' with
      | zero => trivial
      | succ m' =>
        intro j' hj wj hwj
        have hj1 : j' ≤ m' + 1 := Nat.le_succ_of_le hj
        have hwj1 : WExt j' (truncLe hj1 (trunc1 w)) wj := by
          rw [truncLe_succ_right hj (trunc1 w)]
          exact hwj
        exact hselfCl j' hj1 wj hwj1
  | .row (.mk es tl ord) => by
    rw [rawInterp_row] at h ⊢
    rw [wBase_trunc1]
    rcases h with ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys, htopC, hent, htail⟩
    refine ⟨hsh, id1, id2, fs1, fs2, hv1, hv2, hdist, hkeys,
      fun i h1 h2 => rawInterp_anti k' .top (hEmptyT (k' + 1)) (hEmptyR (k' + 1)) (htopC i h1 h2),
      ?_, ?_⟩
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨fv1, fv2, h1, h2, hft⟩ := hent col ft hlk
      exact ⟨fv1, fv2, h1, h2, rawInterp_anti k' ft hT hR hft⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro col fv1 fv2 hnone h1 h2
        exact rawInterp_anti k' ut hT hR (htail col fv1 fv2 hnone h1 h2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        cases hr : ρR[r]? with
        | none => simp only [hr] at htail; exact htail
        | some rs =>
          dsimp only
          simp only [hr] at htail
          have hrsA := hR r rs hr
          refine ⟨fun col rf hnone hlk => ?_, ?_⟩
          · obtain ⟨fv1, fv2, h1, h2, hrf⟩ := htail.1 col rf hnone hlk
            exact ⟨fv1, fv2, h1, h2, hrsA.1 col rf hlk k' (Nat.le_refl (k' + 1)) hrf⟩
          · cases ht : rs.tail with
            | closed => simp only [ht] at htail; exact htail.2
            | slush rSlush =>
              simp only [ht] at htail
              intro col fv1 fv2 hnone1 hnone2 h1 h2
              exact hrsA.2 rSlush ht k' (Nat.le_refl (k' + 1))
                (htail.2 col fv1 fv2 hnone1 hnone2 h1 h2)
  | .table (.mk es tl ord) => by
    rw [rawInterp_table] at h ⊢
    rw [wBase_trunc1]
    rcases h with ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen, htopC, hord, hent, htail⟩
    refine ⟨hsh, id1, id2, cols, rs1, rs2, hv1, hv2, hdist, hrlen,
      fun rIdx hr1 hr2 =>
        let ⟨hc1, hc2, hcells⟩ := htopC rIdx hr1 hr2
        ⟨hc1, hc2, fun cIdx h1 h2 =>
          rawInterp_anti k' .top (hEmptyT (k' + 1)) (hEmptyR (k' + 1)) (hcells cIdx h1 h2)⟩,
      ?_, ?_, ?_⟩
    · intro ho
      obtain ⟨htlC, hcolsEq, hcells⟩ := hord ho
      refine ⟨htlC, hcolsEq, fun cIdx hc he rIdx hr1 hr2 hc1 hc2 => ?_⟩
      have _ : tyMeasure es[cIdx].2 < 1 + keyFieldsMeasure es :=
        tyMeasure_lt_of_mem_keyFields (ck := es[cIdx].1) (List.getElem_mem he)
      exact rawInterp_anti k' es[cIdx].2 hT hR (hcells cIdx hc he rIdx hr1 hr2 hc1 hc2)
    · intro col ft hlk
      have _ := tyMeasure_lt_of_lookupKeyFieldSyntax hlk
      obtain ⟨cIdx, hc, hceq, hcells⟩ := hent col ft hlk
      exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
        rawInterp_anti k' ft hT hR (hcells rIdx hr1 hr2 hc1 hc2)⟩
    · cases htl : tl with
      | closed => simp only [htl] at htail; exact htail
      | slush ut =>
        simp only [htl] at htail
        have _ : rowTailMeasure tl = 1 + tyMeasure ut := by simp [htl, rowTailMeasure]
        intro cIdx hc hnone rIdx hr1 hr2 hc1 hc2
        exact rawInterp_anti k' ut hT hR (htail cIdx hc hnone rIdx hr1 hr2 hc1 hc2)
      | rvar r =>
        dsimp only
        simp only [htl] at htail
        cases hr : ρR[r]? with
        | none => simp only [hr] at htail; exact htail
        | some rs =>
          dsimp only
          simp only [hr] at htail
          have hrsA := hR r rs hr
          refine ⟨fun col rf hnone hlk => ?_, ?_⟩
          · obtain ⟨cIdx, hc, hceq, hcells⟩ := htail.1 col rf hnone hlk
            exact ⟨cIdx, hc, hceq, fun rIdx hr1 hr2 hc1 hc2 =>
              hrsA.1 col rf hlk k' (Nat.le_refl (k' + 1)) (hcells rIdx hr1 hr2 hc1 hc2)⟩
          · cases ht : rs.tail with
            | closed => simp only [ht] at htail; exact htail.2
            | slush rSlush =>
              simp only [ht] at htail
              intro cIdx hc hnone1 hnone2 rIdx hr1 hr2 hc1 hc2
              exact hrsA.2 rSlush ht k' (Nat.le_refl (k' + 1))
                (htail.2 cIdx hc hnone1 hnone2 rIdx hr1 hr2 hc1 hc2)
  | .ref elemTy => by
    rw [rawInterp_ref] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, href, htopR⟩
    refine ⟨l1, l2, hv1, hv2, ?_, ?_⟩
    · refine HasRefInvRaw.congr ?_ href.anti
      intro j hj wj u1 u2
      have hj1 : j < k' + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hj1]
    · cases k' with
      | zero => trivial
      | succ m' =>
        rcases htopR with ⟨Rf, htopRf, hrefS⟩
        exact ⟨Rf, fun j hj => htopRf j (Nat.le_succ_of_le hj), hrefS.anti⟩
  | .rawArray elemTy => by
    rw [rawInterp_rawArray] at h ⊢
    rcases h with ⟨l1, l2, hv1, hv2, harr, htopA⟩
    refine ⟨l1, l2, hv1, hv2, ?_, ?_⟩
    · refine HasArrInvRaw.congr ?_ harr.anti
      intro j hj wj u1 u2
      have hj1 : j < k' + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hj1]
    · cases k' with
      | zero => trivial
      | succ m' =>
        rcases htopA with ⟨Rf, htopRf, harrS⟩
        exact ⟨Rf, fun j hj => htopRf j (Nat.le_succ_of_le hj), harrS.anti⟩
  | .data adtId args => by
    rw [rawInterp_data] at h ⊢
    rw [wBase_trunc1]
    rcases h with ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, hlist, hfields⟩
    refine ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, hv1, hv2, hl1, hl2, ?_, ?_⟩
    · cases hargs : args with
      | nil => trivial
      | cons hd tlA =>
        cases htlA : tlA with
        | cons _ _ => trivial
        | nil =>
          rcases hd with ⟨vr, elemTy⟩
          simp only [hargs, htlA] at hlist
          intro hcond
          obtain ⟨pairs, hpairs, hpRel⟩ := hlist hcond
          have _ : tyMeasure elemTy < 1 + tyVarsMeasure args := by
            simp [hargs, htlA, tyVarsMeasure]; omega
          exact ⟨pairs, hpairs, fun p hp => rawInterp_anti k' elemTy hT hR (hpRel p hp)⟩
    · cases k' with
      | zero => trivial
      | succ m' =>
        rcases hfields with ⟨hfRel, Rs, hlenRs, htopRs, hfTop⟩
        have hArgAnti : ∀ idx, RawFamAntiUpTo (m' + 1)
            ((args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam) := by
          intro idx
          by_cases hidx : idx < args.length
          · have hg : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg]
            intro j hj w1 x1 x2 hx
            have hj1 : j + 1 < m' + 2 := Nat.lt_succ_of_le hj
            have hj0 : j < m' + 2 := Nat.lt_trans (Nat.lt_succ_self j) hj1
            simp only [hj1, hj0, ↓reduceDIte] at hx ⊢
            have hle : j + 1 ≤ m' + 2 := Nat.le_of_lt hj1
            have _ : tyMeasure args[idx].2 < 1 + tyVarsMeasure args :=
              tyMeasure_lt_of_mem_vars (vr := args[idx].1) (List.getElem_mem hidx)
            exact rawInterp_anti j args[idx].2
              (fun i => (hT i).antiLe hle) (fun r rs hr => (hR r rs hr).antiLe hle) hx
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            have hg : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamAntiUpTo.bot (m' + 1)
        have hArgEq : RawEnvEqUpTo m'
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False))
            (args.map (fun (_, argTy) => fun m wm u1 u2 =>
              if _ : m < m' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)) := by
          intro idx j hj wj x1 x2
          by_cases hidx : idx < args.length
          · have hg1 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < m' + 2 then rawInterp Δ R m ρT ρK ρR γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            have hg2 : (args.map (fun (_, argTy) => fun m wm u1 u2 =>
                if _ : m < m' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 argTy wm u1 u2 else False)).getD idx botRawFam =
                (fun m wm u1 u2 =>
                  if _ : m < m' + 1 then rawInterp Δ R m ρT ρK ρR γ1 α1 args[idx].2 wm u1 u2 else False) := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg1, hg2]
            have hj1 : j < m' + 1 := Nat.lt_succ_of_le hj
            have hj2 : j < m' + 2 := Nat.lt_succ_of_lt hj1
            simp [hj1, hj2]
          · have hge : args.length ≤ idx := Nat.le_of_not_lt hidx
            simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
        have hRsAnti : ∀ idx, RawFamAntiUpTo (m' + 1) ((Rs.map SemTypeFam.rel).getD idx botRawFam) := by
          intro idx
          by_cases hidx : idx < Rs.length
          · have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = Rs[idx].rel := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hidx]
            rw [hg]
            exact RawFamAntiUpTo.of_sem (m' + 1) Rs[idx]
          · have hge : Rs.length ≤ idx := Nat.le_of_not_lt hidx
            have hg : (Rs.map SemTypeFam.rel).getD idx botRawFam = botRawFam := by
              simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
            rw [hg]
            exact RawFamAntiUpTo.bot (m' + 1)
        refine ⟨fun i hf h1 h2 => ?_, Rs, hlenRs,
          fun Rf hmem j hj => htopRs Rf hmem j (Nat.le_succ_of_le hj),
          fun i hf h1 h2 =>
            rawInterp_anti m' vdecl.fields[i].2 hRsAnti (hEmptyR (m' + 1)) (hfTop i hf h1 h2)⟩
        have hf0 := rawInterp_anti m' vdecl.fields[i].2 hArgAnti (hEmptyR (m' + 1)) (hfRel i hf h1 h2)
        exact (rawInterp_congr_env hArgEq (RawRowEnvEqUpTo.refl m' [])).mp hf0
  | .refine rId _ valArgs u => by
    rw [rawInterp_refine] at h ⊢
    rw [wBase_trunc1]
    exact ⟨rawInterp_anti k' u hT hR h.1, h.2⟩
  | .union a b => by
    rw [rawInterp_union] at h ⊢
    rcases h with ha | hb
    · exact Or.inl (rawInterp_anti k' a hT hR ha)
    · exact Or.inr (rawInterp_anti k' b hT hR hb)
termination_by (k', topBit t, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex3_lt_k'; omega)
    | (apply lex3_top' (by intro hc; cases hc); omega)
    | (apply lex3_le_sub' (by intro hc; cases hc) (by omega);
       try (simp only [tyMeasure, schemaMeasure]);
       try (have := tyMeasure_lt_of_getElem_list (by assumption));
       omega)

abbrev topSlice (Δ : Adts) (R : Refines) (k : Nat) (w : World k) (v1 v2 : DynExpr) : Prop :=
  rawInterp Δ R k [] [] [] [] [] .top w v1 v2

def BoundedByTopUpTo (Δ : Adts) (R : Refines) (k : Nat) (Rf : SemTypeFam) : Prop :=
  ∀ (j : Nat) (_ : j ≤ k) (wj : World j) (u1 u2 : DynExpr),
    Rf.rel j wj u1 u2 → topSlice Δ R j wj u1 u2

def WfSemSchemaUpTo (Δ : Adts) (R : Refines) (k : Nat) (rs : SemSchema) : Prop :=
  rs.ordered = false ∧
  distinctStrings (rs.entries.map Prod.fst) = true ∧
  (∀ p ∈ rs.entries, BoundedByTopUpTo Δ R k p.2) ∧
  (∀ Rt, rs.tail = .slush Rt → BoundedByTopUpTo Δ R k Rt)

def botFam : SemTypeFam where
  rel _ _ _ _ := False
  mono _ h := False.elim h
  anti h := False.elim h
  shape h := False.elim h

theorem botFam_bounded (Δ : Adts) (R : Refines) (k : Nat) :
    BoundedByTopUpTo Δ R k botFam :=
  fun _ _ _ _ _ h => False.elim h

def emptySemSchema : SemSchema where
  entries := []
  tail := .closed
  ordered := false

theorem emptySemSchema_wf (Δ : Adts) (R : Refines) (k : Nat) :
    WfSemSchemaUpTo Δ R k emptySemSchema := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro _ hp; cases hp
  · intro _ htl; cases htl

theorem emptySemSchema_apart_all (ks : List PString) :
    ks.all (fun ak => semKeyApart ak emptySemSchema) = true := by
  rw [List.all_eq_true]
  intro _ _
  rfl

def interpFam (Δ : Adts) (R : Refines)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (t : Ty) : SemTypeFam where
  rel k w v1 v2 :=
    rawInterp Δ R k (ρT.map SemTypeFam.rel) ρK (ρR.map SemSchema.toRaw) γ1 α1 t w v1 v2
  mono {k w w' v1 v2} hext h := by
    refine rawInterp_mono_wext k t ?_ ?_ hext h
    · intro i
      by_cases hi : i < ρT.length
      · have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = ρT[i].rel := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
        rw [hg]
        exact RawFamMonoUpTo.of_sem k ρT[i]
      · have hge : ρT.length ≤ i := Nat.le_of_not_lt hi
        have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
        rw [hg]
        exact RawFamMonoUpTo.bot k
    · intro r rs hr
      rw [List.getElem?_map] at hr
      cases hs : ρR[r]? with
      | none => simp [hs] at hr
      | some s =>
        rw [hs] at hr
        rcases Option.some.inj hr with rfl
        exact RawSchemaMonoUpTo.of_sem k s
  anti {k w v1 v2} h := by
    refine rawInterp_anti k t ?_ ?_ h
    · intro i
      by_cases hi : i < ρT.length
      · have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = ρT[i].rel := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
        rw [hg]
        exact RawFamAntiUpTo.of_sem (k + 1) ρT[i]
      · have hge : ρT.length ≤ i := Nat.le_of_not_lt hi
        have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
          simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
        rw [hg]
        exact RawFamAntiUpTo.bot (k + 1)
    · intro r rs hr
      rw [List.getElem?_map] at hr
      cases hs : ρR[r]? with
      | none => simp [hs] at hr
      | some s =>
        rw [hs] at hr
        rcases Option.some.inj hr with rfl
        exact RawSchemaAntiUpTo.of_sem (k + 1) s
  shape {k w v1 v2} h := by
    refine rawInterp_shape t ?_ h
    intro i wk u1 u2 hi_rel
    by_cases hi : i < ρT.length
    · have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = ρT[i].rel := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rw [hg] at hi_rel
      exact ρT[i].shape hi_rel
    · have hge : ρT.length ≤ i := Nat.le_of_not_lt hi
      have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
      rw [hg] at hi_rel
      exact False.elim hi_rel

def topFam (Δ : Adts) (R : Refines) : SemTypeFam :=
  interpFam Δ R [] [] [] [] [] .top

abbrev interpSlice (Δ : Adts) (R : Refines) (k : Nat)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) (t : Ty)
    (w : World k) (v1 v2 : DynExpr) : Prop :=
  (interpFam Δ R ρT ρK ρR γ1 α1 t).rel k w v1 v2

abbrev exprRel (Δ : Adts) (R : Refines) (k : Nat) (w : World k)
    (post : (j : Nat) → World j → DynExpr → DynExpr → Prop)
    (e1 e2 : DynExpr) : Prop :=
  exprRelWith (topSlice Δ R) Δ k w post e1 e2

def evalSemSchema (Δ : Adts) (R : Refines)
    (ρT : List SemTypeFam) (ρK : List PString) (ρR : List SemSchema)
    (γ1 : List DynExpr) (α1 : List (List DynExpr)) : Schema → SemSchema
  | .mk es tl ord =>
    let esSem := es.map (fun (ck, t) => (evalColKey ρK ck, interpFam Δ R ρT ρK ρR γ1 α1 t))
    match tl with
    | .closed => { entries := esSem, tail := .closed, ordered := ord }
    | .slush ut => { entries := esSem, tail := .slush (interpFam Δ R ρT ρK ρR γ1 α1 ut), ordered := ord }
    | .rvar r =>
      match ρR[r]? with
      | some rs => { entries := esSem ++ rs.entries, tail := rs.tail, ordered := ord }
      | none => { entries := esSem, tail := .closed, ordered := ord }

private def maxPStrLen : List PString → Nat
  | [] => 0
  | s :: rest => Nat.max s.length (maxPStrLen rest)

private theorem pstr_len_le_maxPStrLen {s : PString} :
    ∀ {ss : List PString}, s ∈ ss → s.length ≤ maxPStrLen ss
  | [], h => nomatch h
  | s' :: rest, h => by
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (pstr_len_le_maxPStrLen hm) (Nat.le_max_right _ _)

def freshPStr (avoid : List PString) : PString :=
  PString.repeatUnit (maxPStrLen avoid + 1) 97

theorem freshPStr_apart (avoid : List PString) :
    avoid.all (fun ak => freshPStr avoid != ak) = true := by
  rw [List.all_eq_true]
  intro ak hmem
  have hle := pstr_len_le_maxPStrLen hmem
  have hne : freshPStr avoid ≠ ak := by
    intro heq
    have hlen := congrArg PString.length heq
    rw [freshPStr, PString.length_repeatUnit] at hlen
    omega
  exact bne_iff_ne.mpr hne

private theorem mkTopSlice {Δ : Adts} {R : Refines} {k : Nat} {w : World k} {v1 v2 : DynExpr}
    (hsh : ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2)
    (hm1 : isDynMethVal v1 = false) (hm2 : isDynMethVal v2 = false)
    (hr : match k, w with
       | 0, _ => True
       | k' + 1, w =>
         match v1, v2 with
         | .refVal l1, .refVal l2 =>
           ∃ Rf : SemTypeFam,
             (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             HasRefInv (k' + 1) w l1 l2 Rf
         | .arrVal l1, .arrVal l2 =>
           ∃ Rf : SemTypeFam,
             (∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             HasArrInv (k' + 1) w l1 l2 Rf
         | .tuple (some _) vs1, .tuple (some _) vs2 =>
           vs1.length = vs2.length ∧
           ∀ (i : Nat) (h1 : i < vs1.length) (h2 : i < vs2.length),
             isDynMethVal vs1[i] = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) vs1[i] vs2[i]
         | .record (some _) fs1, .record (some _) fs2 =>
           distinctStrings (fs1.map Prod.fst) = true ∧
           fs1.map Prod.fst = fs2.map Prod.fst ∧
           ∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
             isDynMethVal fs1[i].2 = true ∨ rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) fs1[i].2 fs2[i].2
         | .rowLit (some _) fs1, .rowLit (some _) fs2 =>
           distinctStrings (fs1.map Prod.fst) = true ∧
           fs1.map Prod.fst = fs2.map Prod.fst ∧
           ∀ (i : Nat) (h1 : i < fs1.length) (h2 : i < fs2.length),
             rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) fs1[i].2 fs2[i].2
         | .tableLit (some _) cols1 rs1, .tableLit (some _) cols2 rs2 =>
           cols1 = cols2 ∧
           distinctStrings cols1 = true ∧
           rs1.length = rs2.length ∧
           ∀ (rIdx : Nat) (hr1 : rIdx < rs1.length) (hr2 : rIdx < rs2.length),
             rs1[rIdx].length = cols1.length ∧
             rs2[rIdx].length = cols1.length ∧
             ∀ (cIdx : Nat) (hc1 : cIdx < rs1[rIdx].length) (hc2 : cIdx < rs2[rIdx].length),
               rawInterp Δ R k' [] [] [] [] [] .top (trunc1 w) rs1[rIdx][cIdx] rs2[rIdx][cIdx]
         | .adtCtor a1 c1 (some _) vs1, .adtCtor a2 c2 (some _) vs2 =>
           a1 = a2 ∧ c1 = c2 ∧
           ∃ (adt : AdtDecl) (vdecl : VariantDecl) (Rs : List SemTypeFam),
             Δ[a1]? = some adt ∧
             adt.variants[c1]? = some vdecl ∧
             Rs.length = adt.variances.length ∧
             vs1.length = vdecl.fields.length ∧
             vs2.length = vdecl.fields.length ∧
             (∀ Rf ∈ Rs, ∀ (j : Nat) (_ : j ≤ k') (wj : World j) (u1 u2 : DynExpr),
               Rf.rel j wj u1 u2 → rawInterp Δ R j [] [] [] [] [] .top wj u1 u2) ∧
             ∀ (i : Nat) (hi : i < vdecl.fields.length) (h1 : i < vs1.length) (h2 : i < vs2.length),
               rawInterp Δ R k' (Rs.map SemTypeFam.rel) [] [] [] [] vdecl.fields[i].2 (trunc1 w) vs1[i] vs2[i]
         | _, _ => True) :
    topSlice Δ R k w v1 v2 := by
  unfold topSlice
  conv => rw [rawInterp.eq_def]
  refine ⟨hsh, hm1, hm2, ?_⟩
  cases k with
  | zero => trivial
  | succ k' =>
    cases hsh <;> exact hr

theorem interpSlice_meth_or_top {Δ : Adts} {R : Refines}
    (k : Nat) {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} (t : Ty)
    {w : World k} {v1 v2 : DynExpr}
    (hT : ∀ Rf ∈ ρT, BoundedByTopUpTo Δ R k Rf)
    (h : interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2) :
    (isDynMethVal v1 = true ∧ (noSurfaceMeth t = false)) ∨ topSlice Δ R k w v1 v2 :=
  match t with
  | .bot => by dsimp only [interpSlice, interpFam] at h; rw [rawInterp_bot] at h; exact False.elim h
  | .num => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_num] at h; rcases h with ⟨n, rfl, rfl⟩
    exact Or.inr (mkTopSlice (.lit (.num n)) rfl rfl (by cases k <;> trivial))
  | .str => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_str] at h; rcases h with ⟨s, rfl, rfl⟩
    exact Or.inr (mkTopSlice (.lit (.str s)) rfl rfl (by cases k <;> trivial))
  | .singStr ck => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_singStr] at h; rcases h with ⟨rfl, rfl⟩
    exact Or.inr (mkTopSlice (.lit (.str _)) rfl rfl (by cases k <;> trivial))
  | .bool => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_bool] at h; rcases h with ⟨b, rfl, rfl⟩
    exact Or.inr (mkTopSlice (.lit (.bool b)) rfl rfl (by cases k <;> trivial))
  | .nothing => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_nothing] at h; rcases h with ⟨rfl, rfl⟩
    exact Or.inr (mkTopSlice (.lit .nothing) rfl rfl (by cases k <;> trivial))
  | .top => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_top_env] at h; exact Or.inr h
  | .tvar i => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_tvar] at h
    by_cases hi : i < ρT.length
    · have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = ρT[i].rel := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_getElem hi]
      rw [hg] at h
      exact Or.inr (hT ρT[i] (List.getElem_mem hi) k (Nat.le_refl k) w v1 v2 h)
    · have hge : ρT.length ≤ i := Nat.le_of_not_lt hi
      have hg : (ρT.map SemTypeFam.rel).getD i botRawFam = botRawFam := by
        simp [List.getD, List.getElem?_map, List.getElem?_eq_none hge]
      rw [hg] at h
      exact False.elim h
  | .arrow ps r => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_arrow] at h
    rcases h with ⟨hsh, hf1, hf2, _⟩
    have hm1 : isDynMethVal v1 = false := by cases v1 <;> first | rfl | cases hf1
    have hm2 : isDynMethVal v2 = false := by cases v2 <;> first | rfl | cases hf2
    refine Or.inr (mkTopSlice hsh hm1 hm2 ?_)
    cases k with
    | zero => trivial
    | succ k' =>
      cases v1 <;> try cases hf1
      all_goals (cases v2 <;> first | trivial | cases hf2)
  | .meth s fn => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_meth] at h
    rcases h.2.1 with ⟨ar, b1, b2, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  | .forall_ b => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_forall] at h
    have hb : interpSlice Δ R k (botFam :: ρT) ρK ρR γ1 α1 b w v1 v2 :=
      h.2 botFam (botFam_bounded Δ R k)
    have hT' : ∀ Rf ∈ (botFam :: ρT), BoundedByTopUpTo Δ R k Rf := by
      intro Rf hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact botFam_bounded Δ R k
      · exact hT Rf hrest
    rcases interpSlice_meth_or_top k b hT' hb with ⟨hmv, hnm⟩ | htop
    · exact Or.inl ⟨hmv, hnm⟩
    · exact Or.inr htop
  | .forallKey avoid b => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_forallKey] at h
    let s0 := freshPStr (evalColKeyList ρK avoid)
    have hb : interpSlice Δ R k ρT (s0 :: ρK) ρR γ1 α1 b w v1 v2 :=
      h.2 s0 (freshPStr_apart _)
    rcases interpSlice_meth_or_top k b hT hb with ⟨hmv, hnm⟩ | htop
    · exact Or.inl ⟨hmv, hnm⟩
    · exact Or.inr htop
  | .forallRow avoid b => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_forallRow] at h
    have hb : interpSlice Δ R k ρT ρK (emptySemSchema :: ρR) γ1 α1 b w v1 v2 :=
      h.2 emptySemSchema rfl rfl (emptySemSchema_apart_all _)
        (fun _ hp => nomatch hp) (fun _ htl => nomatch htl)
    rcases interpSlice_meth_or_top k b hT hb with ⟨hmv, hnm⟩ | htop
    · exact Or.inl ⟨hmv, hnm⟩
    · exact Or.inr htop
  | .mu body => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_mu] at h
    exact Or.inr h.1
  | .tuple ts => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_tuple] at h
    rcases h with ⟨hsh, id1, id2, vs1, vs2, rfl, rfl, hl1, hl2, helems⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' =>
      refine ⟨hl1.trans hl2.symm, fun i h1 h2 => ?_⟩
      have ht : i < ts.length := by omega
      have he1 : interpSlice Δ R (k' + 1) ρT ρK ρR γ1 α1 ts[i] w vs1[i] vs2[i] :=
        helems i ht h1 h2
      have he0 := (interpFam Δ R ρT ρK ρR γ1 α1 ts[i]).anti he1
      have hT0 : ∀ Rf ∈ ρT, BoundedByTopUpTo Δ R k' Rf :=
        fun Rf hm j hj => hT Rf hm j (Nat.le_succ_of_le hj)
      have _ := tyMeasure_lt_of_getElem_list ht
      rcases interpSlice_meth_or_top k' ts[i] hT0 he0 with ⟨hmv, _⟩ | htop
      · exact Or.inl hmv
      · exact Or.inr htop
  | .record fs => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_record] at h
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdist, hkeys, htopF, _⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' => exact ⟨hdist, hkeys, htopF⟩
  | .openRec (.mk es tl ord) => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_openRec_iff] at h
    rcases h with ⟨hsh, id1, id2, vfs1, vfs2, rfl, rfl, hdist, hkeys, htopF, _, _⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' => exact ⟨hdist, hkeys, htopF⟩
  | .row (.mk es tl ord) => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_row] at h
    rcases h with ⟨hsh, id1, id2, fs1, fs2, rfl, rfl, hdist, hkeys, htopC, _, _⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' =>
      exact ⟨hdist, hkeys, fun i h1 h2 => (topFam Δ R).anti (htopC i h1 h2)⟩
  | .table (.mk es tl ord) => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_table] at h
    rcases h with ⟨hsh, id1, id2, cols, rs1, rs2, rfl, rfl, hdist, hrlen, htopC, _, _, _⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' =>
      refine ⟨rfl, hdist, hrlen, fun rIdx hr1 hr2 => ?_⟩
      obtain ⟨hc1, hc2, hcells⟩ := htopC rIdx hr1 hr2
      exact ⟨hc1, hc2, fun cIdx h1 h2 => (topFam Δ R).anti (hcells cIdx h1 h2)⟩
  | .ref elemTy => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_ref] at h
    rcases h with ⟨l1, l2, rfl, rfl, href, htopR⟩
    refine Or.inr (mkTopSlice (.refVal href.locRel) rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' => exact htopR
  | .rawArray elemTy => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_rawArray] at h
    rcases h with ⟨l1, l2, rfl, rfl, harr, htopA⟩
    refine Or.inr (mkTopSlice (.arrVal harr.locRel) rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' => exact htopA
  | .data adtId args => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_data] at h
    rcases h with ⟨hsh, adt, varIdx, id1, id2, vdecl, vs1, vs2, hadt, hvar, rfl, rfl, hl1, hl2, _, hfields⟩
    refine Or.inr (mkTopSlice hsh rfl rfl ?_)
    cases k with
    | zero => trivial
    | succ k' =>
      rcases hfields with ⟨_, Rs, hlenRs, htopRs, hfTop⟩
      exact ⟨rfl, rfl, adt, vdecl, Rs, hadt, hvar, hlenRs, hl1, hl2, htopRs, hfTop⟩
  | .refine rId _ valArgs u => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_refine] at h
    rcases interpSlice_meth_or_top k u hT h.1 with ⟨hmv, hnm⟩ | htop
    · exact Or.inl ⟨hmv, hnm⟩
    · exact Or.inr htop
  | .union a b => by
    dsimp only [interpSlice, interpFam] at h
    rw [rawInterp_union] at h
    rcases h with ha | hb
    · rcases interpSlice_meth_or_top k a hT ha with ⟨hmv, hnm⟩ | htop
      · refine Or.inl ⟨hmv, ?_⟩
        simp [noSurfaceMeth, hnm]
      · exact Or.inr htop
    · rcases interpSlice_meth_or_top k b hT hb with ⟨hmv, hnm⟩ | htop
      · refine Or.inl ⟨hmv, ?_⟩
        simp [noSurfaceMeth, hnm]
      · exact Or.inr htop
termination_by (k, tyMeasure t)
decreasing_by
  all_goals
    first
    | (apply lex2_lt_k; omega)
    | (apply lex2_le_sub (by omega);
       try (simp only [tyMeasure]);
       omega)

theorem noSurfaceMeth_semTop {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    {w : World k} {v1 v2 : DynExpr}
    (hnm : noSurfaceMeth t = true)
    (hT : ∀ Rf ∈ ρT, BoundedByTopUpTo Δ R k Rf)
    (h : interpSlice Δ R k ρT ρK ρR γ1 α1 t w v1 v2) :
    topSlice Δ R k w v1 v2 := by
  rcases interpSlice_meth_or_top k t hT h with ⟨_, hf⟩ | htop
  · rw [hnm] at hf; cases hf
  · exact htop

theorem noSurfaceMeth_bounded {Δ : Adts} {R : Refines} {k : Nat}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty}
    (hnm : noSurfaceMeth t = true)
    (hT : ∀ Rf ∈ ρT, BoundedByTopUpTo Δ R k Rf) :
    BoundedByTopUpTo Δ R k (interpFam Δ R ρT ρK ρR γ1 α1 t) := by
  intro j hj wj u1 u2 hu
  exact noSurfaceMeth_semTop hnm (fun Rf hm m hm' => hT Rf hm m (Nat.le_trans hm' hj)) hu

theorem nonMethFieldTy_not_lam0 {Δ : Adts} {R : Refines}
    {ρK : List PString} {ρR : List RawSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)}
    {w0 : World 0} {ar : Nat} {d1 d2 : DynExpr}
    (t : Ty) {ρT : List RawFam}
    (hnm : nonMethFieldTy t = true)
    (h : rawInterp Δ R 0 ρT ρK ρR γ1 α1 t w0 (.lam ar d1) (.lam ar d2)) : False := by
  cases t with
  | top | tvar _ | arrow _ _ | meth _ _ | forall_ _ | forallKey _ _ | forallRow _ _ =>
    simp [nonMethFieldTy] at hnm
  | bot => rw [rawInterp_bot] at h; exact h
  | num => rw [rawInterp_num] at h; rcases h with ⟨_, hf, _⟩; cases hf
  | str => rw [rawInterp_str] at h; rcases h with ⟨_, hf, _⟩; cases hf
  | singStr _ => rw [rawInterp_singStr] at h; cases h.1
  | bool => rw [rawInterp_bool] at h; rcases h with ⟨_, hf, _⟩; cases hf
  | nothing => rw [rawInterp_nothing] at h; cases h.1
  | tuple _ => rw [rawInterp_tuple] at h; rcases h.2 with ⟨_, _, _, _, hf, _⟩; cases hf
  | record _ => rw [rawInterp_record] at h; rcases h.2 with ⟨_, _, _, _, hf, _⟩; cases hf
  | openRec sch =>
    cases sch with
    | mk _ _ _ => rw [rawInterp_openRec_iff] at h; rcases h.2 with ⟨_, _, _, _, hf, _⟩; cases hf
  | row sch =>
    cases sch with
    | mk _ _ _ => rw [rawInterp_row] at h; rcases h.2 with ⟨_, _, _, _, hf, _⟩; cases hf
  | table sch =>
    cases sch with
    | mk _ _ _ => rw [rawInterp_table] at h; rcases h.2 with ⟨_, _, _, _, _, hf, _⟩; cases hf
  | ref _ => rw [rawInterp_ref] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
  | rawArray _ => rw [rawInterp_rawArray] at h; rcases h with ⟨_, _, hf, _⟩; cases hf
  | data _ _ =>
    rw [rawInterp_data] at h; rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, hf, _⟩; cases hf
  | mu body =>
    simp only [nonMethFieldTy] at hnm
    have hunf := (rawInterp_mu_unfold_iff.mp h).2
    exact nonMethFieldTy_not_lam0 body hnm hunf
  | refine _ _ _ u =>
    simp only [nonMethFieldTy] at hnm
    rw [rawInterp_refine] at h
    exact nonMethFieldTy_not_lam0 u hnm h.1
  | union a b =>
    simp only [nonMethFieldTy, Bool.and_eq_true] at hnm
    rw [rawInterp_union] at h
    rcases h with ha | hb
    · exact nonMethFieldTy_not_lam0 a hnm.1 ha
    · exact nonMethFieldTy_not_lam0 b hnm.2 hb

theorem nonMethFieldTy_not_canBeMeth {Δ : Adts} {R : Refines}
    {ρT : List SemTypeFam} {ρK : List PString} {ρR : List SemSchema}
    {γ1 : List DynExpr} {α1 : List (List DynExpr)} {t : Ty} {defs1 : DynDefs}
    (hnm : nonMethFieldTy t = true) :
    ¬ SemFieldCanBeMethAtRaw defs1 (interpFam Δ R ρT ρK ρR γ1 α1 t).rel := by
  rintro ⟨w0, ar, d1, d2, _, h⟩
  exact nonMethFieldTy_not_lam0 t hnm h

theorem WorldDefsWf.init (Δ : Adts) (R : Refines) (k : Nat) :
    WorldDefsWf Δ R k (initWorld k) := by
  refine ⟨by simp [initBaseWorld, initBaseWorldCanon], fun _ _ h => ?_, fun _ _ h => ?_,
    fun _ _ _ _ _ _ h => ?_, ?_⟩
  · rw [wBase_initWorld] at h; cases h
  · rw [wBase_initWorld] at h; cases h
  · rw [wBase_initWorld] at h; cases h
  · rw [wBase_initWorld]; exact pureDefs_init Δ (maxDynStoreFreePred_on [])

theorem WorldDefsWf.mono_keepDefs {Δ : Adts} {R : Refines} {k : Nat} {w w' : World k}
    (hkeep : WExtKeepDefs k w w') (h : WorldDefsWf Δ R k w) :
    WorldDefsWf Δ R k w' := by
  rcases hkeep with ⟨hext, hd1, hd2⟩
  refine ⟨by rw [hd1, hd2]; exact h.1,
    fun i d1 hi => h.2.1 i d1 (hd1 ▸ hi),
    fun i d2 hi => h.2.2.1 i d2 (hd2 ▸ hi),
    fun adtId adt hk hadt hhk d1 hi => ?_,
    by rw [hd1, ← hext.base.canonDefsEq]; exact h.2.2.2.2⟩
  obtain ⟨d2, hi2, hrel⟩ := h.2.2.2.1 adtId adt hk hadt hhk d1 (hd1 ▸ hi)
  exact ⟨d2, hd2.symm ▸ hi2,
    (interpFam Δ R [] [] [] [] [] (expectedEqualsHookTy adtId adt hk.eqResAdtId hk.eqModeAdtId)).mono hext hrel⟩

theorem WorldDefsWf.anti {Δ : Adts} {R : Refines} {k : Nat} {w : World (k + 1)}
    (h : WorldDefsWf Δ R (k + 1) w) :
    WorldDefsWf Δ R k (trunc1 w) := by
  refine ⟨by simpa only [wBase_trunc1] using h.1,
    fun i d1 hi => h.2.1 i d1 (by simpa only [wBase_trunc1] using hi),
    fun i d2 hi => h.2.2.1 i d2 (by simpa only [wBase_trunc1] using hi),
    fun adtId adt hk hadt hhk d1 hi => ?_,
    by simpa only [wBase_trunc1] using h.2.2.2.2⟩
  obtain ⟨d2, hi2, hrel⟩ := h.2.2.2.1 adtId adt hk hadt hhk d1 (by simpa only [wBase_trunc1] using hi)
  exact ⟨d2, by simpa only [wBase_trunc1] using hi2,
    (interpFam Δ R [] [] [] [] [] (expectedEqualsHookTy adtId adt hk.eqResAdtId hk.eqModeAdtId)).anti hrel⟩

theorem WorldDefsWf.antiLe {Δ : Adts} {R : Refines} {j k : Nat} (hj : j ≤ k) {w : World k}
    (h : WorldDefsWf Δ R k w) :
    WorldDefsWf Δ R j (truncLe hj w) := by
  refine ⟨by simpa only [wBase_truncLe] using h.1,
    fun i d1 hi => h.2.1 i d1 (by simpa only [wBase_truncLe] using hi),
    fun i d2 hi => h.2.2.1 i d2 (by simpa only [wBase_truncLe] using hi),
    fun adtId adt hk hadt hhk d1 hi => ?_,
    by simpa only [wBase_truncLe] using h.2.2.2.2⟩
  obtain ⟨d2, hi2, hrel⟩ := h.2.2.2.1 adtId adt hk hadt hhk d1 (by simpa only [wBase_truncLe] using hi)
  exact ⟨d2, by simpa only [wBase_truncLe] using hi2,
    (interpFam Δ R [] [] [] [] [] (expectedEqualsHookTy adtId adt hk.eqResAdtId hk.eqModeAdtId)).antiLe hj hrel⟩

end StaticPyretVerify
