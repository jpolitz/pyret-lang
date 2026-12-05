import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Semantics

namespace StaticPyret

def RenValid (Γ Γ' : List Ty) (ρ : Nat → Nat) : Prop :=
  ∀ i t, Γ[i]? = some t → Γ'[ρ i]? = some t

theorem renValid_liftRen {Γ Γ' : List Ty} {ρ : Nat → Nat} (P : List Ty)
    (hρ : RenValid Γ Γ' ρ) :
    RenValid (P ++ Γ) (P ++ Γ') (liftRen P.length ρ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftRen
  split at hi
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left hlt]
    exact hi
  · rename_i hge
    have hle : P.length ≤ i := Nat.le_of_not_lt hge
    simp [hge]
    have hle2 : P.length ≤ P.length + ρ (i - P.length) := Nat.le_add_right _ _
    rw [List.getElem?_append_right hle2]
    have hsub : P.length + ρ (i - P.length) - P.length = ρ (i - P.length) := Nat.add_sub_cancel_left _ _
    rw [hsub]
    exact hρ (i - P.length) t hi

theorem renameBodies_length (nRec : Nat) (ρ : Nat → Nat) :
    ∀ (ss : List (List Ty × Ty)) (bs : List Expr),
      (renameBodies ss nRec ρ bs).length = bs.length
  | _, [] => rfl
  | [], b :: bs => by
    simp [renameBodies, renameBodies_length nRec ρ [] bs]
  | s :: ss, b :: bs => by
    simp [renameBodies, renameBodies_length nRec ρ ss bs]

theorem substBodies_length (nRec : Nat) (σ : Nat → Expr) :
    ∀ (ss : List (List Ty × Ty)) (bs : List Expr),
      (substBodies ss nRec σ bs).length = bs.length
  | _, [] => rfl
  | [], b :: bs => by
    simp [substBodies, substBodies_length nRec σ [] bs]
  | s :: ss, b :: bs => by
    simp [substBodies, substBodies_length nRec σ ss bs]

theorem sigArrows_length (sig : List (List Ty × Ty)) :
    (sigArrows sig).length = sig.length := by
  simp [sigArrows]

theorem typing_rename {Δ : Defs} {Γ Γ' : List Ty} {e : Expr} {T : Ty} {ρ : Nat → Nat}
    (ht : HasType Δ Γ e T) (hρ : RenValid Γ Γ' ρ) :
    HasType Δ Γ' (rename ρ e) T := by
  revert Γ' ρ
  refine HasType.rec
    (motive_1 := fun Γ e T _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasType Δ Γ' (rename ρ e) T)
    (motive_2 := fun Γ es ts _ =>
      ∀ {Γ' : List Ty} {ρ : Nat → Nat}, RenValid Γ Γ' ρ → HasTypeArgs Δ Γ' (renameExprs ρ es) ts)
    (motive_3 := fun Γ_rec ss bs _ =>
      ∀ (R Γ0 Γ' : List Ty) (ρ : Nat → Nat),
        Γ_rec = R ++ Γ0 → RenValid Γ0 Γ' ρ →
        HasTypeBodies Δ (R ++ Γ') ss (renameBodies ss R.length ρ bs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro Γ i t hi Γ' ρ hρ
    exact .t_bvar (hρ i t hi)
  · intro Γ i d hd Γ' ρ _
    exact .t_gvar hd
  · intro Γ nv Γ' ρ _
    exact .t_lit_num
  · intro Γ s Γ' ρ _
    exact .t_lit_str
  · intro Γ b Γ' ρ _
    exact .t_lit_bool
  · intro Γ Γ' ρ _
    exact .t_lit_nothing
  · intro Γ paramTys body retTy _ ih Γ' ρ hρ
    exact .t_lam (ih (renValid_liftRen paramTys hρ))
  · intro Γ sig bodies idx ps rt hlen hidx _ ihBodies Γ' ρ hρ
    have hb := ihBodies (sigArrows sig) Γ Γ' ρ rfl hρ
    rw [sigArrows_length] at hb
    have hlen' : sig.length = (renameBodies sig sig.length ρ bodies).length := by
      rw [renameBodies_length]; exact hlen
    exact .t_recLam hlen' hidx hb
  · intro Γ sig bodies body T hlen _ _ ihBodies ihBody Γ' ρ hρ
    have hb := ihBodies (sigArrows sig) Γ Γ' ρ rfl hρ
    rw [sigArrows_length] at hb
    have hlen' : sig.length = (renameBodies sig sig.length ρ bodies).length := by
      rw [renameBodies_length]; exact hlen
    have hbody := ihBody (renValid_liftRen (sigArrows sig) hρ)
    rw [sigArrows_length] at hbody
    exact .t_letrec hlen' hb hbody
  · intro Γ fn args paramTys retTy _ _ ihFn ihArgs Γ' ρ hρ
    exact .t_app (ihFn hρ) (ihArgs hρ)
  · intro Γ p args paramTys retTy hδ _ ihArgs Γ' ρ hρ
    exact .t_primApp hδ (ihArgs hρ)
  · intro Γ ty val body resTy _ _ ihVal ihBody Γ' ρ hρ
    have hρ1 : RenValid ([ty] ++ Γ) ([ty] ++ Γ') (liftRen ([ty] : List Ty).length ρ) :=
      renValid_liftRen [ty] hρ
    exact .t_let (ihVal hρ) (ihBody hρ1)
  · intro Γ cond tBr eBr T _ _ _ ihc iht ihe Γ' ρ hρ
    exact .t_if (ihc hρ) (iht hρ) (ihe hρ)
  · intro Γ e1 e2 T1 T2 _ _ ih1 ih2 Γ' ρ hρ
    exact .t_seq (ih1 hρ) (ih2 hρ)
  · intro Γ e S T _ hsub ih Γ' ρ hρ
    exact .t_sub (ih hρ) hsub
  · intro Γ e _ ih Γ' ρ hρ
    exact .t_raise (ih hρ)
  · intro Γ e S T _ hsub ih Γ' ρ hρ
    exact .t_subsumption (ih hρ) hsub
  · intro Γ Γ' ρ _
    exact .nil
  · intro Γ e es t ts _ _ ihe ihes Γ' ρ hρ
    exact .cons (ihe hρ) (ihes hρ)
  · intro Γ_rec R Γ0 Γ' ρ _ _
    exact .nil
  · intro Γ_rec s ss b bs _ _ ihb ihbs R Γ0 Γ' ρ hEq hρ
    subst hEq
    have hassoc1 : s.1 ++ (R ++ Γ0) = (s.1 ++ R) ++ Γ0 := (List.append_assoc _ _ _).symm
    have hassoc2 : (s.1 ++ R) ++ Γ' = s.1 ++ (R ++ Γ') := List.append_assoc _ _ _
    have hlift : RenValid ((s.1 ++ R) ++ Γ0) ((s.1 ++ R) ++ Γ') (liftRen (s.1 ++ R).length ρ) :=
      renValid_liftRen (s.1 ++ R) hρ
    have hb' : HasType Δ (s.1 ++ (R ++ Γ')) (rename (liftRen (s.1.length + R.length) ρ) b) s.2 := by
      have hlenSR : (s.1 ++ R).length = s.1.length + R.length := List.length_append
      rw [← hlenSR, ← hassoc2]
      apply ihb
      rw [← hassoc1] at hlift
      exact hlift
    exact .cons hb' (ihbs R Γ0 Γ' ρ rfl hρ)

def SubstValid (Δ : Defs) (Γ Γ' : List Ty) (σ : Nat → Expr) : Prop :=
  ∀ i t, Γ[i]? = some t → HasType Δ Γ' (σ i) t

theorem substValid_liftN {Δ : Defs} {Γ Γ' : List Ty} {σ : Nat → Expr} (P : List Ty)
    (hσ : SubstValid Δ Γ Γ' σ) :
    SubstValid Δ (P ++ Γ) (P ++ Γ') (liftN P.length σ) := by
  intro i t hi
  rw [List.getElem?_append] at hi
  unfold liftN
  split at hi
  · rename_i hlt
    simp [hlt]
    exact .t_bvar (by rw [List.getElem?_append_left hlt]; exact hi)
  · rename_i hge
    simp [hge]
    have hsub := hσ (i - P.length) t hi
    apply typing_rename hsub
    intro j u hj
    have hle : P.length ≤ j + P.length := Nat.le_add_left _ _
    rw [List.getElem?_append_right hle]
    have hc : j + P.length - P.length = j := Nat.add_sub_cancel _ _
    rw [hc]
    exact hj

theorem typing_subst {Δ : Defs} {Γ Γ' : List Ty} {e : Expr} {T : Ty} {σ : Nat → Expr}
    (ht : HasType Δ Γ e T) (hσ : SubstValid Δ Γ Γ' σ) :
    HasType Δ Γ' (subst σ e) T := by
  revert Γ' σ
  refine HasType.rec
    (motive_1 := fun Γ e T _ =>
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ Γ Γ' σ → HasType Δ Γ' (subst σ e) T)
    (motive_2 := fun Γ es ts _ =>
      ∀ {Γ' : List Ty} {σ : Nat → Expr}, SubstValid Δ Γ Γ' σ → HasTypeArgs Δ Γ' (substExprs σ es) ts)
    (motive_3 := fun Γ_rec ss bs _ =>
      ∀ (R Γ0 Γ' : List Ty) (σ : Nat → Expr),
        Γ_rec = R ++ Γ0 → SubstValid Δ Γ0 Γ' σ →
        HasTypeBodies Δ (R ++ Γ') ss (substBodies ss R.length σ bs))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro Γ i t hi Γ' σ hσ
    exact hσ i t hi
  · intro Γ i d hd Γ' σ _
    exact .t_gvar hd
  · intro Γ nv Γ' σ _
    exact .t_lit_num
  · intro Γ s Γ' σ _
    exact .t_lit_str
  · intro Γ b Γ' σ _
    exact .t_lit_bool
  · intro Γ Γ' σ _
    exact .t_lit_nothing
  · intro Γ paramTys body retTy _ ih Γ' σ hσ
    exact .t_lam (ih (substValid_liftN paramTys hσ))
  · intro Γ sig bodies idx ps rt hlen hidx _ ihBodies Γ' σ hσ
    have hb := ihBodies (sigArrows sig) Γ Γ' σ rfl hσ
    rw [sigArrows_length] at hb
    have hlen' : sig.length = (substBodies sig sig.length σ bodies).length := by
      rw [substBodies_length]; exact hlen
    exact .t_recLam hlen' hidx hb
  · intro Γ sig bodies body T hlen _ _ ihBodies ihBody Γ' σ hσ
    have hb := ihBodies (sigArrows sig) Γ Γ' σ rfl hσ
    rw [sigArrows_length] at hb
    have hlen' : sig.length = (substBodies sig sig.length σ bodies).length := by
      rw [substBodies_length]; exact hlen
    have hbody := ihBody (substValid_liftN (sigArrows sig) hσ)
    rw [sigArrows_length] at hbody
    exact .t_letrec hlen' hb hbody
  · intro Γ fn args paramTys retTy _ _ ihFn ihArgs Γ' σ hσ
    exact .t_app (ihFn hσ) (ihArgs hσ)
  · intro Γ p args paramTys retTy hδ _ ihArgs Γ' σ hσ
    exact .t_primApp hδ (ihArgs hσ)
  · intro Γ ty val body resTy _ _ ihVal ihBody Γ' σ hσ
    have hσ1 : SubstValid Δ ([ty] ++ Γ) ([ty] ++ Γ') (liftN ([ty] : List Ty).length σ) :=
      substValid_liftN [ty] hσ
    exact .t_let (ihVal hσ) (ihBody hσ1)
  · intro Γ cond tBr eBr T _ _ _ ihc iht ihe Γ' σ hσ
    exact .t_if (ihc hσ) (iht hσ) (ihe hσ)
  · intro Γ e1 e2 T1 T2 _ _ ih1 ih2 Γ' σ hσ
    exact .t_seq (ih1 hσ) (ih2 hσ)
  · intro Γ e S T _ hsub ih Γ' σ hσ
    exact .t_sub (ih hσ) hsub
  · intro Γ e _ ih Γ' σ hσ
    exact .t_raise (ih hσ)
  · intro Γ e S T _ hsub ih Γ' σ hσ
    exact .t_subsumption (ih hσ) hsub
  · intro Γ Γ' σ _
    exact .nil
  · intro Γ e es t ts _ _ ihe ihes Γ' σ hσ
    exact .cons (ihe hσ) (ihes hσ)
  · intro Γ_rec R Γ0 Γ' σ _ _
    exact .nil
  · intro Γ_rec s ss b bs _ _ ihb ihbs R Γ0 Γ' σ hEq hσ
    subst hEq
    have hassoc1 : s.1 ++ (R ++ Γ0) = (s.1 ++ R) ++ Γ0 := (List.append_assoc _ _ _).symm
    have hassoc2 : (s.1 ++ R) ++ Γ' = s.1 ++ (R ++ Γ') := List.append_assoc _ _ _
    have hlift : SubstValid Δ ((s.1 ++ R) ++ Γ0) ((s.1 ++ R) ++ Γ') (liftN (s.1 ++ R).length σ) :=
      substValid_liftN (s.1 ++ R) hσ
    have hb' : HasType Δ (s.1 ++ (R ++ Γ')) (subst (liftN (s.1.length + R.length) σ) b) s.2 := by
      have hlenSR : (s.1 ++ R).length = s.1.length + R.length := List.length_append
      rw [← hlenSR, ← hassoc2]
      apply ihb
      rw [← hassoc1] at hlift
      exact hlift
    exact .cons hb' (ihbs R Γ0 Γ' σ rfl hσ)

theorem hasTypeArgs_length {Δ : Defs} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty}, HasTypeArgs Δ Γ es ts → es.length = ts.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hs => congrArg (· + 1) (hasTypeArgs_length hs)

theorem hasTypeArgs_get {Δ : Defs} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {i : Nat} {t : Ty}, HasTypeArgs Δ Γ es ts →
      (hlt : i < es.length) → ts[i]? = some t → HasType Δ Γ es[i] t
  | [], _, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, .cons he _, _, ht => by
    cases ht; exact he
  | _ :: _, _ :: _, _ + 1, _, .cons _ hs, hlt, ht =>
    hasTypeArgs_get hs (Nat.lt_of_succ_lt_succ hlt) ht

theorem typing_substList {Δ : Defs} {Γ : List Ty} {vs : List Expr} {V : List Ty} {e : Expr} {T : Ty}
    (hvs : HasTypeArgs Δ Γ vs V) (he : HasType Δ (V ++ Γ) e T) :
    HasType Δ Γ (substList vs e) T := by
  apply typing_subst he
  intro i t hi
  rw [List.getElem?_append] at hi
  have hlen : vs.length = V.length := hasTypeArgs_length hvs
  unfold substEnv
  split
  · rename_i hlt
    have hltV : i < V.length := hlen ▸ hlt
    simp only [hltV, ↓reduceIte] at hi
    exact hasTypeArgs_get hvs hlt hi
  · rename_i hge
    have hgeV : ¬ (i < V.length) := hlen ▸ hge
    simp [hgeV] at hi
    rw [hlen]
    exact .t_bvar hi

theorem hasTypeArgs_append {Δ : Defs} {Γ : List Ty} :
    ∀ {es1 es2 : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ Γ es1 ts1 → HasTypeArgs Δ Γ es2 ts2 →
      HasTypeArgs Δ Γ (es1 ++ es2) (ts1 ++ ts2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h1 hs1, h2 =>
    .cons h1 (hasTypeArgs_append hs1 h2)

theorem hasTypeArgs_sub {Δ : Defs} {Γ : List Ty} :
    ∀ {es : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ Γ es ts1 →
      List.Forall₂ (fun a b => Sub b a) ts2 ts1 →
      HasTypeArgs Δ Γ es ts2
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons he hes, .cons hsub hsubs =>
    .cons (.t_subsumption he hsub) (hasTypeArgs_sub hes hsubs)

theorem hasTypeBodies_get {Δ : Defs} {Γ_rec : List Ty} :
    ∀ {ss : List (List Ty × Ty)} {bs : List Expr} {idx : Nat} {ps : List Ty} {rt : Ty} {fbody : Expr},
      HasTypeBodies Δ Γ_rec ss bs →
      ss[idx]? = some (ps, rt) →
      bs[idx]? = some fbody →
      HasType Δ (ps ++ Γ_rec) fbody rt
  | [], _, _, _, _, _, .nil, hs, _ => by simp at hs
  | _ :: _, _ :: _, 0, _, _, _, .cons hb _, hs, hb_idx => by
    cases hs; cases hb_idx; exact hb
  | _ :: _, _ :: _, idx + 1, _, _, _, .cons _ hbs, hs, hb_idx =>
    hasTypeBodies_get hbs hs hb_idx

private theorem mkRecLams_typed_aux {Δ : Defs} {Γ : List Ty}
    {sig : List (List Ty × Ty)} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hbodies : HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies) :
    ∀ (k : Nat) (ss : List (List Ty × Ty)),
      k + ss.length = sig.length →
      (∀ j s, ss[j]? = some s → sig[k + j]? = some s) →
      HasTypeArgs Δ Γ
        ((List.range ss.length).map (fun j => Expr.recLam sig bodies (k + j)))
        (sigArrows ss)
  | _, [], _, _ => .nil
  | k, (ps, rt) :: ss, hsum, hget => by
    have hk : sig[k]? = some (ps, rt) := by
      have h0 := hget 0 (ps, rt) rfl
      simpa using h0
    have hhead : HasType Δ Γ (.recLam sig bodies k) (.arrow ps rt) :=
      .t_recLam hlen hk hbodies
    have htail := mkRecLams_typed_aux hlen hbodies (k + 1) ss
      (by simp at hsum; omega)
      (fun j s hj => by
        have hj' := hget (j + 1) s hj
        have hadd : k + (j + 1) = k + 1 + j := by omega
        rwa [← hadd])
    have hrng : List.range ((ps, rt) :: ss).length = 0 :: (List.range ss.length).map (· + 1) :=
      List.range_succ_eq_map
    simp only [hrng, List.map_cons, List.map_map, Nat.add_zero, sigArrows]
    have hfn : ((fun j => Expr.recLam sig bodies (k + j)) ∘ (· + 1)) =
        (fun j => Expr.recLam sig bodies (k + 1 + j)) := by
      funext j
      simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]
    rw [hfn]
    exact .cons hhead htail

theorem mkRecLams_typed {Δ : Defs} {Γ : List Ty}
    {sig : List (List Ty × Ty)} {bodies : List Expr}
    (hlen : sig.length = bodies.length)
    (hbodies : HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies) :
    HasTypeArgs Δ Γ (mkRecLams sig bodies) (sigArrows sig) := by
  have h := mkRecLams_typed_aux hlen hbodies 0 sig (Nat.zero_add _) (fun j s hj => by simpa using hj)
  simpa [mkRecLams] using h

theorem val_typing_inv {Δ : Defs} {Γ : List Ty} {v : Expr} {T : Ty}
    (hv : isVal v = true) (ht : HasType Δ Γ v T) :
    (∃ nv, v = .lit (.num nv) ∧ Sub .num T) ∨
    (∃ s, v = .lit (.str s) ∧ Sub .str T) ∨
    (∃ b, v = .lit (.bool b) ∧ Sub .bool T) ∨
    (v = .lit .nothing ∧ Sub .nothing T) ∨
    (∃ ps rt body, v = .lam ps body ∧ HasType Δ (ps ++ Γ) body rt ∧ Sub (.arrow ps rt) T) ∨
    (∃ sig bodies idx ps rt,
      v = .recLam sig bodies idx ∧
      sig.length = bodies.length ∧
      sig[idx]? = some (ps, rt) ∧
      HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies ∧
      Sub (.arrow ps rt) T) := by
  revert hv
  refine HasType.rec
    (motive_1 := fun Γ v T _ =>
      isVal v = true →
        (∃ nv, v = .lit (.num nv) ∧ Sub .num T) ∨
        (∃ s, v = .lit (.str s) ∧ Sub .str T) ∨
        (∃ b, v = .lit (.bool b) ∧ Sub .bool T) ∨
        (v = .lit .nothing ∧ Sub .nothing T) ∨
        (∃ ps rt body, v = .lam ps body ∧ HasType Δ (ps ++ Γ) body rt ∧ Sub (.arrow ps rt) T) ∨
        (∃ sig bodies idx ps rt,
          v = .recLam sig bodies idx ∧
          sig.length = bodies.length ∧
          sig[idx]? = some (ps, rt) ∧
          HasTypeBodies Δ (sigArrows sig ++ Γ) sig bodies ∧
          Sub (.arrow ps rt) T))
    (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · intro _ _ _ _ hv; cases hv
  · intro _ _ _ _ hv; cases hv
  · intro _ nv _; exact Or.inl ⟨nv, rfl, .sub_refl⟩
  · intro _ s _; exact Or.inr (Or.inl ⟨s, rfl, .sub_refl⟩)
  · intro _ b _; exact Or.inr (Or.inr (Or.inl ⟨b, rfl, .sub_refl⟩))
  · intro _ _; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, .sub_refl⟩)))
  · intro _ ps body rt hbody _ _
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ps, rt, body, rfl, hbody, .sub_refl⟩))))
  · intro _ sig bodies idx ps rt hlen hidx hbodies _ _
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨sig, bodies, idx, ps, rt, rfl, hlen, hidx, hbodies, .sub_refl⟩))))
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intros; contradiction
  · intro _ _ _ _ _ hsub ih hv
    rcases ih hv with
      ⟨nv, rfl, hs⟩ | ⟨s, rfl, hs⟩ | ⟨b, rfl, hs⟩ | ⟨rfl, hs⟩ |
      ⟨ps, rt, body, rfl, hb, hs⟩ | ⟨sig, bodies, idx, ps, rt, rfl, hl, hi, hbs, hs⟩
    · exact Or.inl ⟨nv, rfl, sub_trans hs hsub⟩
    · exact Or.inr (Or.inl ⟨s, rfl, sub_trans hs hsub⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, rfl, sub_trans hs hsub⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, sub_trans hs hsub⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ps, rt, body, rfl, hb, sub_trans hs hsub⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨sig, bodies, idx, ps, rt, rfl, hl, hi, hbs, sub_trans hs hsub⟩))))
  · intro _; trivial
  · intro _ _ _ _ _ _ _ _ _; trivial
  · intro _; trivial
  · intro _ _ _ _ _ _ _ _ _; trivial

theorem canonical_num {Δ : Defs} {v : Expr} (hv : isVal v = true) (ht : HasType Δ [] v .num) :
    ∃ nv, v = .lit (.num nv) := by
  rcases val_typing_inv hv ht with
    ⟨nv, rfl, _⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, hs⟩ | ⟨_, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩
  · exact ⟨nv, rfl⟩
  all_goals
    have hc := subCheck_complete hs
    simp [subCheck] at hc

theorem canonical_str {Δ : Defs} {v : Expr} (hv : isVal v = true) (ht : HasType Δ [] v .str) :
    ∃ s, v = .lit (.str s) := by
  rcases val_typing_inv hv ht with
    ⟨_, _, hs⟩ | ⟨s, rfl, _⟩ | ⟨_, _, hs⟩ | ⟨_, hs⟩ | ⟨_, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · exact ⟨s, rfl⟩
  all_goals
    have hc := subCheck_complete hs
    simp [subCheck] at hc

theorem canonical_bool {Δ : Defs} {v : Expr} (hv : isVal v = true) (ht : HasType Δ [] v .bool) :
    ∃ b, v = .lit (.bool b) := by
  rcases val_typing_inv hv ht with
    ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨b, rfl, _⟩ | ⟨_, hs⟩ | ⟨_, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · exact ⟨b, rfl⟩
  all_goals
    have hc := subCheck_complete hs
    simp [subCheck] at hc

theorem canonical_nothing {Δ : Defs} {v : Expr} (hv : isVal v = true) (ht : HasType Δ [] v .nothing) :
    v = .lit .nothing := by
  rcases val_typing_inv hv ht with
    ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, _, hs⟩ | ⟨_, _, _, _, _, _, _, _, _, hs⟩
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · rfl
  all_goals
    have hc := subCheck_complete hs
    simp [subCheck] at hc

theorem canonical_arrow {Δ : Defs} {v : Expr} {paramTys : List Ty} {retTy : Ty}
    (hv : isVal v = true) (ht : HasType Δ [] v (.arrow paramTys retTy)) :
    (∃ ps rt body,
      v = .lam ps body ∧
      HasType Δ (ps ++ []) body rt ∧
      List.Forall₂ (fun a b => Sub b a) ps paramTys ∧
      Sub rt retTy ∧
      ps.length = paramTys.length) ∨
    (∃ sig bodies idx ps rt,
      v = .recLam sig bodies idx ∧
      sig.length = bodies.length ∧
      sig[idx]? = some (ps, rt) ∧
      HasTypeBodies Δ (sigArrows sig ++ []) sig bodies ∧
      List.Forall₂ (fun a b => Sub b a) ps paramTys ∧
      Sub rt retTy ∧
      ps.length = paramTys.length) := by
  rcases val_typing_inv hv ht with
    ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, hs⟩ |
    ⟨ps, rt, body, rfl, hb, hs⟩ | ⟨sig, bodies, idx, ps, rt, rfl, hl, hi, hbs, hs⟩
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · have hc := subCheck_complete hs; simp [subCheck] at hc
  · obtain ⟨hps, hrt, hlen⟩ := sub_arrow_inv hs
    exact Or.inl ⟨ps, rt, body, rfl, hb, hps, hrt, hlen⟩
  · obtain ⟨hps, hrt, hlen⟩ := sub_arrow_inv hs
    exact Or.inr ⟨sig, bodies, idx, ps, rt, rfl, hl, hi, hbs, hps, hrt, hlen⟩

private def PrimParamAllowed : Ty → Prop
  | .num | .str | .bool | .top => True
  | _ => False

private theorem δ_ty_params_allowed (p : Prim) :
    ∀ t ∈ (δ_ty p).1, PrimParamAllowed t := by
  cases p <;> intro t ht <;> simp [δ_ty] at ht <;> rcases ht with rfl | rfl | rfl <;> trivial

private theorem val_to_primArgMatch {Δ : Defs} {v : Expr} {t : Ty}
    (hv : isVal v = true) (ht : HasType Δ [] v t) (hall : PrimParamAllowed t) :
    PrimArgMatch v t := by
  cases t with
  | num =>
    obtain ⟨nv, rfl⟩ := canonical_num hv ht
    exact .num nv
  | str =>
    obtain ⟨s, rfl⟩ := canonical_str hv ht
    exact .str s
  | bool =>
    obtain ⟨b, rfl⟩ := canonical_bool hv ht
    exact .bool b
  | top =>
    exact .top hv
  | _ => cases hall

private theorem vals_to_primArgMatches {Δ : Defs} :
    ∀ {vs : List Expr} {ts : List Ty},
      (∀ v ∈ vs, isVal v = true) →
      HasTypeArgs Δ [] vs ts →
      (∀ t ∈ ts, PrimParamAllowed t) →
      List.Forall₂ PrimArgMatch vs ts
  | [], [], _, .nil, _ => .nil
  | v :: _, t :: _, hvs, .cons ht hts, hall =>
    .cons
      (val_to_primArgMatch (hvs v List.mem_cons_self) ht (hall t List.mem_cons_self))
      (vals_to_primArgMatches
        (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
        hts
        (fun u hu => hall u (List.mem_cons_of_mem _ hu)))

private theorem primRetMatch_hasType {Δ : Defs} {v : Expr} {t : Ty}
    (h : PrimRetMatch v t) : HasType Δ [] v t := by
  cases h with
  | num _ => exact .t_lit_num
  | str _ => exact .t_lit_str
  | bool _ => exact .t_lit_bool
  | nothing => exact .t_lit_nothing

theorem δ_sound {Δ : Defs} (p : Prim) {vs : List Expr} {paramTys : List Ty} {retTy : Ty}
    (hδ : δ_ty p = (paramTys, retTy))
    (hvs : ∀ v ∈ vs, isVal v = true)
    (hargs : HasTypeArgs Δ [] vs paramTys) :
    ∃ res, δ_step p vs = some res ∧
      (∀ v', res = .ok v' → isVal v' = true ∧ HasType Δ [] v' retTy) := by
  have hall0 := δ_ty_params_allowed p
  have hp1 : (δ_ty p).1 = paramTys := by rw [hδ]
  have hp2 : (δ_ty p).2 = retTy := by rw [hδ]
  rw [hp1] at hall0
  have hpm : List.Forall₂ PrimArgMatch vs (δ_ty p).1 := by
    rw [hp1]
    exact vals_to_primArgMatches hvs hargs hall0
  obtain ⟨res, hstep, hok⟩ := δ_step_typed p hpm
  refine ⟨res, hstep, ?_⟩
  intro v' hv'
  obtain ⟨hval, hret⟩ := hok v' hv'
  rw [hp2] at hret
  exact ⟨hval, primRetMatch_hasType hret⟩

theorem val_no_step {Δ : Defs} {v : Expr} {out : StepOutcome}
    (hv : isVal v = true) (hs : Step Δ v out) : False := by
  cases hs <;> cases hv

theorem preservation {Δ : Defs} {e e' : Expr} {T : Ty}
    (hwf : WfDefs Δ) (ht : HasType Δ [] e T) (hstep : Step Δ e (.step e')) :
    HasType Δ [] e' T := by
  have hmain := HasType.rec
    (motive_1 := fun Γ e T _ =>
      Γ = [] → ∀ e', Step Δ e (.step e') → HasType Δ [] e' T)
    (motive_2 := fun Γ args paramTys _ =>
      Γ = [] → ∀ vs e e' rest,
        args = vs ++ e :: rest →
        (∀ v ∈ vs, isVal v = true) →
        Step Δ e (.step e') →
        HasTypeArgs Δ [] (vs ++ e' :: rest) paramTys)
    (motive_3 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact hmain rfl e' hstep
  · intro _ _ _ _ _ _ hs; cases hs
  · intro _ i d hd _ _ hs
    cases hs with
    | s_gvar hd' =>
      rw [hd] at hd'
      cases hd'
      exact (hwf d (List.mem_of_getElem? hd)).2
  · intro _ _ _ _ hs; cases hs
  · intro _ _ _ _ hs; cases hs
  · intro _ _ _ _ hs; cases hs
  · intro _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ hs; cases hs
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs; cases hs
  · intro Γ sig bodies body T hlen hbodies hbody _ _ hΓ _ hs
    subst hΓ
    cases hs with
    | s_letrec =>
      exact typing_substList (mkRecLams_typed hlen hbodies) hbody
  · intro Γ fn args paramTys retTy hfn hargs ihFn ihArgs hΓ _ hs
    subst hΓ
    cases hs with
    | s_app_fn_step hfs =>
      exact .t_app (ihFn rfl _ hfs) hargs
    | s_app_arg_step hvfn hvs hes =>
      exact .t_app hfn (ihArgs rfl _ _ _ _ rfl hvs hes)
    | s_app_lam hvs _ =>
      rcases canonical_arrow rfl hfn with
        ⟨ps, rt, body, heq, hbody, hpsSub, hrtSub, _⟩ |
        ⟨_, _, _, _, _, heq, _, _, _, _, _, _⟩
      · cases heq
        have hargs' := hasTypeArgs_sub hargs hpsSub
        exact .t_subsumption (typing_substList hargs' hbody) hrtSub
      · cases heq
    | s_app_recLam hvs hlen hsig hbodyIdx _ =>
      rcases canonical_arrow rfl hfn with
        ⟨_, _, _, heq, _, _, _, _⟩ |
        ⟨sig', bodies', idx', ps', rt', heq, hlen', hsig', hbodies', hpsSub, hrtSub, _⟩
      · cases heq
      · cases heq
        rw [hsig] at hsig'
        cases hsig'
        have hfbody := hasTypeBodies_get hbodies' hsig hbodyIdx
        have hvsTyped := hasTypeArgs_sub hargs hpsSub
        have hrecTyped := mkRecLams_typed hlen' hbodies'
        have hallArgs := hasTypeArgs_append hvsTyped hrecTyped
        rw [← List.append_assoc] at hfbody
        exact .t_subsumption (typing_substList hallArgs hfbody) hrtSub
  · intro Γ p args paramTys retTy hδ hargs ihArgs hΓ _ hs
    subst hΓ
    cases hs with
    | s_prim_arg_step hvs hes =>
      exact .t_primApp hδ (ihArgs rfl _ _ _ _ rfl hvs hes)
    | s_prim_ok hvs hok =>
      obtain ⟨res, hres, hvalid⟩ := δ_sound p hδ hvs hargs
      rw [hok] at hres
      cases hres
      exact (hvalid _ rfl).2
  · intro Γ ty val body resTy hval hbody ihVal _ hΓ _ hs
    subst hΓ
    cases hs with
    | s_let_step hvs =>
      exact .t_let (ihVal rfl _ hvs) hbody
    | s_let_val _ =>
      have h1 : HasTypeArgs Δ [] [ _ ] [ty] := .cons hval .nil
      exact typing_substList h1 hbody
  · intro Γ cond tBr eBr T hcond htBr heBr ihCond _ _ hΓ _ hs
    subst hΓ
    cases hs with
    | s_if_step hcs =>
      exact .t_if (ihCond rfl _ hcs) htBr heBr
    | s_if_true => exact htBr
    | s_if_false => exact heBr
  · intro Γ e1 e2 T1 T2 _ he2 ih1 _ hΓ _ hs
    subst hΓ
    cases hs with
    | s_seq_step hs1 =>
      exact .t_seq (ih1 rfl _ hs1) he2
    | s_seq_val _ => exact he2
  · intro Γ e S T he hsub ih hΓ _ hs
    subst hΓ
    cases hs with
    | s_sub_step hse =>
      exact .t_sub (ih rfl _ hse) hsub
    | s_sub_val _ =>
      exact .t_subsumption he hsub
  · intro Γ e _ ih hΓ _ hs
    subst hΓ
    cases hs with
    | s_raise_step hse =>
      exact .t_raise (ih rfl _ hse)
  · intro Γ e S T _ hsub ih hΓ e' hs
    exact .t_subsumption (ih hΓ e' hs) hsub
  · intro _ _ vs _ _ _ heq _ _
    cases vs <;> simp at heq
  · intro Γ e0 es t ts he0 hes ihe0 ihes hΓ vs e e' rest heq hvs hes_step
    subst hΓ
    cases vs with
    | nil =>
      simp at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact .cons (ihe0 rfl _ hes_step) hes
    | cons v vs' =>
      simp at heq
      obtain ⟨rfl, heq'⟩ := heq
      exact .cons he0 (ihes rfl vs' e e' rest heq' (fun x hx => hvs x (List.mem_cons_of_mem _ hx)) hes_step)
  · intro _; trivial
  · intro _ _ _ _ _ _ _ _ _; trivial

private theorem lt_of_getElem?_some :
    ∀ {α : Type} {xs : List α} {i : Nat} {x : α}, xs[i]? = some x → i < xs.length
  | _, [], _, _, h => by simp at h
  | _, _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _, _ :: xs, i + 1, _, h => Nat.succ_lt_succ (lt_of_getElem?_some (xs := xs) h)

theorem progress {Δ : Defs} {e : Expr} {T : Ty}
    (hwf : WfDefs Δ) (ht : HasType Δ [] e T) :
    isVal e = true ∨ ∃ out, Step Δ e out := by
  have _ := hwf
  have hmain := HasType.rec
    (motive_1 := fun Γ e _ _ =>
      Γ = [] → isVal e = true ∨ ∃ out, Step Δ e out)
    (motive_2 := fun Γ args _ _ =>
      Γ = [] →
        (∀ v ∈ args, isVal v = true) ∨
        ∃ vs e rest out, args = vs ++ e :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ e out)
    (motive_3 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
  · exact hmain rfl
  · intro Γ i t hi hΓ
    subst hΓ
    simp at hi
  · intro _ i d hd _
    exact Or.inr ⟨.step d.body, .s_gvar hd⟩
  · intro _ _ _; exact Or.inl rfl
  · intro _ _ _; exact Or.inl rfl
  · intro _ _ _; exact Or.inl rfl
  · intro _ _; exact Or.inl rfl
  · intro _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ _ _ _ _ _ _ _ _ _ _; exact Or.inl rfl
  · intro _ sig bodies body _ _ _ _ _ _ _
    exact Or.inr ⟨.step (substList (mkRecLams sig bodies) body), .s_letrec⟩
  · intro Γ fn args paramTys retTy hfn hargs ihFn ihArgs hΓ
    subst hΓ
    rcases ihFn rfl with hvFn | ⟨outFn, hsFn⟩
    · rcases ihArgs rfl with hvArgs | ⟨vs, argE, rest, outArg, rfl, hvs, hsArg⟩
      · have hlenArgs : args.length = paramTys.length := hasTypeArgs_length hargs
        rcases canonical_arrow hvFn hfn with
          ⟨ps, _, body, rfl, _, _, _, hpsLen⟩ |
          ⟨sig, bodies, idx, ps, rt, rfl, hlenSB, hsigIdx, _, _, _, hpsLen⟩
        · exact Or.inr ⟨.step (substList args body), .s_app_lam hvArgs (hlenArgs.trans hpsLen.symm)⟩
        · have hidxLt : idx < bodies.length := hlenSB ▸ lt_of_getElem?_some hsigIdx
          exact Or.inr ⟨.step (substList (args ++ mkRecLams sig bodies) bodies[idx]),
            .s_app_recLam hvArgs hlenSB hsigIdx (List.getElem?_eq_getElem hidxLt) (hlenArgs.trans hpsLen.symm)⟩
      · cases outArg with
        | step argE' => exact Or.inr ⟨.step (.app fn (vs ++ argE' :: rest)), .s_app_arg_step hvFn hvs hsArg⟩
        | err err => exact Or.inr ⟨.err err, .s_app_arg_err hvFn hvs hsArg⟩
    · cases outFn with
      | step fn' => exact Or.inr ⟨.step (.app fn' args), .s_app_fn_step hsFn⟩
      | err err => exact Or.inr ⟨.err err, .s_app_fn_err hsFn⟩
  · intro Γ p args paramTys retTy hδ hargs ihArgs hΓ
    subst hΓ
    rcases ihArgs rfl with hvArgs | ⟨vs, argE, rest, outArg, rfl, hvs, hsArg⟩
    · obtain ⟨res, hres, _⟩ := δ_sound p hδ hvArgs hargs
      cases res with
      | ok v' => exact Or.inr ⟨.step v', .s_prim_ok hvArgs hres⟩
      | error err => exact Or.inr ⟨.err err, .s_prim_err hvArgs hres⟩
    · cases outArg with
      | step argE' => exact Or.inr ⟨.step (.primApp p (vs ++ argE' :: rest)), .s_prim_arg_step hvs hsArg⟩
      | err err => exact Or.inr ⟨.err err, .s_prim_arg_err hvs hsArg⟩
  · intro Γ ty val body _ _ _ ihVal _ hΓ
    subst hΓ
    rcases ihVal rfl with hvVal | ⟨outVal, hsVal⟩
    · exact Or.inr ⟨.step (substList [val] body), .s_let_val hvVal⟩
    · cases outVal with
      | step val' => exact Or.inr ⟨.step (.let_ ty val' body), .s_let_step hsVal⟩
      | err err => exact Or.inr ⟨.err err, .s_let_err hsVal⟩
  · intro Γ cond tBr eBr _ hcond _ _ ihCond _ _ hΓ
    subst hΓ
    rcases ihCond rfl with hvCond | ⟨outCond, hsCond⟩
    · obtain ⟨b, rfl⟩ := canonical_bool hvCond hcond
      cases b with
      | true => exact Or.inr ⟨.step tBr, .s_if_true⟩
      | false => exact Or.inr ⟨.step eBr, .s_if_false⟩
    · cases outCond with
      | step cond' => exact Or.inr ⟨.step (.if_ cond' tBr eBr), .s_if_step hsCond⟩
      | err err => exact Or.inr ⟨.err err, .s_if_err hsCond⟩
  · intro Γ e1 e2 _ _ _ _ ih1 _ hΓ
    subst hΓ
    rcases ih1 rfl with hv1 | ⟨out1, hs1⟩
    · exact Or.inr ⟨.step e2, .s_seq_val hv1⟩
    · cases out1 with
      | step e1' => exact Or.inr ⟨.step (.seq e1' e2), .s_seq_step hs1⟩
      | err err => exact Or.inr ⟨.err err, .s_seq_err hs1⟩
  · intro Γ e _ T _ _ ih hΓ
    subst hΓ
    rcases ih rfl with hve | ⟨oute, hse⟩
    · exact Or.inr ⟨.step e, .s_sub_val hve⟩
    · cases oute with
      | step e' => exact Or.inr ⟨.step (.sub e' T), .s_sub_step hse⟩
      | err err => exact Or.inr ⟨.err err, .s_sub_err hse⟩
  · intro Γ e _ ih hΓ
    subst hΓ
    rcases ih rfl with hve | ⟨oute, hse⟩
    · exact Or.inr ⟨.err .userRaise, .s_raise_val hve⟩
    · cases oute with
      | step e' => exact Or.inr ⟨.step (.raise e'), .s_raise_step hse⟩
      | err err => exact Or.inr ⟨.err err, .s_raise_err hse⟩
  · intro _ _ _ _ _ _ ih hΓ
    exact ih hΓ
  · intro _ _
    exact Or.inl (fun _ h => by cases h)
  · intro Γ e es _ _ _ _ ihe ihes hΓ
    subst hΓ
    rcases ihe rfl with hve | ⟨oute, hse⟩
    · rcases ihes rfl with hves | ⟨vs, argE, rest, outArg, rfl, hvs, hsArg⟩
      · refine Or.inl (fun v hv => ?_)
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hves v h
      · refine Or.inr ⟨e :: vs, argE, rest, outArg, rfl, ?_, hsArg⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl h => subst h; exact hve
        | inr h => exact hvs v h
    · exact Or.inr ⟨[], e, es, oute, rfl, (fun _ h => by cases h), hse⟩
  · intro _; trivial
  · intro _ _ _ _ _ _ _ _ _; trivial

end StaticPyret
