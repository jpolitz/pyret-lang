import StaticPyretVerify.StoreFree

namespace StaticPyretVerify

open StaticPyret

private theorem forall2_imp {α β : Type} {R1 R2 : α → β → Prop}
    (f : ∀ a b, R1 a b → R2 a b) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R1 xs ys → List.Forall₂ R2 xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons (f _ _ h) (forall2_imp f hs)

structure PartialBij where
  pairs : List (Nat × Nat)
  leftInj : ∀ {x y1 y2}, (x, y1) ∈ pairs → (x, y2) ∈ pairs → y1 = y2
  rightInj : ∀ {x1 x2 y}, (x1, y) ∈ pairs → (x2, y) ∈ pairs → x1 = x2

namespace PartialBij

def Rel (B : PartialBij) (x y : Nat) : Prop := (x, y) ∈ B.pairs

def Dom (B : PartialBij) (x : Nat) : Prop := ∃ y, (x, y) ∈ B.pairs

def Cod (B : PartialBij) (y : Nat) : Prop := ∃ x, (x, y) ∈ B.pairs

def Bounded (B : PartialBij) (a1 a2 : Nat) : Prop :=
  ∀ {x y}, (x, y) ∈ B.pairs → x < a1 ∧ y < a2

def Sub (B1 B2 : PartialBij) : Prop :=
  ∀ {x y}, (x, y) ∈ B1.pairs → (x, y) ∈ B2.pairs

theorem Sub.refl (B : PartialBij) : B.Sub B := fun h => h

theorem Sub.trans {B1 B2 B3 : PartialBij} (h12 : B1.Sub B2) (h23 : B2.Sub B3) : B1.Sub B3 :=
  fun h => h23 (h12 h)

theorem Bounded.mono {B : PartialBij} {a1 a2 a1' a2' : Nat}
    (hb : B.Bounded a1 a2) (h1 : a1 ≤ a1') (h2 : a2 ≤ a2') :
    B.Bounded a1' a2' := by
  intro x y hmem
  obtain ⟨hx, hy⟩ := hb hmem
  exact ⟨Nat.lt_of_lt_of_le hx h1, Nat.lt_of_lt_of_le hy h2⟩

theorem eq_iff {B : PartialBij} {x1 y1 x2 y2 : Nat}
    (h1 : B.Rel x1 y1) (h2 : B.Rel x2 y2) :
    x1 = x2 ↔ y1 = y2 := by
  constructor
  · intro hx; subst hx; exact B.leftInj h1 h2
  · intro hy; subst hy; exact B.rightInj h1 h2

theorem beq_eq {B : PartialBij} {x1 y1 x2 y2 : Nat}
    (h1 : B.Rel x1 y1) (h2 : B.Rel x2 y2) :
    (x1 == x2) = (y1 == y2) := by
  by_cases hx : x1 = x2
  · have hy : y1 = y2 := (B.eq_iff h1 h2).mp hx
    rw [beq_iff_eq.mpr hx, beq_iff_eq.mpr hy]
  · have hy : y1 ≠ y2 := fun h => hx ((B.eq_iff h1 h2).mpr h)
    rw [beq_eq_false_iff_ne.mpr hx, beq_eq_false_iff_ne.mpr hy]

theorem bne_eq {B : PartialBij} {x1 y1 x2 y2 : Nat}
    (h1 : B.Rel x1 y1) (h2 : B.Rel x2 y2) :
    (x1 != x2) = (y1 != y2) := by
  simp only [bne]
  rw [B.beq_eq h1 h2]

theorem some_beq_eq {B : PartialBij} {x1 y1 x2 y2 : Nat}
    (h1 : B.Rel x1 y1) (h2 : B.Rel x2 y2) :
    ((some x1 : Option Nat) == some x2) = ((some y1 : Option Nat) == some y2) := by
  change (x1 == x2) = (y1 == y2)
  exact B.beq_eq h1 h2

def empty : PartialBij where
  pairs := []
  leftInj h1 _ := by cases h1
  rightInj h1 _ := by cases h1

theorem empty_bounded (a1 a2 : Nat) : empty.Bounded a1 a2 := by
  intro _ _ h; cases h

def initAlloc : PartialBij where
  pairs := [(0, 0)]
  leftInj h1 h2 := by
    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact h1.2.trans h2.2.symm
  rightInj h1 h2 := by
    simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
    exact h1.1.trans h2.1.symm

theorem initAlloc_bounded : initAlloc.Bounded 1 1 := by
  intro x y h
  simp only [initAlloc, List.mem_singleton, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩

theorem initAlloc_rel_zero : initAlloc.Rel 0 0 :=
  List.mem_singleton.mpr rfl

theorem not_dom_of_bounded {B : PartialBij} {a1 a2 x : Nat}
    (hb : B.Bounded a1 a2) (hx : a1 ≤ x) : ¬ B.Dom x := by
  rintro ⟨y, hmem⟩
  have hlt := (hb hmem).1
  omega

theorem not_cod_of_bounded {B : PartialBij} {a1 a2 y : Nat}
    (hb : B.Bounded a1 a2) (hy : a2 ≤ y) : ¬ B.Cod y := by
  rintro ⟨x, hmem⟩
  have hlt := (hb hmem).2
  omega

def insert (B : PartialBij) (x y : Nat) (hx : ¬ B.Dom x) (hy : ¬ B.Cod y) : PartialBij where
  pairs := (x, y) :: B.pairs
  leftInj {x0 y1 y2} h1 h2 := by
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm
    · have heq : x0 = x := (Prod.mk.inj h1').1
      subst heq
      exact False.elim (hx ⟨y2, h2'⟩)
    · have heq : x0 = x := (Prod.mk.inj h2').1
      subst heq
      exact False.elim (hx ⟨y1, h1'⟩)
    · exact B.leftInj h1' h2'
  rightInj {x1 x2 y0} h1 h2 := by
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · exact (Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm
    · have heq : y0 = y := (Prod.mk.inj h1').2
      subst heq
      exact False.elim (hy ⟨x2, h2'⟩)
    · have heq : y0 = y := (Prod.mk.inj h2').2
      subst heq
      exact False.elim (hy ⟨x1, h1'⟩)
    · exact B.rightInj h1' h2'

theorem insert_sub (B : PartialBij) (x y : Nat) (hx : ¬ B.Dom x) (hy : ¬ B.Cod y) :
    B.Sub (B.insert x y hx hy) :=
  fun h => List.mem_cons_of_mem _ h

theorem insert_rel_self (B : PartialBij) (x y : Nat) (hx : ¬ B.Dom x) (hy : ¬ B.Cod y) :
    (B.insert x y hx hy).Rel x y :=
  List.mem_cons_self

theorem insert_bounded {B : PartialBij} {a1 a2 a1' a2' x y : Nat}
    (hb : B.Bounded a1 a2) (hx : ¬ B.Dom x) (hy : ¬ B.Cod y)
    (h1 : a1 ≤ a1') (h2 : a2 ≤ a2') (hxlt : x < a1') (hylt : y < a2') :
    (B.insert x y hx hy).Bounded a1' a2' := by
  intro x0 y0 hmem
  rcases List.mem_cons.mp hmem with heq | hrest
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact ⟨hxlt, hylt⟩
  · exact (hb.mono h1 h2) hrest

end PartialBij

private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedupList xs else x :: dedupList xs

private theorem mem_dedupList {α : Type} [DecidableEq α] (xs : List α) (z : α) :
    z ∈ dedupList xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons x rest ih =>
    dsimp only [dedupList]
    by_cases h : x ∈ rest
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hz) <;> assumption
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (xs : List α) :
    (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    dsimp only [dedupList]
    by_cases h : x ∈ rest
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte, List.nodup_cons, mem_dedupList, not_false_eq_true, true_and]
      exact ih

private theorem nodup_sub_length_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ ys := hsub x (.head _)
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (.tail _ hz))
    have ih := nodup_sub_length_le hnd.2 hsub'
    have hlen : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    dsimp only [List.length]
    omega

private def prodList {α : Type} : List α → List α → List (α × α)
  | [], _ => []
  | x :: xs, ys => ys.map (fun y => (x, y)) ++ prodList xs ys

private theorem length_prodList {α : Type} (xs ys : List α) :
    (prodList xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [prodList]
  | cons x rest ih =>
    dsimp only [prodList, List.length]
    rw [List.length_append, List.length_map, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem mem_prodList {α : Type} {xs ys : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ ys) : (a, b) ∈ prodList xs ys := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    dsimp only [prodList]
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    · exact List.mem_append_right _ (ih hrest)

private theorem nodup_map_on {α β : Type} (f : α → β) :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: rest, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    dsimp only [List.map]
    rw [List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_on f hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
    rintro ⟨y, hy, heq⟩
    have hxy : y = x := hinj y (.tail _ hy) x (.head _) heq
    subst hxy
    exact hnd.1 hy

private def PartialBij.domList (B : PartialBij) : List Nat :=
  dedupList (B.pairs.map Prod.fst)

private def PartialBij.codList (B : PartialBij) : List Nat :=
  dedupList (B.pairs.map Prod.snd)

private theorem PartialBij.mem_domList_iff (B : PartialBij) (x : Nat) :
    x ∈ B.domList ↔ B.Dom x := by
  unfold PartialBij.domList PartialBij.Dom
  rw [mem_dedupList, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩; exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩; exact ⟨(x, b), hmem, rfl⟩

private theorem PartialBij.mem_codList_iff (B : PartialBij) (y : Nat) :
    y ∈ B.codList ↔ B.Cod y := by
  unfold PartialBij.codList PartialBij.Cod
  rw [mem_dedupList, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩; exact ⟨a, hmem⟩
  · rintro ⟨a, hmem⟩; exact ⟨(a, y), hmem, rfl⟩

private def PartialBij.fwdLookup (B : PartialBij) (x : Nat) : Nat :=
  match B.pairs.find? (fun p => p.1 == x) with
  | some (_, y) => y
  | none => 0

private theorem PartialBij.fwdLookup_rel {B : PartialBij} {x : Nat} (hx : B.Dom x) :
    B.Rel x (B.fwdLookup x) := by
  unfold PartialBij.fwdLookup
  cases hf : B.pairs.find? (fun p => p.1 == x) with
  | none =>
    rcases hx with ⟨y, hmem⟩
    have hnone := List.find?_eq_none.mp hf (x, y) hmem
    simp at hnone
  | some p =>
    rcases p with ⟨x', y'⟩
    have hmem := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    subst heq
    exact hmem

private theorem PartialBij.domList_length_le {B : PartialBij} {s1 s2 : Nat}
    (hb : B.Bounded s1 s2) : B.domList.length ≤ s1 ∧ B.domList.length ≤ s2 := by
  have hnd : B.domList.Nodup := nodup_dedupList _
  have hle1 : B.domList.length ≤ s1 := by
    have hsub : ∀ x ∈ B.domList, x ∈ List.range s1 := by
      intro x hx
      rcases (B.mem_domList_iff x).mp hx with ⟨y, hmem⟩
      exact List.mem_range.mpr (hb hmem).1
    have h := nodup_sub_length_le hnd hsub
    rwa [List.length_range] at h
  have hle2 : B.domList.length ≤ s2 := by
    have hmapNd : (B.domList.map B.fwdLookup).Nodup := by
      refine nodup_map_on B.fwdLookup hnd ?_
      intro x1 hx1 x2 hx2 heq
      have hr1 := B.fwdLookup_rel ((B.mem_domList_iff x1).mp hx1)
      have hr2 := B.fwdLookup_rel ((B.mem_domList_iff x2).mp hx2)
      rw [heq] at hr1
      exact B.rightInj hr1 hr2
    have hsub2 : ∀ y ∈ B.domList.map B.fwdLookup, y ∈ List.range s2 := by
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      have hdom : B.Dom x := (B.mem_domList_iff x).mp hx
      exact List.mem_range.mpr (hb (B.fwdLookup_rel hdom)).2
    have h := nodup_sub_length_le hmapNd hsub2
    rw [List.length_map, List.length_range] at h
    exact h
  exact ⟨hle1, hle2⟩

private def PartialBij.bwdLookup (B : PartialBij) (y : Nat) : Nat :=
  match B.pairs.find? (fun p => p.2 == y) with
  | some (x, _) => x
  | none => 0

private theorem PartialBij.bwdLookup_rel {B : PartialBij} {y : Nat} (hy : B.Cod y) :
    B.Rel (B.bwdLookup y) y := by
  unfold PartialBij.bwdLookup
  cases hf : B.pairs.find? (fun p => p.2 == y) with
  | none =>
    rcases hy with ⟨x, hmem⟩
    have hnone := List.find?_eq_none.mp hf (x, y) hmem
    simp at hnone
  | some p =>
    rcases p with ⟨x', y'⟩
    have hmem := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    subst heq
    exact hmem

private theorem PartialBij.codList_length_le {B : PartialBij} {s1 s2 : Nat}
    (hb : B.Bounded s1 s2) : B.codList.length ≤ s1 ∧ B.codList.length ≤ s2 := by
  have hnd : B.codList.Nodup := nodup_dedupList _
  have hle2 : B.codList.length ≤ s2 := by
    have hsub : ∀ y ∈ B.codList, y ∈ List.range s2 := by
      intro y hy
      rcases (B.mem_codList_iff y).mp hy with ⟨x, hmem⟩
      exact List.mem_range.mpr (hb hmem).2
    have h := nodup_sub_length_le hnd hsub
    rwa [List.length_range] at h
  have hle1 : B.codList.length ≤ s1 := by
    have hmapNd : (B.codList.map B.bwdLookup).Nodup := by
      refine nodup_map_on B.bwdLookup hnd ?_
      intro y1 hy1 y2 hy2 heq
      have hr1 := B.bwdLookup_rel ((B.mem_codList_iff y1).mp hy1)
      have hr2 := B.bwdLookup_rel ((B.mem_codList_iff y2).mp hy2)
      rw [heq] at hr1
      exact B.leftInj hr1 hr2
    have hsub1 : ∀ x ∈ B.codList.map B.bwdLookup, x ∈ List.range s1 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hcod : B.Cod y := (B.mem_codList_iff y).mp hy
      exact List.mem_range.mpr (hb (B.bwdLookup_rel hcod)).1
    have h := nodup_sub_length_le hmapNd hsub1
    rw [List.length_map, List.length_range] at h
    exact h
  exact ⟨hle1, hle2⟩

mutual
inductive ValShapeSim (abij lbij : PartialBij) : DynExpr → DynExpr → Prop where
  | lit (l : Lit) : ValShapeSim abij lbij (.lit l) (.lit l)
  | lam (ar : Nat) (b1 b2 : DynExpr) : ValShapeSim abij lbij (.lam ar b1) (.lam ar b2)
  | recLam (ars : List Nat) (bs1 bs2 : List DynExpr) (idx : Nat) :
      ValShapeSim abij lbij (.recLam ars bs1 idx) (.recLam ars bs2 idx)
  | methVal (b1 b2 : DynExpr) : ValShapeSim abij lbij (.methVal b1) (.methVal b2)
  | refVal {l1 l2 : Nat} (hl : lbij.Rel l1 l2) : ValShapeSim abij lbij (.refVal l1) (.refVal l2)
  | arrVal {l1 l2 : Nat} (hl : lbij.Rel l1 l2) : ValShapeSim abij lbij (.arrVal l1) (.arrVal l2)
  | tuple {id1 id2 : Nat} {vs1 vs2 : List DynExpr}
      (hid : abij.Rel id1 id2)
      (hrel : ValShapeSimList abij lbij vs1 vs2) :
      ValShapeSim abij lbij (.tuple (some id1) vs1) (.tuple (some id2) vs2)
  | record {id1 id2 : Nat} {fs1 fs2 : List (PString × DynExpr)}
      (hid : abij.Rel id1 id2)
      (hrel : ValShapeSimFields abij lbij fs1 fs2) :
      ValShapeSim abij lbij (.record (some id1) fs1) (.record (some id2) fs2)
  | rowLit {id1 id2 : Nat} {fs1 fs2 : List (PString × DynExpr)}
      (hid : abij.Rel id1 id2)
      (hrel : ValShapeSimFields abij lbij fs1 fs2) :
      ValShapeSim abij lbij (.rowLit (some id1) fs1) (.rowLit (some id2) fs2)
  | tableLit {id1 id2 : Nat} (cols : List PString) {rs1 rs2 : List (List DynExpr)}
      (hid : abij.Rel id1 id2)
      (hrel : ValShapeSimRows abij lbij rs1 rs2) :
      ValShapeSim abij lbij (.tableLit (some id1) cols rs1) (.tableLit (some id2) cols rs2)
  | adtCtor (adtId varIdx : Nat) {id1 id2 : Nat} {vs1 vs2 : List DynExpr}
      (hid : abij.Rel id1 id2)
      (hrel : ValShapeSimList abij lbij vs1 vs2) :
      ValShapeSim abij lbij (.adtCtor adtId varIdx (some id1) vs1) (.adtCtor adtId varIdx (some id2) vs2)

inductive ValShapeSimList (abij lbij : PartialBij) : List DynExpr → List DynExpr → Prop where
  | nil : ValShapeSimList abij lbij [] []
  | cons {v1 v2 : DynExpr} {vs1 vs2 : List DynExpr} :
      ValShapeSim abij lbij v1 v2 →
      ValShapeSimList abij lbij vs1 vs2 →
      ValShapeSimList abij lbij (v1 :: vs1) (v2 :: vs2)

inductive ValShapeSimFields (abij lbij : PartialBij) :
    List (PString × DynExpr) → List (PString × DynExpr) → Prop where
  | nil : ValShapeSimFields abij lbij [] []
  | cons (k : PString) {v1 v2 : DynExpr} {fs1 fs2 : List (PString × DynExpr)} :
      ValShapeSim abij lbij v1 v2 →
      ValShapeSimFields abij lbij fs1 fs2 →
      ValShapeSimFields abij lbij ((k, v1) :: fs1) ((k, v2) :: fs2)

inductive ValShapeSimRows (abij lbij : PartialBij) :
    List (List DynExpr) → List (List DynExpr) → Prop where
  | nil : ValShapeSimRows abij lbij [] []
  | cons {r1 r2 : List DynExpr} {rs1 rs2 : List (List DynExpr)} :
      ValShapeSimList abij lbij r1 r2 →
      ValShapeSimRows abij lbij rs1 rs2 →
      ValShapeSimRows abij lbij (r1 :: rs1) (r2 :: rs2)
end

theorem valShapeSimList_iff_forall2 {abij lbij : PartialBij} :
    ∀ {vs1 vs2 : List DynExpr},
      ValShapeSimList abij lbij vs1 vs2 ↔ List.Forall₂ (ValShapeSim abij lbij) vs1 vs2
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, _ :: _ =>
    ⟨fun h => by cases h with | cons hv hvs => exact .cons hv (valShapeSimList_iff_forall2.mp hvs),
     fun h => by cases h with | cons hv hvs => exact .cons hv (valShapeSimList_iff_forall2.mpr hvs)⟩

theorem valShapeSimFields_iff_forall2 {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 ↔
        List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ ValShapeSim abij lbij p1.2 p2.2) fs1 fs2
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | (k1, _) :: _, (_, _) :: _ =>
    ⟨fun h => by
       cases h with
       | cons _ hv hfs => exact .cons ⟨rfl, hv⟩ (valShapeSimFields_iff_forall2.mp hfs),
     fun h => by
       cases h with
       | cons hp hfs =>
         dsimp only at hp
         rcases hp with ⟨rfl, hv⟩
         exact .cons k1 hv (valShapeSimFields_iff_forall2.mpr hfs)⟩

theorem valShapeSimRows_iff_forall2 {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 ↔
        List.Forall₂ (List.Forall₂ (ValShapeSim abij lbij)) rs1 rs2
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | _ :: _, [] => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | [], _ :: _ => ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | _ :: _, _ :: _ =>
    ⟨fun h => by
       cases h with
       | cons hr hrs => exact .cons (valShapeSimList_iff_forall2.mp hr) (valShapeSimRows_iff_forall2.mp hrs),
     fun h => by
       cases h with
       | cons hr hrs => exact .cons (valShapeSimList_iff_forall2.mpr hr) (valShapeSimRows_iff_forall2.mpr hrs)⟩

mutual
theorem ValShapeSim.mono {abij abij' lbij lbij' : PartialBij}
    (ha : abij.Sub abij') (hl : lbij.Sub lbij') :
    ∀ {v1 v2 : DynExpr}, ValShapeSim abij lbij v1 v2 → ValShapeSim abij' lbij' v1 v2
  | _, _, .lit l => .lit l
  | _, _, .lam ar b1 b2 => .lam ar b1 b2
  | _, _, .recLam ars bs1 bs2 idx => .recLam ars bs1 bs2 idx
  | _, _, .methVal b1 b2 => .methVal b1 b2
  | _, _, .refVal h => .refVal (hl h)
  | _, _, .arrVal h => .arrVal (hl h)
  | _, _, .tuple hid hrel => .tuple (ha hid) (ValShapeSimList.mono ha hl hrel)
  | _, _, .record hid hrel => .record (ha hid) (ValShapeSimFields.mono ha hl hrel)
  | _, _, .rowLit hid hrel => .rowLit (ha hid) (ValShapeSimFields.mono ha hl hrel)
  | _, _, .tableLit cols hid hrel => .tableLit cols (ha hid) (ValShapeSimRows.mono ha hl hrel)
  | _, _, .adtCtor a c hid hrel => .adtCtor a c (ha hid) (ValShapeSimList.mono ha hl hrel)

theorem ValShapeSimList.mono {abij abij' lbij lbij' : PartialBij}
    (ha : abij.Sub abij') (hl : lbij.Sub lbij') :
    ∀ {vs1 vs2 : List DynExpr}, ValShapeSimList abij lbij vs1 vs2 → ValShapeSimList abij' lbij' vs1 vs2
  | _, _, .nil => .nil
  | _, _, .cons hv hvs => .cons (ValShapeSim.mono ha hl hv) (ValShapeSimList.mono ha hl hvs)

theorem ValShapeSimFields.mono {abij abij' lbij lbij' : PartialBij}
    (ha : abij.Sub abij') (hl : lbij.Sub lbij') :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 → ValShapeSimFields abij' lbij' fs1 fs2
  | _, _, .nil => .nil
  | _, _, .cons k hv hfs => .cons k (ValShapeSim.mono ha hl hv) (ValShapeSimFields.mono ha hl hfs)

theorem ValShapeSimRows.mono {abij abij' lbij lbij' : PartialBij}
    (ha : abij.Sub abij') (hl : lbij.Sub lbij') :
    ∀ {rs1 rs2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 → ValShapeSimRows abij' lbij' rs1 rs2
  | _, _, .nil => .nil
  | _, _, .cons hr hrs => .cons (ValShapeSimList.mono ha hl hr) (ValShapeSimRows.mono ha hl hrs)
end

mutual
theorem ValShapeSim.isDynVal_both {abij lbij : PartialBij} :
    ∀ {v1 v2 : DynExpr}, ValShapeSim abij lbij v1 v2 → isDynVal v1 = true ∧ isDynVal v2 = true
  | _, _, .lit _ | _, _, .lam _ _ _ | _, _, .recLam _ _ _ _
  | _, _, .methVal _ _ | _, _, .refVal _ | _, _, .arrVal _ => ⟨rfl, rfl⟩
  | _, _, .tuple _ hrel | _, _, .adtCtor _ _ _ hrel =>
    ValShapeSimList.isDynValList_both hrel
  | _, _, .record _ hrel | _, _, .rowLit _ hrel =>
    ValShapeSimFields.isDynValFields_both hrel
  | _, _, .tableLit _ _ hrel =>
    ValShapeSimRows.isDynValRows_both hrel

theorem ValShapeSimList.isDynValList_both {abij lbij : PartialBij} :
    ∀ {vs1 vs2 : List DynExpr},
      ValShapeSimList abij lbij vs1 vs2 → isDynValList vs1 = true ∧ isDynValList vs2 = true
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons hv hvs => by
    obtain ⟨h1, h2⟩ := hv.isDynVal_both
    obtain ⟨hs1, hs2⟩ := hvs.isDynValList_both
    simp [isDynValList, h1, h2, hs1, hs2]

theorem ValShapeSimFields.isDynValFields_both {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 → isDynValFields fs1 = true ∧ isDynValFields fs2 = true
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons _ hv hfs => by
    obtain ⟨h1, h2⟩ := hv.isDynVal_both
    obtain ⟨hs1, hs2⟩ := hfs.isDynValFields_both
    simp [isDynValFields, h1, h2, hs1, hs2]

theorem ValShapeSimRows.isDynValRows_both {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 → isDynValRows rs1 = true ∧ isDynValRows rs2 = true
  | _, _, .nil => ⟨rfl, rfl⟩
  | _, _, .cons hr hrs => by
    obtain ⟨h1, h2⟩ := hr.isDynValList_both
    obtain ⟨hs1, hs2⟩ := hrs.isDynValRows_both
    simp [isDynValRows, h1, h2, hs1, hs2]
end

theorem ValShapeSim.isDynVal_left {abij lbij : PartialBij} {v1 v2 : DynExpr}
    (h : ValShapeSim abij lbij v1 v2) : isDynVal v1 = true := h.isDynVal_both.1

theorem ValShapeSim.isDynVal_right {abij lbij : PartialBij} {v1 v2 : DynExpr}
    (h : ValShapeSim abij lbij v1 v2) : isDynVal v2 = true := h.isDynVal_both.2

mutual
theorem ValShapeSim.valDepth_eq {abij lbij : PartialBij} :
    ∀ {v1 v2 : DynExpr}, ValShapeSim abij lbij v1 v2 → valDepth v1 = valDepth v2
  | _, _, .lit _ | _, _, .lam _ _ _ | _, _, .recLam _ _ _ _
  | _, _, .methVal _ _ | _, _, .refVal _ | _, _, .arrVal _ => rfl
  | _, _, .tuple _ hrel => congrArg (· + 1) hrel.valDepthList_eq
  | _, _, .record _ hrel => congrArg (· + 1) hrel.valDepthFields_eq
  | _, _, .rowLit _ hrel => congrArg (· + 1) hrel.valDepthFields_eq
  | _, _, .tableLit _ _ hrel => congrArg (· + 1) hrel.valDepthRows_eq
  | _, _, .adtCtor _ _ _ hrel => congrArg (· + 1) hrel.valDepthList_eq

theorem ValShapeSimList.valDepthList_eq {abij lbij : PartialBij} :
    ∀ {vs1 vs2 : List DynExpr}, ValShapeSimList abij lbij vs1 vs2 → valDepthList vs1 = valDepthList vs2
  | _, _, .nil => rfl
  | _, _, .cons hv hvs => by simp [valDepthList, hv.valDepth_eq, hvs.valDepthList_eq]

theorem ValShapeSimFields.valDepthFields_eq {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 → valDepthFields fs1 = valDepthFields fs2
  | _, _, .nil => rfl
  | _, _, .cons _ hv hfs => by simp [valDepthFields, hv.valDepth_eq, hfs.valDepthFields_eq]

theorem ValShapeSimRows.valDepthRows_eq {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 → valDepthRows rs1 = valDepthRows rs2
  | _, _, .nil => rfl
  | _, _, .cons hr hrs => by simp [valDepthRows, hr.valDepthList_eq, hrs.valDepthRows_eq]
end

theorem ValShapeSimList.length_eq {abij lbij : PartialBij} :
    ∀ {vs1 vs2 : List DynExpr}, ValShapeSimList abij lbij vs1 vs2 → vs1.length = vs2.length
  | _, _, .nil => rfl
  | _, _, .cons _ hvs => congrArg (· + 1) hvs.length_eq

theorem ValShapeSimFields.keys_eq {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 → fs1.map Prod.fst = fs2.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons k _ hfs => congrArg (k :: ·) hfs.keys_eq

theorem ValShapeSimFields.length_eq {abij lbij : PartialBij}
    {fs1 fs2 : List (PString × DynExpr)} (h : ValShapeSimFields abij lbij fs1 fs2) :
    fs1.length = fs2.length := by
  have hk := congrArg List.length h.keys_eq
  simpa using hk

theorem ValShapeSimRows.length_eq {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)}, ValShapeSimRows abij lbij rs1 rs2 → rs1.length = rs2.length
  | _, _, .nil => rfl
  | _, _, .cons _ hrs => congrArg (· + 1) hrs.length_eq

theorem ValShapeSim.purePrimRel (abij lbij : PartialBij) :
    PurePrimRel id (ValShapeSim abij lbij) where
  fAdt_inj _ _ h := h
  isDynVal_eq h := by rw [h.isDynVal_left, h.isDynVal_right]
  isDynFuncVal_eq h := by cases h <;> rfl
  isDynMethVal_eq h := by cases h <;> rfl
  valDepth_eq h := h.valDepth_eq
  eqStruct_eq h := by cases h <;> rfl
  lit_inv h := by cases h; rfl
  refVal_inv h := by cases h with | @refVal l1 _ _ => exact ⟨l1, rfl⟩
  arrVal_inv h := by cases h with | @arrVal l1 _ _ => exact ⟨l1, rfl⟩
  tuple_inv h := by
    cases h with
    | @tuple id1 _ vs1 _ _ hrel =>
      exact ⟨some id1, vs1, rfl, rfl, valShapeSimList_iff_forall2.mp hrel⟩
  record_inv h := by
    cases h with
    | @record id1 _ fs1 _ _ hrel =>
      exact ⟨some id1, fs1, rfl, rfl, valShapeSimFields_iff_forall2.mp hrel⟩
  rowLit_inv h := by
    cases h with
    | @rowLit id1 _ fs1 _ _ hrel =>
      exact ⟨some id1, fs1, rfl, rfl, valShapeSimFields_iff_forall2.mp hrel⟩
  tableLit_inv h := by
    cases h with
    | @tableLit id1 _ cols rs1 _ _ hrel =>
      exact ⟨some id1, rs1, rfl, rfl, valShapeSimRows_iff_forall2.mp hrel⟩
  adtCtor_inv h := by
    cases h with
    | @adtCtor a c id1 _ vs1 _ _ hrel =>
      exact ⟨some id1, vs1, rfl, rfl, valShapeSimList_iff_forall2.mp hrel⟩

inductive CellShapeSim (abij lbij : PartialBij) : DynStoreCell → DynStoreCell → Prop where
  | refNone : CellShapeSim abij lbij (.refCell none) (.refCell none)
  | refSome {v1 v2 : DynExpr} (hv : ValShapeSim abij lbij v1 v2) :
      CellShapeSim abij lbij (.refCell (some v1)) (.refCell (some v2))
  | arr {vs1 vs2 : List DynExpr} (hvs : ValShapeSimList abij lbij vs1 vs2) :
      CellShapeSim abij lbij (.arrCell vs1) (.arrCell vs2)

theorem CellShapeSim.mono {abij abij' lbij lbij' : PartialBij}
    (ha : abij.Sub abij') (hl : lbij.Sub lbij') {c1 c2 : DynStoreCell}
    (h : CellShapeSim abij lbij c1 c2) : CellShapeSim abij' lbij' c1 c2 := by
  cases h with
  | refNone => exact .refNone
  | refSome hv => exact .refSome (hv.mono ha hl)
  | arr hvs => exact .arr (hvs.mono ha hl)

theorem CellShapeSim.cellDepth_eq {abij lbij : PartialBij} {c1 c2 : DynStoreCell}
    (h : CellShapeSim abij lbij c1 c2) : cellDepth c1 = cellDepth c2 := by
  cases h with
  | refNone => rfl
  | refSome hv => simp [cellDepth, hv.valDepth_eq]
  | arr hvs => simp [cellDepth, hvs.valDepthList_eq]

def StoreShapeSim (abij lbij : PartialBij) (σ1 σ2 : DynStore) : Prop :=
  lbij.Bounded σ1.length σ2.length ∧
  ∀ {l1 l2}, lbij.Rel l1 l2 →
    ∃ c1 c2, σ1[l1]? = some c1 ∧ σ2[l2]? = some c2 ∧ CellShapeSim abij lbij c1 c2

theorem StoreShapeSim.mono_alloc {abij abij' lbij : PartialBij} {σ1 σ2 : DynStore}
    (ha : abij.Sub abij') (h : StoreShapeSim abij lbij σ1 σ2) :
    StoreShapeSim abij' lbij σ1 σ2 := by
  refine ⟨h.1, fun hl => ?_⟩
  obtain ⟨c1, c2, h1, h2, hc⟩ := h.2 hl
  exact ⟨c1, c2, h1, h2, hc.mono ha (PartialBij.Sub.refl lbij)⟩

theorem StoreShapeSim.prefix_left {abij lbij : PartialBij} {σ1 σ1' σ2 : DynStore}
    (h : StoreShapeSim abij lbij σ1 σ2) (hpre : σ1 <+: σ1') :
    StoreShapeSim abij lbij σ1' σ2 := by
  rcases hpre with ⟨rest, rfl⟩
  refine ⟨PartialBij.Bounded.mono h.1 (by simp) (Nat.le_refl _), fun {l1 l2} hl => ?_⟩
  obtain ⟨c1, c2, h1, h2, hc⟩ := h.2 hl
  have hlt1 : l1 < σ1.length := (h.1 hl).1
  rw [List.getElem?_append_left hlt1]
  exact ⟨c1, c2, h1, h2, hc⟩

theorem StoreShapeSim.append_pair {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    {c1 c2 : DynStoreCell}
    (h : StoreShapeSim abij lbij σ1 σ2)
    (hx : ¬ lbij.Dom σ1.length) (hy : ¬ lbij.Cod σ2.length)
    (hc : CellShapeSim abij (lbij.insert σ1.length σ2.length hx hy) c1 c2) :
    StoreShapeSim abij (lbij.insert σ1.length σ2.length hx hy) (σ1 ++ [c1]) (σ2 ++ [c2]) := by
  let lbij' := lbij.insert σ1.length σ2.length hx hy
  have hsub : lbij.Sub lbij' := lbij.insert_sub σ1.length σ2.length hx hy
  refine ⟨?_, fun {l1 l2} hl => ?_⟩
  · simp only [List.length_append, List.length_singleton]
    exact lbij.insert_bounded h.1 hx hy (Nat.le_succ _) (Nat.le_succ _)
      (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  · rcases List.mem_cons.mp hl with heq | hold
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have h1 : (σ1 ++ [c1])[σ1.length]? = some c1 := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      have h2 : (σ2 ++ [c2])[σ2.length]? = some c2 := by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp
      exact ⟨c1, c2, h1, h2, hc⟩
    · obtain ⟨d1, d2, hd1, hd2, hdc⟩ := h.2 hold
      have hlt1 : l1 < σ1.length := (h.1 hold).1
      have hlt2 : l2 < σ2.length := (h.1 hold).2
      rw [List.getElem?_append_left hlt1, List.getElem?_append_left hlt2]
      exact ⟨d1, d2, hd1, hd2, hdc.mono (PartialBij.Sub.refl abij) hsub⟩

theorem StoreShapeSim.set_pair {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    {l1 l2 : Nat} {c1 c2 : DynStoreCell}
    (h : StoreShapeSim abij lbij σ1 σ2)
    (hl : lbij.Rel l1 l2)
    (hc : CellShapeSim abij lbij c1 c2) :
    StoreShapeSim abij lbij (σ1.set l1 c1) (σ2.set l2 c2) := by
  have hlt1 : l1 < σ1.length := (h.1 hl).1
  have hlt2 : l2 < σ2.length := (h.1 hl).2
  refine ⟨?_, fun {x1 x2} hx => ?_⟩
  · rw [List.length_set, List.length_set]; exact h.1
  · by_cases heq1 : l1 = x1
    · have heq2 : l2 = x2 := (lbij.eq_iff hl hx).mp heq1
      subst heq1; subst heq2
      rw [List.getElem?_set_self hlt1, List.getElem?_set_self hlt2]
      exact ⟨c1, c2, rfl, rfl, hc⟩
    · have heq2 : l2 ≠ x2 := fun h2 => heq1 ((lbij.eq_iff hl hx).mpr h2)
      rw [List.getElem?_set_ne heq1, List.getElem?_set_ne heq2]
      exact h.2 hx

theorem identicalFn_congr (Δ : Adts) {abij lbij : PartialBij}
    {u1 u2 v1 v2 : DynExpr}
    (hu : ValShapeSim abij lbij u1 u2)
    (hv : ValShapeSim abij lbij v1 v2) :
    identicalFn Δ u1 v1 = identicalFn Δ u2 v2 := by
  have hRel := ValShapeSim.purePrimRel abij lbij
  have hfu := hRel.isDynFuncVal_eq hu
  have hfv := hRel.isDynFuncVal_eq hv
  have hmu := hRel.isDynMethVal_eq hu
  have hmv := hRel.isDynMethVal_eq hv
  unfold identicalFn
  rw [hfu, hfv, hmu, hmv]
  by_cases hfn : (isDynFuncVal u2 && isDynFuncVal v2) = true
  · simp [hfn]
  · simp only [hfn, Bool.false_eq_true, ↓reduceIte]
    by_cases hmt : (isDynMethVal u2 && isDynMethVal v2) = true
    · simp [hmt]
    · simp only [hmt, Bool.false_eq_true, ↓reduceIte]
      cases hu with
      | lit l1 =>
        cases hv with
        | lit _ => rfl
        | _ =>
          cases l1 with
          | num nv => cases nv <;> rfl
          | _ => rfl
      | lam _ _ _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | _ => rfl
      | recLam _ _ _ _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | _ => rfl
      | methVal _ _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | _ => rfl
      | refVal hl1 =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | refVal hl2 => dsimp only; rw [lbij.beq_eq hl1 hl2]
        | _ => rfl
      | arrVal hl1 =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | arrVal hl2 => dsimp only; rw [lbij.beq_eq hl1 hl2]
        | _ => rfl
      | tuple hid1 _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | tuple hid2 _ => dsimp only; rw [abij.beq_eq hid1 hid2]
        | _ => rfl
      | record hid1 _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | record hid2 _ => dsimp only; rw [abij.beq_eq hid1 hid2]
        | _ => rfl
      | rowLit hid1 _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | rowLit hid2 _ => dsimp only; rw [abij.beq_eq hid1 hid2]
        | _ => rfl
      | tableLit _ hid1 _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | tableLit _ hid2 _ => dsimp only; rw [abij.beq_eq hid1 hid2]
        | _ => rfl
      | adtCtor _ _ hid1 _ =>
        cases hv with
        | lit l2 =>
          cases l2 with
          | num nv => cases nv <;> rfl
          | _ => rfl
        | adtCtor _ _ hid2 _ => dsimp only; rw [abij.beq_eq hid1 hid2]
        | _ => rfl

private theorem lookupExprField_shape_congr {abij lbij : PartialBij} (k : PString) :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 →
      match lookupExprField fs1 k, lookupExprField fs2 k with
      | none, none => True
      | some v1, some v2 => ValShapeSim abij lbij v1 v2
      | _, _ => False
  | [], [], .nil => trivial
  | (fk, _) :: _, (_, _) :: _, .cons _ hv hfs => by
    dsimp only [lookupExprField]
    by_cases hk : (fk == k) = true
    · simp only [hk, ↓reduceIte]; exact hv
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      exact lookupExprField_shape_congr k hfs

private theorem lookupExprField_isSome_congr {abij lbij : PartialBij} (k : PString)
    {fs1 fs2 : List (PString × DynExpr)} (h : ValShapeSimFields abij lbij fs1 fs2) :
    (lookupExprField fs1 k).isSome = (lookupExprField fs2 k).isSome := by
  have hlk := lookupExprField_shape_congr k h
  cases h1 : lookupExprField fs1 k with
  | none =>
    cases h2 : lookupExprField fs2 k with
    | none => rfl
    | some _ => rw [h1, h2] at hlk; exact False.elim hlk
  | some _ =>
    cases h2 : lookupExprField fs2 k with
    | none => rw [h1, h2] at hlk; exact False.elim hlk
    | some _ => rfl

private theorem all_lookup_isSome_congr {abij lbij : PartialBij}
    {gs1 gs2 : List (PString × DynExpr)} (hg : ValShapeSimFields abij lbij gs1 gs2) :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 →
      fs1.all (fun (k, _) => (lookupExprField gs1 k).isSome) =
        fs2.all (fun (k, _) => (lookupExprField gs2 k).isSome)
  | [], [], .nil => rfl
  | (k, _) :: _, (_, _) :: _, .cons _ _ hrest => by
    dsimp only [List.all]
    rw [lookupExprField_isSome_congr k hg, all_lookup_isSome_congr hg hrest]

private theorem sameRecordKeySet_congr {abij lbij : PartialBij}
    {fs1 fs2 gs1 gs2 : List (PString × DynExpr)}
    (hf : ValShapeSimFields abij lbij fs1 fs2)
    (hg : ValShapeSimFields abij lbij gs1 gs2) :
    sameRecordKeySet fs1 gs1 = sameRecordKeySet fs2 gs2 := by
  unfold sameRecordKeySet
  rw [hf.length_eq, hg.length_eq, all_lookup_isSome_congr hg hf, all_lookup_isSome_congr hf hg]

private theorem foldlM_congr_forall2 {α β γ : Type} {P : α → β → Prop}
    {f1 : γ → α → Except DynErr γ} {f2 : γ → β → Except DynErr γ}
    {xs : List α} {ys : List β}
    (hrel : List.Forall₂ P xs ys)
    (hf : ∀ acc x y, P x y → f1 acc x = f2 acc y) :
    ∀ init, xs.foldlM f1 init = ys.foldlM f2 init := by
  intro init
  induction hrel generalizing init with
  | nil => rfl
  | cons hxy _ ih =>
    dsimp only [List.foldlM]
    rw [hf init _ _ hxy]
    cases f2 init _ with
    | error _ => rfl
    | ok next => exact ih next

private theorem valShapeSimList_zip {abij lbij : PartialBij} :
    ∀ {xs1 xs2 ys1 ys2 : List DynExpr},
      ValShapeSimList abij lbij xs1 xs2 →
      ValShapeSimList abij lbij ys1 ys2 →
      List.Forall₂ (fun p1 p2 => ValShapeSim abij lbij p1.1 p2.1 ∧ ValShapeSim abij lbij p1.2 p2.2)
        (xs1.zip ys1) (xs2.zip ys2)
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, [], [], _, .nil => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hy hys =>
    .cons ⟨hx, hy⟩ (valShapeSimList_zip hxs hys)

private theorem valShapeSimFields_zip {abij lbij : PartialBij} :
    ∀ {fs1 fs2 gs1 gs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 →
      ValShapeSimFields abij lbij gs1 gs2 →
      List.Forall₂
        (fun p1 p2 => ValShapeSim abij lbij p1.1.2 p2.1.2 ∧ ValShapeSim abij lbij p1.2.2 p2.2.2)
        (fs1.zip gs1) (fs2.zip gs2)
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, [], [], _, .nil => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons _ hx hxs, .cons _ hy hys =>
    .cons ⟨hx, hy⟩ (valShapeSimFields_zip hxs hys)

private theorem valShapeSimRows_zip {abij lbij : PartialBij} :
    ∀ {rs1 rs2 ts1 ts2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 →
      ValShapeSimRows abij lbij ts1 ts2 →
      List.Forall₂
        (fun p1 p2 => ValShapeSimList abij lbij p1.1 p2.1 ∧ ValShapeSimList abij lbij p1.2 p2.2)
        (rs1.zip ts1) (rs2.zip ts2)
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, [], [], _, .nil => .nil
  | _ :: _, _ :: _, _ :: _, _ :: _, .cons hx hxs, .cons hy hys =>
    .cons ⟨hx, hy⟩ (valShapeSimRows_zip hxs hys)

theorem eqValLoop_congr (leaf : NumVal → NumVal → Except DynErr EqAns)
    {abij lbij : PartialBij} :
    ∀ (fuel : Nat) {u1 u2 v1 v2 : DynExpr},
      ValShapeSim abij lbij u1 u2 →
      ValShapeSim abij lbij v1 v2 →
      eqValLoop leaf fuel u1 v1 = eqValLoop leaf fuel u2 v2
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, u1, u2, v1, v2, hu, hv => by
    have hRel := ValShapeSim.purePrimRel abij lbij
    have hfu := hRel.isDynFuncVal_eq hu
    have hfv := hRel.isDynFuncVal_eq hv
    have hmu := hRel.isDynMethVal_eq hu
    have hmv := hRel.isDynMethVal_eq hv
    unfold eqValLoop
    rw [hfu, hfv, hmu, hmv]
    by_cases hfn : (isDynFuncVal u2 && isDynFuncVal v2) = true
    · simp [hfn]
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte]
      by_cases hmt : (isDynMethVal u2 && isDynMethVal v2) = true
      · simp [hmt]
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte]
        cases hu with
        | lit l1 =>
          cases hv with
          | lit _ => rfl
          | _ => cases l1 <;> rfl
        | lam _ _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | recLam _ _ _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | methVal _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | refVal hl1 =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | refVal hl2 => dsimp only; rw [lbij.beq_eq hl1 hl2]
          | _ => rfl
        | arrVal hl1 =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | arrVal hl2 => dsimp only; rw [lbij.beq_eq hl1 hl2]
          | _ => rfl
        | @tuple uid1 uid2 uxs1 uxs2 hid1 hxs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @tuple vid1 vid2 vys1 vys2 hid2 hys =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hxs.length_eq, hys.length_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hlen : (uxs2.length != vys2.length) = true
              · rw [hlen]; rfl
              · have hnlen : (uxs2.length != vys2.length) = false := Bool.eq_false_iff.mpr hlen
                rw [hnlen]
                refine foldlM_congr_forall2 (valShapeSimList_zip hxs hys) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
                dsimp only at ha hb ⊢
                rw [eqValLoop_congr leaf fuel ha hb]
          | _ => rfl
        | @record uid1 uid2 ufs1 ufs2 hid1 hfs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @record vid1 vid2 vgs1 vgs2 hid2 hgs =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, sameRecordKeySet_congr hfs hgs]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hks : (!sameRecordKeySet ufs2 vgs2) = true
              · rw [hks]; rfl
              · have hnks : (!sameRecordKeySet ufs2 vgs2) = false := Bool.eq_false_iff.mpr hks
                rw [hnks]
                refine foldlM_congr_forall2 (valShapeSimFields_iff_forall2.mp hfs) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨hk, ha⟩
                rcases p1 with ⟨k1, a1⟩; rcases p2 with ⟨k2, a2⟩
                dsimp only at hk ha ⊢
                subst hk
                by_cases hacc : (acc == EqAns.eqFalse) = true
                · rw [hacc]; rfl
                · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                  rw [hnacc]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlk := lookupExprField_shape_congr k1 hgs
                  cases h1 : lookupExprField vgs1 k1 with
                  | none =>
                    cases h2 : lookupExprField vgs2 k1 with
                    | none => rfl
                    | some _ => rw [h1, h2] at hlk; exact False.elim hlk
                  | some _ =>
                    cases h2 : lookupExprField vgs2 k1 with
                    | none => rw [h1, h2] at hlk; exact False.elim hlk
                    | some _ =>
                      rw [h1, h2] at hlk
                      dsimp only at hlk ⊢
                      rw [eqValLoop_congr leaf fuel ha hlk]
          | _ => rfl
        | @adtCtor a1 c1 uid1 uid2 uxs1 uxs2 hid1 hxs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @adtCtor a2 c2 vid1 vid2 vys1 vys2 hid2 hys =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hxs.length_eq, hys.length_eq]
            by_cases htag : (a1 != a2 || c1 != c2 || uxs2.length != vys2.length) = true
            · rw [htag]; rfl
            · have hntag : (a1 != a2 || c1 != c2 || uxs2.length != vys2.length) = false := Bool.eq_false_iff.mpr htag
              rw [hntag]
              by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
              · rw [heqId]; rfl
              · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
                rw [hneId]
                refine foldlM_congr_forall2 (valShapeSimList_zip hxs hys) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
                dsimp only at ha hb ⊢
                rw [eqValLoop_congr leaf fuel ha hb]
          | _ => rfl
        | @rowLit uid1 uid2 ufs1 ufs2 hid1 hfs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @rowLit vid1 vid2 vgs1 vgs2 hid2 hgs =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hfs.keys_eq, hgs.keys_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hks : (ufs2.map Prod.fst != vgs2.map Prod.fst) = true
              · rw [hks]; rfl
              · have hnks : (ufs2.map Prod.fst != vgs2.map Prod.fst) = false := Bool.eq_false_iff.mpr hks
                rw [hnks]
                refine foldlM_congr_forall2 (valShapeSimFields_zip hfs hgs) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨⟨_, a1⟩, ⟨_, b1⟩⟩; rcases p2 with ⟨⟨_, a2⟩, ⟨_, b2⟩⟩
                dsimp only at ha hb ⊢
                rw [eqValLoop_congr leaf fuel ha hb]
          | _ => rfl
        | @tableLit uid1 uid2 cols1 urs1 urs2 hid1 hrs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @tableLit vid1 vid2 cols2 vts1 vts2 hid2 hts =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hrs.length_eq, hts.length_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hhdr : (cols1 != cols2 || urs2.length != vts2.length) = true
              · rw [hhdr]; rfl
              · have hnhdr : (cols1 != cols2 || urs2.length != vts2.length) = false := Bool.eq_false_iff.mpr hhdr
                rw [hnhdr]
                refine foldlM_congr_forall2 (valShapeSimRows_zip hrs hts) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨hr1, hr2⟩
                rcases p1 with ⟨r1, t1⟩; rcases p2 with ⟨r2, t2⟩
                dsimp only at hr1 hr2 ⊢
                rw [hr1.length_eq, hr2.length_eq]
                by_cases hacc : (acc == EqAns.eqFalse) = true
                · rw [hacc]; rfl
                · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                  rw [hnacc]; simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hrlen : (r2.length != t2.length) = true
                  · rw [hrlen]; rfl
                  · have hnrlen : (r2.length != t2.length) = false := Bool.eq_false_iff.mpr hrlen
                    rw [hnrlen]; simp only [Bool.false_eq_true, ↓reduceIte]
                    refine foldlM_congr_forall2 (valShapeSimList_zip hr1 hr2) ?_ acc
                    intro racc q1 q2 ⟨ha, hb⟩
                    rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
                    dsimp only at ha hb ⊢
                    rw [eqValLoop_congr leaf fuel ha hb]
          | _ => rfl

private theorem seen_contains_congr {lbij : PartialBij}
    {l1 l2 r1 r2 : Nat} (hl : lbij.Rel l1 l2) (hr : lbij.Rel r1 r2) :
    ∀ {seen1 seen2 : List (Nat × Nat)},
      List.Forall₂ (fun p1 p2 => lbij.Rel p1.1 p2.1 ∧ lbij.Rel p1.2 p2.2) seen1 seen2 →
      seen1.contains (l1, r1) = seen2.contains (l2, r2)
  | [], [], .nil => rfl
  | (a1, b1) :: _, (a2, b2) :: _, .cons ⟨ha, hb⟩ hrest => by
    simp only [List.contains, List.elem]
    have hpeq : ((l1, r1) == (a1, b1)) = ((l2, r2) == (a2, b2)) := by
      change (l1 == a1 && r1 == b1) = (l2 == a2 && r2 == b2)
      rw [lbij.beq_eq hl ha, lbij.beq_eq hr hb]
    rw [hpeq]
    cases ((l2, r2) == (a2, b2))
    · exact seen_contains_congr hl hr hrest
    · rfl

theorem eqValNowLoop_same_fuel_congr {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2)
    (leaf : NumVal → NumVal → Except DynErr EqAns) :
    ∀ (fuel : Nat) {seen1 seen2 : List (Nat × Nat)} {u1 u2 v1 v2 : DynExpr},
      List.Forall₂ (fun p1 p2 => lbij.Rel p1.1 p2.1 ∧ lbij.Rel p1.2 p2.2) seen1 seen2 →
      ValShapeSim abij lbij u1 u2 →
      ValShapeSim abij lbij v1 v2 →
      eqValNowLoop σ1 leaf fuel seen1 u1 v1 = eqValNowLoop σ2 leaf fuel seen2 u2 v2
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, seen1, seen2, u1, u2, v1, v2, hseen, hu, hv => by
    have hRel := ValShapeSim.purePrimRel abij lbij
    have hfu := hRel.isDynFuncVal_eq hu
    have hfv := hRel.isDynFuncVal_eq hv
    have hmu := hRel.isDynMethVal_eq hu
    have hmv := hRel.isDynMethVal_eq hv
    unfold eqValNowLoop
    rw [hfu, hfv, hmu, hmv]
    by_cases hfn : (isDynFuncVal u2 && isDynFuncVal v2) = true
    · simp [hfn]
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte]
      by_cases hmt : (isDynMethVal u2 && isDynMethVal v2) = true
      · simp [hmt]
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte]
        cases hu with
        | lit l1 =>
          cases hv with
          | lit l2 => cases l1 <;> cases l2 <;> rfl
          | _ => cases l1 <;> rfl
        | lam _ _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | recLam _ _ _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | methVal _ _ =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | _ => rfl
        | @refVal l1 l2 hl =>
          cases hv with
          | lit l0 => cases l0 <;> rfl
          | @refVal r1 r2 hr =>
            dsimp only
            rw [lbij.beq_eq hl hr, seen_contains_congr hl hr hseen]
            by_cases hhit : (l2 == r2 || seen2.contains (l2, r2)) = true
            · rw [hhit]; rfl
            · have hnhit : (l2 == r2 || seen2.contains (l2, r2)) = false := Bool.eq_false_iff.mpr hhit
              rw [hnhit]; simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hl
              obtain ⟨d1, d2, hd1, hd2, hds⟩ := hstore.2 hr
              rw [hc1, hc2, hd1, hd2]
              cases hcs with
              | refNone => cases hds <;> rfl
              | arr _ => cases hds <;> rfl
              | refSome ha =>
                cases hds with
                | refNone => rfl
                | arr _ => rfl
                | refSome hb =>
                  exact eqValNowLoop_same_fuel_congr hstore leaf fuel (.cons ⟨hl, hr⟩ hseen) ha hb
          | _ => rfl
        | @arrVal l1 l2 hl =>
          cases hv with
          | lit l0 => cases l0 <;> rfl
          | @arrVal r1 r2 hr =>
            dsimp only
            rw [lbij.beq_eq hl hr, seen_contains_congr hl hr hseen]
            by_cases hhit : (l2 == r2 || seen2.contains (l2, r2)) = true
            · rw [hhit]; rfl
            · have hnhit : (l2 == r2 || seen2.contains (l2, r2)) = false := Bool.eq_false_iff.mpr hhit
              rw [hnhit]; simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hl
              obtain ⟨d1, d2, hd1, hd2, hds⟩ := hstore.2 hr
              rw [hc1, hc2, hd1, hd2]
              cases hcs with
              | refNone => cases hds <;> rfl
              | refSome _ => cases hds <;> rfl
              | @arr xs1 xs2 hxs =>
                cases hds with
                | refNone => rfl
                | refSome _ => rfl
                | @arr ys1 ys2 hys =>
                  dsimp only
                  rw [hxs.length_eq, hys.length_eq]
                  by_cases hlen : (xs2.length != ys2.length) = true
                  · rw [hlen]; rfl
                  · have hnlen : (xs2.length != ys2.length) = false := Bool.eq_false_iff.mpr hlen
                    rw [hnlen]; simp only [Bool.false_eq_true, ↓reduceIte]
                    refine foldlM_congr_forall2 (valShapeSimList_zip hxs hys) ?_ EqAns.eqTrue
                    intro acc p1 p2 ⟨ha, hb⟩
                    rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
                    dsimp only at ha hb ⊢
                    rw [eqValNowLoop_same_fuel_congr hstore leaf fuel
                      (seen1 := (l1, r1) :: seen1) (seen2 := (l2, r2) :: seen2)
                      (.cons ⟨hl, hr⟩ hseen) ha hb]
          | _ => rfl
        | @tuple uid1 uid2 uxs1 uxs2 hid1 hxs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @tuple vid1 vid2 vys1 vys2 hid2 hys =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hxs.length_eq, hys.length_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hlen : (uxs2.length != vys2.length) = true
              · rw [hlen]; rfl
              · have hnlen : (uxs2.length != vys2.length) = false := Bool.eq_false_iff.mpr hlen
                rw [hnlen]
                refine foldlM_congr_forall2 (valShapeSimList_zip hxs hys) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨a1, b1⟩; rcases p2 with ⟨a2, b2⟩
                dsimp only at ha hb ⊢
                rw [eqValNowLoop_same_fuel_congr hstore leaf fuel hseen ha hb]
          | _ => rfl
        | @record uid1 uid2 ufs1 ufs2 hid1 hfs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @record vid1 vid2 vgs1 vgs2 hid2 hgs =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, sameRecordKeySet_congr hfs hgs]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hks : (!sameRecordKeySet ufs2 vgs2) = true
              · rw [hks]; rfl
              · have hnks : (!sameRecordKeySet ufs2 vgs2) = false := Bool.eq_false_iff.mpr hks
                rw [hnks]
                refine foldlM_congr_forall2 (valShapeSimFields_iff_forall2.mp hfs) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨hk, ha⟩
                rcases p1 with ⟨k1, a1⟩; rcases p2 with ⟨k2, a2⟩
                dsimp only at hk ha ⊢
                subst hk
                by_cases hacc : (acc == EqAns.eqFalse) = true
                · rw [hacc]; rfl
                · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                  rw [hnacc]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlk := lookupExprField_shape_congr k1 hgs
                  cases h1 : lookupExprField vgs1 k1 with
                  | none =>
                    cases h2 : lookupExprField vgs2 k1 with
                    | none => rfl
                    | some _ => rw [h1, h2] at hlk; exact False.elim hlk
                  | some _ =>
                    cases h2 : lookupExprField vgs2 k1 with
                    | none => rw [h1, h2] at hlk; exact False.elim hlk
                    | some _ =>
                      rw [h1, h2] at hlk
                      dsimp only at hlk ⊢
                      rw [eqValNowLoop_same_fuel_congr hstore leaf fuel hseen ha hlk]
          | _ => rfl
        | @adtCtor a1 c1 uid1 uid2 uxs1 uxs2 hid1 hxs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @adtCtor a2 c2 vid1 vid2 vys1 vys2 hid2 hys =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hxs.length_eq, hys.length_eq]
            by_cases htag : (a1 != a2 || c1 != c2 || uxs2.length != vys2.length) = true
            · rw [htag]; rfl
            · have hntag : (a1 != a2 || c1 != c2 || uxs2.length != vys2.length) = false := Bool.eq_false_iff.mpr htag
              rw [hntag]
              by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
              · rw [heqId]; rfl
              · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
                rw [hneId]
                refine foldlM_congr_forall2 (valShapeSimList_zip hxs hys) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
                dsimp only at ha hb ⊢
                rw [eqValNowLoop_same_fuel_congr hstore leaf fuel hseen ha hb]
          | _ => rfl
        | @rowLit uid1 uid2 ufs1 ufs2 hid1 hfs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @rowLit vid1 vid2 vgs1 vgs2 hid2 hgs =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hfs.keys_eq, hgs.keys_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hks : (ufs2.map Prod.fst != vgs2.map Prod.fst) = true
              · rw [hks]; rfl
              · have hnks : (ufs2.map Prod.fst != vgs2.map Prod.fst) = false := Bool.eq_false_iff.mpr hks
                rw [hnks]
                refine foldlM_congr_forall2 (valShapeSimFields_zip hfs hgs) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨ha, hb⟩
                rcases p1 with ⟨⟨_, a1⟩, ⟨_, b1⟩⟩; rcases p2 with ⟨⟨_, a2⟩, ⟨_, b2⟩⟩
                dsimp only at ha hb ⊢
                rw [eqValNowLoop_same_fuel_congr hstore leaf fuel hseen ha hb]
          | _ => rfl
        | @tableLit uid1 uid2 cols1 urs1 urs2 hid1 hrs =>
          cases hv with
          | lit l2 => cases l2 <;> rfl
          | @tableLit vid1 vid2 cols2 vts1 vts2 hid2 hts =>
            dsimp only [Option.isSome, Bool.true_and]
            rw [abij.some_beq_eq hid1 hid2, hrs.length_eq, hts.length_eq]
            by_cases heqId : ((some uid2 : Option Nat) == some vid2) = true
            · rw [heqId]; rfl
            · have hneId : ((some uid2 : Option Nat) == some vid2) = false := Bool.eq_false_iff.mpr heqId
              rw [hneId]
              by_cases hhdr : (cols1 != cols2 || urs2.length != vts2.length) = true
              · rw [hhdr]; rfl
              · have hnhdr : (cols1 != cols2 || urs2.length != vts2.length) = false := Bool.eq_false_iff.mpr hhdr
                rw [hnhdr]
                refine foldlM_congr_forall2 (valShapeSimRows_zip hrs hts) ?_ EqAns.eqTrue
                intro acc p1 p2 ⟨hr1, hr2⟩
                rcases p1 with ⟨r1, t1⟩; rcases p2 with ⟨r2, t2⟩
                dsimp only at hr1 hr2 ⊢
                rw [hr1.length_eq, hr2.length_eq]
                by_cases hacc : (acc == EqAns.eqFalse) = true
                · rw [hacc]; rfl
                · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                  rw [hnacc]; simp only [Bool.false_eq_true, ↓reduceIte]
                  by_cases hrlen : (r2.length != t2.length) = true
                  · rw [hrlen]; rfl
                  · have hnrlen : (r2.length != t2.length) = false := Bool.eq_false_iff.mpr hrlen
                    rw [hnrlen]; simp only [Bool.false_eq_true, ↓reduceIte]
                    refine foldlM_congr_forall2 (valShapeSimList_zip hr1 hr2) ?_ acc
                    intro racc q1 q2 ⟨ha, hb⟩
                    rcases q1 with ⟨a1, b1⟩; rcases q2 with ⟨a2, b2⟩
                    dsimp only at ha hb ⊢
                    rw [eqValNowLoop_same_fuel_congr hstore leaf fuel hseen ha hb]
          | _ => rfl

mutual
private def ValLocsIn (domL : List Nat) : DynExpr → Prop
  | .refVal l => l ∈ domL
  | .arrVal l => l ∈ domL
  | .tuple _ es => ValLocsInList domL es
  | .record _ fs => ValLocsInFields domL fs
  | .rowLit _ fs => ValLocsInFields domL fs
  | .tableLit _ _ rs => ValLocsInRows domL rs
  | .adtCtor _ _ _ es => ValLocsInList domL es
  | _ => True

private def ValLocsInList (domL : List Nat) : List DynExpr → Prop
  | [] => True
  | e :: es => ValLocsIn domL e ∧ ValLocsInList domL es

private def ValLocsInFields (domL : List Nat) : List (PString × DynExpr) → Prop
  | [] => True
  | (_, e) :: fs => ValLocsIn domL e ∧ ValLocsInFields domL fs

private def ValLocsInRows (domL : List Nat) : List (List DynExpr) → Prop
  | [] => True
  | r :: rs => ValLocsInList domL r ∧ ValLocsInRows domL rs
end

mutual
private theorem ValShapeSim.locs_both {abij lbij : PartialBij} :
    ∀ {v1 v2 : DynExpr},
      ValShapeSim abij lbij v1 v2 →
      ValLocsIn lbij.domList v1 ∧ ValLocsIn lbij.codList v2
  | _, _, .lit _ | _, _, .lam _ _ _ | _, _, .recLam _ _ _ _ | _, _, .methVal _ _ => ⟨trivial, trivial⟩
  | _, _, .refVal hl =>
    ⟨(lbij.mem_domList_iff _).mpr ⟨_, hl⟩, (lbij.mem_codList_iff _).mpr ⟨_, hl⟩⟩
  | _, _, .arrVal hl =>
    ⟨(lbij.mem_domList_iff _).mpr ⟨_, hl⟩, (lbij.mem_codList_iff _).mpr ⟨_, hl⟩⟩
  | _, _, .tuple _ hrel | _, _, .adtCtor _ _ _ hrel =>
    hrel.locs_both
  | _, _, .record _ hrel | _, _, .rowLit _ hrel =>
    hrel.locs_both
  | _, _, .tableLit _ _ hrel =>
    hrel.locs_both

private theorem ValShapeSimList.locs_both {abij lbij : PartialBij} :
    ∀ {vs1 vs2 : List DynExpr},
      ValShapeSimList abij lbij vs1 vs2 →
      ValLocsInList lbij.domList vs1 ∧ ValLocsInList lbij.codList vs2
  | _, _, .nil => ⟨trivial, trivial⟩
  | _, _, .cons hv hvs =>
    ⟨⟨hv.locs_both.1, hvs.locs_both.1⟩, ⟨hv.locs_both.2, hvs.locs_both.2⟩⟩

private theorem ValShapeSimFields.locs_both {abij lbij : PartialBij} :
    ∀ {fs1 fs2 : List (PString × DynExpr)},
      ValShapeSimFields abij lbij fs1 fs2 →
      ValLocsInFields lbij.domList fs1 ∧ ValLocsInFields lbij.codList fs2
  | _, _, .nil => ⟨trivial, trivial⟩
  | _, _, .cons _ hv hfs =>
    ⟨⟨hv.locs_both.1, hfs.locs_both.1⟩, ⟨hv.locs_both.2, hfs.locs_both.2⟩⟩

private theorem ValShapeSimRows.locs_both {abij lbij : PartialBij} :
    ∀ {rs1 rs2 : List (List DynExpr)},
      ValShapeSimRows abij lbij rs1 rs2 →
      ValLocsInRows lbij.domList rs1 ∧ ValLocsInRows lbij.codList rs2
  | _, _, .nil => ⟨trivial, trivial⟩
  | _, _, .cons hr hrs =>
    ⟨⟨hr.locs_both.1, hrs.locs_both.1⟩, ⟨hr.locs_both.2, hrs.locs_both.2⟩⟩
end

private theorem valLocsInList_mem {domL : List Nat} :
    ∀ {es : List DynExpr} {e : DynExpr}, ValLocsInList domL es → e ∈ es → ValLocsIn domL e
  | [], _, _, h => by cases h
  | _ :: _, _, ⟨h1, _⟩, .head _ => h1
  | _ :: _, _, ⟨_, h2⟩, .tail _ hm => valLocsInList_mem h2 hm

private theorem valLocsInFields_mem {domL : List Nat} :
    ∀ {fs : List (PString × DynExpr)} {k : PString} {e : DynExpr},
      ValLocsInFields domL fs → (k, e) ∈ fs → ValLocsIn domL e
  | [], _, _, _, h => by cases h
  | (_, _) :: _, _, _, ⟨h1, _⟩, .head _ => h1
  | (_, _) :: _, _, _, ⟨_, h2⟩, .tail _ hm => valLocsInFields_mem h2 hm

private theorem valLocsInFields_lookup {domL : List Nat} (k : PString) :
    ∀ {fs : List (PString × DynExpr)} {e : DynExpr},
      ValLocsInFields domL fs → lookupExprField fs k = some e → ValLocsIn domL e
  | [], _, _, h => by cases h
  | (fk, _) :: _, _, ⟨h1, h2⟩, hlk => by
    dsimp only [lookupExprField] at hlk
    by_cases hk : (fk == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact h1
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlk
      exact valLocsInFields_lookup k h2 hlk

private theorem valLocsInRows_mem {domL : List Nat} :
    ∀ {rs : List (List DynExpr)} {r : List DynExpr},
      ValLocsInRows domL rs → r ∈ rs → ValLocsInList domL r
  | [], _, _, h => by cases h
  | _ :: _, _, ⟨h1, _⟩, .head _ => h1
  | _ :: _, _, ⟨_, h2⟩, .tail _ hm => valLocsInRows_mem h2 hm

private theorem valDepth_pos : ∀ (v : DynExpr), 1 ≤ valDepth v
  | .tuple _ _ | .record _ _ | .rowLit _ _ | .tableLit _ _ _ | .adtCtor _ _ _ _ => Nat.le_add_left 1 _
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ | .letrec _ _ _ | .methVal _
  | .tupleGet _ _ | .recExtend _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ | .allocUninit | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ | .rawArrayOf _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ | .if_ _ _ _ | .seq _ _
  | .tryCatch _ _ | .raise _ | .refineCast _ _ _ | .refineCheck _ _ _ => Nat.le_refl 1

private theorem valDepthList_mem :
    ∀ {es : List DynExpr} {e : DynExpr}, e ∈ es → valDepth e ≤ valDepthList es
  | [], _, h => by cases h
  | _ :: _, _, .head _ => by dsimp only [valDepthList]; exact Nat.le_max_left _ _
  | _ :: _, _, .tail _ hm => by
    dsimp only [valDepthList]
    exact Nat.le_trans (valDepthList_mem hm) (Nat.le_max_right _ _)

private theorem valDepthFields_mem :
    ∀ {fs : List (PString × DynExpr)} {k : PString} {e : DynExpr},
      (k, e) ∈ fs → valDepth e ≤ valDepthFields fs
  | [], _, _, h => by cases h
  | (_, _) :: _, _, _, .head _ => by dsimp only [valDepthFields]; exact Nat.le_max_left _ _
  | (_, _) :: _, _, _, .tail _ hm => by
    dsimp only [valDepthFields]
    exact Nat.le_trans (valDepthFields_mem hm) (Nat.le_max_right _ _)

private theorem valDepthFields_lookup (k : PString) :
    ∀ {fs : List (PString × DynExpr)} {e : DynExpr},
      lookupExprField fs k = some e → valDepth e ≤ valDepthFields fs
  | [], _, h => by cases h
  | (fk, _) :: _, _, hlk => by
    dsimp only [lookupExprField, valDepthFields] at hlk ⊢
    by_cases hk : (fk == k) = true
    · simp only [hk, ↓reduceIte, Option.some.injEq] at hlk
      subst hlk; exact Nat.le_max_left _ _
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hlk
      exact Nat.le_trans (valDepthFields_lookup k hlk) (Nat.le_max_right _ _)

private theorem valDepthRows_mem :
    ∀ {rs : List (List DynExpr)} {r : List DynExpr},
      r ∈ rs → valDepthList r ≤ valDepthRows rs
  | [], _, h => by cases h
  | _ :: _, _, .head _ => by dsimp only [valDepthRows]; exact Nat.le_max_left _ _
  | _ :: _, _, .tail _ hm => by
    dsimp only [valDepthRows]
    exact Nat.le_trans (valDepthRows_mem hm) (Nat.le_max_right _ _)

private theorem maxStoreDepth_pos : ∀ (σ : DynStore), 1 ≤ maxStoreDepth σ
  | [] => Nat.le_refl 1
  | _ :: cs => by dsimp only [maxStoreDepth]; exact Nat.le_trans (maxStoreDepth_pos cs) (Nat.le_max_right _ _)

private theorem cellDepth_le_maxStoreDepth :
    ∀ {σ : DynStore} {l : Nat} {c : DynStoreCell}, σ[l]? = some c → cellDepth c ≤ maxStoreDepth σ
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    dsimp only [maxStoreDepth]
    exact Nat.le_max_left _ _
  | _ :: _, _ + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    dsimp only [maxStoreDepth]
    exact Nat.le_trans (cellDepth_le_maxStoreDepth h) (Nat.le_max_right _ _)

private theorem mem_zip_fst {α β : Type} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β}, (a, b) ∈ xs.zip ys → a ∈ xs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨rfl, _⟩; exact .head _
    · exact .tail _ (mem_zip_fst htl)

private theorem mem_zip_snd {α β : Type} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β}, (a, b) ∈ xs.zip ys → b ∈ ys
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | _ :: _, _ :: _, _, _, h => by
    rcases List.mem_cons.mp h with heq | htl
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact .head _
    · exact .tail _ (mem_zip_snd htl)

private def StoreDomClosed (σ : DynStore) (domL : List Nat) (D : Nat) : Prop :=
  1 ≤ D ∧
  ∀ l ∈ domL, ∃ c, σ[l]? = some c ∧ cellDepth c ≤ D ∧
    match c with
    | .refCell none => True
    | .refCell (some v) => ValLocsIn domL v
    | .arrCell vs => ValLocsInList domL vs

private def seenDomCount (domL : List Nat) (seen : List (Nat × Nat)) : Nat :=
  (dedupList (seen.filter (fun p => decide (p.1 ∈ domL ∧ p.2 ∈ domL)))).length

private theorem seenDomCount_le_sq (domL : List Nat) (seen : List (Nat × Nat)) :
    seenDomCount domL seen ≤ domL.length * domL.length := by
  unfold seenDomCount
  have hnd := nodup_dedupList (seen.filter (fun p => decide (p.1 ∈ domL ∧ p.2 ∈ domL)))
  have hsub : ∀ p ∈ dedupList (seen.filter (fun p => decide (p.1 ∈ domL ∧ p.2 ∈ domL))),
      p ∈ prodList domL domL := by
    intro p hp
    rw [mem_dedupList, List.mem_filter, decide_eq_true_eq] at hp
    rcases p with ⟨a, b⟩
    exact mem_prodList hp.2.1 hp.2.2
  have hle := nodup_sub_length_le hnd hsub
  rwa [length_prodList] at hle

private theorem seenDomCount_push_gt {domL : List Nat} {seen : List (Nat × Nat)} {l1 l2 : Nat}
    (hl1 : l1 ∈ domL) (hl2 : l2 ∈ domL) (hnot : seen.contains (l1, l2) = false) :
    seenDomCount domL seen < seenDomCount domL ((l1, l2) :: seen) := by
  unfold seenDomCount
  have hdec : decide ((l1, l2).1 ∈ domL ∧ (l1, l2).2 ∈ domL) = true :=
    decide_eq_true ⟨hl1, hl2⟩
  dsimp only [List.filter]
  rw [hdec]
  dsimp only [↓reduceIte, dedupList]
  have hnin : (l1, l2) ∉ seen.filter (fun p => decide (p.1 ∈ domL ∧ p.2 ∈ domL)) := by
    intro hmem
    have hs := (List.mem_filter.mp hmem).1
    have hc : seen.contains (l1, l2) = true := List.elem_eq_true_of_mem hs
    rw [hnot] at hc
    cases hc
  simp only [hnin, ↓reduceIte, List.length_cons]
  omega

private def eqNowMeasure (domL : List Nat) (D : Nat) (seen : List (Nat × Nat)) (u v : DynExpr) : Nat :=
  (domL.length * domL.length - seenDomCount domL seen) * D + Nat.max (valDepth u) (valDepth v)

private theorem foldlM_mem_congr {α γ : Type} {f1 f2 : γ → α → Except DynErr γ}
    {xs : List α} (hf : ∀ acc x, x ∈ xs → f1 acc x = f2 acc x) :
    ∀ init, xs.foldlM f1 init = xs.foldlM f2 init := by
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro init
    dsimp only [List.foldlM]
    rw [hf init x (.head _)]
    cases f2 init x with
    | error _ => rfl
    | ok next => exact ih (fun acc y hy => hf acc y (.tail _ hy)) next

private theorem eqValNowLoop_fuel_stable_aux
    {σ : DynStore} {domL : List Nat} {D : Nat}
    (hcl : StoreDomClosed σ domL D)
    (leaf : NumVal → NumVal → Except DynErr EqAns) :
    ∀ (m : Nat) {fuel1 fuel2 : Nat} {seen : List (Nat × Nat)} {u v : DynExpr},
      ValLocsIn domL u →
      ValLocsIn domL v →
      eqNowMeasure domL D seen u v ≤ m →
      m < fuel1 →
      m < fuel2 →
      eqValNowLoop σ leaf fuel1 seen u v = eqValNowLoop σ leaf fuel2 seen u v
  | _, 0, _, _, _, _, _, _, _, hf1, _ => by omega
  | _, _, 0, _, _, _, _, _, _, _, hf2 => by omega
  | 0, _ + 1, _ + 1, _, u, v, _, _, hm, _, _ => by
    have hpos : 1 ≤ Nat.max (valDepth u) (valDepth v) :=
      Nat.le_trans (valDepth_pos u) (Nat.le_max_left _ _)
    unfold eqNowMeasure at hm
    omega
  | m + 1, fuel1 + 1, fuel2 + 1, seen, u, v, hu, hv, hm, hf1, hf2 => by
    have hf1' : m < fuel1 := by omega
    have hf2' : m < fuel2 := by omega
    unfold eqValNowLoop
    by_cases hfn : (isDynFuncVal u && isDynFuncVal v) = true
    · simp [hfn]
    · simp only [hfn, Bool.false_eq_true, ↓reduceIte]
      by_cases hmt : (isDynMethVal u && isDynMethVal v) = true
      · simp [hmt]
      · simp only [hmt, Bool.false_eq_true, ↓reduceIte]
        cases u <;> cases v <;> try rfl
        case lit.bvar la _ => cases la <;> rfl
        case lit.gvar la _ => cases la <;> rfl
        case lit.lam la _ _ => cases la <;> rfl
        case lit.recLam la _ _ _ => cases la <;> rfl
        case lit.letrec la _ _ _ => cases la <;> rfl
        case lit.methVal la _ => cases la <;> rfl
        case lit.tuple la _ _ => cases la <;> rfl
        case lit.tupleGet la _ _ => cases la <;> rfl
        case lit.record la _ _ => cases la <;> rfl
        case lit.recExtend la _ _ => cases la <;> rfl
        case lit.getField la _ _ => cases la <;> rfl
        case lit.getFieldDirect la _ _ => cases la <;> rfl
        case lit.rowLit la _ _ => cases la <;> rfl
        case lit.rowLit1 la _ _ => cases la <;> rfl
        case lit.rowGet la _ _ => cases la <;> rfl
        case lit.rowHas la _ _ => cases la <;> rfl
        case lit.rowColCount la _ => cases la <;> rfl
        case lit.rowColNameN la _ _ => cases la <;> rfl
        case lit.tableLit la _ _ _ => cases la <;> rfl
        case lit.tableEmpty1 la _ => cases la <;> rfl
        case lit.tableEmptyFromRow la _ => cases la <;> rfl
        case lit.tableLen la _ => cases la <;> rfl
        case lit.tableColCount la _ => cases la <;> rfl
        case lit.tableColNameN la _ _ => cases la <;> rfl
        case lit.tableRowN la _ _ => cases la <;> rfl
        case lit.tableCell la _ _ _ => cases la <;> rfl
        case lit.tableCellIndex la _ _ _ => cases la <;> rfl
        case lit.tableRow la _ _ => cases la <;> rfl
        case lit.tableEmpty la _ => cases la <;> rfl
        case lit.tableAddRow la _ _ => cases la <;> rfl
        case lit.tableStack la _ _ => cases la <;> rfl
        case lit.tableHConcat la _ _ => cases la <;> rfl
        case lit.tableReplaceCol la _ _ _ => cases la <;> rfl
        case lit.tableDrop la _ _ => cases la <;> rfl
        case lit.tableRename la _ _ _ => cases la <;> rfl
        case lit.tableSelect la _ _ => cases la <;> rfl
        case lit.refVal la _ => cases la <;> rfl
        case lit.allocRef la _ => cases la <;> rfl
        case lit.allocUninit la => cases la <;> rfl
        case lit.deref la _ => cases la <;> rfl
        case lit.setRef la _ _ => cases la <;> rfl
        case lit.arrVal la _ => cases la <;> rfl
        case lit.rawArrayLit la _ => cases la <;> rfl
        case lit.rawArrayOf la _ _ => cases la <;> rfl
        case lit.rawArrayGet la _ _ => cases la <;> rfl
        case lit.rawArraySet la _ _ _ => cases la <;> rfl
        case lit.rawArrayLen la _ => cases la <;> rfl
        case lit.adtCtor la _ _ _ _ => cases la <;> rfl
        case lit.cases_ la _ _ _ _ => cases la <;> rfl
        case lit.isAdt la _ _ => cases la <;> rfl
        case lit.isVariant la _ _ _ => cases la <;> rfl
        case lit.asTag la _ _ _ => cases la <;> rfl
        case lit.app la _ _ => cases la <;> rfl
        case lit.primApp la _ _ => cases la <;> rfl
        case lit.eqStep la _ _ _ _ => cases la <;> rfl
        case lit.let_ la _ _ => cases la <;> rfl
        case lit.if_ la _ _ _ => cases la <;> rfl
        case lit.seq la _ _ => cases la <;> rfl
        case lit.tryCatch la _ _ => cases la <;> rfl
        case lit.raise la _ => cases la <;> rfl
        case lit.refineCast la _ _ _ => cases la <;> rfl
        case lit.refineCheck la _ _ _ => cases la <;> rfl
        case lit.lit la lb =>
          cases la <;> cases lb <;> rfl
        case refVal.refVal l1 l2 =>
          dsimp only
          by_cases hhit : (l1 == l2 || seen.contains (l1, l2)) = true
          · rw [hhit]; rfl
          · have hnhit : (l1 == l2 || seen.contains (l1, l2)) = false := Bool.eq_false_iff.mpr hhit
            rw [hnhit]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hhitParts := Bool.or_eq_false_iff.mp hnhit
            obtain ⟨c1, hc1, hd1, hloc1⟩ := hcl.2 l1 hu
            obtain ⟨c2, hc2, hd2, hloc2⟩ := hcl.2 l2 hv
            rw [hc1, hc2]
            cases c1 with
            | arrCell _ =>
              cases c2 with
              | arrCell _ => rfl
              | refCell o2 => cases o2 <;> rfl
            | refCell o1 =>
              cases c2 with
              | arrCell _ => cases o1 <;> rfl
              | refCell o2 =>
                cases o1 <;> cases o2 <;> try rfl
                case some.some a1 a2 =>
                  have hcnt := seenDomCount_push_gt hu hv hhitParts.2
                  have hsq := seenDomCount_le_sq domL ((l1, l2) :: seen)
                  dsimp only [cellDepth] at hd1 hd2
                  have hmaxA : Nat.max (valDepth a1) (valDepth a2) < D := by
                    exact Nat.max_lt.mpr ⟨by omega, by omega⟩
                  have hmNext : eqNowMeasure domL D ((l1, l2) :: seen) a1 a2 ≤ m := by
                    unfold eqNowMeasure at hm ⊢
                    have hmul : (domL.length * domL.length - seenDomCount domL ((l1, l2) :: seen)) * D + D ≤
                        (domL.length * domL.length - seenDomCount domL seen) * D := by
                      have hdiff : domL.length * domL.length - seenDomCount domL ((l1, l2) :: seen) + 1 ≤
                          domL.length * domL.length - seenDomCount domL seen := by omega
                      have h1 := Nat.mul_le_mul_right D hdiff
                      rwa [Nat.add_mul, Nat.one_mul] at h1
                    have hvd : Nat.max (valDepth (.refVal l1)) (valDepth (.refVal l2)) = 1 := rfl
                    rw [hvd] at hm
                    omega
                  exact eqValNowLoop_fuel_stable_aux hcl leaf m hloc1 hloc2 hmNext hf1' hf2'
        case arrVal.arrVal l1 l2 =>
          dsimp only
          by_cases hhit : (l1 == l2 || seen.contains (l1, l2)) = true
          · rw [hhit]; rfl
          · have hnhit : (l1 == l2 || seen.contains (l1, l2)) = false := Bool.eq_false_iff.mpr hhit
            rw [hnhit]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hhitParts := Bool.or_eq_false_iff.mp hnhit
            obtain ⟨c1, hc1, hd1, hloc1⟩ := hcl.2 l1 hu
            obtain ⟨c2, hc2, hd2, hloc2⟩ := hcl.2 l2 hv
            rw [hc1, hc2]
            cases c1 <;> cases c2 <;> try rfl
            case arrCell.arrCell es1 es2 =>
              dsimp only
              by_cases hlen : (es1.length != es2.length) = true
              · rw [hlen]; rfl
              · have hnlen : (es1.length != es2.length) = false := Bool.eq_false_iff.mpr hlen
                rw [hnlen]; simp only [Bool.false_eq_true, ↓reduceIte]
                refine foldlM_mem_congr ?_ EqAns.eqTrue
                intro acc p hp
                rcases p with ⟨a1, a2⟩
                have ha1 : a1 ∈ es1 := mem_zip_fst hp
                have ha2 : a2 ∈ es2 := mem_zip_snd hp
                have hla1 : ValLocsIn domL a1 := valLocsInList_mem hloc1 ha1
                have hla2 : ValLocsIn domL a2 := valLocsInList_mem hloc2 ha2
                have hda1 : valDepth a1 ≤ valDepthList es1 := valDepthList_mem ha1
                have hda2 : valDepth a2 ≤ valDepthList es2 := valDepthList_mem ha2
                dsimp only [cellDepth] at hd1 hd2
                have hcnt := seenDomCount_push_gt hu hv hhitParts.2
                have hsq := seenDomCount_le_sq domL ((l1, l2) :: seen)
                have hmNext : eqNowMeasure domL D ((l1, l2) :: seen) a1 a2 ≤ m := by
                  unfold eqNowMeasure at hm ⊢
                  have hdiff : domL.length * domL.length - seenDomCount domL ((l1, l2) :: seen) + 1 ≤
                      domL.length * domL.length - seenDomCount domL seen := by omega
                  have hmul : (domL.length * domL.length - seenDomCount domL ((l1, l2) :: seen)) * D + D ≤
                      (domL.length * domL.length - seenDomCount domL seen) * D := by
                    have h1 := Nat.mul_le_mul_right D hdiff
                    rwa [Nat.add_mul, Nat.one_mul] at h1
                  have hmaxA' : Nat.max (valDepth a1) (valDepth a2) < D := by
                    rw [Nat.max_lt]; exact ⟨by omega, by omega⟩
                  have hvd : Nat.max (valDepth (.arrVal l1)) (valDepth (.arrVal l2)) = 1 := rfl
                  rw [hvd] at hm
                  omega
                by_cases hacc : (acc == EqAns.eqFalse) = true
                · rw [hacc]; rfl
                · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                  rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                  rw [eqValNowLoop_fuel_stable_aux hcl leaf m hla1 hla2 hmNext hf1' hf2']
        case tuple.tuple id1 es1 id2 es2 =>
          dsimp only
          by_cases hid : (id1.isSome && id1 == id2) = true
          · rw [hid]; rfl
          · have hnid : (id1.isSome && id1 == id2) = false := Bool.eq_false_iff.mpr hid
            rw [hnid]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hlen : (es1.length != es2.length) = true
            · rw [hlen]; rfl
            · have hnlen : (es1.length != es2.length) = false := Bool.eq_false_iff.mpr hlen
              rw [hnlen]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine foldlM_mem_congr ?_ EqAns.eqTrue
              intro acc p hp
              rcases p with ⟨a1, a2⟩
              have ha1 := mem_zip_fst hp
              have ha2 := mem_zip_snd hp
              have hda1 := valDepthList_mem ha1
              have hda2 := valDepthList_mem ha2
              have hmNext : eqNowMeasure domL D seen a1 a2 ≤ m := by
                unfold eqNowMeasure at hm ⊢
                dsimp only [valDepth] at hm
                have hlt : Nat.max (valDepth a1) (valDepth a2) <
                    Nat.max (valDepthList es1 + 1) (valDepthList es2 + 1) :=
                  Nat.max_lt.mpr
                    ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hda1) (Nat.le_max_left _ _),
                     Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hda2) (Nat.le_max_right _ _)⟩
                omega
              by_cases hacc : (acc == EqAns.eqFalse) = true
              · rw [hacc]; rfl
              · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                rw [eqValNowLoop_fuel_stable_aux hcl leaf m
                  (valLocsInList_mem hu ha1) (valLocsInList_mem hv ha2) hmNext hf1' hf2']
        case record.record id1 fs1 id2 fs2 =>
          dsimp only
          by_cases hid : (id1.isSome && id1 == id2) = true
          · rw [hid]; rfl
          · have hnid : (id1.isSome && id1 == id2) = false := Bool.eq_false_iff.mpr hid
            rw [hnid]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hks : (!sameRecordKeySet fs1 fs2) = true
            · rw [hks]; rfl
            · have hnks : (!sameRecordKeySet fs1 fs2) = false := Bool.eq_false_iff.mpr hks
              rw [hnks]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine foldlM_mem_congr ?_ EqAns.eqTrue
              intro acc p hp
              rcases p with ⟨k, a1⟩
              by_cases hacc : (acc == EqAns.eqFalse) = true
              · rw [hacc]; rfl
              · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                cases hlk : lookupExprField fs2 k with
                | none => rfl
                | some a2 =>
                  dsimp only
                  have hda1 := valDepthFields_mem hp
                  have hda2 := valDepthFields_lookup k hlk
                  have hmNext : eqNowMeasure domL D seen a1 a2 ≤ m := by
                    unfold eqNowMeasure at hm ⊢
                    dsimp only [valDepth] at hm
                    have hlt : Nat.max (valDepth a1) (valDepth a2) <
                        Nat.max (valDepthFields fs1 + 1) (valDepthFields fs2 + 1) :=
                      Nat.max_lt.mpr
                        ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hda1) (Nat.le_max_left _ _),
                         Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hda2) (Nat.le_max_right _ _)⟩
                    omega
                  rw [eqValNowLoop_fuel_stable_aux hcl leaf m
                    (valLocsInFields_mem hu hp) (valLocsInFields_lookup k hv hlk) hmNext hf1' hf2']
        case adtCtor.adtCtor a1 c1 id1 es1 a2 c2 id2 es2 =>
          dsimp only
          by_cases htag : (a1 != a2 || c1 != c2 || es1.length != es2.length) = true
          · rw [htag]; rfl
          · have hntag : (a1 != a2 || c1 != c2 || es1.length != es2.length) = false := Bool.eq_false_iff.mpr htag
            rw [hntag]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hid : (id1.isSome && id1 == id2) = true
            · rw [hid]; rfl
            · have hnid : (id1.isSome && id1 == id2) = false := Bool.eq_false_iff.mpr hid
              rw [hnid]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine foldlM_mem_congr ?_ EqAns.eqTrue
              intro acc p hp
              rcases p with ⟨x1, x2⟩
              have hx1 := mem_zip_fst hp
              have hx2 := mem_zip_snd hp
              have hdx1 := valDepthList_mem hx1
              have hdx2 := valDepthList_mem hx2
              have hmNext : eqNowMeasure domL D seen x1 x2 ≤ m := by
                unfold eqNowMeasure at hm ⊢
                dsimp only [valDepth] at hm
                have hlt : Nat.max (valDepth x1) (valDepth x2) <
                    Nat.max (valDepthList es1 + 1) (valDepthList es2 + 1) :=
                  Nat.max_lt.mpr
                    ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx1) (Nat.le_max_left _ _),
                     Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx2) (Nat.le_max_right _ _)⟩
                omega
              by_cases hacc : (acc == EqAns.eqFalse) = true
              · rw [hacc]; rfl
              · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                rw [eqValNowLoop_fuel_stable_aux hcl leaf m
                  (valLocsInList_mem hu hx1) (valLocsInList_mem hv hx2) hmNext hf1' hf2']
        case rowLit.rowLit id1 fs1 id2 fs2 =>
          dsimp only
          by_cases hid : (id1.isSome && id1 == id2) = true
          · rw [hid]; rfl
          · have hnid : (id1.isSome && id1 == id2) = false := Bool.eq_false_iff.mpr hid
            rw [hnid]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hks : (fs1.map Prod.fst != fs2.map Prod.fst) = true
            · rw [hks]; rfl
            · have hnks : (fs1.map Prod.fst != fs2.map Prod.fst) = false := Bool.eq_false_iff.mpr hks
              rw [hnks]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine foldlM_mem_congr ?_ EqAns.eqTrue
              intro acc p hp
              rcases p with ⟨⟨k1, x1⟩, ⟨k2, x2⟩⟩
              have hx1 := mem_zip_fst hp
              have hx2 := mem_zip_snd hp
              have hdx1 := valDepthFields_mem hx1
              have hdx2 := valDepthFields_mem hx2
              have hmNext : eqNowMeasure domL D seen x1 x2 ≤ m := by
                unfold eqNowMeasure at hm ⊢
                dsimp only [valDepth] at hm
                have hlt : Nat.max (valDepth x1) (valDepth x2) <
                    Nat.max (valDepthFields fs1 + 1) (valDepthFields fs2 + 1) :=
                  Nat.max_lt.mpr
                    ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx1) (Nat.le_max_left _ _),
                     Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx2) (Nat.le_max_right _ _)⟩
                omega
              by_cases hacc : (acc == EqAns.eqFalse) = true
              · rw [hacc]; rfl
              · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                rw [eqValNowLoop_fuel_stable_aux hcl leaf m
                  (valLocsInFields_mem hu hx1) (valLocsInFields_mem hv hx2) hmNext hf1' hf2']
        case tableLit.tableLit id1 cols1 rs1 id2 cols2 rs2 =>
          dsimp only
          by_cases hid : (id1.isSome && id1 == id2) = true
          · rw [hid]; rfl
          · have hnid : (id1.isSome && id1 == id2) = false := Bool.eq_false_iff.mpr hid
            rw [hnid]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases hhdr : (cols1 != cols2 || rs1.length != rs2.length) = true
            · rw [hhdr]; rfl
            · have hnhdr : (cols1 != cols2 || rs1.length != rs2.length) = false := Bool.eq_false_iff.mpr hhdr
              rw [hnhdr]; simp only [Bool.false_eq_true, ↓reduceIte]
              refine foldlM_mem_congr ?_ EqAns.eqTrue
              intro acc p hp
              rcases p with ⟨r1, r2⟩
              by_cases hacc : (acc == EqAns.eqFalse) = true
              · rw [hacc]; rfl
              · have hnacc : (acc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hacc
                rw [hnacc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hrlen : (r1.length != r2.length) = true
                · rw [hrlen]; rfl
                · have hnrlen : (r1.length != r2.length) = false := Bool.eq_false_iff.mpr hrlen
                  rw [hnrlen]; simp only [Bool.false_eq_true, ↓reduceIte]
                  have hr1 := mem_zip_fst hp
                  have hr2 := mem_zip_snd hp
                  refine foldlM_mem_congr ?_ acc
                  intro racc q hq
                  rcases q with ⟨x1, x2⟩
                  have hx1 := mem_zip_fst hq
                  have hx2 := mem_zip_snd hq
                  have hdx1 := Nat.le_trans (valDepthList_mem hx1) (valDepthRows_mem hr1)
                  have hdx2 := Nat.le_trans (valDepthList_mem hx2) (valDepthRows_mem hr2)
                  have hmNext : eqNowMeasure domL D seen x1 x2 ≤ m := by
                    unfold eqNowMeasure at hm ⊢
                    dsimp only [valDepth] at hm
                    have hlt : Nat.max (valDepth x1) (valDepth x2) <
                        Nat.max (valDepthRows rs1 + 1) (valDepthRows rs2 + 1) :=
                      Nat.max_lt.mpr
                        ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx1) (Nat.le_max_left _ _),
                         Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hdx2) (Nat.le_max_right _ _)⟩
                    omega
                  by_cases hracc : (racc == EqAns.eqFalse) = true
                  · rw [hracc]; rfl
                  · have hnracc : (racc == EqAns.eqFalse) = false := Bool.eq_false_iff.mpr hracc
                    rw [hnracc]; dsimp only [Bool.false_eq_true, ↓reduceIte]
                    rw [eqValNowLoop_fuel_stable_aux hcl leaf m
                      (valLocsInList_mem (valLocsInRows_mem hu hr1) hx1)
                      (valLocsInList_mem (valLocsInRows_mem hv hr2) hx2) hmNext hf1' hf2']

private theorem storeDomClosed_left {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2) :
    StoreDomClosed σ1 lbij.domList (Nat.min (maxStoreDepth σ1) (maxStoreDepth σ2)) := by
  refine ⟨Nat.le_min.mpr ⟨maxStoreDepth_pos σ1, maxStoreDepth_pos σ2⟩, ?_⟩
  intro l1 hl1
  rcases (lbij.mem_domList_iff l1).mp hl1 with ⟨l2, hrel⟩
  obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hrel
  have hd1 : cellDepth c1 ≤ maxStoreDepth σ1 := cellDepth_le_maxStoreDepth hc1
  have hd2 : cellDepth c1 ≤ maxStoreDepth σ2 := by
    rw [hcs.cellDepth_eq]; exact cellDepth_le_maxStoreDepth hc2
  refine ⟨c1, hc1, Nat.le_min.mpr ⟨hd1, hd2⟩, ?_⟩
  cases hcs with
  | refNone => trivial
  | refSome hv => exact hv.locs_both.1
  | arr hvs => exact hvs.locs_both.1

private theorem storeDomClosed_right {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2) :
    StoreDomClosed σ2 lbij.codList (Nat.min (maxStoreDepth σ1) (maxStoreDepth σ2)) := by
  refine ⟨Nat.le_min.mpr ⟨maxStoreDepth_pos σ1, maxStoreDepth_pos σ2⟩, ?_⟩
  intro l2 hl2
  rcases (lbij.mem_codList_iff l2).mp hl2 with ⟨l1, hrel⟩
  obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hrel
  have hd1 : cellDepth c2 ≤ maxStoreDepth σ1 := by
    rw [← hcs.cellDepth_eq]; exact cellDepth_le_maxStoreDepth hc1
  have hd2 : cellDepth c2 ≤ maxStoreDepth σ2 := cellDepth_le_maxStoreDepth hc2
  refine ⟨c2, hc2, Nat.le_min.mpr ⟨hd1, hd2⟩, ?_⟩
  cases hcs with
  | refNone => trivial
  | refSome hv => exact hv.locs_both.2
  | arr hvs => exact hvs.locs_both.2

private theorem eqNowMeasure_lt_nowEqFuel {σ : DynStore} {domL : List Nat} {D : Nat}
    (hlen : domL.length ≤ σ.length) (hD : D ≤ maxStoreDepth σ) (u v : DynExpr) :
    eqNowMeasure domL D [] u v < nowEqFuel σ u v := by
  unfold eqNowMeasure nowEqFuel
  have h1 : domL.length * domL.length - seenDomCount domL [] ≤ σ.length * σ.length :=
    Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul hlen hlen)
  have h2 : (domL.length * domL.length - seenDomCount domL []) * D ≤ (σ.length * σ.length) * maxStoreDepth σ :=
    Nat.mul_le_mul h1 hD
  have h3 : Nat.max (valDepth u) (valDepth v) ≤ valDepth u + valDepth v := by
    rw [Nat.max_le]; exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hsq : σ.length * σ.length + 1 ≤ (σ.length + 2) * (σ.length + 2) := by
    have : (σ.length + 2) * (σ.length + 2) = σ.length * σ.length + 4 * σ.length + 4 := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    omega
  have hmul : (σ.length * σ.length) * maxStoreDepth σ + (valDepth u + valDepth v) <
      (σ.length + 2) * (σ.length + 2) * (maxStoreDepth σ + valDepth u + valDepth v + 4) := by
    have ha : (σ.length * σ.length) * maxStoreDepth σ ≤
        (σ.length * σ.length) * (maxStoreDepth σ + valDepth u + valDepth v + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have hb : 1 * (maxStoreDepth σ + valDepth u + valDepth v + 4) +
        (σ.length * σ.length) * (maxStoreDepth σ + valDepth u + valDepth v + 4) ≤
        (σ.length + 2) * (σ.length + 2) * (maxStoreDepth σ + valDepth u + valDepth v + 4) := by
      rw [← Nat.add_mul, Nat.add_comm 1]
      exact Nat.mul_le_mul_right _ hsq
    omega
  omega

theorem eqValNowLoop_nowEqFuel_congr {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2)
    (leaf : NumVal → NumVal → Except DynErr EqAns)
    {u1 u2 v1 v2 : DynExpr}
    (hu : ValShapeSim abij lbij u1 u2)
    (hv : ValShapeSim abij lbij v1 v2) :
    eqValNowLoop σ1 leaf (nowEqFuel σ1 u1 v1) [] u1 v1 =
      eqValNowLoop σ2 leaf (nowEqFuel σ2 u2 v2) [] u2 v2 := by
  let F := Nat.max (nowEqFuel σ1 u1 v1) (nowEqFuel σ2 u2 v2)
  let D := Nat.min (maxStoreDepth σ1) (maxStoreDepth σ2)
  have hcl1 := storeDomClosed_left hstore
  have hcl2 := storeDomClosed_right hstore
  have hdom1 := (lbij.domList_length_le hstore.1).1
  have hcod2 := (lbij.codList_length_le hstore.1).2
  have hm1 := eqNowMeasure_lt_nowEqFuel (σ := σ1) (domL := lbij.domList) (D := D)
    hdom1 (Nat.min_le_left _ _) u1 v1
  have hm2 := eqNowMeasure_lt_nowEqFuel (σ := σ2) (domL := lbij.codList) (D := D)
    hcod2 (Nat.min_le_right _ _) u2 v2
  have hF1 : eqNowMeasure lbij.domList D [] u1 v1 < F :=
    Nat.lt_of_lt_of_le hm1 (Nat.le_max_left _ _)
  have hF2 : eqNowMeasure lbij.codList D [] u2 v2 < F :=
    Nat.lt_of_lt_of_le hm2 (Nat.le_max_right _ _)
  have hst1 := eqValNowLoop_fuel_stable_aux hcl1 leaf _ hu.locs_both.1 hv.locs_both.1
    (Nat.le_refl _) hm1 hF1
  have hst2 := eqValNowLoop_fuel_stable_aux hcl2 leaf _ hu.locs_both.2 hv.locs_both.2
    (Nat.le_refl _) hF2 hm2
  rw [hst1, ← hst2]
  exact eqValNowLoop_same_fuel_congr hstore leaf F .nil hu hv

private theorem active_find_congr {lbij : PartialBij} {l1 l2 : Nat} (hl : lbij.Rel l1 l2) :
    ∀ {act1 act2 : List (Nat × Nat)},
      List.Forall₂ (fun p1 p2 => lbij.Rel p1.1 p2.1 ∧ p1.2 = p2.2) act1 act2 →
      (act1.find? (fun p => p.1 == l1)).map Prod.snd =
        (act2.find? (fun p => p.1 == l2)).map Prod.snd
  | [], [], .nil => rfl
  | (a1, _) :: _, (a2, _) :: _, .cons ⟨ha, hfid⟩ hrest => by
    dsimp only at ha hfid
    subst hfid
    dsimp only [List.find?]
    rw [lbij.beq_eq ha hl]
    cases (a2 == l2)
    · exact active_find_congr hl hrest
    · rfl

private theorem foldl_congr_forall2 {α β γ : Type} {P : α → β → Prop}
    {f1 : γ → α → γ} {f2 : γ → β → γ}
    {xs : List α} {ys : List β}
    (hrel : List.Forall₂ P xs ys)
    (hf : ∀ acc x y, P x y → f1 acc x = f2 acc y) :
    ∀ init, xs.foldl f1 init = ys.foldl f2 init := by
  intro init
  induction hrel generalizing init with
  | nil => rfl
  | cons hxy _ ih =>
    dsimp only [List.foldl]
    rw [hf init _ _ hxy]
    exact ih _

theorem fmtValLoop_same_fuel_congr (Δ : Adts) {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2) :
    ∀ (fuel : Nat) (isRepr inAdt : Bool) {act1 act2 : List (Nat × Nat)} (st : FmtSt) {v1 v2 : DynExpr},
      List.Forall₂ (fun p1 p2 => lbij.Rel p1.1 p2.1 ∧ p1.2 = p2.2) act1 act2 →
      ValShapeSim abij lbij v1 v2 →
      fmtValLoop Δ σ1 fuel isRepr inAdt act1 st v1 =
        fmtValLoop Δ σ2 fuel isRepr inAdt act2 st v2
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, isRepr, inAdt, act1, act2, st, _, _, hact, hv => by
    unfold fmtValLoop
    cases hv with
    | lit l =>
      simp only []
      cases l with
      | bool b => cases b <;> rfl
      | _ => rfl
    | methVal _ _ => simp only []
    | lam _ _ _ => simp only []
    | recLam _ _ _ _ => simp only []
    | @refVal l1 l2 hl =>
      simp only []
      have hfind := active_find_congr hl hact
      cases hf1 : act1.find? (fun p => p.1 == l1) <;> cases hf2 : act2.find? (fun p => p.1 == l2)
      · obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hl
        rw [hc1, hc2]
        cases hcs with
        | refNone | arr _ => rfl
        | refSome hinner =>
          simp only []
          rw [fmtValLoop_same_fuel_congr Δ hstore fuel isRepr false
            (act1 := (l1, st.nextFrame) :: act1) (act2 := (l2, st.nextFrame) :: act2)
            { st with nextFrame := st.nextFrame + 1 }
            (.cons ⟨hl, rfl⟩ hact) hinner]
      · rw [hf1, hf2] at hfind; cases hfind
      · rw [hf1, hf2] at hfind; cases hfind
      · rename_i p1 p2
        rcases p1 with ⟨_, fid1⟩
        rcases p2 with ⟨_, fid2⟩
        rw [hf1, hf2] at hfind
        simp only [Option.map_some, Option.some.injEq] at hfind
        subst hfind
        rfl
    | @arrVal l1 l2 hl =>
      simp only []
      have hfind := active_find_congr hl hact
      cases hf1 : act1.find? (fun p => p.1 == l1) <;> cases hf2 : act2.find? (fun p => p.1 == l2)
      · obtain ⟨c1, c2, hc1, hc2, hcs⟩ := hstore.2 hl
        rw [hc1, hc2]
        cases hcs with
        | refNone | refSome _ => rfl
        | @arr vs1 vs2 hvs =>
          simp only []
          have hfl := foldl_congr_forall2 (valShapeSimList_iff_forall2.mp hvs)
            (f1 := fun (acc, curSt) e =>
              let (s, nextSt) := fmtValLoop Δ σ1 fuel true false ((l1, st.nextFrame) :: act1) curSt e
              (acc ++ [s], nextSt))
            (f2 := fun (acc, curSt) e =>
              let (s, nextSt) := fmtValLoop Δ σ2 fuel true false ((l2, st.nextFrame) :: act2) curSt e
              (acc ++ [s], nextSt))
            (fun (acc, curSt) e1 e2 he => by
              dsimp only
              rw [fmtValLoop_same_fuel_congr Δ hstore fuel true false
                (act1 := (l1, st.nextFrame) :: act1) (act2 := (l2, st.nextFrame) :: act2)
                curSt (.cons ⟨hl, rfl⟩ hact) he])
            (([] : List PString), { st with nextFrame := st.nextFrame + 1 })
          simp only [] at hfl
          rw [hfl]
      · rw [hf1, hf2] at hfind; cases hfind
      · rw [hf1, hf2] at hfind; cases hfind
      · rename_i p1 p2
        rcases p1 with ⟨_, fid1⟩
        rcases p2 with ⟨_, fid2⟩
        rw [hf1, hf2] at hfind
        simp only [Option.map_some, Option.some.injEq] at hfind
        subst hfind
        rfl
    | @tuple _ _ vs1 vs2 _ hvs =>
      simp only []
      have hfl := foldl_congr_forall2 (valShapeSimList_iff_forall2.mp hvs)
        (f1 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ1 fuel isRepr false act1 curSt e
          (acc ++ [s], nextSt))
        (f2 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ2 fuel isRepr false act2 curSt e
          (acc ++ [s], nextSt))
        (fun (acc, curSt) e1 e2 he => by
          dsimp only
          rw [fmtValLoop_same_fuel_congr Δ hstore fuel isRepr false curSt hact he])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    | @record _ _ fs1 fs2 _ hfs =>
      simp only []
      have hfl := foldl_congr_forall2 (valShapeSimFields_iff_forall2.mp hfs)
        (f1 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ1 fuel isRepr false act1 curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (f2 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ2 fuel isRepr false act2 curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (fun (acc, curSt) (k1, e1) (k2, e2) ⟨hk, he⟩ => by
          dsimp only at hk he ⊢
          subst hk
          rw [fmtValLoop_same_fuel_congr Δ hstore fuel isRepr false curSt hact he])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    | @rowLit _ _ fs1 fs2 _ hfs =>
      simp only []
      have hfl := foldl_congr_forall2 (valShapeSimFields_iff_forall2.mp hfs)
        (f1 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ1 fuel true false act1 curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (f2 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ2 fuel true false act2 curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (fun (acc, curSt) (k1, e1) (k2, e2) ⟨hk, he⟩ => by
          dsimp only at hk he ⊢
          subst hk
          rw [fmtValLoop_same_fuel_congr Δ hstore fuel true false curSt hact he])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    | @tableLit _ _ cols rs1 rs2 _ hrs =>
      simp only []
      have hemp : rs1.isEmpty = rs2.isEmpty := by
        cases hrs <;> rfl
      rw [hemp]
      cases rs2.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl := foldl_congr_forall2 (valShapeSimRows_iff_forall2.mp hrs)
          (f1 := fun (acc, curSt) r =>
            let (cells, nextSt) := r.foldl (fun (cacc, cst) e =>
              let (s, nst) := fmtValLoop Δ σ1 fuel true false act1 cst e
              (cacc ++ [s], nst)) (([] : List PString), curSt)
            (acc ++ ["  row: " ++ PString.intercalate ", " cells], nextSt))
          (f2 := fun (acc, curSt) r =>
            let (cells, nextSt) := r.foldl (fun (cacc, cst) e =>
              let (s, nst) := fmtValLoop Δ σ2 fuel true false act2 cst e
              (cacc ++ [s], nst)) (([] : List PString), curSt)
            (acc ++ ["  row: " ++ PString.intercalate ", " cells], nextSt))
          (fun (acc, curSt) r1 r2 hr => by
            have hcell := foldl_congr_forall2 hr
              (f1 := fun (cacc, cst) e =>
                let (s, nst) := fmtValLoop Δ σ1 fuel true false act1 cst e
                (cacc ++ [s], nst))
              (f2 := fun (cacc, cst) e =>
                let (s, nst) := fmtValLoop Δ σ2 fuel true false act2 cst e
                (cacc ++ [s], nst))
              (fun (cacc, cst) e1 e2 he => by
                dsimp only
                rw [fmtValLoop_same_fuel_congr Δ hstore fuel true false cst hact he])
              (([] : List PString), curSt)
            simp only [] at hcell ⊢
            rw [hcell])
          (([] : List PString), st)
        simp only [] at hfl
        rw [hfl]
      · simp only [↓reduceIte]
    | @adtCtor aIdx vIdx _ _ vs1 vs2 _ hvs =>
      simp only []
      cases (match Δ[aIdx]?.bind (fun d => d.variants[vIdx]?) with
             | some vd => (vd.name, vd.isSingleton)
             | none => (("variant" : PString), false)).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl := foldl_congr_forall2 (valShapeSimList_iff_forall2.mp hvs)
          (f1 := fun (acc, curSt) e =>
            let (s, nextSt) := fmtValLoop Δ σ1 fuel isRepr true act1 curSt e
            (acc ++ [s], nextSt))
          (f2 := fun (acc, curSt) e =>
            let (s, nextSt) := fmtValLoop Δ σ2 fuel isRepr true act2 curSt e
            (acc ++ [s], nextSt))
          (fun (acc, curSt) e1 e2 he => by
            dsimp only
            rw [fmtValLoop_same_fuel_congr Δ hstore fuel isRepr true curSt hact he])
          (([] : List PString), st)
        simp only [] at hfl
        rw [hfl]
      · simp only [↓reduceIte]

private def activeDomCount (domL : List Nat) (act : List (Nat × Nat)) : Nat :=
  (dedupList ((act.map Prod.fst).filter (fun l => decide (l ∈ domL)))).length

private theorem activeDomCount_le (domL : List Nat) (act : List (Nat × Nat)) :
    activeDomCount domL act ≤ domL.length := by
  unfold activeDomCount
  have hnd := nodup_dedupList ((act.map Prod.fst).filter (fun l => decide (l ∈ domL)))
  refine nodup_sub_length_le hnd ?_
  intro l hl
  rw [mem_dedupList, List.mem_filter, decide_eq_true_eq] at hl
  exact hl.2

private theorem activeDomCount_push_gt {domL : List Nat} {act : List (Nat × Nat)}
    {loc fid : Nat} (hloc : loc ∈ domL)
    (hnot : act.find? (fun p => p.1 == loc) = none) :
    activeDomCount domL act < activeDomCount domL ((loc, fid) :: act) := by
  unfold activeDomCount
  have hdec : decide (loc ∈ domL) = true := decide_eq_true hloc
  dsimp only [List.map, List.filter]
  rw [hdec]
  dsimp only [↓reduceIte, dedupList]
  have hnin : loc ∉ (act.map Prod.fst).filter (fun l => decide (l ∈ domL)) := by
    intro hmem
    have hm := (List.mem_filter.mp hmem).1
    rcases List.mem_map.mp hm with ⟨⟨a, f⟩, hpa, rfl⟩
    have hnone := List.find?_eq_none.mp hnot (a, f) hpa
    simp at hnone
  simp only [hnin, ↓reduceIte, List.length_cons]
  omega

private def fmtMeasure (domL : List Nat) (D : Nat) (act : List (Nat × Nat)) (v : DynExpr) : Nat :=
  (domL.length - activeDomCount domL act) * D + valDepth v

private theorem foldl_mem_congr {α γ : Type} {f1 f2 : γ → α → γ}
    {xs : List α} (hf : ∀ acc x, x ∈ xs → f1 acc x = f2 acc x) :
    ∀ init, xs.foldl f1 init = xs.foldl f2 init := by
  induction xs with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro init
    dsimp only [List.foldl]
    rw [hf init x (.head _)]
    exact ih (fun acc y hy => hf acc y (.tail _ hy)) _

private theorem fmtValLoop_fuel_stable_aux (Δ : Adts)
    {σ : DynStore} {domL : List Nat} {D : Nat}
    (hcl : StoreDomClosed σ domL D) :
    ∀ (m : Nat) {fuel1 fuel2 : Nat} (isRepr inAdt : Bool)
      {act : List (Nat × Nat)} (st : FmtSt) {v : DynExpr},
      ValLocsIn domL v →
      fmtMeasure domL D act v ≤ m →
      m < fuel1 →
      m < fuel2 →
      fmtValLoop Δ σ fuel1 isRepr inAdt act st v =
        fmtValLoop Δ σ fuel2 isRepr inAdt act st v
  | _, 0, _, _, _, _, _, _, _, _, hf1, _ => by omega
  | _, _, 0, _, _, _, _, _, _, _, _, hf2 => by omega
  | 0, _ + 1, _ + 1, _, _, _, _, v, _, hm, _, _ => by
    have hpos := valDepth_pos v
    unfold fmtMeasure at hm
    omega
  | m + 1, fuel1 + 1, fuel2 + 1, isRepr, inAdt, act, st, v, hv, hm, hf1, hf2 => by
    have hf1' : m < fuel1 := by omega
    have hf2' : m < fuel2 := by omega
    unfold fmtValLoop
    simp only []
    cases v <;> try rfl
    case lit l =>
      cases l with
      | bool b => cases b <;> rfl
      | _ => rfl
    case refVal loc =>
      simp only []
      cases hf : act.find? (fun p => p.1 == loc) with
      | some p => rcases p with ⟨_, _⟩; rfl
      | none =>
        obtain ⟨c, hc, hd, hloc⟩ := hcl.2 loc hv
        rw [hc]
        cases c with
        | refCell opt =>
          cases opt with
          | none => rfl
          | some inner =>
            simp only []
            dsimp only [cellDepth] at hd
            have hcnt := activeDomCount_push_gt (fid := st.nextFrame) hv hf
            have hle := activeDomCount_le domL ((loc, st.nextFrame) :: act)
            have hmNext : fmtMeasure domL D ((loc, st.nextFrame) :: act) inner ≤ m := by
              unfold fmtMeasure at hm ⊢
              have hdiff : domL.length - activeDomCount domL ((loc, st.nextFrame) :: act) + 1 ≤
                  domL.length - activeDomCount domL act := by omega
              have hmul : (domL.length - activeDomCount domL ((loc, st.nextFrame) :: act)) * D + D ≤
                  (domL.length - activeDomCount domL act) * D := by
                have h1 := Nat.mul_le_mul_right D hdiff
                rwa [Nat.add_mul, Nat.one_mul] at h1
              have hvd : valDepth (.refVal loc) = 1 := rfl
              rw [hvd] at hm
              omega
            rw [fmtValLoop_fuel_stable_aux Δ hcl m isRepr false _ hloc hmNext hf1' hf2']
        | arrCell _ => rfl
    case arrVal loc =>
      simp only []
      cases hf : act.find? (fun p => p.1 == loc) with
      | some p => rcases p with ⟨_, _⟩; rfl
      | none =>
        obtain ⟨c, hc, hd, hloc⟩ := hcl.2 loc hv
        rw [hc]
        cases c with
        | refCell _ => rfl
        | arrCell es =>
          simp only []
          dsimp only [cellDepth] at hd
          have hcnt := activeDomCount_push_gt (fid := st.nextFrame) hv hf
          have hle := activeDomCount_le domL ((loc, st.nextFrame) :: act)
          have hfl := foldl_mem_congr (xs := es)
            (f1 := fun (acc, curSt) e =>
              let (s, nextSt) := fmtValLoop Δ σ fuel1 true false ((loc, st.nextFrame) :: act) curSt e
              (acc ++ [s], nextSt))
            (f2 := fun (acc, curSt) e =>
              let (s, nextSt) := fmtValLoop Δ σ fuel2 true false ((loc, st.nextFrame) :: act) curSt e
              (acc ++ [s], nextSt))
            (fun (acc, curSt) e he => by
              have hde := valDepthList_mem he
              have hmNext : fmtMeasure domL D ((loc, st.nextFrame) :: act) e ≤ m := by
                unfold fmtMeasure at hm ⊢
                have hdiff : domL.length - activeDomCount domL ((loc, st.nextFrame) :: act) + 1 ≤
                    domL.length - activeDomCount domL act := by omega
                have hmul : (domL.length - activeDomCount domL ((loc, st.nextFrame) :: act)) * D + D ≤
                    (domL.length - activeDomCount domL act) * D := by
                  have h1 := Nat.mul_le_mul_right D hdiff
                  rwa [Nat.add_mul, Nat.one_mul] at h1
                have hvd : valDepth (.arrVal loc) = 1 := rfl
                rw [hvd] at hm
                omega
              dsimp only
              rw [fmtValLoop_fuel_stable_aux Δ hcl m true false curSt
                (valLocsInList_mem hloc he) hmNext hf1' hf2'])
            (([] : List PString), { st with nextFrame := st.nextFrame + 1 })
          simp only [] at hfl
          rw [hfl]
    case tuple _ es =>
      simp only []
      have hfl := foldl_mem_congr (xs := es)
        (f1 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ fuel1 isRepr false act curSt e
          (acc ++ [s], nextSt))
        (f2 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ fuel2 isRepr false act curSt e
          (acc ++ [s], nextSt))
        (fun (acc, curSt) e he => by
          have hde := valDepthList_mem he
          have hmNext : fmtMeasure domL D act e ≤ m := by
            unfold fmtMeasure at hm ⊢
            dsimp only [valDepth] at hm
            omega
          dsimp only
          rw [fmtValLoop_fuel_stable_aux Δ hcl m isRepr false curSt
            (valLocsInList_mem hv he) hmNext hf1' hf2'])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    case record _ fs =>
      simp only []
      have hfl := foldl_mem_congr (xs := fs)
        (f1 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ fuel1 isRepr false act curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (f2 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ fuel2 isRepr false act curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (fun (acc, curSt) (k, fv) hkf => by
          have hdf := valDepthFields_mem hkf
          have hmNext : fmtMeasure domL D act fv ≤ m := by
            unfold fmtMeasure at hm ⊢
            dsimp only [valDepth] at hm
            omega
          dsimp only
          rw [fmtValLoop_fuel_stable_aux Δ hcl m isRepr false curSt
            (valLocsInFields_mem hv hkf) hmNext hf1' hf2'])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    case rowLit _ fs =>
      simp only []
      have hfl := foldl_mem_congr (xs := fs)
        (f1 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ fuel1 true false act curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (f2 := fun (acc, curSt) (k, fv) =>
          let (s, nextSt) := fmtValLoop Δ σ fuel2 true false act curSt fv
          (acc ++ [k ++ ": " ++ s], nextSt))
        (fun (acc, curSt) (k, fv) hkf => by
          have hdf := valDepthFields_mem hkf
          have hmNext : fmtMeasure domL D act fv ≤ m := by
            unfold fmtMeasure at hm ⊢
            dsimp only [valDepth] at hm
            omega
          dsimp only
          rw [fmtValLoop_fuel_stable_aux Δ hcl m true false curSt
            (valLocsInFields_mem hv hkf) hmNext hf1' hf2'])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]
    case tableLit _ cols rows =>
      simp only []
      cases rows.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hfl := foldl_mem_congr (xs := rows)
          (f1 := fun (acc, curSt) r =>
            let (cells, nextSt) := r.foldl (fun (cacc, cst) e =>
              let (s, nst) := fmtValLoop Δ σ fuel1 true false act cst e
              (cacc ++ [s], nst)) (([] : List PString), curSt)
            (acc ++ ["  row: " ++ PString.intercalate ", " cells], nextSt))
          (f2 := fun (acc, curSt) r =>
            let (cells, nextSt) := r.foldl (fun (cacc, cst) e =>
              let (s, nst) := fmtValLoop Δ σ fuel2 true false act cst e
              (cacc ++ [s], nst)) (([] : List PString), curSt)
            (acc ++ ["  row: " ++ PString.intercalate ", " cells], nextSt))
          (fun (acc, curSt) r hr => by
            have hcell := foldl_mem_congr (xs := r)
              (f1 := fun (cacc, cst) e =>
                let (s, nst) := fmtValLoop Δ σ fuel1 true false act cst e
                (cacc ++ [s], nst))
              (f2 := fun (cacc, cst) e =>
                let (s, nst) := fmtValLoop Δ σ fuel2 true false act cst e
                (cacc ++ [s], nst))
              (fun (cacc, cst) e he => by
                have hde := Nat.le_trans (valDepthList_mem he) (valDepthRows_mem hr)
                have hmNext : fmtMeasure domL D act e ≤ m := by
                  unfold fmtMeasure at hm ⊢
                  dsimp only [valDepth] at hm
                  omega
                dsimp only
                rw [fmtValLoop_fuel_stable_aux Δ hcl m true false cst
                  (valLocsInList_mem (valLocsInRows_mem hv hr) he) hmNext hf1' hf2'])
              (([] : List PString), curSt)
            simp only [] at hcell ⊢
            rw [hcell])
          (([] : List PString), st)
        simp only [] at hfl
        rw [hfl]
      · simp only [↓reduceIte]
    case adtCtor aIdx vIdx _ es =>
      have hfl := foldl_mem_congr (xs := es)
        (f1 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ fuel1 isRepr true act curSt e
          (acc ++ [s], nextSt))
        (f2 := fun (acc, curSt) e =>
          let (s, nextSt) := fmtValLoop Δ σ fuel2 isRepr true act curSt e
          (acc ++ [s], nextSt))
        (fun (acc, curSt) e he => by
          have hde := valDepthList_mem he
          have hmNext : fmtMeasure domL D act e ≤ m := by
            unfold fmtMeasure at hm ⊢
            dsimp only [valDepth] at hm
            omega
          dsimp only
          rw [fmtValLoop_fuel_stable_aux Δ hcl m isRepr true curSt
            (valLocsInList_mem hv he) hmNext hf1' hf2'])
        (([] : List PString), st)
      simp only [] at hfl ⊢
      rw [hfl]

private theorem fmtMeasure_lt_fmtFuel {σ : DynStore} {domL : List Nat} {D : Nat}
    (hlen : domL.length ≤ σ.length) (hD : D ≤ maxStoreDepth σ) (v : DynExpr) :
    fmtMeasure domL D [] v < (σ.length + 2) * (maxStoreDepth σ + valDepth v + 4) := by
  unfold fmtMeasure
  have h1 : domL.length - activeDomCount domL [] ≤ σ.length :=
    Nat.le_trans (Nat.sub_le _ _) hlen
  have h2 : (domL.length - activeDomCount domL []) * D ≤ σ.length * maxStoreDepth σ :=
    Nat.mul_le_mul h1 hD
  have ha : σ.length * maxStoreDepth σ ≤ σ.length * (maxStoreDepth σ + valDepth v + 4) :=
    Nat.mul_le_mul_left _ (by omega)
  have hb : (σ.length + 2) * (maxStoreDepth σ + valDepth v + 4) =
      σ.length * (maxStoreDepth σ + valDepth v + 4) + 2 * (maxStoreDepth σ + valDepth v + 4) := by
    rw [Nat.add_mul]
  omega

theorem fmtVal_congr (Δ : Adts) {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2)
    (isRepr : Bool) {v1 v2 : DynExpr}
    (hv : ValShapeSim abij lbij v1 v2) :
    fmtVal Δ σ1 isRepr v1 = fmtVal Δ σ2 isRepr v2 := by
  unfold fmtVal
  let f1 := (σ1.length + 2) * (maxStoreDepth σ1 + valDepth v1 + 4)
  let f2 := (σ2.length + 2) * (maxStoreDepth σ2 + valDepth v2 + 4)
  let F := Nat.max f1 f2
  let D := Nat.min (maxStoreDepth σ1) (maxStoreDepth σ2)
  have hcl1 := storeDomClosed_left hstore
  have hcl2 := storeDomClosed_right hstore
  have hdom1 := (lbij.domList_length_le hstore.1).1
  have hcod2 := (lbij.codList_length_le hstore.1).2
  have hm1 : fmtMeasure lbij.domList D [] v1 < f1 :=
    fmtMeasure_lt_fmtFuel hdom1 (Nat.min_le_left _ _) v1
  have hm2 : fmtMeasure lbij.codList D [] v2 < f2 :=
    fmtMeasure_lt_fmtFuel hcod2 (Nat.min_le_right _ _) v2
  have hF1 : fmtMeasure lbij.domList D [] v1 < F := Nat.lt_of_lt_of_le hm1 (Nat.le_max_left _ _)
  have hF2 : fmtMeasure lbij.codList D [] v2 < F := Nat.lt_of_lt_of_le hm2 (Nat.le_max_right _ _)
  have hst1 := fmtValLoop_fuel_stable_aux Δ hcl1 _ isRepr false {} hv.locs_both.1
    (Nat.le_refl _) hm1 hF1
  have hst2 := fmtValLoop_fuel_stable_aux Δ hcl2 _ isRepr false {} hv.locs_both.2
    (Nat.le_refl _) hF2 hm2
  change (fmtValLoop Δ σ1 f1 isRepr false [] {} v1).1 =
    (fmtValLoop Δ σ2 f2 isRepr false [] {} v2).1
  rw [hst1, ← hst2]
  exact congrArg Prod.fst (fmtValLoop_same_fuel_congr Δ hstore F isRepr false {} .nil hv)

private theorem binTopBool_shape_congr {abij lbij : PartialBij}
    {f1 f2 : DynExpr → DynExpr → Except DynErr Bool}
    (hf : ∀ {u1 u2 v1 v2}, ValShapeSim abij lbij u1 u2 → ValShapeSim abij lbij v1 v2 →
      f1 u1 v1 = f2 u2 v2)
    {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    binTopBool f1 args1 = binTopBool f2 args2 := by
  cases hargs with
  | nil => rfl
  | cons ha hrest =>
    cases hrest with
    | nil => rfl
    | cons hb hrest2 =>
      cases hrest2 with
      | nil =>
        dsimp only [binTopBool]
        rw [ha.isDynVal_left, ha.isDynVal_right, hb.isDynVal_left, hb.isDynVal_right, hf ha hb]
      | cons _ _ => rfl

private theorem numTopTopBool_shape_congr {abij lbij : PartialBij}
    {f1 f2 : NumVal → DynExpr → DynExpr → Except DynErr Bool}
    (hf : ∀ n {u1 u2 v1 v2}, ValShapeSim abij lbij u1 u2 → ValShapeSim abij lbij v1 v2 →
      f1 n u1 v1 = f2 n u2 v2)
    {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    numTopTopBool f1 args1 = numTopTopBool f2 args2 := by
  cases hargs with
  | nil => rfl
  | cons hn hrest =>
    cases hrest with
    | nil =>
      cases hn with
      | lit l => cases l <;> rfl
      | _ => rfl
    | cons ha hrest2 =>
      cases hrest2 with
      | nil =>
        cases hn with
        | lit l => cases l <;> rfl
        | _ => rfl
      | cons hb hrest3 =>
        cases hrest3 with
        | nil =>
          cases hn with
          | lit l =>
            cases l with
            | num n =>
              dsimp only [numTopTopBool]
              rw [ha.isDynVal_left, ha.isDynVal_right, hb.isDynVal_left, hb.isDynVal_right, hf n ha hb]
            | _ => rfl
          | _ => rfl
        | cons _ _ =>
          cases hn with
          | lit l => cases l <;> rfl
          | _ => rfl

private theorem unaryTopStr_shape_congr {abij lbij : PartialBij}
    {f1 f2 : DynExpr → Except DynErr PString}
    (hf : ∀ {v1 v2}, ValShapeSim abij lbij v1 v2 → f1 v1 = f2 v2)
    {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    unaryTopStr f1 args1 = unaryTopStr f2 args2 := by
  cases hargs with
  | nil => rfl
  | cons hv hrest =>
    cases hrest with
    | nil =>
      dsimp only [unaryTopStr]
      rw [hv.isDynVal_left, hv.isDynVal_right, hf hv]
    | cons _ _ => rfl

private theorem unaryTopNothing_shape_congr {abij lbij : PartialBij}
    {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    unaryTopNothing args1 = unaryTopNothing args2 := by
  cases hargs with
  | nil => rfl
  | cons hv hrest =>
    cases hrest with
    | nil =>
      dsimp only [unaryTopNothing]
      rw [hv.isDynVal_left, hv.isDynVal_right]
    | cons _ _ => rfl

private theorem strTopNothing_shape_congr {abij lbij : PartialBij}
    {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    strTopNothing args1 = strTopNothing args2 := by
  cases hargs with
  | nil => rfl
  | cons hs hrest =>
    cases hrest with
    | nil =>
      cases hs with
      | lit _ => rfl
      | _ => rfl
    | cons hv hrest2 =>
      cases hrest2 with
      | nil =>
        cases hs with
        | lit l =>
          cases l with
          | str _ =>
            dsimp only [strTopNothing]
            rw [hv.isDynVal_left, hv.isDynVal_right]
          | _ => rfl
        | _ => rfl
      | cons _ _ =>
        cases hs with
        | lit l => cases l <;> rfl
        | _ => rfl

theorem delta_step_congr_shape (Δ : Adts) {abij lbij : PartialBij} {σ1 σ2 : DynStore}
    (hstore : StoreShapeSim abij lbij σ1 σ2)
    (p : Prim) {args1 args2 : List DynExpr}
    (hargs : List.Forall₂ (ValShapeSim abij lbij) args1 args2) :
    δ_step Δ σ1 p args1 = δ_step Δ σ2 p args2 := by
  cases hp : isEffectfulPrim p
  · exact delta_step_congr_pure (ValShapeSim.purePrimRel abij lbij) Δ Δ σ1 σ2 p hp hargs
  · have hEqAlways : ∀ {u1 u2 v1 v2}, ValShapeSim abij lbij u1 u2 → ValShapeSim abij lbij v1 v2 →
        equalAlwaysFn u1 v1 = equalAlwaysFn u2 v2 := by
      intro u1 u2 v1 v2 hu hv
      simp only [equalAlwaysFn, hu.valDepth_eq, hv.valDepth_eq, eqValLoop_congr equalAlwaysLeaf _ hu hv]
    have hWithinAlways : ∀ cmp tol {u1 u2 v1 v2},
        ValShapeSim abij lbij u1 u2 → ValShapeSim abij lbij v1 v2 →
        withinAlwaysValWith cmp tol u1 v1 = withinAlwaysValWith cmp tol u2 v2 := by
      intro cmp tol u1 u2 v1 v2 hu hv
      simp only [withinAlwaysValWith, hu.valDepth_eq, hv.valDepth_eq, eqValLoop_congr _ _ hu hv]
    have hWithinNow : ∀ cmp tol {u1 u2 v1 v2},
        ValShapeSim abij lbij u1 u2 → ValShapeSim abij lbij v1 v2 →
        withinValWith σ1 cmp tol u1 v1 = withinValWith σ2 cmp tol u2 v2 := by
      intro cmp tol u1 u2 v1 v2 hu hv
      simp only [withinValWith, eqValNowLoop_nowEqFuel_congr hstore _ hu hv]
    cases p <;> try (dsimp [isEffectfulPrim] at hp; contradiction)
    · exact binTopBool_shape_congr hEqAlways hargs
    · exact binTopBool_shape_congr (fun hu hv => congrArg (Except.map (!·)) (hEqAlways hu hv)) hargs
    · exact binTopBool_shape_congr
        (fun hu hv => by simp only [equalNowFn, eqValNowLoop_nowEqFuel_congr hstore _ hu hv]) hargs
    · exact binTopBool_shape_congr (identicalFn_congr Δ) hargs
    · exact binTopBool_shape_congr (hWithinAlways _ _) hargs
    · exact binTopBool_shape_congr (hWithinNow _ _) hargs
    · exact numTopTopBool_shape_congr (hWithinAlways _) hargs
    · exact numTopTopBool_shape_congr (hWithinAlways _) hargs
    · exact numTopTopBool_shape_congr (hWithinAlways _) hargs
    · exact numTopTopBool_shape_congr (hWithinNow _) hargs
    · exact numTopTopBool_shape_congr (hWithinNow _) hargs
    · exact numTopTopBool_shape_congr (hWithinNow _) hargs
    · exact unaryTopStr_shape_congr (fun hv => congrArg Except.ok (fmtVal_congr Δ hstore false hv)) hargs
    · exact unaryTopStr_shape_congr (fun hv => congrArg Except.ok (fmtVal_congr Δ hstore true hv)) hargs
    all_goals
      first
      | exact unaryTopNothing_shape_congr hargs
      | exact strTopNothing_shape_congr hargs
      | (dsimp only [δ_step, hostPrimStep]
         have hvl := (valShapeSimList_iff_forall2.mpr hargs).isDynValList_both
         rw [hargs.length_eq, hvl.1, hvl.2])
      | (dsimp only [δ_step, unmodeledHostPrimStep]
         have hvl := (valShapeSimList_iff_forall2.mpr hargs).isDynValList_both
         rw [hargs.length_eq, hvl.1, hvl.2])

structure BaseWorld where
  alloc1 : Nat
  alloc2 : Nat
  storeLen1 : Nat
  storeLen2 : Nat
  defs1 : DynDefs
  defs2 : DynDefs
  canonDefs : DynDefs := []
  allocBij : PartialBij
  locBij : PartialBij
  hZeroAlloc : allocBij.Rel 0 0
  hAllocBound : allocBij.Bounded alloc1 alloc2
  hLocBound : locBij.Bounded storeLen1 storeLen2

def BaseWExt (b b' : BaseWorld) : Prop :=
  b.alloc1 ≤ b'.alloc1 ∧
  b.alloc2 ≤ b'.alloc2 ∧
  b.storeLen1 ≤ b'.storeLen1 ∧
  b.storeLen2 ≤ b'.storeLen2 ∧
  b.allocBij.Sub b'.allocBij ∧
  b.locBij.Sub b'.locBij ∧
  b.defs1 <+: b'.defs1 ∧
  b.defs2 <+: b'.defs2 ∧
  b.canonDefs = b'.canonDefs

theorem BaseWExt.allocSub {b b' : BaseWorld} (h : BaseWExt b b') : b.allocBij.Sub b'.allocBij :=
  h.2.2.2.2.1

theorem BaseWExt.locSub {b b' : BaseWorld} (h : BaseWExt b b') : b.locBij.Sub b'.locBij :=
  h.2.2.2.2.2.1

theorem BaseWExt.defs1Pre {b b' : BaseWorld} (h : BaseWExt b b') : b.defs1 <+: b'.defs1 :=
  h.2.2.2.2.2.2.1

theorem BaseWExt.defs2Pre {b b' : BaseWorld} (h : BaseWExt b b') : b.defs2 <+: b'.defs2 :=
  h.2.2.2.2.2.2.2.1

theorem BaseWExt.canonDefsEq {b b' : BaseWorld} (h : BaseWExt b b') : b.canonDefs = b'.canonDefs :=
  h.2.2.2.2.2.2.2.2

theorem BaseWExt.refl (b : BaseWorld) : BaseWExt b b :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   PartialBij.Sub.refl b.allocBij, PartialBij.Sub.refl b.locBij,
   List.prefix_refl b.defs1, List.prefix_refl b.defs2, rfl⟩

theorem BaseWExt.trans {b1 b2 b3 : BaseWorld}
    (h12 : BaseWExt b1 b2) (h23 : BaseWExt b2 b3) : BaseWExt b1 b3 :=
  ⟨Nat.le_trans h12.1 h23.1,
   Nat.le_trans h12.2.1 h23.2.1,
   Nat.le_trans h12.2.2.1 h23.2.2.1,
   Nat.le_trans h12.2.2.2.1 h23.2.2.2.1,
   PartialBij.Sub.trans h12.allocSub h23.allocSub,
   PartialBij.Sub.trans h12.locSub h23.locSub,
   h12.defs1Pre.trans h23.defs1Pre,
   h12.defs2Pre.trans h23.defs2Pre,
   h12.canonDefsEq.trans h23.canonDefsEq⟩

def initBaseWorldCanon (canonDefs : DynDefs) : BaseWorld where
  alloc1 := 1
  alloc2 := 1
  storeLen1 := 0
  storeLen2 := 0
  defs1 := []
  defs2 := []
  canonDefs := canonDefs
  allocBij := PartialBij.initAlloc
  locBij := PartialBij.empty
  hZeroAlloc := PartialBij.initAlloc_rel_zero
  hAllocBound := PartialBij.initAlloc_bounded
  hLocBound := PartialBij.empty_bounded 0 0

def initBaseWorld : BaseWorld := initBaseWorldCanon []

inductive CellKind where
  | refKind
  | arrKind
  deriving DecidableEq, Repr

def WorldPair : Nat → Type × Type
  | 0 => (BaseWorld, BaseWorld → DynExpr → DynExpr → Prop)
  | n + 1 =>
    let prev := WorldPair n
    let W := BaseWorld × List (Nat × Nat × CellKind × prev.2)
    (W, (W → DynExpr → DynExpr → Prop) × prev.2)

structure World (n : Nat) where
  raw : (WorldPair n).1

def CellPred (n : Nat) : Type := (WorldPair n).2

def wBase : {n : Nat} → World n → BaseWorld
  | 0, w => w.raw
  | _ + 1, w => w.raw.1

def wCells {n : Nat} (w : World (n + 1)) : List (Nat × Nat × CellKind × CellPred n) :=
  w.raw.2

def evalTop : {n : Nat} → CellPred n → World n → DynExpr → DynExpr → Prop
  | 0, P, w => P w.raw
  | _ + 1, P, w => P.1 w.raw

def trunc1 : {n : Nat} → World (n + 1) → World n
  | 0, w => ⟨w.raw.1⟩
  | _ + 1, w => ⟨(w.raw.1, w.raw.2.map (fun (l1, l2, kind, P) => (l1, l2, kind, P.2)))⟩

@[simp] theorem wBase_trunc1 {n : Nat} (w : World (n + 1)) :
    wBase (trunc1 w) = wBase w := by
  cases n <;> rfl

def truncLe : {k m : Nat} → k ≤ m → World m → World k
  | 0, 0, _, w => w
  | 0, _ + 1, _, w => ⟨w.raw.1⟩
  | k + 1, 0, h, _ => False.elim (Nat.not_succ_le_zero k h)
  | k + 1, m + 1, h, w =>
    if hEq : k + 1 = m + 1 then
      hEq ▸ w
    else
      have hle : k + 1 ≤ m := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)
      truncLe hle (trunc1 w)

@[simp] theorem truncLe_refl {n : Nat} (h : n ≤ n) (w : World n) :
    truncLe h w = w := by
  cases n with
  | zero => rfl
  | succ _ => simp [truncLe]

theorem truncLe_proof_irrel {k m : Nat} (h1 h2 : k ≤ m) (w : World m) :
    truncLe h1 w = truncLe h2 w := rfl

theorem truncLe_succ_right {k m : Nat} (h : k ≤ m) (w : World (m + 1)) :
    truncLe (Nat.le_succ_of_le h) w = truncLe h (trunc1 w) := by
  cases k with
  | zero =>
    cases m <;> rfl
  | succ k' =>
    dsimp only [truncLe]
    have hne : ¬ (k' + 1 = m + 1) := by omega
    simp only [hne, ↓reduceDIte]

@[simp] theorem wBase_truncLe {k m : Nat} (h : k ≤ m) (w : World m) :
    wBase (truncLe h w) = wBase w := by
  induction m generalizing k with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    rfl
  | succ m' ih =>
    by_cases heq : k = m' + 1
    · subst heq; simp
    · have hle : k ≤ m' := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h heq)
      have hEq : truncLe h w = truncLe hle (trunc1 w) := by
        rw [← truncLe_succ_right hle w]
      rw [hEq, ih hle (trunc1 w), wBase_trunc1]

theorem truncLe_trans {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) (w : World k) :
    truncLe hij (truncLe hjk w) = truncLe (Nat.le_trans hij hjk) w := by
  induction k generalizing j with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi0
    rfl
  | succ k' ih =>
    by_cases hjeq : j = k' + 1
    · subst hjeq
      simp
    · have hjle : j ≤ k' := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hjk hjeq)
      have h1 : truncLe hjk w = truncLe hjle (trunc1 w) := by
        rw [← truncLe_succ_right hjle w]
      have h2 : truncLe (Nat.le_trans hij hjk) w = truncLe (Nat.le_trans hij hjle) (trunc1 w) := by
        rw [← truncLe_succ_right (Nat.le_trans hij hjle) w]
      rw [h1, h2, ih hij hjle (trunc1 w)]

def CellPredEq : (n : Nat) → CellPred n → CellPred n → Prop
  | 0, P, Q => ∀ (w : World 0) v1 v2, evalTop P w v1 v2 ↔ evalTop Q w v1 v2
  | n + 1, P, Q =>
    (∀ (w : World (n + 1)) v1 v2, evalTop P w v1 v2 ↔ evalTop Q w v1 v2) ∧
    CellPredEq n P.2 Q.2

theorem CellPredEq.refl : ∀ (n : Nat) (P : CellPred n), CellPredEq n P P
  | 0, _ => fun _ _ _ => Iff.rfl
  | n + 1, P => ⟨fun _ _ _ => Iff.rfl, CellPredEq.refl n P.2⟩

theorem CellPredEq.symm : ∀ {n : Nat} {P Q : CellPred n}, CellPredEq n P Q → CellPredEq n Q P
  | 0, _, _, h => fun w v1 v2 => (h w v1 v2).symm
  | _ + 1, _, _, h => ⟨fun w v1 v2 => (h.1 w v1 v2).symm, h.2.symm⟩

theorem CellPredEq.trans :
    ∀ {n : Nat} {P Q R : CellPred n}, CellPredEq n P Q → CellPredEq n Q R → CellPredEq n P R
  | 0, _, _, _, h1, h2 => fun w v1 v2 => (h1 w v1 v2).trans (h2 w v1 v2)
  | _ + 1, _, _, _, h1, h2 =>
    ⟨fun w v1 v2 => (h1.1 w v1 v2).trans (h2.1 w v1 v2), h1.2.trans h2.2⟩

theorem CellPredEq.evalTop_iff {n : Nat} {P Q : CellPred n}
    (h : CellPredEq n P Q) (w : World n) (v1 v2 : DynExpr) :
    evalTop P w v1 v2 ↔ evalTop Q w v1 v2 := by
  cases n with
  | zero => exact h w v1 v2
  | succ _ => exact h.1 w v1 v2

def WExt : (n : Nat) → World n → World n → Prop
  | 0, w, w' => BaseWExt (wBase w) (wBase w')
  | n + 1, w, w' =>
    BaseWExt (wBase w) (wBase w') ∧
    ∀ l1 l2 kind P, (l1, l2, kind, P) ∈ wCells w →
      ∃ P', (l1, l2, kind, P') ∈ wCells w' ∧ CellPredEq n P P'

theorem WExt.base {n : Nat} {w w' : World n} (h : WExt n w w') :
    BaseWExt (wBase w) (wBase w') := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem WExt.refl : ∀ (n : Nat) (w : World n), WExt n w w
  | 0, w => BaseWExt.refl (wBase w)
  | n + 1, w => ⟨BaseWExt.refl (wBase w), fun _ _ _ P h => ⟨P, h, CellPredEq.refl n P⟩⟩

theorem WExt.trans : ∀ {n : Nat} {w1 w2 w3 : World n},
    WExt n w1 w2 → WExt n w2 w3 → WExt n w1 w3
  | 0, _, _, _, h12, h23 => BaseWExt.trans h12 h23
  | _ + 1, _, _, _, h12, h23 => by
    refine ⟨BaseWExt.trans h12.1 h23.1, fun l1 l2 kind P1 hm1 => ?_⟩
    obtain ⟨P2, hm2, heq12⟩ := h12.2 l1 l2 kind P1 hm1
    obtain ⟨P3, hm3, heq23⟩ := h23.2 l1 l2 kind P2 hm2
    exact ⟨P3, hm3, heq12.trans heq23⟩

theorem trunc1_mono {n : Nat} {w w' : World (n + 1)} (h : WExt (n + 1) w w') :
    WExt n (trunc1 w) (trunc1 w') := by
  cases n with
  | zero => exact h.1
  | succ m =>
    refine ⟨h.1, fun l1 l2 kind Pm hm => ?_⟩
    dsimp only [trunc1, wCells] at hm ⊢
    rcases List.mem_map.mp hm with ⟨x, hmem, heq⟩
    rcases x with ⟨l1', l2', kind', P⟩
    dsimp only at heq
    obtain ⟨hl1, heq2⟩ := Prod.mk.inj heq
    obtain ⟨hl2, heq3⟩ := Prod.mk.inj heq2
    obtain ⟨hk, hP⟩ := Prod.mk.inj heq3
    subst hl1; subst hl2; subst hk; subst hP
    obtain ⟨P', hmem', hpeq⟩ := h.2 l1' l2' kind' P hmem
    exact ⟨P'.2, List.mem_map.mpr ⟨(l1', l2', kind', P'), hmem', rfl⟩, hpeq.2⟩

theorem truncLe_mono {k m : Nat} (hle : k ≤ m) {w w' : World m} (h : WExt m w w') :
    WExt k (truncLe hle w) (truncLe hle w') := by
  induction m generalizing k with
  | zero =>
    cases Nat.eq_zero_of_le_zero hle
    exact h
  | succ m' ih =>
    by_cases heq : k = m' + 1
    · subst heq
      simpa using h
    · have hk : k ≤ m' := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq)
      have h1 : truncLe hle w = truncLe hk (trunc1 w) := by rw [← truncLe_succ_right hk w]
      have h2 : truncLe hle w' = truncLe hk (trunc1 w') := by rw [← truncLe_succ_right hk w']
      rw [h1, h2]
      exact ih hk (trunc1_mono h)

def WExtKeepDefs (n : Nat) (w w' : World n) : Prop :=
  WExt n w w' ∧ (wBase w').defs1 = (wBase w).defs1 ∧ (wBase w').defs2 = (wBase w).defs2

theorem WExtKeepDefs.refl (n : Nat) (w : World n) : WExtKeepDefs n w w :=
  ⟨WExt.refl n w, rfl, rfl⟩

theorem WExtKeepDefs.trans {n : Nat} {w1 w2 w3 : World n}
    (h12 : WExtKeepDefs n w1 w2) (h23 : WExtKeepDefs n w2 w3) : WExtKeepDefs n w1 w3 :=
  ⟨WExt.trans h12.1 h23.1, h23.2.1.trans h12.2.1, h23.2.2.trans h12.2.2⟩

theorem trunc1_mono_keepDefs {n : Nat} {w w' : World (n + 1)} (h : WExtKeepDefs (n + 1) w w') :
    WExtKeepDefs n (trunc1 w) (trunc1 w') :=
  ⟨trunc1_mono h.1, by rw [wBase_trunc1, wBase_trunc1]; exact h.2.1,
   by rw [wBase_trunc1, wBase_trunc1]; exact h.2.2⟩

theorem truncLe_mono_keepDefs {k m : Nat} (hle : k ≤ m) {w w' : World m} (h : WExtKeepDefs m w w') :
    WExtKeepDefs k (truncLe hle w) (truncLe hle w') :=
  ⟨truncLe_mono hle h.1, by rw [wBase_truncLe, wBase_truncLe]; exact h.2.1,
   by rw [wBase_truncLe, wBase_truncLe]; exact h.2.2⟩

def CellPredWf : (n : Nat) → CellPred n → Prop
  | 0, P =>
    (∀ {w w' : World 0} {v1 v2}, WExt 0 w w' → evalTop P w v1 v2 → evalTop P w' v1 v2) ∧
    (∀ {w : World 0} {v1 v2}, evalTop P w v1 v2 → ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2)
  | n + 1, P =>
    (∀ {w w' : World (n + 1)} {v1 v2}, WExt (n + 1) w w' → evalTop P w v1 v2 → evalTop P w' v1 v2) ∧
    (∀ {w : World (n + 1)} {v1 v2}, evalTop P w v1 v2 → ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2) ∧
    (∀ {w : World (n + 1)} {v1 v2}, evalTop P w v1 v2 → evalTop P.2 (trunc1 w) v1 v2) ∧
    CellPredWf n P.2

theorem CellPredWf.evalTop_mono {n : Nat} {P : CellPred n} (hwf : CellPredWf n P)
    {w w' : World n} {v1 v2 : DynExpr} (hext : WExt n w w') (h : evalTop P w v1 v2) :
    evalTop P w' v1 v2 := by
  cases n with
  | zero => exact hwf.1 hext h
  | succ _ => exact hwf.1 hext h

theorem CellPredWf.evalTop_shape {n : Nat} {P : CellPred n} (hwf : CellPredWf n P)
    {w : World n} {v1 v2 : DynExpr} (h : evalTop P w v1 v2) :
    ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2 := by
  cases n with
  | zero => exact hwf.2 h
  | succ _ => exact hwf.2.1 h

structure SemTypeFam where
  rel : (k : Nat) → World k → DynExpr → DynExpr → Prop
  mono : ∀ {k : Nat} {w w' : World k} {v1 v2 : DynExpr},
    WExt k w w' → rel k w v1 v2 → rel k w' v1 v2
  anti : ∀ {k : Nat} {w : World (k + 1)} {v1 v2 : DynExpr},
    rel (k + 1) w v1 v2 → rel k (trunc1 w) v1 v2
  shape : ∀ {k : Nat} {w : World k} {v1 v2 : DynExpr},
    rel k w v1 v2 → ValShapeSim (wBase w).allocBij (wBase w).locBij v1 v2

theorem SemTypeFam.antiLe (R : SemTypeFam) {k m : Nat} (hle : k ≤ m)
    {w : World m} {v1 v2 : DynExpr} (h : R.rel m w v1 v2) :
    R.rel k (truncLe hle w) v1 v2 := by
  induction m generalizing k with
  | zero =>
    cases Nat.eq_zero_of_le_zero hle
    exact h
  | succ m' ih =>
    by_cases heq : k = m' + 1
    · subst heq
      simpa using h
    · have hk : k ≤ m' := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq)
      have hEq : truncLe hle w = truncLe hk (trunc1 w) := by rw [← truncLe_succ_right hk w]
      rw [hEq]
      exact ih hk (R.anti h)

def mkCellPred : (n : Nat) → SemTypeFam → CellPred n
  | 0, R => fun raw => R.rel 0 ⟨raw⟩
  | n + 1, R => (fun raw => R.rel (n + 1) ⟨raw⟩, mkCellPred n R)

@[simp] theorem evalTop_mkCellPred (n : Nat) (R : SemTypeFam) (w : World n) :
    evalTop (mkCellPred n R) w = R.rel n w := by
  cases n <;> cases w <;> rfl

theorem mkCellPred_wf : ∀ (n : Nat) (R : SemTypeFam), CellPredWf n (mkCellPred n R)
  | 0, R =>
    ⟨fun hext h => by rw [evalTop_mkCellPred] at h ⊢; exact R.mono hext h,
     fun h => by rw [evalTop_mkCellPred] at h; exact R.shape h⟩
  | n + 1, R =>
    ⟨fun hext h => by rw [evalTop_mkCellPred] at h ⊢; exact R.mono hext h,
     fun h => by rw [evalTop_mkCellPred] at h; exact R.shape h,
     fun {w _ _} h => by
       rw [evalTop_mkCellPred] at h
       change evalTop (mkCellPred n R) (trunc1 w) _ _
       rw [evalTop_mkCellPred]
       exact R.anti h,
     mkCellPred_wf n R⟩

def evalAt : {n : Nat} → CellPred n → (k : Nat) → k ≤ n → World k → DynExpr → DynExpr → Prop
  | 0, P, 0, _, wk => evalTop P wk
  | 0, _, k + 1, h, _ => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, P, k, h, wk =>
    if hEq : k = n + 1 then
      evalTop P (hEq ▸ wk)
    else
      evalAt P.2 k (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hEq)) wk

@[simp] theorem evalAt_top {n : Nat} (P : CellPred n) (h : n ≤ n) (w : World n) :
    evalAt P n h w = evalTop P w := by
  cases n with
  | zero => rfl
  | succ _ => simp [evalAt]

theorem evalAt_succ {n : Nat} (P : CellPred (n + 1)) {k : Nat} (hk : k ≤ n) (wk : World k) :
    evalAt P k (Nat.le_succ_of_le hk) wk = evalAt P.2 k hk wk := by
  dsimp only [evalAt]
  have hne : ¬ (k = n + 1) := by omega
  simp only [hne, ↓reduceDIte]

theorem evalAt_mkCellPred : ∀ (n : Nat) (R : SemTypeFam) (k : Nat) (hk : k ≤ n) (wk : World k),
    evalAt (mkCellPred n R) k hk wk = R.rel k wk
  | 0, R, 0, _, wk => evalTop_mkCellPred 0 R wk
  | 0, _, k + 1, hk, _ => False.elim (Nat.not_succ_le_zero k hk)
  | n + 1, R, k, hk, wk => by
    by_cases heq : k = n + 1
    · subst heq
      rw [evalAt_top, evalTop_mkCellPred]
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hk heq)
      have hEq : evalAt (mkCellPred (n + 1) R) k hk wk = evalAt (mkCellPred n R) k hk' wk :=
        evalAt_succ (mkCellPred (n + 1) R) hk' wk
      rw [hEq, evalAt_mkCellPred n R k hk' wk]

theorem CellPredEq.evalAt_iff :
    ∀ {n : Nat} {P Q : CellPred n} (_heq : CellPredEq n P Q)
      (k : Nat) (hk : k ≤ n) (wk : World k) (v1 v2 : DynExpr),
      evalAt P k hk wk v1 v2 ↔ evalAt Q k hk wk v1 v2
  | 0, _, _, heq, 0, _, wk, v1, v2 => heq wk v1 v2
  | 0, _, _, _, k + 1, hk, _, _, _ => False.elim (Nat.not_succ_le_zero k hk)
  | n + 1, P, Q, heq, k, hk, wk, v1, v2 => by
    by_cases hkeq : k = n + 1
    · subst hkeq
      rw [evalAt_top, evalAt_top]
      exact heq.1 wk v1 v2
    · have hk' : k ≤ n := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hk hkeq)
      have h1 : evalAt P k hk wk = evalAt P.2 k hk' wk := evalAt_succ P hk' wk
      have h2 : evalAt Q k hk wk = evalAt Q.2 k hk' wk := evalAt_succ Q hk' wk
      rw [h1, h2]
      exact heq.2.evalAt_iff k hk' wk v1 v2

def CellListWf (n : Nat) (b : BaseWorld) (cells : List (Nat × Nat × CellKind × CellPred n)) : Prop :=
  (∀ l1 l2 kind P, (l1, l2, kind, P) ∈ cells → b.locBij.Rel l1 l2 ∧ CellPredWf n P) ∧
  (∀ l1 l2 kind1 P1 kind2 P2,
    (l1, l2, kind1, P1) ∈ cells → (l1, l2, kind2, P2) ∈ cells →
    kind1 = kind2 ∧ CellPredEq n P1 P2)

def CellSatAt (n : Nat) (wPrev : World n) (σ1 σ2 : DynStore)
    (l1 l2 : Nat) (kind : CellKind) (P : CellPred n) : Prop :=
  match kind with
  | .refKind =>
    (σ1[l1]? = some (.refCell none) ∧ σ2[l2]? = some (.refCell none)) ∨
    (∃ v1 v2, σ1[l1]? = some (.refCell (some v1)) ∧ σ2[l2]? = some (.refCell (some v2)) ∧
      evalTop P wPrev v1 v2)
  | .arrKind =>
    ∃ vs1 vs2, σ1[l1]? = some (.arrCell vs1) ∧ σ2[l2]? = some (.arrCell vs2) ∧
      List.Forall₂ (evalTop P wPrev) vs1 vs2

def StoreSat : (n : Nat) → World n → DynStore → DynStore → Prop
  | 0, w, σ1, σ2 =>
    (wBase w).storeLen1 = σ1.length ∧
    (wBase w).storeLen2 = σ2.length ∧
    StoreShapeSim (wBase w).allocBij (wBase w).locBij σ1 σ2
  | n + 1, w, σ1, σ2 =>
    (wBase w).storeLen1 = σ1.length ∧
    (wBase w).storeLen2 = σ2.length ∧
    StoreShapeSim (wBase w).allocBij (wBase w).locBij σ1 σ2 ∧
    CellListWf n (wBase w) (wCells w) ∧
    ∀ l1 l2 kind P, (l1, l2, kind, P) ∈ wCells w → CellSatAt n (trunc1 w) σ1 σ2 l1 l2 kind P

theorem StoreSat.len1 {n : Nat} {w : World n} {σ1 σ2 : DynStore}
    (h : StoreSat n w σ1 σ2) : (wBase w).storeLen1 = σ1.length := by
  cases n with
  | zero => exact h.1
  | succ _ => exact h.1

theorem StoreSat.len2 {n : Nat} {w : World n} {σ1 σ2 : DynStore}
    (h : StoreSat n w σ1 σ2) : (wBase w).storeLen2 = σ2.length := by
  cases n with
  | zero => exact h.2.1
  | succ _ => exact h.2.1

theorem StoreSat.shape {n : Nat} {w : World n} {σ1 σ2 : DynStore}
    (h : StoreSat n w σ1 σ2) : StoreShapeSim (wBase w).allocBij (wBase w).locBij σ1 σ2 := by
  cases n with
  | zero => exact h.2.2
  | succ _ => exact h.2.2.1

def initWorldCanon (canonDefs : DynDefs) : (n : Nat) → World n
  | 0 => ⟨initBaseWorldCanon canonDefs⟩
  | _ + 1 => ⟨(initBaseWorldCanon canonDefs, [])⟩

@[simp] theorem wBase_initWorldCanon (canonDefs : DynDefs) (n : Nat) :
    wBase (initWorldCanon canonDefs n) = initBaseWorldCanon canonDefs := by
  cases n <;> rfl

theorem StoreSat.initCanon (canonDefs : DynDefs) (n : Nat) :
    StoreSat n (initWorldCanon canonDefs n) [] [] := by
  cases n with
  | zero =>
    exact ⟨rfl, rfl, PartialBij.empty_bounded 0 0, fun hl => by cases hl⟩
  | succ _ =>
    refine ⟨rfl, rfl, ⟨PartialBij.empty_bounded 0 0, fun hl => by cases hl⟩, ?_, ?_⟩
    · exact ⟨(fun _ _ _ _ hm => nomatch hm), (fun _ _ _ _ _ _ hm _ => nomatch hm)⟩
    · intro _ _ _ _ hm; exact nomatch hm

def initWorld : (n : Nat) → World n := initWorldCanon []

@[simp] theorem wBase_initWorld (n : Nat) : wBase (initWorld n) = initBaseWorld := by
  cases n <;> rfl

theorem StoreSat.init (n : Nat) : StoreSat n (initWorld n) [] [] :=
  StoreSat.initCanon [] n

theorem StoreSat.trunc1 {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    (h : StoreSat (n + 1) w σ1 σ2) : StoreSat n (StaticPyretVerify.trunc1 w) σ1 σ2 := by
  cases n with
  | zero =>
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  | succ m =>
    rcases h with ⟨hl1, hl2, hshape, hwf, hcells⟩
    refine ⟨hl1, hl2, hshape, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro l1 l2 kind Pm hm
        dsimp only [StaticPyretVerify.trunc1, wCells] at hm
        rcases List.mem_map.mp hm with ⟨x, hmem, heq⟩
        rcases x with ⟨l1', l2', kind', P⟩
        dsimp only at heq
        obtain ⟨hl1', heq2⟩ := Prod.mk.inj heq
        obtain ⟨hl2', heq3⟩ := Prod.mk.inj heq2
        obtain ⟨hk', hP'⟩ := Prod.mk.inj heq3
        subst hl1'; subst hl2'; subst hk'; subst hP'
        obtain ⟨hrel, hpwf⟩ := hwf.1 l1' l2' kind' P hmem
        exact ⟨hrel, hpwf.2.2.2⟩
      · intro l1 l2 k1 P1m k2 P2m hm1 hm2
        dsimp only [StaticPyretVerify.trunc1, wCells] at hm1 hm2
        rcases List.mem_map.mp hm1 with ⟨x, hq1, heq1⟩
        rcases List.mem_map.mp hm2 with ⟨y, hq2, heq2⟩
        rcases x with ⟨x1, y1, kc1, Q1⟩
        rcases y with ⟨x2, y2, kc2, Q2⟩
        dsimp only at heq1 heq2
        obtain ⟨hx1, heq1b⟩ := Prod.mk.inj heq1
        obtain ⟨hy1, heq1c⟩ := Prod.mk.inj heq1b
        obtain ⟨hkc1, hQ1⟩ := Prod.mk.inj heq1c
        obtain ⟨hx2, heq2b⟩ := Prod.mk.inj heq2
        obtain ⟨hy2, heq2c⟩ := Prod.mk.inj heq2b
        obtain ⟨hkc2, hQ2⟩ := Prod.mk.inj heq2c
        subst hx1; subst hy1; subst hkc1; subst hQ1
        subst hx2; subst hy2; subst hkc2; subst hQ2
        obtain ⟨hkeq, hpeq⟩ := hwf.2 x2 y2 kc1 Q1 kc2 Q2 hq1 hq2
        exact ⟨hkeq, hpeq.2⟩
    · intro l1 l2 kind Pm hm
      dsimp only [StaticPyretVerify.trunc1, wCells] at hm
      rcases List.mem_map.mp hm with ⟨x, hmem, heq⟩
      rcases x with ⟨l1', l2', kind', P⟩
      dsimp only at heq
      obtain ⟨hl1', heq2⟩ := Prod.mk.inj heq
      obtain ⟨hl2', heq3⟩ := Prod.mk.inj heq2
      obtain ⟨hk', hP'⟩ := Prod.mk.inj heq3
      subst hl1'; subst hl2'; subst hk'; subst hP'
      have hpwf := (hwf.1 l1' l2' kind' P hmem).2
      have hsat := hcells l1' l2' kind' P hmem
      cases kind' with
      | refKind =>
        rcases hsat with hnone | ⟨v1, v2, hs1, hs2, hv⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨v1, v2, hs1, hs2, hpwf.2.2.1 hv⟩
      | arrKind =>
        rcases hsat with ⟨vs1, vs2, hs1, hs2, hvs⟩
        exact ⟨vs1, vs2, hs1, hs2, forall2_imp (fun _ _ hv => hpwf.2.2.1 hv) hvs⟩

theorem StoreSat.truncLe {k m : Nat} (hle : k ≤ m) {w : World m} {σ1 σ2 : DynStore}
    (h : StoreSat m w σ1 σ2) : StoreSat k (StaticPyretVerify.truncLe hle w) σ1 σ2 := by
  induction m generalizing k with
  | zero =>
    cases Nat.eq_zero_of_le_zero hle
    exact h
  | succ m' ih =>
    by_cases heq : k = m' + 1
    · subst heq; simpa using h
    · have hk : k ≤ m' := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hle heq)
      have hEq : StaticPyretVerify.truncLe hle w = StaticPyretVerify.truncLe hk (StaticPyretVerify.trunc1 w) := by
        rw [← truncLe_succ_right hk w]
      rw [hEq]
      exact ih hk h.trunc1

def HasRefInv : (n : Nat) → World n → Nat → Nat → SemTypeFam → Prop
  | 0, w, l1, l2, _ => (wBase w).locBij.Rel l1 l2
  | n + 1, w, l1, l2, R =>
    (wBase w).locBij.Rel l1 l2 ∧
    ∃ P, (l1, l2, .refKind, P) ∈ wCells w ∧
      ∀ (k : Nat) (hk : k ≤ n) (wk : World k),
        (wBase w).defs1 <+: (wBase wk).defs1 →
        ∀ (v1 v2 : DynExpr),
          evalAt P k hk wk v1 v2 ↔ R.rel k wk v1 v2

def HasArrInv : (n : Nat) → World n → Nat → Nat → SemTypeFam → Prop
  | 0, w, l1, l2, _ => (wBase w).locBij.Rel l1 l2
  | n + 1, w, l1, l2, R =>
    (wBase w).locBij.Rel l1 l2 ∧
    ∃ P, (l1, l2, .arrKind, P) ∈ wCells w ∧
      ∀ (k : Nat) (hk : k ≤ n) (wk : World k),
        (wBase w).defs1 <+: (wBase wk).defs1 →
        ∀ (v1 v2 : DynExpr),
          evalAt P k hk wk v1 v2 ↔ R.rel k wk v1 v2

theorem HasRefInv.locRel {n : Nat} {w : World n} {l1 l2 : Nat} {R : SemTypeFam}
    (h : HasRefInv n w l1 l2 R) : (wBase w).locBij.Rel l1 l2 := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem HasArrInv.locRel {n : Nat} {w : World n} {l1 l2 : Nat} {R : SemTypeFam}
    (h : HasArrInv n w l1 l2 R) : (wBase w).locBij.Rel l1 l2 := by
  cases n with
  | zero => exact h
  | succ _ => exact h.1

theorem HasRefInv.mono {n : Nat} {w w' : World n} {l1 l2 : Nat} {R : SemTypeFam}
    (hext : WExt n w w') (h : HasRefInv n w l1 l2 R) : HasRefInv n w' l1 l2 R := by
  cases n with
  | zero => exact hext.locSub h
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    obtain ⟨P', hmem', hpeq⟩ := hext.2 l1 l2 .refKind P hmem
    refine ⟨hext.1.locSub hl, P', hmem', fun k hk wk hpre v1 v2 => ?_⟩
    exact (hpeq.symm.evalAt_iff k hk wk v1 v2).trans
      (hiff k hk wk (hext.1.defs1Pre.trans hpre) v1 v2)

theorem HasArrInv.mono {n : Nat} {w w' : World n} {l1 l2 : Nat} {R : SemTypeFam}
    (hext : WExt n w w') (h : HasArrInv n w l1 l2 R) : HasArrInv n w' l1 l2 R := by
  cases n with
  | zero => exact hext.locSub h
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    obtain ⟨P', hmem', hpeq⟩ := hext.2 l1 l2 .arrKind P hmem
    refine ⟨hext.1.locSub hl, P', hmem', fun k hk wk hpre v1 v2 => ?_⟩
    exact (hpeq.symm.evalAt_iff k hk wk v1 v2).trans
      (hiff k hk wk (hext.1.defs1Pre.trans hpre) v1 v2)

theorem HasRefInv.anti {n : Nat} {w : World (n + 1)} {l1 l2 : Nat} {R : SemTypeFam}
    (h : HasRefInv (n + 1) w l1 l2 R) : HasRefInv n (trunc1 w) l1 l2 R := by
  cases n with
  | zero => exact h.1
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    refine ⟨hl, P.2, List.mem_map.mpr ⟨(l1, l2, .refKind, P), hmem, rfl⟩, fun k hk wk hpre v1 v2 => ?_⟩
    rw [wBase_trunc1] at hpre
    rw [← evalAt_succ P hk wk]
    exact hiff k (Nat.le_succ_of_le hk) wk hpre v1 v2

theorem HasArrInv.anti {n : Nat} {w : World (n + 1)} {l1 l2 : Nat} {R : SemTypeFam}
    (h : HasArrInv (n + 1) w l1 l2 R) : HasArrInv n (trunc1 w) l1 l2 R := by
  cases n with
  | zero => exact h.1
  | succ _ =>
    rcases h with ⟨hl, P, hmem, hiff⟩
    refine ⟨hl, P.2, List.mem_map.mpr ⟨(l1, l2, .arrKind, P), hmem, rfl⟩, fun k hk wk hpre v1 v2 => ?_⟩
    rw [wBase_trunc1] at hpre
    rw [← evalAt_succ P hk wk]
    exact hiff k (Nat.le_succ_of_le hk) wk hpre v1 v2

theorem HasRefInv.deref {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    {l1 l2 : Nat} {R : SemTypeFam}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (href : HasRefInv (n + 1) w l1 l2 R) :
    (σ1[l1]? = some (.refCell none) ∧ σ2[l2]? = some (.refCell none)) ∨
    (∃ v1 v2, σ1[l1]? = some (.refCell (some v1)) ∧ σ2[l2]? = some (.refCell (some v2)) ∧
      R.rel n (trunc1 w) v1 v2) := by
  rcases href with ⟨_, P, hmem, hiff⟩
  have hcell := hsat.2.2.2.2 l1 l2 .refKind P hmem
  rcases hcell with hnone | ⟨v1, v2, hs1, hs2, htop⟩
  · exact Or.inl hnone
  · refine Or.inr ⟨v1, v2, hs1, hs2, ?_⟩
    have htop' : evalAt P n (Nat.le_refl n) (trunc1 w) v1 v2 := by
      rw [evalAt_top]; exact htop
    exact (hiff n (Nat.le_refl n) (trunc1 w) (by simp) v1 v2).mp htop'

theorem HasArrInv.getCell {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    {l1 l2 : Nat} {R : SemTypeFam}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (harr : HasArrInv (n + 1) w l1 l2 R) :
    ∃ vs1 vs2, σ1[l1]? = some (.arrCell vs1) ∧ σ2[l2]? = some (.arrCell vs2) ∧
      List.Forall₂ (R.rel n (trunc1 w)) vs1 vs2 := by
  rcases harr with ⟨_, P, hmem, hiff⟩
  obtain ⟨vs1, vs2, hs1, hs2, hvs⟩ := hsat.2.2.2.2 l1 l2 .arrKind P hmem
  refine ⟨vs1, vs2, hs1, hs2, forall2_imp (fun v1 v2 htop => ?_) hvs⟩
  have htop' : evalAt P n (Nat.le_refl n) (trunc1 w) v1 v2 := by
    rw [evalAt_top]; exact htop
  exact (hiff n (Nat.le_refl n) (trunc1 w) (by simp) v1 v2).mp htop'

def updateWorldBase : {n : Nat} → World n → BaseWorld → World n
  | 0, _, b' => ⟨b'⟩
  | _ + 1, w, b' => ⟨(b', w.raw.2)⟩

@[simp] theorem wBase_updateWorldBase {n : Nat} (w : World n) (b' : BaseWorld) :
    wBase (updateWorldBase w b') = b' := by
  cases n <;> rfl

theorem trunc1_updateWorldBase {n : Nat} (w : World (n + 1)) (b' : BaseWorld) :
    trunc1 (updateWorldBase w b') = updateWorldBase (trunc1 w) b' := by
  cases n <;> rfl

theorem WExt.of_updateWorldBase {n : Nat} (w : World n) {b' : BaseWorld}
    (hb : BaseWExt (wBase w) b') : WExt n w (updateWorldBase w b') := by
  cases n with
  | zero => exact hb
  | succ m =>
    exact ⟨hb, fun _ _ _ P hm => ⟨P, hm, CellPredEq.refl m P⟩⟩

theorem stepAllocPair {n : Nat} {w : World n} {σ1 σ2 : DynStore} {a1 a2 : Nat}
    (hsat : StoreSat n w σ1 σ2)
    (ha1 : (wBase w).alloc1 ≤ a1)
    (ha2 : (wBase w).alloc2 ≤ a2) :
    ∃ w' : World n,
      WExtKeepDefs n w w' ∧
      StoreSat n w' σ1 σ2 ∧
      (wBase w').alloc1 = a1 + 1 ∧
      (wBase w').alloc2 = a2 + 1 ∧
      (wBase w').allocBij.Rel a1 a2 := by
  let b := wBase w
  have hx : ¬ b.allocBij.Dom a1 := b.allocBij.not_dom_of_bounded b.hAllocBound ha1
  have hy : ¬ b.allocBij.Cod a2 := b.allocBij.not_cod_of_bounded b.hAllocBound ha2
  let abij' := b.allocBij.insert a1 a2 hx hy
  have hsub : b.allocBij.Sub abij' := b.allocBij.insert_sub a1 a2 hx hy
  let b' : BaseWorld := {
    alloc1 := a1 + 1
    alloc2 := a2 + 1
    storeLen1 := b.storeLen1
    storeLen2 := b.storeLen2
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := abij'
    locBij := b.locBij
    hZeroAlloc := hsub b.hZeroAlloc
    hAllocBound := b.allocBij.insert_bounded b.hAllocBound hx hy
      (Nat.le_succ_of_le ha1) (Nat.le_succ_of_le ha2)
      (Nat.lt_succ_self a1) (Nat.lt_succ_self a2)
    hLocBound := b.hLocBound
  }
  have hbext : BaseWExt b b' :=
    ⟨Nat.le_succ_of_le ha1, Nat.le_succ_of_le ha2, Nat.le_refl _, Nat.le_refl _,
     hsub, PartialBij.Sub.refl b.locBij, List.prefix_refl _, List.prefix_refl _, rfl⟩
  let w' := updateWorldBase w b'
  have hwext : WExt n w w' := WExt.of_updateWorldBase w hbext
  have hkeep : WExtKeepDefs n w w' :=
    ⟨hwext, by rw [wBase_updateWorldBase], by rw [wBase_updateWorldBase]⟩
  refine ⟨w', hkeep, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero =>
      exact ⟨hsat.1, hsat.2.1, hsat.2.2.mono_alloc hsub⟩
    | succ m =>
      rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
      refine ⟨hl1, hl2, hshape.mono_alloc hsub, hwf, ?_⟩
      intro l1 l2 kind P hm
      have hpwf := (hwf.1 l1 l2 kind P hm).2
      have hsatCell := hcells l1 l2 kind P hm
      have htrExt : WExt m (trunc1 w) (trunc1 w') := trunc1_mono hwext
      cases kind with
      | refKind =>
        rcases hsatCell with hnone | ⟨v1, v2, hs1, hs2, hv⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨v1, v2, hs1, hs2, hpwf.evalTop_mono htrExt hv⟩
      | arrKind =>
        rcases hsatCell with ⟨vs1, vs2, hs1, hs2, hvs⟩
        exact ⟨vs1, vs2, hs1, hs2, forall2_imp (fun _ _ hv => hpwf.evalTop_mono htrExt hv) hvs⟩
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]; exact b.allocBij.insert_rel_self a1 a2 hx hy

theorem stepSide1Private {n : Nat} {w : World n} {σ1 σ1' σ2 : DynStore} {a1' : Nat}
    (hsat : StoreSat n w σ1 σ2)
    (ha1 : (wBase w).alloc1 ≤ a1')
    (hpre : σ1 <+: σ1') :
    ∃ w' : World n,
      WExtKeepDefs n w w' ∧
      StoreSat n w' σ1' σ2 ∧
      (wBase w').alloc1 = a1' ∧
      (wBase w').alloc2 = (wBase w).alloc2 := by
  let b := wBase w
  have hlen1 : b.storeLen1 ≤ σ1'.length := by
    rw [hsat.len1]
    rcases hpre with ⟨_, rfl⟩
    simp
  let b' : BaseWorld := {
    alloc1 := a1'
    alloc2 := b.alloc2
    storeLen1 := σ1'.length
    storeLen2 := b.storeLen2
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := b.locBij
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := PartialBij.Bounded.mono b.hAllocBound ha1 (Nat.le_refl _)
    hLocBound := PartialBij.Bounded.mono b.hLocBound hlen1 (Nat.le_refl _)
  }
  have hbext : BaseWExt b b' :=
    ⟨ha1, Nat.le_refl _, hlen1, Nat.le_refl _,
     PartialBij.Sub.refl b.allocBij, PartialBij.Sub.refl b.locBij,
     List.prefix_refl _, List.prefix_refl _, rfl⟩
  let w' := updateWorldBase w b'
  have hwext : WExt n w w' := WExt.of_updateWorldBase w hbext
  have hkeep : WExtKeepDefs n w w' :=
    ⟨hwext, by rw [wBase_updateWorldBase], by rw [wBase_updateWorldBase]⟩
  refine ⟨w', hkeep, ?_, ?_, ?_⟩
  · cases n with
    | zero =>
      exact ⟨rfl, hsat.2.1, hsat.2.2.prefix_left hpre⟩
    | succ m =>
      rcases hsat with ⟨_, hl2, hshape, hwf, hcells⟩
      refine ⟨rfl, hl2, hshape.prefix_left hpre, hwf, ?_⟩
      intro l1 l2 kind P hm
      obtain ⟨hrel, hpwf⟩ := hwf.1 l1 l2 kind P hm
      have hlt1 : l1 < σ1.length := (hshape.1 hrel).1
      have hget1 : σ1'[l1]? = σ1[l1]? := by
        rcases hpre with ⟨_, rfl⟩
        exact List.getElem?_append_left hlt1
      have hsatCell := hcells l1 l2 kind P hm
      have htrExt : WExt m (trunc1 w) (trunc1 w') := trunc1_mono hwext
      cases kind with
      | refKind =>
        rcases hsatCell with ⟨hs1, hs2⟩ | ⟨v1, v2, hs1, hs2, hv⟩
        · exact Or.inl ⟨hget1.trans hs1, hs2⟩
        · exact Or.inr ⟨v1, v2, hget1.trans hs1, hs2, hpwf.evalTop_mono htrExt hv⟩
      | arrKind =>
        rcases hsatCell with ⟨vs1, vs2, hs1, hs2, hvs⟩
        exact ⟨vs1, vs2, hget1.trans hs1, hs2, forall2_imp (fun _ _ hv => hpwf.evalTop_mono htrExt hv) hvs⟩
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]

theorem stepAllocRefSome {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    (R : SemTypeFam) {v1 v2 : DynExpr}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (hv : R.rel n (trunc1 w) v1 v2) :
    ∃ w' : World n,
      WExtKeepDefs n (trunc1 w) w' ∧
      StoreSat n w' (σ1 ++ [.refCell (some v1)]) (σ2 ++ [.refCell (some v2)]) ∧
      (wBase w').alloc1 = (wBase w).alloc1 ∧
      (wBase w').alloc2 = (wBase w).alloc2 ∧
      HasRefInv n w' σ1.length σ2.length R := by
  let b := wBase w
  rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
  have hx : ¬ b.locBij.Dom σ1.length := b.locBij.not_dom_of_bounded hshape.1 (Nat.le_refl _)
  have hy : ¬ b.locBij.Cod σ2.length := b.locBij.not_cod_of_bounded hshape.1 (Nat.le_refl _)
  let lbij' := b.locBij.insert σ1.length σ2.length hx hy
  have hsub : b.locBij.Sub lbij' := b.locBij.insert_sub σ1.length σ2.length hx hy
  let b' : BaseWorld := {
    alloc1 := b.alloc1
    alloc2 := b.alloc2
    storeLen1 := σ1.length + 1
    storeLen2 := σ2.length + 1
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := lbij'
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := b.hAllocBound
    hLocBound := b.locBij.insert_bounded hshape.1 hx hy
      (Nat.le_succ _) (Nat.le_succ _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  }
  have hbext : BaseWExt b b' := by
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, PartialBij.Sub.refl b.allocBij, hsub,
      List.prefix_refl _, List.prefix_refl _, rfl⟩
    · rw [hl1]; exact Nat.le_succ _
    · rw [hl2]; exact Nat.le_succ _
  have hvShape : ValShapeSim b.allocBij lbij' v1 v2 := by
    have hs0 := R.shape hv
    rw [wBase_trunc1] at hs0
    exact hs0.mono (PartialBij.Sub.refl b.allocBij) hsub
  have hshape' : StoreShapeSim b.allocBij lbij'
      (σ1 ++ [.refCell (some v1)]) (σ2 ++ [.refCell (some v2)]) :=
    hshape.append_pair hx hy (.refSome hvShape)
  have hsl1 : σ1.length + 1 = (σ1 ++ [DynStoreCell.refCell (some v1)]).length := by simp
  have hsl2 : σ2.length + 1 = (σ2 ++ [DynStoreCell.refCell (some v2)]).length := by simp
  cases n with
  | zero =>
    refine ⟨⟨b'⟩, ⟨hbext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape'⟩, rfl, rfl,
      b.locBij.insert_rel_self _ _ hx hy⟩
  | succ m =>
    let newEntry : Nat × Nat × CellKind × CellPred m :=
      (σ1.length, σ2.length, .refKind, mkCellPred m R)
    let oldCells := wCells (trunc1 w)
    let w' : World (m + 1) := ⟨(b', newEntry :: oldCells)⟩
    have hwext : WExt (m + 1) (trunc1 w) w' :=
      ⟨hbext, fun _ _ _ P hm => ⟨P, List.mem_cons_of_mem _ hm, CellPredEq.refl m P⟩⟩
    have htrSat := StoreSat.trunc1 ⟨hl1, hl2, hshape, hwf, hcells⟩
    have hOldWf : CellListWf m b oldCells := htrSat.2.2.2.1
    have hNewWf : CellListWf m b' (newEntry :: oldCells) := by
      refine ⟨?_, ?_⟩
      · intro l1 l2 kind P hm
        rcases List.mem_cons.mp hm with heq | hold
        · simp only [newEntry, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred_wf m R⟩
        · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
          exact ⟨hsub hrel, hpwf⟩
      · intro l1 l2 k1 P1 k2 P2 hm1 hm2
        rcases List.mem_cons.mp hm1 with heq1 | hold1 <;> rcases List.mem_cons.mp hm2 with heq2 | hold2
        · simp only [newEntry, Prod.mk.injEq] at heq1 heq2
          rcases heq1 with ⟨_, _, rfl, rfl⟩
          rcases heq2 with ⟨_, _, rfl, rfl⟩
          exact ⟨rfl, CellPredEq.refl m _⟩
        · simp only [newEntry, Prod.mk.injEq] at heq1
          rcases heq1 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k2 P2 hold2).1⟩)
        · simp only [newEntry, Prod.mk.injEq] at heq2
          rcases heq2 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k1 P1 hold1).1⟩)
        · exact hOldWf.2 l1 l2 k1 P1 k2 P2 hold1 hold2
    refine ⟨w', ⟨hwext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape', hNewWf, ?_⟩, rfl, rfl, ?_⟩
    · intro l1 l2 kind P hm
      have htrExt : WExt m (trunc1 (trunc1 w)) (trunc1 w') := trunc1_mono hwext
      rcases List.mem_cons.mp hm with heq | hold
      · simp only [newEntry, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        refine Or.inr ⟨v1, v2, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · rw [evalTop_mkCellPred]
          exact R.mono htrExt (R.anti hv)
      · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
        have hlt1 : l1 < σ1.length := (hshape.1 hrel).1
        have hlt2 : l2 < σ2.length := (hshape.1 hrel).2
        have hcell := htrSat.2.2.2.2 l1 l2 kind P hold
        cases kind with
        | refKind =>
          rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
          · exact Or.inl ⟨(List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2⟩
          · exact Or.inr ⟨u1, u2, (List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2, hpwf.evalTop_mono htrExt hu⟩
        | arrKind =>
          rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
          exact ⟨us1, us2, (List.getElem?_append_left hlt1).trans hs1,
            (List.getElem?_append_left hlt2).trans hs2,
            forall2_imp (fun _ _ hu => hpwf.evalTop_mono htrExt hu) hus⟩
    · refine ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred m R, List.mem_cons_self, ?_⟩
      intro k hk wk _ u1 u2
      rw [evalAt_mkCellPred]

theorem stepAllocRefNone {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    (R : SemTypeFam)
    (hsat : StoreSat (n + 1) w σ1 σ2) :
    ∃ w' : World n,
      WExtKeepDefs n (trunc1 w) w' ∧
      StoreSat n w' (σ1 ++ [.refCell none]) (σ2 ++ [.refCell none]) ∧
      (wBase w').alloc1 = (wBase w).alloc1 ∧
      (wBase w').alloc2 = (wBase w).alloc2 ∧
      HasRefInv n w' σ1.length σ2.length R := by
  let b := wBase w
  rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
  have hx : ¬ b.locBij.Dom σ1.length := b.locBij.not_dom_of_bounded hshape.1 (Nat.le_refl _)
  have hy : ¬ b.locBij.Cod σ2.length := b.locBij.not_cod_of_bounded hshape.1 (Nat.le_refl _)
  let lbij' := b.locBij.insert σ1.length σ2.length hx hy
  have hsub : b.locBij.Sub lbij' := b.locBij.insert_sub σ1.length σ2.length hx hy
  let b' : BaseWorld := {
    alloc1 := b.alloc1
    alloc2 := b.alloc2
    storeLen1 := σ1.length + 1
    storeLen2 := σ2.length + 1
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := lbij'
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := b.hAllocBound
    hLocBound := b.locBij.insert_bounded hshape.1 hx hy
      (Nat.le_succ _) (Nat.le_succ _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  }
  have hbext : BaseWExt b b' := by
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, PartialBij.Sub.refl b.allocBij, hsub,
      List.prefix_refl _, List.prefix_refl _, rfl⟩
    · rw [hl1]; exact Nat.le_succ _
    · rw [hl2]; exact Nat.le_succ _
  have hshape' : StoreShapeSim b.allocBij lbij'
      (σ1 ++ [.refCell none]) (σ2 ++ [.refCell none]) :=
    hshape.append_pair hx hy .refNone
  have hsl1 : σ1.length + 1 = (σ1 ++ [DynStoreCell.refCell none]).length := by simp
  have hsl2 : σ2.length + 1 = (σ2 ++ [DynStoreCell.refCell none]).length := by simp
  cases n with
  | zero =>
    refine ⟨⟨b'⟩, ⟨hbext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape'⟩, rfl, rfl,
      b.locBij.insert_rel_self _ _ hx hy⟩
  | succ m =>
    let newEntry : Nat × Nat × CellKind × CellPred m :=
      (σ1.length, σ2.length, .refKind, mkCellPred m R)
    let oldCells := wCells (trunc1 w)
    let w' : World (m + 1) := ⟨(b', newEntry :: oldCells)⟩
    have hwext : WExt (m + 1) (trunc1 w) w' :=
      ⟨hbext, fun _ _ _ P hm => ⟨P, List.mem_cons_of_mem _ hm, CellPredEq.refl m P⟩⟩
    have htrSat := StoreSat.trunc1 ⟨hl1, hl2, hshape, hwf, hcells⟩
    have hOldWf : CellListWf m b oldCells := htrSat.2.2.2.1
    have hNewWf : CellListWf m b' (newEntry :: oldCells) := by
      refine ⟨?_, ?_⟩
      · intro l1 l2 kind P hm
        rcases List.mem_cons.mp hm with heq | hold
        · simp only [newEntry, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred_wf m R⟩
        · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
          exact ⟨hsub hrel, hpwf⟩
      · intro l1 l2 k1 P1 k2 P2 hm1 hm2
        rcases List.mem_cons.mp hm1 with heq1 | hold1 <;> rcases List.mem_cons.mp hm2 with heq2 | hold2
        · simp only [newEntry, Prod.mk.injEq] at heq1 heq2
          rcases heq1 with ⟨_, _, rfl, rfl⟩
          rcases heq2 with ⟨_, _, rfl, rfl⟩
          exact ⟨rfl, CellPredEq.refl m _⟩
        · simp only [newEntry, Prod.mk.injEq] at heq1
          rcases heq1 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k2 P2 hold2).1⟩)
        · simp only [newEntry, Prod.mk.injEq] at heq2
          rcases heq2 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k1 P1 hold1).1⟩)
        · exact hOldWf.2 l1 l2 k1 P1 k2 P2 hold1 hold2
    refine ⟨w', ⟨hwext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape', hNewWf, ?_⟩, rfl, rfl, ?_⟩
    · intro l1 l2 kind P hm
      have htrExt : WExt m (trunc1 (trunc1 w)) (trunc1 w') := trunc1_mono hwext
      rcases List.mem_cons.mp hm with heq | hold
      · simp only [newEntry, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        refine Or.inl ⟨?_, ?_⟩
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
        have hlt1 : l1 < σ1.length := (hshape.1 hrel).1
        have hlt2 : l2 < σ2.length := (hshape.1 hrel).2
        have hcell := htrSat.2.2.2.2 l1 l2 kind P hold
        cases kind with
        | refKind =>
          rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
          · exact Or.inl ⟨(List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2⟩
          · exact Or.inr ⟨u1, u2, (List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2, hpwf.evalTop_mono htrExt hu⟩
        | arrKind =>
          rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
          exact ⟨us1, us2, (List.getElem?_append_left hlt1).trans hs1,
            (List.getElem?_append_left hlt2).trans hs2,
            forall2_imp (fun _ _ hu => hpwf.evalTop_mono htrExt hu) hus⟩
    · refine ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred m R, List.mem_cons_self, ?_⟩
      intro k hk wk _ u1 u2
      rw [evalAt_mkCellPred]

theorem stepAllocArr {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    (R : SemTypeFam) {vs1 vs2 : List DynExpr}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (hvs : List.Forall₂ (R.rel n (trunc1 w)) vs1 vs2) :
    ∃ w' : World n,
      WExtKeepDefs n (trunc1 w) w' ∧
      StoreSat n w' (σ1 ++ [.arrCell vs1]) (σ2 ++ [.arrCell vs2]) ∧
      (wBase w').alloc1 = (wBase w).alloc1 ∧
      (wBase w').alloc2 = (wBase w).alloc2 ∧
      HasArrInv n w' σ1.length σ2.length R := by
  let b := wBase w
  rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
  have hx : ¬ b.locBij.Dom σ1.length := b.locBij.not_dom_of_bounded hshape.1 (Nat.le_refl _)
  have hy : ¬ b.locBij.Cod σ2.length := b.locBij.not_cod_of_bounded hshape.1 (Nat.le_refl _)
  let lbij' := b.locBij.insert σ1.length σ2.length hx hy
  have hsub : b.locBij.Sub lbij' := b.locBij.insert_sub σ1.length σ2.length hx hy
  let b' : BaseWorld := {
    alloc1 := b.alloc1
    alloc2 := b.alloc2
    storeLen1 := σ1.length + 1
    storeLen2 := σ2.length + 1
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := lbij'
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := b.hAllocBound
    hLocBound := b.locBij.insert_bounded hshape.1 hx hy
      (Nat.le_succ _) (Nat.le_succ _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  }
  have hbext : BaseWExt b b' := by
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, PartialBij.Sub.refl b.allocBij, hsub,
      List.prefix_refl _, List.prefix_refl _, rfl⟩
    · rw [hl1]; exact Nat.le_succ _
    · rw [hl2]; exact Nat.le_succ _
  have hvsShape : ValShapeSimList b.allocBij lbij' vs1 vs2 :=
    valShapeSimList_iff_forall2.mpr
      (forall2_imp (fun _ _ hv => by
        have hs0 := R.shape hv
        rw [wBase_trunc1] at hs0
        exact hs0.mono (PartialBij.Sub.refl b.allocBij) hsub) hvs)
  have hshape' : StoreShapeSim b.allocBij lbij'
      (σ1 ++ [.arrCell vs1]) (σ2 ++ [.arrCell vs2]) :=
    hshape.append_pair hx hy (.arr hvsShape)
  have hsl1 : σ1.length + 1 = (σ1 ++ [DynStoreCell.arrCell vs1]).length := by simp
  have hsl2 : σ2.length + 1 = (σ2 ++ [DynStoreCell.arrCell vs2]).length := by simp
  cases n with
  | zero =>
    refine ⟨⟨b'⟩, ⟨hbext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape'⟩, rfl, rfl,
      b.locBij.insert_rel_self _ _ hx hy⟩
  | succ m =>
    let newEntry : Nat × Nat × CellKind × CellPred m :=
      (σ1.length, σ2.length, .arrKind, mkCellPred m R)
    let oldCells := wCells (trunc1 w)
    let w' : World (m + 1) := ⟨(b', newEntry :: oldCells)⟩
    have hwext : WExt (m + 1) (trunc1 w) w' :=
      ⟨hbext, fun _ _ _ P hm => ⟨P, List.mem_cons_of_mem _ hm, CellPredEq.refl m P⟩⟩
    have htrSat := StoreSat.trunc1 ⟨hl1, hl2, hshape, hwf, hcells⟩
    have hOldWf : CellListWf m b oldCells := htrSat.2.2.2.1
    have hNewWf : CellListWf m b' (newEntry :: oldCells) := by
      refine ⟨?_, ?_⟩
      · intro l1 l2 kind P hm
        rcases List.mem_cons.mp hm with heq | hold
        · simp only [newEntry, Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred_wf m R⟩
        · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
          exact ⟨hsub hrel, hpwf⟩
      · intro l1 l2 k1 P1 k2 P2 hm1 hm2
        rcases List.mem_cons.mp hm1 with heq1 | hold1 <;> rcases List.mem_cons.mp hm2 with heq2 | hold2
        · simp only [newEntry, Prod.mk.injEq] at heq1 heq2
          rcases heq1 with ⟨_, _, rfl, rfl⟩
          rcases heq2 with ⟨_, _, rfl, rfl⟩
          exact ⟨rfl, CellPredEq.refl m _⟩
        · simp only [newEntry, Prod.mk.injEq] at heq1
          rcases heq1 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k2 P2 hold2).1⟩)
        · simp only [newEntry, Prod.mk.injEq] at heq2
          rcases heq2 with ⟨rfl, rfl, _, _⟩
          exact False.elim (hx ⟨σ2.length, (hOldWf.1 _ _ k1 P1 hold1).1⟩)
        · exact hOldWf.2 l1 l2 k1 P1 k2 P2 hold1 hold2
    refine ⟨w', ⟨hwext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape', hNewWf, ?_⟩, rfl, rfl, ?_⟩
    · intro l1 l2 kind P hm
      have htrExt : WExt m (trunc1 (trunc1 w)) (trunc1 w') := trunc1_mono hwext
      rcases List.mem_cons.mp hm with heq | hold
      · simp only [newEntry, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨vs1, vs2, ?_, ?_, ?_⟩
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
        · rw [evalTop_mkCellPred]
          exact forall2_imp (fun _ _ hv => R.mono htrExt (R.anti hv)) hvs
      · obtain ⟨hrel, hpwf⟩ := hOldWf.1 l1 l2 kind P hold
        have hlt1 : l1 < σ1.length := (hshape.1 hrel).1
        have hlt2 : l2 < σ2.length := (hshape.1 hrel).2
        have hcell := htrSat.2.2.2.2 l1 l2 kind P hold
        cases kind with
        | refKind =>
          rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
          · exact Or.inl ⟨(List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2⟩
          · exact Or.inr ⟨u1, u2, (List.getElem?_append_left hlt1).trans hs1,
              (List.getElem?_append_left hlt2).trans hs2, hpwf.evalTop_mono htrExt hu⟩
        | arrKind =>
          rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
          exact ⟨us1, us2, (List.getElem?_append_left hlt1).trans hs1,
            (List.getElem?_append_left hlt2).trans hs2,
            forall2_imp (fun _ _ hu => hpwf.evalTop_mono htrExt hu) hus⟩
    · refine ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred m R, List.mem_cons_self, ?_⟩
      intro k hk wk _ u1 u2
      rw [evalAt_mkCellPred]

theorem stepSetRef {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    {l1 l2 : Nat} {R : SemTypeFam} {v1 v2 : DynExpr}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (href : HasRefInv (n + 1) w l1 l2 R)
    (hv : R.rel n (trunc1 w) v1 v2) :
    StoreSat n (trunc1 w) (σ1.set l1 (.refCell (some v1))) (σ2.set l2 (.refCell (some v2))) := by
  have htr := hsat.trunc1
  let b := wBase w
  have hlrel : b.locBij.Rel l1 l2 := href.locRel
  have hvShape : ValShapeSim b.allocBij b.locBij v1 v2 := by
    have hs0 := R.shape hv
    rwa [wBase_trunc1] at hs0
  have hshape' : StoreShapeSim b.allocBij b.locBij
      (σ1.set l1 (.refCell (some v1))) (σ2.set l2 (.refCell (some v2))) :=
    hsat.shape.set_pair hlrel (.refSome hvShape)
  cases n with
  | zero =>
    refine ⟨?_, ?_, hshape'⟩
    · rw [List.length_set]; exact htr.1
    · rw [List.length_set]; exact htr.2.1
  | succ m =>
    rcases htr with ⟨hl1, hl2, _, hwfTr, hcellsTr⟩
    refine ⟨by rw [List.length_set]; exact hl1, by rw [List.length_set]; exact hl2, hshape', hwfTr, ?_⟩
    intro x1 x2 kind Pm hm
    have hxrel := (hwfTr.1 x1 x2 kind Pm hm).1
    by_cases heq1 : l1 = x1
    · have heq2 : l2 = x2 := (b.locBij.eq_iff hlrel hxrel).mp heq1
      subst heq1; subst heq2
      rcases href.anti with ⟨_, P0, hm0, hiff0⟩
      obtain ⟨hkeq, hpeq⟩ := hwfTr.2 l1 l2 .refKind P0 kind Pm hm0 hm
      subst hkeq
      have hlt1 : l1 < σ1.length := (hsat.shape.1 hlrel).1
      have hlt2 : l2 < σ2.length := (hsat.shape.1 hlrel).2
      refine Or.inr ⟨v1, v2, List.getElem?_set_self hlt1, List.getElem?_set_self hlt2, ?_⟩
      refine (hpeq.evalTop_iff _ _ _).mp ?_
      rw [← evalAt_top P0 (Nat.le_refl m)]
      exact (hiff0 m (Nat.le_refl m) (trunc1 (trunc1 w)) (by simp) v1 v2).mpr (R.anti hv)
    · have heq2 : l2 ≠ x2 := fun h2 => heq1 ((b.locBij.eq_iff hlrel hxrel).mpr h2)
      have hcell := hcellsTr x1 x2 kind Pm hm
      cases kind with
      | refKind =>
        rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
        · exact Or.inl ⟨(List.getElem?_set_ne heq1).trans hs1, (List.getElem?_set_ne heq2).trans hs2⟩
        · exact Or.inr ⟨u1, u2, (List.getElem?_set_ne heq1).trans hs1,
            (List.getElem?_set_ne heq2).trans hs2, hu⟩
      | arrKind =>
        rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
        exact ⟨us1, us2, (List.getElem?_set_ne heq1).trans hs1,
          (List.getElem?_set_ne heq2).trans hs2, hus⟩

theorem stepSetArr {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    {l1 l2 : Nat} {R : SemTypeFam} {vs1 vs2 : List DynExpr}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (harr : HasArrInv (n + 1) w l1 l2 R)
    (hvs : List.Forall₂ (R.rel n (trunc1 w)) vs1 vs2) :
    StoreSat n (trunc1 w) (σ1.set l1 (.arrCell vs1)) (σ2.set l2 (.arrCell vs2)) := by
  have htr := hsat.trunc1
  let b := wBase w
  have hlrel : b.locBij.Rel l1 l2 := harr.locRel
  have hvsShape : ValShapeSimList b.allocBij b.locBij vs1 vs2 :=
    valShapeSimList_iff_forall2.mpr
      (forall2_imp (fun _ _ hv => by
        have hs0 := R.shape hv
        rwa [wBase_trunc1] at hs0) hvs)
  have hshape' : StoreShapeSim b.allocBij b.locBij
      (σ1.set l1 (.arrCell vs1)) (σ2.set l2 (.arrCell vs2)) :=
    hsat.shape.set_pair hlrel (.arr hvsShape)
  cases n with
  | zero =>
    refine ⟨?_, ?_, hshape'⟩
    · rw [List.length_set]; exact htr.1
    · rw [List.length_set]; exact htr.2.1
  | succ m =>
    rcases htr with ⟨hl1, hl2, _, hwfTr, hcellsTr⟩
    refine ⟨by rw [List.length_set]; exact hl1, by rw [List.length_set]; exact hl2, hshape', hwfTr, ?_⟩
    intro x1 x2 kind Pm hm
    have hxrel := (hwfTr.1 x1 x2 kind Pm hm).1
    by_cases heq1 : l1 = x1
    · have heq2 : l2 = x2 := (b.locBij.eq_iff hlrel hxrel).mp heq1
      subst heq1; subst heq2
      rcases harr.anti with ⟨_, P0, hm0, hiff0⟩
      obtain ⟨hkeq, hpeq⟩ := hwfTr.2 l1 l2 .arrKind P0 kind Pm hm0 hm
      subst hkeq
      have hlt1 : l1 < σ1.length := (hsat.shape.1 hlrel).1
      have hlt2 : l2 < σ2.length := (hsat.shape.1 hlrel).2
      refine ⟨vs1, vs2, List.getElem?_set_self hlt1, List.getElem?_set_self hlt2, ?_⟩
      refine forall2_imp (fun u1 u2 hu => ?_) hvs
      refine (hpeq.evalTop_iff _ _ _).mp ?_
      rw [← evalAt_top P0 (Nat.le_refl m)]
      exact (hiff0 m (Nat.le_refl m) (trunc1 (trunc1 w)) (by simp) u1 u2).mpr (R.anti hu)
    · have heq2 : l2 ≠ x2 := fun h2 => heq1 ((b.locBij.eq_iff hlrel hxrel).mpr h2)
      have hcell := hcellsTr x1 x2 kind Pm hm
      cases kind with
      | refKind =>
        rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
        · exact Or.inl ⟨(List.getElem?_set_ne heq1).trans hs1, (List.getElem?_set_ne heq2).trans hs2⟩
        · exact Or.inr ⟨u1, u2, (List.getElem?_set_ne heq1).trans hs1,
            (List.getElem?_set_ne heq2).trans hs2, hu⟩
      | arrKind =>
        rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
        exact ⟨us1, us2, (List.getElem?_set_ne heq1).trans hs1,
          (List.getElem?_set_ne heq2).trans hs2, hus⟩

theorem stepAllocArrKeep {n : Nat} {w : World (n + 1)} {σ1 σ2 : DynStore}
    (R : SemTypeFam) {vs1 vs2 : List DynExpr}
    (hsat : StoreSat (n + 1) w σ1 σ2)
    (hvs : List.Forall₂ (R.rel n (trunc1 w)) vs1 vs2) :
    ∃ w' : World (n + 1),
      WExtKeepDefs (n + 1) w w' ∧
      StoreSat (n + 1) w' (σ1 ++ [.arrCell vs1]) (σ2 ++ [.arrCell vs2]) ∧
      (wBase w').alloc1 = (wBase w).alloc1 ∧
      (wBase w').alloc2 = (wBase w).alloc2 ∧
      HasArrInv (n + 1) w' σ1.length σ2.length R := by
  let b := wBase w
  rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
  have hx : ¬ b.locBij.Dom σ1.length := b.locBij.not_dom_of_bounded hshape.1 (Nat.le_refl _)
  have hy : ¬ b.locBij.Cod σ2.length := b.locBij.not_cod_of_bounded hshape.1 (Nat.le_refl _)
  let lbij' := b.locBij.insert σ1.length σ2.length hx hy
  have hsub : b.locBij.Sub lbij' := b.locBij.insert_sub σ1.length σ2.length hx hy
  let b' : BaseWorld := {
    alloc1 := b.alloc1
    alloc2 := b.alloc2
    storeLen1 := σ1.length + 1
    storeLen2 := σ2.length + 1
    defs1 := b.defs1
    defs2 := b.defs2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := lbij'
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := b.hAllocBound
    hLocBound := b.locBij.insert_bounded hshape.1 hx hy
      (Nat.le_succ _) (Nat.le_succ _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
  }
  have hbext : BaseWExt b b' := by
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, ?_, PartialBij.Sub.refl b.allocBij, hsub,
      List.prefix_refl _, List.prefix_refl _, rfl⟩
    · rw [hl1]; exact Nat.le_succ _
    · rw [hl2]; exact Nat.le_succ _
  have hvsShape : ValShapeSimList b.allocBij lbij' vs1 vs2 :=
    valShapeSimList_iff_forall2.mpr
      (forall2_imp (fun _ _ hv => by
        have hs0 := R.shape hv
        rw [wBase_trunc1] at hs0
        exact hs0.mono (PartialBij.Sub.refl b.allocBij) hsub) hvs)
  have hshape' : StoreShapeSim b.allocBij lbij'
      (σ1 ++ [.arrCell vs1]) (σ2 ++ [.arrCell vs2]) :=
    hshape.append_pair hx hy (.arr hvsShape)
  have hsl1 : σ1.length + 1 = (σ1 ++ [DynStoreCell.arrCell vs1]).length := by simp
  have hsl2 : σ2.length + 1 = (σ2 ++ [DynStoreCell.arrCell vs2]).length := by simp
  let newEntry : Nat × Nat × CellKind × CellPred n :=
    (σ1.length, σ2.length, .arrKind, mkCellPred n R)
  let oldCells := wCells w
  let w' : World (n + 1) := ⟨(b', newEntry :: oldCells)⟩
  have hwext : WExt (n + 1) w w' :=
    ⟨hbext, fun _ _ _ P hm => ⟨P, List.mem_cons_of_mem _ hm, CellPredEq.refl n P⟩⟩
  have hNewWf : CellListWf n b' (newEntry :: oldCells) := by
    refine ⟨?_, ?_⟩
    · intro l1 l2 kind P hm
      rcases List.mem_cons.mp hm with heq | hold
      · simp only [newEntry, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred_wf n R⟩
      · obtain ⟨hrel, hpwf⟩ := hwf.1 l1 l2 kind P hold
        exact ⟨hsub hrel, hpwf⟩
    · intro l1 l2 k1 P1 k2 P2 hm1 hm2
      rcases List.mem_cons.mp hm1 with heq1 | hold1 <;> rcases List.mem_cons.mp hm2 with heq2 | hold2
      · simp only [newEntry, Prod.mk.injEq] at heq1 heq2
        rcases heq1 with ⟨_, _, rfl, rfl⟩
        rcases heq2 with ⟨_, _, rfl, rfl⟩
        exact ⟨rfl, CellPredEq.refl n _⟩
      · simp only [newEntry, Prod.mk.injEq] at heq1
        rcases heq1 with ⟨rfl, rfl, _, _⟩
        exact False.elim (hx ⟨σ2.length, (hwf.1 _ _ k2 P2 hold2).1⟩)
      · simp only [newEntry, Prod.mk.injEq] at heq2
        rcases heq2 with ⟨rfl, rfl, _, _⟩
        exact False.elim (hx ⟨σ2.length, (hwf.1 _ _ k1 P1 hold1).1⟩)
      · exact hwf.2 l1 l2 k1 P1 k2 P2 hold1 hold2
  refine ⟨w', ⟨hwext, rfl, rfl⟩, ⟨hsl1, hsl2, hshape', hNewWf, ?_⟩, rfl, rfl, ?_⟩
  · intro l1 l2 kind P hm
    have htrExt : WExt n (trunc1 w) (trunc1 w') := trunc1_mono hwext
    rcases List.mem_cons.mp hm with heq | hold
    · simp only [newEntry, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨vs1, vs2, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      · rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      · rw [evalTop_mkCellPred]
        exact forall2_imp (fun _ _ hv => R.mono htrExt hv) hvs
    · obtain ⟨hrel, hpwf⟩ := hwf.1 l1 l2 kind P hold
      have hlt1 : l1 < σ1.length := (hshape.1 hrel).1
      have hlt2 : l2 < σ2.length := (hshape.1 hrel).2
      have hcell := hcells l1 l2 kind P hold
      cases kind with
      | refKind =>
        rcases hcell with ⟨hs1, hs2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
        · exact Or.inl ⟨(List.getElem?_append_left hlt1).trans hs1,
            (List.getElem?_append_left hlt2).trans hs2⟩
        · exact Or.inr ⟨u1, u2, (List.getElem?_append_left hlt1).trans hs1,
            (List.getElem?_append_left hlt2).trans hs2, hpwf.evalTop_mono htrExt hu⟩
      | arrKind =>
        rcases hcell with ⟨us1, us2, hs1, hs2, hus⟩
        exact ⟨us1, us2, (List.getElem?_append_left hlt1).trans hs1,
          (List.getElem?_append_left hlt2).trans hs2,
          forall2_imp (fun _ _ hu => hpwf.evalTop_mono htrExt hu) hus⟩
  · refine ⟨b.locBij.insert_rel_self _ _ hx hy, mkCellPred n R, List.mem_cons_self, ?_⟩
    intro k hk wk _ u1 u2
    rw [evalAt_mkCellPred]

theorem stepExtendDefs {n : Nat} {w : World n} {σ1 σ2 : DynStore}
    (extra1 extra2 : DynDefs)
    (hsat : StoreSat n w σ1 σ2) :
    ∃ w' : World n,
      WExt n w w' ∧
      StoreSat n w' σ1 σ2 ∧
      (wBase w').alloc1 = (wBase w).alloc1 ∧
      (wBase w').alloc2 = (wBase w).alloc2 ∧
      (wBase w').defs1 = (wBase w).defs1 ++ extra1 ∧
      (wBase w').defs2 = (wBase w).defs2 ++ extra2 := by
  let b := wBase w
  let b' : BaseWorld := {
    alloc1 := b.alloc1
    alloc2 := b.alloc2
    storeLen1 := b.storeLen1
    storeLen2 := b.storeLen2
    defs1 := b.defs1 ++ extra1
    defs2 := b.defs2 ++ extra2
    canonDefs := b.canonDefs
    allocBij := b.allocBij
    locBij := b.locBij
    hZeroAlloc := b.hZeroAlloc
    hAllocBound := b.hAllocBound
    hLocBound := b.hLocBound
  }
  have hbext : BaseWExt b b' :=
    ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
     PartialBij.Sub.refl b.allocBij, PartialBij.Sub.refl b.locBij,
     ⟨extra1, rfl⟩, ⟨extra2, rfl⟩, rfl⟩
  let w' := updateWorldBase w b'
  have hwext : WExt n w w' := WExt.of_updateWorldBase w hbext
  refine ⟨w', hwext, ?_, ?_, ?_, ?_, ?_⟩
  · cases n with
    | zero => exact hsat
    | succ m =>
      rcases hsat with ⟨hl1, hl2, hshape, hwf, hcells⟩
      refine ⟨hl1, hl2, hshape, hwf, ?_⟩
      intro l1 l2 kind P hm
      have hpwf := (hwf.1 l1 l2 kind P hm).2
      have hsatCell := hcells l1 l2 kind P hm
      have htrExt : WExt m (trunc1 w) (trunc1 w') := trunc1_mono hwext
      cases kind with
      | refKind =>
        rcases hsatCell with hnone | ⟨v1, v2, hs1, hs2, hv⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨v1, v2, hs1, hs2, hpwf.evalTop_mono htrExt hv⟩
      | arrKind =>
        rcases hsatCell with ⟨vs1, vs2, hs1, hs2, hvs⟩
        exact ⟨vs1, vs2, hs1, hs2, forall2_imp (fun _ _ hv => hpwf.evalTop_mono htrExt hv) hvs⟩
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]
  · rw [wBase_updateWorldBase]

end StaticPyretVerify
