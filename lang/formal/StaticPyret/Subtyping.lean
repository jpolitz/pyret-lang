import StaticPyret.Types

inductive List.Forall₂ {α : Type u} {β : Type v} (R : α → β → Prop) : List α → List β → Prop where
  | nil : List.Forall₂ R [] []
  | cons {a b as_ bs} : R a b → List.Forall₂ R as_ bs → List.Forall₂ R (a :: as_) (b :: bs)

theorem List.Forall₂.length_eq {α : Type u} {β : Type v} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

namespace StaticPyret

inductive Sub : Ty → Ty → Prop where
  | sub_refl : Sub t t
  | sub_bot : Sub .bot t
  | sub_top : Sub t .top
  | sub_arrow : List.Forall₂ (fun a b => Sub b a) ps1 ps2 → Sub r1 r2 → Sub (.arrow ps1 r1) (.arrow ps2 r2)
  | sub_union_l : Sub t u1 → Sub t (.union u1 u2)
  | sub_union_r : Sub t u2 → Sub t (.union u1 u2)
  | sub_union_elim : Sub t1 u → Sub t2 u → Sub (.union t1 t2) u

mutual
def subCheck : Ty → Ty → Bool
  | .bot, _ => true
  | .union t1 t2, u => subCheck t1 u && subCheck t2 u
  | _, .top => true
  | t, .union u1 u2 => subCheck t u1 || subCheck t u2
  | .num, .num => true
  | .str, .str => true
  | .bool, .bool => true
  | .nothing, .nothing => true
  | .arrow ps1 r1, .arrow ps2 r2 => subCheckList ps2 ps1 && subCheck r1 r2
  | _, _ => false
termination_by t u => sizeOf t + sizeOf u

def subCheckList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => subCheck a b && subCheckList as_ bs
  | _, _ => false
termination_by xs ys => sizeOf xs + sizeOf ys
end

theorem subCheck_top : ∀ t : Ty, subCheck t .top = true
  | .bot => by simp [subCheck]
  | .num => by simp [subCheck]
  | .str => by simp [subCheck]
  | .bool => by simp [subCheck]
  | .nothing => by simp [subCheck]
  | .top => by simp [subCheck]
  | .arrow _ _ => by simp [subCheck]
  | .union t1 t2 => by
    simp [subCheck, subCheck_top t1, subCheck_top t2]

theorem subCheck_union_r1 {t u1 u2 : Ty} (h : subCheck t u1 = true) :
    subCheck t (.union u1 u2) = true := by
  cases t with
  | bot => simp [subCheck]
  | union t1 t2 =>
    simp [subCheck] at h ⊢
    exact ⟨subCheck_union_r1 h.1, subCheck_union_r1 h.2⟩
  | num | str | bool | nothing | top | arrow _ _ =>
    simp [subCheck, h]

theorem subCheck_union_r2 {t u1 u2 : Ty} (h : subCheck t u2 = true) :
    subCheck t (.union u1 u2) = true := by
  cases t with
  | bot => simp [subCheck]
  | union t1 t2 =>
    simp [subCheck] at h ⊢
    exact ⟨subCheck_union_r2 h.1, subCheck_union_r2 h.2⟩
  | num | str | bool | nothing | top | arrow _ _ =>
    simp [subCheck, h]

private theorem subCheck_refl_aux :
    ∀ n : Nat,
      (∀ t : Ty, sizeOf t ≤ n → subCheck t t = true) ∧
      (∀ ps : List Ty, sizeOf ps ≤ n → subCheckList ps ps = true)
  | 0 =>
    ⟨fun t hsz => by cases t <;> simp +arith at hsz,
     fun ps hsz => by
       cases ps with
       | nil => simp [subCheckList]
       | cons _ _ => simp +arith at hsz⟩
  | n + 1 => by
    obtain ⟨ihTy, ihList⟩ := subCheck_refl_aux n
    refine ⟨?_, ?_⟩
    · intro t hsz
      cases t with
      | bot | num | str | bool | nothing | top => simp [subCheck]
      | arrow ps r =>
        have hps : sizeOf ps ≤ n := by simp +arith at hsz; omega
        have hr : sizeOf r ≤ n := by simp +arith at hsz; omega
        simp [subCheck, ihList ps hps, ihTy r hr]
      | union t1 t2 =>
        have h1 : sizeOf t1 ≤ n := by simp +arith at hsz; omega
        have h2 : sizeOf t2 ≤ n := by simp +arith at hsz; omega
        simp [subCheck, subCheck_union_r1 (ihTy t1 h1), subCheck_union_r2 (ihTy t2 h2)]
    · intro ps hsz
      cases ps with
      | nil => simp [subCheckList]
      | cons p rest =>
        have hp : sizeOf p ≤ n := by simp +arith at hsz; omega
        have hrest : sizeOf rest ≤ n := by simp +arith at hsz; omega
        simp [subCheckList, ihTy p hp, ihList rest hrest]

theorem subCheck_refl (t : Ty) : subCheck t t = true :=
  (subCheck_refl_aux (sizeOf t)).1 t (Nat.le_refl _)

private theorem subCheck_sound_aux :
    ∀ n : Nat,
      (∀ t u : Ty, sizeOf t + sizeOf u ≤ n → subCheck t u = true → Sub t u) ∧
      (∀ xs ys : List Ty, sizeOf xs + sizeOf ys ≤ n →
        subCheckList ys xs = true → List.Forall₂ (fun a b => Sub b a) xs ys)
  | 0 =>
    ⟨fun t _ hsz _ => by cases t <;> simp +arith at hsz,
     fun xs ys hsz h => by
       cases xs with
       | nil =>
         cases ys with
         | nil => exact .nil
         | cons _ _ => simp [subCheckList] at h
       | cons _ _ => simp +arith at hsz⟩
  | n + 1 => by
    obtain ⟨ihTy, ihList⟩ := subCheck_sound_aux n
    refine ⟨?_, ?_⟩
    · intro t u hsz h
      cases t with
      | bot => exact .sub_bot
      | union t1 t2 =>
        simp [subCheck] at h
        have h1 : sizeOf t1 + sizeOf u ≤ n := by simp +arith at hsz; omega
        have h2 : sizeOf t2 + sizeOf u ≤ n := by simp +arith at hsz; omega
        exact .sub_union_elim (ihTy t1 u h1 h.1) (ihTy t2 u h2 h.2)
      | num =>
        cases u with
        | top => exact .sub_top
        | num => exact .sub_refl
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf Ty.num + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy .num u1 hs h1)
          | inr h2 =>
            have hs : sizeOf Ty.num + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy .num u2 hs h2)
        | _ => simp [subCheck] at h
      | str =>
        cases u with
        | top => exact .sub_top
        | str => exact .sub_refl
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf Ty.str + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy .str u1 hs h1)
          | inr h2 =>
            have hs : sizeOf Ty.str + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy .str u2 hs h2)
        | _ => simp [subCheck] at h
      | bool =>
        cases u with
        | top => exact .sub_top
        | bool => exact .sub_refl
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf Ty.bool + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy .bool u1 hs h1)
          | inr h2 =>
            have hs : sizeOf Ty.bool + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy .bool u2 hs h2)
        | _ => simp [subCheck] at h
      | nothing =>
        cases u with
        | top => exact .sub_top
        | nothing => exact .sub_refl
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf Ty.nothing + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy .nothing u1 hs h1)
          | inr h2 =>
            have hs : sizeOf Ty.nothing + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy .nothing u2 hs h2)
        | _ => simp [subCheck] at h
      | top =>
        cases u with
        | top => exact .sub_top
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf Ty.top + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy .top u1 hs h1)
          | inr h2 =>
            have hs : sizeOf Ty.top + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy .top u2 hs h2)
        | _ => simp [subCheck] at h
      | arrow ps1 r1 =>
        cases u with
        | top => exact .sub_top
        | union u1 u2 =>
          simp [subCheck] at h
          cases h with
          | inl h1 =>
            have hs : sizeOf (Ty.arrow ps1 r1) + sizeOf u1 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_l (ihTy (.arrow ps1 r1) u1 hs h1)
          | inr h2 =>
            have hs : sizeOf (Ty.arrow ps1 r1) + sizeOf u2 ≤ n := by simp +arith at hsz ⊢; omega
            exact .sub_union_r (ihTy (.arrow ps1 r1) u2 hs h2)
        | arrow ps2 r2 =>
          simp [subCheck] at h
          have hps : sizeOf ps1 + sizeOf ps2 ≤ n := by simp +arith at hsz; omega
          have hr : sizeOf r1 + sizeOf r2 ≤ n := by simp +arith at hsz; omega
          exact .sub_arrow (ihList ps1 ps2 hps h.1) (ihTy r1 r2 hr h.2)
        | _ => simp [subCheck] at h
    · intro xs ys hsz h
      cases xs with
      | nil =>
        cases ys with
        | nil => exact .nil
        | cons _ _ => simp [subCheckList] at h
      | cons x restX =>
        cases ys with
        | nil => simp [subCheckList] at h
        | cons y restY =>
          simp [subCheckList] at h
          have hxy : sizeOf y + sizeOf x ≤ n := by simp +arith at hsz; omega
          have hrest : sizeOf restX + sizeOf restY ≤ n := by simp +arith at hsz; omega
          exact .cons (ihTy y x hxy h.1) (ihList restX restY hrest h.2)

theorem subCheck_sound {t u : Ty} (h : subCheck t u = true) : Sub t u :=
  (subCheck_sound_aux (sizeOf t + sizeOf u)).1 t u (Nat.le_refl _) h

theorem subCheckList_sound {xs ys : List Ty} (h : subCheckList ys xs = true) :
    List.Forall₂ (fun a b => Sub b a) xs ys :=
  (subCheck_sound_aux (sizeOf xs + sizeOf ys)).2 xs ys (Nat.le_refl _) h

theorem subCheck_complete {t u : Ty} (h : Sub t u) : subCheck t u = true :=
  @Sub.rec
    (motive_1 := fun t u _ => subCheck t u = true)
    (motive_2 := fun xs ys _ => subCheckList ys xs = true)
    (fun {t} => subCheck_refl t)
    (by simp [subCheck])
    (fun {t} => subCheck_top t)
    (fun _ _ ihps ihr => by simp [subCheck, ihps, ihr])
    (fun _ ih => subCheck_union_r1 ih)
    (fun _ ih => subCheck_union_r2 ih)
    (fun _ _ ih1 ih2 => by simp [subCheck, ih1, ih2])
    (by simp [subCheckList])
    (fun _ _ ihab ihrest => by simp [subCheckList, ihab, ihrest])
    t u h

private def isNonBotNonUnion : Ty → Bool
  | .bot => false
  | .union _ _ => false
  | _ => true

private theorem subCheck_not_bot {t : Ty} (hg : isNonBotNonUnion t = true) (h : subCheck t .bot = true) : False := by
  cases t <;> simp [isNonBotNonUnion, subCheck] at hg h

private theorem subCheck_union_inv_r {t u1 u2 : Ty}
    (hg : isNonBotNonUnion t = true) (h : subCheck t (.union u1 u2) = true) :
    subCheck t u1 = true ∨ subCheck t u2 = true := by
  cases t <;> simp [isNonBotNonUnion, subCheck] at hg h <;> exact h

private theorem subCheck_trans_aux :
    ∀ n : Nat,
      (∀ t1 t2 t3 : Ty, sizeOf t1 + sizeOf t2 + sizeOf t3 ≤ n →
        subCheck t1 t2 = true → subCheck t2 t3 = true → subCheck t1 t3 = true) ∧
      (∀ l1 l2 l3 : List Ty, sizeOf l1 + sizeOf l2 + sizeOf l3 ≤ n →
        subCheckList l1 l2 = true → subCheckList l2 l3 = true → subCheckList l1 l3 = true)
  | 0 =>
    ⟨fun t1 _ _ hsz _ _ => by cases t1 <;> simp +arith at hsz,
     fun l1 l2 l3 hsz _ _ => by
       cases l1 with
       | nil =>
         cases l2 with
         | nil =>
           cases l3 with
           | nil => simp [subCheckList]
           | cons _ _ => simp +arith at hsz
         | cons _ _ => simp +arith at hsz
       | cons _ _ => simp +arith at hsz⟩
  | n + 1 => by
    obtain ⟨ihTy, ihList⟩ := subCheck_trans_aux n
    refine ⟨?_, ?_⟩
    · intro t1 t2 t3 hsz h12 h23
      cases hnb1 : isNonBotNonUnion t1 with
      | false =>
        cases t1 with
        | bot => simp [subCheck]
        | union a b =>
          simp [subCheck] at h12 ⊢
          have ha : sizeOf a + sizeOf t2 + sizeOf t3 ≤ n := by simp +arith at hsz; omega
          have hb : sizeOf b + sizeOf t2 + sizeOf t3 ≤ n := by simp +arith at hsz; omega
          exact ⟨ihTy a t2 t3 ha h12.1 h23, ihTy b t2 t3 hb h12.2 h23⟩
        | _ => simp [isNonBotNonUnion] at hnb1
      | true =>
        cases hnb2 : isNonBotNonUnion t2 with
        | false =>
          cases t2 with
          | bot => exact False.elim (subCheck_not_bot hnb1 h12)
          | union m1 m2 =>
            simp [subCheck] at h23
            cases subCheck_union_inv_r hnb1 h12 with
            | inl hm1 =>
              have hsz1 : sizeOf t1 + sizeOf m1 + sizeOf t3 ≤ n := by simp +arith at hsz; omega
              exact ihTy t1 m1 t3 hsz1 hm1 h23.1
            | inr hm2 =>
              have hsz2 : sizeOf t1 + sizeOf m2 + sizeOf t3 ≤ n := by simp +arith at hsz; omega
              exact ihTy t1 m2 t3 hsz2 hm2 h23.2
          | _ => simp [isNonBotNonUnion] at hnb2
        | true =>
          cases t3 with
          | top => exact subCheck_top t1
          | union u1 u2 =>
            cases subCheck_union_inv_r hnb2 h23 with
            | inl hu1 =>
              have hsz1 : sizeOf t1 + sizeOf t2 + sizeOf u1 ≤ n := by simp +arith at hsz; omega
              exact subCheck_union_r1 (ihTy t1 t2 u1 hsz1 h12 hu1)
            | inr hu2 =>
              have hsz2 : sizeOf t1 + sizeOf t2 + sizeOf u2 ≤ n := by simp +arith at hsz; omega
              exact subCheck_union_r2 (ihTy t1 t2 u2 hsz2 h12 hu2)
          | bot => exact False.elim (subCheck_not_bot hnb2 h23)
          | num | str | bool | nothing =>
            cases t2 <;> simp [isNonBotNonUnion, subCheck] at hnb2 h23 <;> subst_vars <;> exact h12
          | arrow ps3 r3 =>
            cases t2 with
            | arrow ps2 r2 =>
              cases t1 with
              | arrow ps1 r1 =>
                simp [subCheck] at h12 h23 ⊢
                have hps : sizeOf ps3 + sizeOf ps2 + sizeOf ps1 ≤ n := by simp +arith at hsz; omega
                have hr : sizeOf r1 + sizeOf r2 + sizeOf r3 ≤ n := by simp +arith at hsz; omega
                exact ⟨ihList ps3 ps2 ps1 hps h23.1 h12.1, ihTy r1 r2 r3 hr h12.2 h23.2⟩
              | _ => simp [isNonBotNonUnion, subCheck] at hnb1 h12
            | _ => simp [isNonBotNonUnion, subCheck] at hnb2 h23
    · intro l1 l2 l3 hsz h12 h23
      cases l1 with
      | nil =>
        cases l2 with
        | nil =>
          cases l3 with
          | nil => simp [subCheckList]
          | cons _ _ => simp [subCheckList] at h23
        | cons _ _ => simp [subCheckList] at h12
      | cons x1 xs1 =>
        cases l2 with
        | nil => simp [subCheckList] at h12
        | cons x2 xs2 =>
          cases l3 with
          | nil => simp [subCheckList] at h23
          | cons x3 xs3 =>
            simp [subCheckList] at h12 h23 ⊢
            have hx : sizeOf x1 + sizeOf x2 + sizeOf x3 ≤ n := by simp +arith at hsz; omega
            have hxs : sizeOf xs1 + sizeOf xs2 + sizeOf xs3 ≤ n := by simp +arith at hsz; omega
            exact ⟨ihTy x1 x2 x3 hx h12.1 h23.1, ihList xs1 xs2 xs3 hxs h12.2 h23.2⟩

theorem subCheck_trans {t1 t2 t3 : Ty}
    (h12 : subCheck t1 t2 = true) (h23 : subCheck t2 t3 = true) :
    subCheck t1 t3 = true :=
  (subCheck_trans_aux (sizeOf t1 + sizeOf t2 + sizeOf t3)).1 t1 t2 t3 (Nat.le_refl _) h12 h23

theorem sub_trans {t1 t2 t3 : Ty} (h12 : Sub t1 t2) (h23 : Sub t2 t3) : Sub t1 t3 :=
  subCheck_sound (subCheck_trans (subCheck_complete h12) (subCheck_complete h23))

theorem sub_arrow_inv {ps1 ps2 : List Ty} {r1 r2 : Ty}
    (h : Sub (.arrow ps1 r1) (.arrow ps2 r2)) :
    List.Forall₂ (fun a b => Sub b a) ps1 ps2 ∧ Sub r1 r2 ∧ ps1.length = ps2.length := by
  have hc := subCheck_complete h
  simp [subCheck] at hc
  have hps := subCheckList_sound hc.1
  exact ⟨hps, subCheck_sound hc.2, hps.length_eq⟩

end StaticPyret
