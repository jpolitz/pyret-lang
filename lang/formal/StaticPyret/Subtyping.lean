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

instance : LawfulBEq Variance where
  eq_of_beq {a b} h := by cases a <;> cases b <;> cases h <;> rfl
  rfl {a} := by cases a <;> rfl

theorem colKey_beq_refl : ∀ (k : ColKey), (k == k) = true
  | .lit s => ReflBEq.rfl (a := s)
  | .kvar i => ReflBEq.rfl (a := i)

theorem colKey_eq_of_beq : ∀ {a b : ColKey}, (a == b) = true → a = b
  | .lit s1, .lit s2, h => congrArg ColKey.lit (LawfulBEq.eq_of_beq (α := PString) h)
  | .kvar i1, .kvar i2, h => congrArg ColKey.kvar (LawfulBEq.eq_of_beq (α := Nat) h)
  | .lit _, .kvar _, h => by cases h
  | .kvar _, .lit _, h => by cases h

instance : LawfulBEq ColKey where
  eq_of_beq := colKey_eq_of_beq
  rfl {a} := colKey_beq_refl a

def lookupField : List (PString × Ty) → PString → Option Ty
  | [], _ => none
  | (k', t) :: rest, k => if k' == k then some t else lookupField rest k

def lookupColKey : List (ColKey × Ty) → ColKey → Option Ty
  | [], _ => none
  | (k', t) :: rest, k => if k' == k then some t else lookupColKey rest k

theorem lookupField_mem : ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
    lookupField fs k = some t → (k, t) ∈ fs
  | [], _, _, h => by simp [lookupField] at h
  | (k', _) :: rest, k, _, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupField_mem h)

theorem lookupColKey_mem : ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
    lookupColKey es k = some t → (k, t) ∈ es
  | [], _, _, h => by simp [lookupColKey] at h
  | (k', _) :: rest, k, _, h => by
    simp only [lookupColKey] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookupColKey_mem h)

theorem lookupColKey_some_of_mem : ∀ {es : List (ColKey × Ty)} {p : ColKey × Ty},
    p ∈ es → ∃ t, lookupColKey es p.1 = some t
  | [], _, h => by cases h
  | (k', t') :: _, (k, _), h => by
    simp only [lookupColKey]
    by_cases heq : (k' == k) = true
    · exact ⟨t', by simp [heq]⟩
    · simp only [heq]
      cases List.mem_cons.mp h with
      | inl hh => cases hh; simp at heq
      | inr hr => exact lookupColKey_some_of_mem hr

theorem isSome_lookupColKey_of_mem {es : List (ColKey × Ty)} {p : ColKey × Ty}
    (hp : p ∈ es) : (lookupColKey es p.1).isSome = true := by
  obtain ⟨_, ht⟩ := lookupColKey_some_of_mem hp
  simp [ht]

theorem lookupColKey_map_lit : ∀ (fs : List (PString × Ty)) (s : PString),
    lookupColKey (fs.map (fun (k, t) => (ColKey.lit k, t))) (.lit s) = lookupField fs s
  | [], _ => rfl
  | (k', t) :: rest, s => by
    simp only [List.map_cons, lookupColKey, lookupField]
    have hbeq : (ColKey.lit k' == ColKey.lit s) = (k' == s) := rfl
    rw [hbeq]
    split
    · rfl
    · exact lookupColKey_map_lit rest s

theorem lookupColKey_map_lit_kvar : ∀ (fs : List (PString × Ty)) (i : Nat),
    lookupColKey (fs.map (fun (k, t) => (ColKey.lit k, t))) (.kvar i) = none
  | [], _ => rfl
  | (_, _) :: rest, i => lookupColKey_map_lit_kvar rest i

def noSurfaceMeth : Ty → Bool
  | .meth _ _ => false
  | .forall_ b | .forallKey _ b | .forallRow _ b => noSurfaceMeth b
  | .refine _ _ _ u => noSurfaceMeth u
  | .union a b => noSurfaceMeth a && noSurfaceMeth b
  | _ => true

def nonMethFieldTy : Ty → Bool
  | .top | .tvar _ | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _ => false
  | .mu b => nonMethFieldTy b
  | .refine _ _ _ u => nonMethFieldTy u
  | .union a b => nonMethFieldTy a && nonMethFieldTy b
  | _ => true

def isCallableMethFnTy : Ty → Bool
  | .arrow _ _ => true
  | .forall_ b | .forallKey _ b | .forallRow _ b => isCallableMethFnTy b
  | _ => false

theorem isCallableMethFnTy_noSurfaceMeth : ∀ {t : Ty}, isCallableMethFnTy t = true → noSurfaceMeth t = true
  | .arrow _ _, _ => rfl
  | .forall_ b, h => isCallableMethFnTy_noSurfaceMeth (t := b) h
  | .forallKey _ b, h => isCallableMethFnTy_noSurfaceMeth (t := b) h
  | .forallRow _ b, h => isCallableMethFnTy_noSurfaceMeth (t := b) h
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .meth _ _, h | .mu _, h | .tuple _, h | .record _, h
  | .openRec _, h | .table _, h | .row _, h | .ref _, h | .rawArray _, h
  | .data _ _, h | .refine _ _ _ _, h | .union _ _, h => by simp [isCallableMethFnTy] at h

def noMuOrTvarOnUnionSpine : Ty → Bool
  | .mu _ | .tvar _ => false
  | .union a b => noMuOrTvarOnUnionSpine a && noMuOrTvarOnUnionSpine b
  | _ => true

def validMethSelfTy : Ty → Bool
  | .mu _ => true
  | t => noMuOrTvarOnUnionSpine t

theorem nonMethFieldTy_noSurfaceMeth : ∀ {t : Ty}, nonMethFieldTy t = true → noSurfaceMeth t = true
  | .top, h | .tvar _, h | .arrow _ _, h | .meth _ _, h
  | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h => by simp [nonMethFieldTy] at h
  | .refine _ _ _ u, h => nonMethFieldTy_noSurfaceMeth (t := u) h
  | .union a b, h => by
    simp [nonMethFieldTy] at h
    simp [noSurfaceMeth, nonMethFieldTy_noSurfaceMeth h.1, nonMethFieldTy_noSurfaceMeth h.2]
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .bot, _ | .mu _, _
  | .tuple _, _ | .record _, _ | .openRec _, _ | .table _, _ | .row _, _ | .ref _, _ | .rawArray _, _ | .data _ _, _ => rfl

def noSurfaceMethList : List Ty → Bool
  | [] => true
  | t :: ts => noSurfaceMeth t && noSurfaceMethList ts

def noSurfaceMethFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => noSurfaceMeth t && noSurfaceMethFields fs

def noSurfaceMethKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => noSurfaceMeth t && noSurfaceMethKeyFields fs

def allNonMethFields : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => nonMethFieldTy t && allNonMethFields fs

def allNonMethKeyFields : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => nonMethFieldTy t && allNonMethKeyFields fs

theorem allNonMethFields_noSurfaceMeth : ∀ {fs : List (PString × Ty)},
    allNonMethFields fs = true → noSurfaceMethFields fs = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [allNonMethFields] at h
    simp [noSurfaceMethFields, nonMethFieldTy_noSurfaceMeth h.1, allNonMethFields_noSurfaceMeth h.2]

theorem allNonMethKeyFields_noSurfaceMeth : ∀ {es : List (ColKey × Ty)},
    allNonMethKeyFields es = true → noSurfaceMethKeyFields es = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [allNonMethKeyFields] at h
    simp [noSurfaceMethKeyFields, nonMethFieldTy_noSurfaceMeth h.1, allNonMethKeyFields_noSurfaceMeth h.2]

theorem nonMethFieldTy_of_lookupColKey : ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
    allNonMethKeyFields es = true → lookupColKey es k = some t → nonMethFieldTy t = true
  | [], _, _, _, hlk => by simp [lookupColKey] at hlk
  | (_, _) :: _, _, _, hnm, hlk => by
    simp [allNonMethKeyFields] at hnm
    simp only [lookupColKey] at hlk
    split at hlk
    · cases hlk; exact hnm.1
    · exact nonMethFieldTy_of_lookupColKey hnm.2 hlk

theorem nonMethFieldTy_of_lookupField : ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
    allNonMethFields fs = true → lookupField fs k = some t → nonMethFieldTy t = true
  | [], _, _, _, hlk => by simp [lookupField] at hlk
  | (_, _) :: _, _, _, hnm, hlk => by
    simp [allNonMethFields] at hnm
    simp only [lookupField] at hlk
    split at hlk
    · cases hlk; exact hnm.1
    · exact nonMethFieldTy_of_lookupField hnm.2 hlk

theorem noSurfaceMethKeyFields_map_lit : ∀ (fs : List (PString × Ty)),
    noSurfaceMethKeyFields (fs.map (fun (k, t) => (ColKey.lit k, t))) = noSurfaceMethFields fs
  | [] => rfl
  | (_, t) :: rest => congrArg (noSurfaceMeth t && ·) (noSurfaceMethKeyFields_map_lit rest)

theorem noSurfaceMeth_of_lookupColKey : ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
    noSurfaceMethKeyFields es = true → lookupColKey es k = some t → noSurfaceMeth t = true
  | [], _, _, _, hlk => by simp [lookupColKey] at hlk
  | (_, _) :: _, _, _, hnm, hlk => by
    simp [noSurfaceMethKeyFields] at hnm
    simp only [lookupColKey] at hlk
    split at hlk
    · cases hlk; exact hnm.1
    · exact noSurfaceMeth_of_lookupColKey hnm.2 hlk

theorem noSurfaceMeth_of_mem_keyFields : ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
    noSurfaceMethKeyFields es = true → (k, t) ∈ es → noSurfaceMeth t = true
  | [], _, _, _, hm => by cases hm
  | (_, _) :: _, _, _, hnm, hm => by
    simp [noSurfaceMethKeyFields] at hnm
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact hnm.1
    | inr h => exact noSurfaceMeth_of_mem_keyFields hnm.2 h

theorem noSurfaceMeth_of_lookupField : ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
    noSurfaceMethFields fs = true → lookupField fs k = some t → noSurfaceMeth t = true
  | [], _, _, _, hlk => by simp [lookupField] at hlk
  | (_, _) :: _, _, _, hnm, hlk => by
    simp [noSurfaceMethFields] at hnm
    simp only [lookupField] at hlk
    split at hlk
    · cases hlk; exact hnm.1
    · exact noSurfaceMeth_of_lookupField hnm.2 hlk

def isRVarTail : RowTail → Bool
  | .rvar _ => true
  | _ => false

def WfColKey (kvars : Nat) : ColKey → Bool
  | .lit _ => true
  | .kvar i => i < kvars

def KeyApart (ΓK : List (List ColKey)) : ColKey → ColKey → Bool
  | .lit s1, .lit s2 => s1 != s2
  | .kvar i, k2 =>
    ((ΓK[i]?.map (·.contains k2)).getD false) ||
    (match k2 with
     | .kvar j => (ΓK[j]?.map (·.contains (.kvar i))).getD false
     | _ => false)
  | k1, .kvar j => (ΓK[j]?.map (·.contains k1)).getD false

theorem keyApart_symm (ΓK : List (List ColKey)) : ∀ (k1 k2 : ColKey),
    KeyApart ΓK k1 k2 = KeyApart ΓK k2 k1
  | .lit s1, .lit s2 => by
    simp only [KeyApart, bne]
    by_cases h : (s1 == s2) = true
    · have heq : s1 = s2 := LawfulBEq.eq_of_beq h
      subst heq; rfl
    · have h2 : (s2 == s1) = false := by
        cases h2' : (s2 == s1)
        · rfl
        · have heq : s2 = s1 := LawfulBEq.eq_of_beq h2'
          subst heq; simp at h
      simp [h, h2]
  | .kvar _, .lit _ => by simp [KeyApart]
  | .lit _, .kvar _ => by simp [KeyApart]
  | .kvar _, .kvar _ => by simp [KeyApart, Bool.or_comm]

def pairwiseKeyApart (ΓK : List (List ColKey)) : List ColKey → Bool
  | [] => true
  | k :: ks => ks.all (KeyApart ΓK k) && pairwiseKeyApart ΓK ks

def RowApart (ΓR : List (List ColKey)) (r : Nat) (k : ColKey) : Bool :=
  (ΓR[r]?.map (·.contains k)).getD false

def KeyApartFromSchema (ΓK ΓR : List (List ColKey)) (k : ColKey) (s : Schema) : Bool :=
  s.entries.all (fun (ek, _) => KeyApart ΓK k ek) &&
  match s.tail with
  | .closed => true
  | .slush _ => false
  | .rvar r => RowApart ΓR r k

def WfKeyCtx (ΓK : List (List ColKey)) : Bool :=
  (List.range ΓK.length).all (fun i =>
    match ΓK[i]? with
    | some av => !(av.contains (.kvar i))
    | none => true)

theorem keyApart_irrefl {ΓK : List (List ColKey)} (hwf : WfKeyCtx ΓK = true) :
    ∀ (k : ColKey), KeyApart ΓK k k = false
  | .lit _ => by simp [KeyApart]
  | .kvar i => by
    simp only [KeyApart, Bool.or_self]
    cases hg : ΓK[i]? with
    | none => rfl
    | some av =>
      have hlt : i < ΓK.length :=
        Nat.lt_of_not_le (fun hge => by
          have hn : ΓK[i]? = none := List.getElem?_eq_none hge
          rw [hg] at hn; cases hn)
      have hmem : i ∈ List.range ΓK.length := List.mem_range.mpr hlt
      have hc := List.all_eq_true.mp hwf i hmem
      simp [hg] at hc ⊢
      exact hc

theorem keyApart_ne {ΓK : List (List ColKey)} (hwf : WfKeyCtx ΓK = true)
    {k1 k2 : ColKey} (hap : KeyApart ΓK k1 k2 = true) : k1 ≠ k2 := by
  intro heq
  subst heq
  rw [keyApart_irrefl hwf k1] at hap
  cases hap

mutual
def SepTy (ΓK ΓR : List (List ColKey)) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => SepTyList ΓK ΓR ps && SepTy ΓK ΓR r
  | .meth s fn => SepTy ΓK ΓR s && SepTy ΓK ΓR fn && isCallableMethFnTy fn
  | .forall_ b => SepTy ΓK ΓR b
  | .forallKey avoid b =>
    SepTy ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b
  | .forallRow avoid b =>
    SepTy ΓK (avoid :: ΓR) b
  | .mu b => SepTy ΓK ΓR b
  | .tuple ts => SepTyList ΓK ΓR ts
  | .ref t | .rawArray t => SepTy ΓK ΓR t
  | .record fs => SepTyFields ΓK ΓR fs
  | .openRec s | .table s | .row s => SepSchema ΓK ΓR s
  | .data _ as_ => SepTyVars ΓK ΓR as_
  | .refine _ as_ _ u => SepTyVars ΓK ΓR as_ && SepTy ΓK ΓR u
  | .union a b => SepTy ΓK ΓR a && SepTy ΓK ΓR b

def SepRowTail (ΓK ΓR : List (List ColKey)) : RowTail → Bool
  | .closed => true
  | .slush t => SepTy ΓK ΓR t && noSurfaceMeth t
  | .rvar _ => true

def SepSchema (ΓK ΓR : List (List ColKey)) : Schema → Bool
  | .mk es tl ord =>
    pairwiseKeyApart ΓK (es.map Prod.fst) &&
    noSurfaceMethKeyFields es &&
    SepKeyFields ΓK ΓR es &&
    SepRowTail ΓK ΓR tl &&
    match tl with
    | .closed => true
    | .slush _ => !ord
    | .rvar r => !ord && es.all (fun (k, _) => RowApart ΓR r k)

def SepKeyFields (ΓK ΓR : List (List ColKey)) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: fs => SepTy ΓK ΓR t && SepKeyFields ΓK ΓR fs

def SepTyList (ΓK ΓR : List (List ColKey)) : List Ty → Bool
  | [] => true
  | t :: ts => SepTy ΓK ΓR t && SepTyList ΓK ΓR ts

def SepTyFields (ΓK ΓR : List (List ColKey)) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => SepTy ΓK ΓR t && SepTyFields ΓK ΓR fs

def SepTyVars (ΓK ΓR : List (List ColKey)) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: vs => SepTy ΓK ΓR t && SepTyVars ΓK ΓR vs
end

theorem sepSchema_withOrdered {ΓK ΓR : List (List ColKey)} {s : Schema}
    (h : SepSchema ΓK ΓR s = true) : SepSchema ΓK ΓR (s.withOrdered false) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | closed => exact h
    | slush _ =>
      simp [Schema.withOrdered, SepSchema] at h ⊢
      exact h.1
    | rvar _ =>
      simp [Schema.withOrdered, SepSchema] at h ⊢
      exact ⟨h.1, h.2.2⟩

theorem sepTy_of_lookupField {ΓK ΓR : List (List ColKey)} :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      SepTyFields ΓK ΓR fs = true → lookupField fs k = some t → SepTy ΓK ΓR t = true
  | [], _, _, _, hlk => by simp [lookupField] at hlk
  | (_, _) :: _, _, _, hsep, hlk => by
    simp [SepTyFields] at hsep
    simp only [lookupField] at hlk
    split at hlk
    · cases hlk; exact hsep.1
    · exact sepTy_of_lookupField hsep.2 hlk

theorem sepTy_of_lookupColKey {ΓK ΓR : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      SepKeyFields ΓK ΓR es = true → lookupColKey es k = some t → SepTy ΓK ΓR t = true
  | [], _, _, _, hlk => by simp [lookupColKey] at hlk
  | (_, _) :: _, _, _, hsep, hlk => by
    simp [SepKeyFields] at hsep
    simp only [lookupColKey] at hlk
    split at hlk
    · cases hlk; exact hsep.1
    · exact sepTy_of_lookupColKey hsep.2 hlk

mutual
def tyEq : Ty → Ty → Bool
  | .num, .num => true
  | .str, .str => true
  | .singStr k1, .singStr k2 => k1 == k2
  | .bool, .bool => true
  | .nothing, .nothing => true
  | .top, .top => true
  | .bot, .bot => true
  | .tvar i, .tvar j => i == j
  | .arrow ps1 r1, .arrow ps2 r2 => tyEqList ps1 ps2 && tyEq r1 r2
  | .meth s1 fn1, .meth s2 fn2 => tyEq s1 s2 && tyEq fn1 fn2
  | .forall_ b1, .forall_ b2 => tyEq b1 b2
  | .forallKey av1 b1, .forallKey av2 b2 => av1 == av2 && tyEq b1 b2
  | .forallRow av1 b1, .forallRow av2 b2 => av1 == av2 && tyEq b1 b2
  | .mu b1, .mu b2 => tyEq b1 b2
  | .tuple ts1, .tuple ts2 => tyEqList ts1 ts2
  | .ref t1, .ref t2 => tyEq t1 t2
  | .rawArray t1, .rawArray t2 => tyEq t1 t2
  | .record fs1, .record fs2 => tyEqFields fs1 fs2
  | .openRec s1, .openRec s2 => schemaEq s1 s2
  | .table s1, .table s2 => schemaEq s1 s2
  | .row s1, .row s2 => schemaEq s1 s2
  | .data id1 as1, .data id2 as2 => id1 == id2 && tyEqVarList as1 as2
  | .refine id1 as1 va1 u1, .refine id2 as2 va2 u2 =>
    id1 == id2 && va1 == va2 && tyEqVarList as1 as2 && tyEq u1 u2
  | .union a1 b1, .union a2 b2 => tyEq a1 a2 && tyEq b1 b2
  | _, _ => false

def rowTailEq : RowTail → RowTail → Bool
  | .closed, .closed => true
  | .slush t1, .slush t2 => tyEq t1 t2
  | .rvar i1, .rvar i2 => i1 == i2
  | _, _ => false

def schemaEq : Schema → Schema → Bool
  | .mk es1 tl1 ord1, .mk es2 tl2 ord2 =>
    ord1 == ord2 && rowTailEq tl1 tl2 && tyEqKeyFields es1 es2

def tyEqKeyFields : List (ColKey × Ty) → List (ColKey × Ty) → Bool
  | [], [] => true
  | (k1, t1) :: es1, (k2, t2) :: es2 => k1 == k2 && tyEq t1 t2 && tyEqKeyFields es1 es2
  | _, _ => false

def tyEqList : List Ty → List Ty → Bool
  | [], [] => true
  | x :: xs, y :: ys => tyEq x y && tyEqList xs ys
  | _, _ => false

def tyEqFields : List (PString × Ty) → List (PString × Ty) → Bool
  | [], [] => true
  | (k1, t1) :: fs1, (k2, t2) :: fs2 => k1 == k2 && tyEq t1 t2 && tyEqFields fs1 fs2
  | _, _ => false

def tyEqVarList : List (Variance × Ty) → List (Variance × Ty) → Bool
  | [], [] => true
  | (v1, t1) :: as1, (v2, t2) :: as2 => v1 == v2 && tyEq t1 t2 && tyEqVarList as1 as2
  | _, _ => false
end

mutual
theorem tyEq_sound : ∀ {t1 t2 : Ty}, tyEq t1 t2 = true → t1 = t2
  | .num, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .str, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .singStr _, t2, h => by cases t2 <;> simp [tyEq] at h; rw [h]
  | .bool, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .nothing, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .top, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .bot, t2, h => by cases t2 <;> simp [tyEq] at h <;> rfl
  | .tvar _, t2, h => by cases t2 <;> simp [tyEq] at h; rw [h]
  | .arrow ps1 r1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEqList_sound (l1 := ps1) h.1, tyEq_sound (t1 := r1) h.2]
  | .meth s1 fn1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound (t1 := s1) h.1, tyEq_sound (t1 := fn1) h.2]
  | .forall_ b1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEq_sound (t1 := b1) h]
  | .forallKey _ b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h.1, tyEq_sound (t1 := b1) h.2]
  | .forallRow _ b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h.1, tyEq_sound (t1 := b1) h.2]
  | .mu b1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEq_sound (t1 := b1) h]
  | .tuple ts1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEqList_sound (l1 := ts1) h]
  | .ref t1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEq_sound (t1 := t1) h]
  | .rawArray t1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEq_sound (t1 := t1) h]
  | .record fs1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [tyEqFields_sound (f1 := fs1) h]
  | .openRec s1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [schemaEq_sound (s1 := s1) h]
  | .table s1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [schemaEq_sound (s1 := s1) h]
  | .row s1, t2, h => by cases t2 <;> simp [tyEq] at h; rw [schemaEq_sound (s1 := s1) h]
  | .data _ as1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h.1, tyEqVarList_sound (v1 := as1) h.2]
  | .refine _ as1 _ u1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [h.1.1.1, h.1.1.2, tyEqVarList_sound (v1 := as1) h.1.2, tyEq_sound (t1 := u1) h.2]
  | .union a1 b1, t2, h => by
    cases t2 <;> simp [tyEq] at h
    rw [tyEq_sound (t1 := a1) h.1, tyEq_sound (t1 := b1) h.2]

theorem rowTailEq_sound : ∀ {tl1 tl2 : RowTail}, rowTailEq tl1 tl2 = true → tl1 = tl2
  | .closed, tl2, h => by cases tl2 <;> simp [rowTailEq] at h <;> rfl
  | .slush t1, tl2, h => by cases tl2 <;> simp [rowTailEq] at h; rw [tyEq_sound (t1 := t1) h]
  | .rvar _, tl2, h => by cases tl2 <;> simp [rowTailEq] at h; rw [h]

theorem schemaEq_sound : ∀ {s1 s2 : Schema}, schemaEq s1 s2 = true → s1 = s2
  | .mk es1 tl1 _, .mk _ _ _, h => by
    simp [schemaEq] at h
    rw [h.1.1, rowTailEq_sound (tl1 := tl1) h.1.2, tyEqKeyFields_sound (es1 := es1) h.2]

theorem tyEqKeyFields_sound : ∀ {es1 es2 : List (ColKey × Ty)}, tyEqKeyFields es1 es2 = true → es1 = es2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqKeyFields] at h
  | _ :: _, [], h => by simp [tyEqKeyFields] at h
  | (_, t1) :: es1, (_, _) :: _, h => by
    simp [tyEqKeyFields] at h
    rw [h.1.1, tyEq_sound (t1 := t1) h.1.2, tyEqKeyFields_sound (es1 := es1) h.2]

theorem tyEqList_sound : ∀ {l1 l2 : List Ty}, tyEqList l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqList] at h
  | _ :: _, [], h => by simp [tyEqList] at h
  | x :: xs, _ :: _, h => by
    simp [tyEqList] at h
    rw [tyEq_sound (t1 := x) h.1, tyEqList_sound (l1 := xs) h.2]

theorem tyEqFields_sound : ∀ {f1 f2 : List (PString × Ty)}, tyEqFields f1 f2 = true → f1 = f2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqFields] at h
  | _ :: _, [], h => by simp [tyEqFields] at h
  | (_, t1) :: fs1, (_, _) :: _, h => by
    simp [tyEqFields] at h
    rw [h.1.1, tyEq_sound (t1 := t1) h.1.2, tyEqFields_sound (f1 := fs1) h.2]

theorem tyEqVarList_sound : ∀ {v1 v2 : List (Variance × Ty)}, tyEqVarList v1 v2 = true → v1 = v2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tyEqVarList] at h
  | _ :: _, [], h => by simp [tyEqVarList] at h
  | (_, t1) :: as1, (_, _) :: _, h => by
    simp [tyEqVarList] at h
    rw [h.1.1, tyEq_sound (t1 := t1) h.1.2, tyEqVarList_sound (v1 := as1) h.2]
end

theorem liftTyRen_ext {k : Nat} {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ i, liftTyRen k ρ1 i = liftTyRen k ρ2 i := by
  intro i; simp [liftTyRen, h]

theorem liftTyRen_id_n (k : Nat) : ∀ i, liftTyRen k (fun j => j) i = i := by
  intro i; dsimp only [liftTyRen]; split <;> omega

theorem liftTyRen_comp (ρ1 ρ2 : Nat → Nat) (i : Nat) :
    liftTyRen 1 ρ2 (liftTyRen 1 ρ1 i) = liftTyRen 1 (fun j => ρ2 (ρ1 j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, hlt]
  · have hlt2 : ¬ (1 + ρ1 (i - 1) < 1) := by omega
    simp [liftTyRen, hlt, hlt2]

theorem renameColKey_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (k : ColKey), renameColKey ρ1 k = renameColKey ρ2 k
  | .lit _ => rfl
  | .kvar i => congrArg ColKey.kvar (h i)

theorem renameColKeyList_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) :
    ∀ (ks : List ColKey), renameColKeyList ρ1 ks = renameColKeyList ρ2 ks
  | [] => rfl
  | k :: ks => by simp [renameColKeyList, renameColKey_ext h k, renameColKeyList_ext h ks]

theorem renameColKey_id : ∀ (k : ColKey), renameColKey (fun i => i) k = k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem renameColKeyList_id : ∀ (ks : List ColKey), renameColKeyList (fun i => i) ks = ks
  | [] => rfl
  | k :: ks => by simp [renameColKeyList, renameColKey_id k, renameColKeyList_id ks]

theorem renameColKey_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (k : ColKey), renameColKey ρ2 (renameColKey ρ1 k) = renameColKey (fun i => ρ2 (ρ1 i)) k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem renameColKeyList_comp (ρ1 ρ2 : Nat → Nat) :
    ∀ (ks : List ColKey), renameColKeyList ρ2 (renameColKeyList ρ1 ks) = renameColKeyList (fun i => ρ2 (ρ1 i)) ks
  | [] => rfl
  | k :: ks => by simp [renameColKeyList, renameColKey_comp ρ1 ρ2 k, renameColKeyList_comp ρ1 ρ2 ks]

theorem renameColKeyList_eq_map (ρ : Nat → Nat) :
    ∀ (ks : List ColKey), renameColKeyList ρ ks = ks.map (renameColKey ρ)
  | [] => rfl
  | k :: ks => congrArg (renameColKey ρ k :: ·) (renameColKeyList_eq_map ρ ks)

mutual
theorem renameAll_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (t : Ty), renameAll ρT1 ρK1 ρR1 t = renameAll ρT2 ρK2 ρR2 t
  | .num | .str | .bool | .nothing | .top | .bot => rfl
  | .singStr k => congrArg Ty.singStr (renameColKey_ext hK k)
  | .tvar i => congrArg Ty.tvar (hT i)
  | .arrow ps r => by simp [renameAll, renameAllList_ext hT hK hR ps, renameAll_ext hT hK hR r]
  | .meth s fn => by
    simp [renameAll, renameAll_ext hT hK hR s, renameAll_ext hT hK hR fn]
  | .forall_ b => by simp [renameAll, renameAll_ext (liftTyRen_ext hT) hK hR b]
  | .forallKey av b => by
    simp [renameAll, renameColKeyList_ext hK av, renameAll_ext hT (liftTyRen_ext hK) hR b]
  | .forallRow av b => by
    simp [renameAll, renameColKeyList_ext hK av, renameAll_ext hT hK (liftTyRen_ext hR) b]
  | .mu b => by simp [renameAll, renameAll_ext (liftTyRen_ext hT) hK hR b]
  | .tuple ts => by simp [renameAll, renameAllList_ext hT hK hR ts]
  | .ref t => by simp [renameAll, renameAll_ext hT hK hR t]
  | .rawArray t => by simp [renameAll, renameAll_ext hT hK hR t]
  | .record fs => by simp [renameAll, renameAllFields_ext hT hK hR fs]
  | .openRec s => by simp [renameAll, renameAllSchema_ext hT hK hR s]
  | .table s => by simp [renameAll, renameAllSchema_ext hT hK hR s]
  | .row s => by simp [renameAll, renameAllSchema_ext hT hK hR s]
  | .data _ as_ => by simp [renameAll, renameAllVarList_ext hT hK hR as_]
  | .refine _ as_ _ u => by simp [renameAll, renameAllVarList_ext hT hK hR as_, renameAll_ext hT hK hR u]
  | .union a b => by simp [renameAll, renameAll_ext hT hK hR a, renameAll_ext hT hK hR b]

theorem renameAllRowTail_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (tl : RowTail), renameAllRowTail ρT1 ρK1 ρR1 tl = renameAllRowTail ρT2 ρK2 ρR2 tl
  | .closed => rfl
  | .slush t => congrArg RowTail.slush (renameAll_ext hT hK hR t)
  | .rvar i => congrArg RowTail.rvar (hR i)

theorem renameAllSchema_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (s : Schema), renameAllSchema ρT1 ρK1 ρR1 s = renameAllSchema ρT2 ρK2 ρR2 s
  | .mk es tl _ => by
    simp [renameAllSchema, renameAllKeyFields_ext hT hK hR es, renameAllRowTail_ext hT hK hR tl]

theorem renameAllKeyFields_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (es : List (ColKey × Ty)), renameAllKeyFields ρT1 ρK1 ρR1 es = renameAllKeyFields ρT2 ρK2 ρR2 es
  | [] => rfl
  | (k, t) :: es => by
    simp [renameAllKeyFields, renameColKey_ext hK k, renameAll_ext hT hK hR t, renameAllKeyFields_ext hT hK hR es]

theorem renameAllList_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (l : List Ty), renameAllList ρT1 ρK1 ρR1 l = renameAllList ρT2 ρK2 ρR2 l
  | [] => rfl
  | x :: xs => by simp [renameAllList, renameAll_ext hT hK hR x, renameAllList_ext hT hK hR xs]

theorem renameAllFields_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (f : List (PString × Ty)), renameAllFields ρT1 ρK1 ρR1 f = renameAllFields ρT2 ρK2 ρR2 f
  | [] => rfl
  | (_, t) :: fs => by simp [renameAllFields, renameAll_ext hT hK hR t, renameAllFields_ext hT hK hR fs]

theorem renameAllVarList_ext {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat}
    (hT : ∀ i, ρT1 i = ρT2 i) (hK : ∀ i, ρK1 i = ρK2 i) (hR : ∀ i, ρR1 i = ρR2 i) :
    ∀ (v : List (Variance × Ty)), renameAllVarList ρT1 ρK1 ρR1 v = renameAllVarList ρT2 ρK2 ρR2 v
  | [] => rfl
  | (_, t) :: vs => by simp [renameAllVarList, renameAll_ext hT hK hR t, renameAllVarList_ext hT hK hR vs]
end

mutual
theorem renameAll_id : ∀ (t : Ty), renameAll (fun i => i) (fun i => i) (fun i => i) t = t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr k => by simp [renameAll, renameColKey_id]
  | .arrow ps r => by simp [renameAll, renameAllList_id ps, renameAll_id r]
  | .meth s fn => by simp [renameAll, renameAll_id s, renameAll_id fn]
  | .forall_ b => by
    simp [renameAll, renameAll_ext (liftTyRen_id_n 1) (fun _ => rfl) (fun _ => rfl) b, renameAll_id b]
  | .forallKey av b => by
    simp [renameAll, renameColKeyList_id av,
      renameAll_ext (fun _ => rfl) (liftTyRen_id_n 1) (fun _ => rfl) b, renameAll_id b]
  | .forallRow av b => by
    simp [renameAll, renameColKeyList_id av,
      renameAll_ext (fun _ => rfl) (fun _ => rfl) (liftTyRen_id_n 1) b, renameAll_id b]
  | .mu b => by
    simp [renameAll, renameAll_ext (liftTyRen_id_n 1) (fun _ => rfl) (fun _ => rfl) b, renameAll_id b]
  | .tuple ts => by simp [renameAll, renameAllList_id ts]
  | .ref t => by simp [renameAll, renameAll_id t]
  | .rawArray t => by simp [renameAll, renameAll_id t]
  | .record fs => by simp [renameAll, renameAllFields_id fs]
  | .openRec s => by simp [renameAll, renameAllSchema_id s]
  | .table s => by simp [renameAll, renameAllSchema_id s]
  | .row s => by simp [renameAll, renameAllSchema_id s]
  | .data _ as_ => by simp [renameAll, renameAllVarList_id as_]
  | .refine _ as_ _ u => by simp [renameAll, renameAllVarList_id as_, renameAll_id u]
  | .union a b => by simp [renameAll, renameAll_id a, renameAll_id b]

theorem renameAllRowTail_id : ∀ (tl : RowTail), renameAllRowTail (fun i => i) (fun i => i) (fun i => i) tl = tl
  | .closed | .rvar _ => rfl
  | .slush t => by simp [renameAllRowTail, renameAll_id t]

theorem renameAllSchema_id : ∀ (s : Schema), renameAllSchema (fun i => i) (fun i => i) (fun i => i) s = s
  | .mk es tl _ => by simp [renameAllSchema, renameAllKeyFields_id es, renameAllRowTail_id tl]

theorem renameAllKeyFields_id : ∀ (es : List (ColKey × Ty)), renameAllKeyFields (fun i => i) (fun i => i) (fun i => i) es = es
  | [] => rfl
  | (k, t) :: es => by simp [renameAllKeyFields, renameColKey_id k, renameAll_id t, renameAllKeyFields_id es]

theorem renameAllList_id : ∀ (l : List Ty), renameAllList (fun i => i) (fun i => i) (fun i => i) l = l
  | [] => rfl
  | x :: xs => by simp [renameAllList, renameAll_id x, renameAllList_id xs]

theorem renameAllFields_id : ∀ (f : List (PString × Ty)), renameAllFields (fun i => i) (fun i => i) (fun i => i) f = f
  | [] => rfl
  | (_, t) :: fs => by simp [renameAllFields, renameAll_id t, renameAllFields_id fs]

theorem renameAllVarList_id : ∀ (v : List (Variance × Ty)), renameAllVarList (fun i => i) (fun i => i) (fun i => i) v = v
  | [] => rfl
  | (_, t) :: vs => by simp [renameAllVarList, renameAll_id t, renameAllVarList_id vs]
end

mutual
theorem renameAll_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (t : Ty), renameAll ρT2 ρK2 ρR2 (renameAll ρT1 ρK1 ρR1 t) =
      renameAll (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr _ => by simp [renameAll, renameColKey_comp]
  | .arrow ps r => by
    simp [renameAll, renameAllList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 ps, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 r]
  | .meth s fn => by
    simp [renameAll, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 s, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 fn]
  | .forall_ b => by
    simp only [renameAll, renameAll_comp (liftTyRen 1 ρT1) ρK1 ρR1 (liftTyRen 1 ρT2) ρK2 ρR2 b]
    exact congrArg Ty.forall_ (renameAll_ext (liftTyRen_comp ρT1 ρT2) (fun _ => rfl) (fun _ => rfl) b)
  | .forallKey av b => by
    simp only [renameAll, renameColKeyList_comp ρK1 ρK2 av,
      renameAll_comp ρT1 (liftTyRen 1 ρK1) ρR1 ρT2 (liftTyRen 1 ρK2) ρR2 b]
    exact congrArg (Ty.forallKey _) (renameAll_ext (fun _ => rfl) (liftTyRen_comp ρK1 ρK2) (fun _ => rfl) b)
  | .forallRow av b => by
    simp only [renameAll, renameColKeyList_comp ρK1 ρK2 av,
      renameAll_comp ρT1 ρK1 (liftTyRen 1 ρR1) ρT2 ρK2 (liftTyRen 1 ρR2) b]
    exact congrArg (Ty.forallRow _) (renameAll_ext (fun _ => rfl) (fun _ => rfl) (liftTyRen_comp ρR1 ρR2) b)
  | .mu b => by
    simp only [renameAll, renameAll_comp (liftTyRen 1 ρT1) ρK1 ρR1 (liftTyRen 1 ρT2) ρK2 ρR2 b]
    exact congrArg Ty.mu (renameAll_ext (liftTyRen_comp ρT1 ρT2) (fun _ => rfl) (fun _ => rfl) b)
  | .tuple ts => by simp [renameAll, renameAllList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 ts]
  | .ref t => by simp [renameAll, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t]
  | .rawArray t => by simp [renameAll, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t]
  | .record fs => by simp [renameAll, renameAllFields_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 fs]
  | .openRec s => by simp [renameAll, renameAllSchema_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 s]
  | .table s => by simp [renameAll, renameAllSchema_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 s]
  | .row s => by simp [renameAll, renameAllSchema_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 s]
  | .data _ as_ => by simp [renameAll, renameAllVarList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 as_]
  | .refine _ as_ _ u => by
    simp [renameAll, renameAllVarList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 as_, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 u]
  | .union a b => by
    simp [renameAll, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 a, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 b]

theorem renameAllRowTail_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (tl : RowTail), renameAllRowTail ρT2 ρK2 ρR2 (renameAllRowTail ρT1 ρK1 ρR1 tl) =
      renameAllRowTail (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) tl
  | .closed | .rvar _ => rfl
  | .slush t => by simp [renameAllRowTail, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t]

theorem renameAllSchema_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (s : Schema), renameAllSchema ρT2 ρK2 ρR2 (renameAllSchema ρT1 ρK1 ρR1 s) =
      renameAllSchema (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) s
  | .mk es tl _ => by
    simp [renameAllSchema, renameAllKeyFields_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 es,
      renameAllRowTail_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 tl]

theorem renameAllKeyFields_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)), renameAllKeyFields ρT2 ρK2 ρR2 (renameAllKeyFields ρT1 ρK1 ρR1 es) =
      renameAllKeyFields (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) es
  | [] => rfl
  | (k, t) :: es => by
    simp [renameAllKeyFields, renameColKey_comp ρK1 ρK2 k, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t,
      renameAllKeyFields_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 es]

theorem renameAllList_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (l : List Ty), renameAllList ρT2 ρK2 ρR2 (renameAllList ρT1 ρK1 ρR1 l) =
      renameAllList (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) l
  | [] => rfl
  | x :: xs => by
    simp [renameAllList, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 x, renameAllList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 xs]

theorem renameAllFields_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (f : List (PString × Ty)), renameAllFields ρT2 ρK2 ρR2 (renameAllFields ρT1 ρK1 ρR1 f) =
      renameAllFields (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) f
  | [] => rfl
  | (_, t) :: fs => by
    simp [renameAllFields, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t, renameAllFields_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 fs]

theorem renameAllVarList_comp (ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 : Nat → Nat) :
    ∀ (v : List (Variance × Ty)), renameAllVarList ρT2 ρK2 ρR2 (renameAllVarList ρT1 ρK1 ρR1 v) =
      renameAllVarList (fun i => ρT2 (ρT1 i)) (fun i => ρK2 (ρK1 i)) (fun i => ρR2 (ρR1 i)) v
  | [] => rfl
  | (_, t) :: vs => by
    simp [renameAllVarList, renameAll_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 t, renameAllVarList_comp ρT1 ρK1 ρR1 ρT2 ρK2 ρR2 vs]
end

theorem renameTy_ext {ρ1 ρ2 : Nat → Nat} (h : ∀ i, ρ1 i = ρ2 i) (t : Ty) :
    renameTy ρ1 t = renameTy ρ2 t :=
  renameAll_ext h (fun _ => rfl) (fun _ => rfl) t

theorem renameTy_id (t : Ty) : renameTy (fun i => i) t = t :=
  renameAll_id t

theorem shiftAll_zero (t : Ty) : shiftAll 0 0 0 t = t :=
  renameAll_id t

theorem shiftSchemaAll_zero (s : Schema) : shiftSchemaAll 0 0 0 s = s :=
  renameAllSchema_id s

theorem shiftKey_zero (k : ColKey) : shiftKey 0 k = k :=
  renameColKey_id k

theorem shiftKeyList_zero (ks : List ColKey) : shiftKeyList 0 ks = ks :=
  renameColKeyList_id ks

theorem shiftTy_zero (t : Ty) : shiftTy 0 t = t :=
  renameAll_id t

theorem renameTy_comp (ρ1 ρ2 : Nat → Nat) (t : Ty) :
    renameTy ρ2 (renameTy ρ1 t) = renameTy (fun i => ρ2 (ρ1 i)) t :=
  renameAll_comp ρ1 (fun i => i) (fun i => i) ρ2 (fun i => i) (fun i => i) t

theorem substColKey_ext {σ1 σ2 : Nat → ColKey} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (k : ColKey), substColKey σ1 k = substColKey σ2 k
  | .lit _ => rfl
  | .kvar i => h i

theorem substColKeyList_ext {σ1 σ2 : Nat → ColKey} (h : ∀ i, σ1 i = σ2 i) :
    ∀ (ks : List ColKey), substColKeyList σ1 ks = substColKeyList σ2 ks
  | [] => rfl
  | k :: ks => by simp [substColKeyList, substColKey_ext h k, substColKeyList_ext h ks]

theorem substColKey_id : ∀ (k : ColKey), substColKey ColKey.kvar k = k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem substColKeyList_id : ∀ (ks : List ColKey), substColKeyList ColKey.kvar ks = ks
  | [] => rfl
  | k :: ks => by simp [substColKeyList, substColKey_id k, substColKeyList_id ks]

theorem renameColKey_substColKey (ρ : Nat → Nat) (σ : Nat → ColKey) :
    ∀ (k : ColKey), renameColKey ρ (substColKey σ k) = substColKey (fun i => renameColKey ρ (σ i)) k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem renameColKeyList_substColKeyList (ρ : Nat → Nat) (σ : Nat → ColKey) :
    ∀ (ks : List ColKey), renameColKeyList ρ (substColKeyList σ ks) = substColKeyList (fun i => renameColKey ρ (σ i)) ks
  | [] => rfl
  | k :: ks => by simp [substColKeyList, renameColKeyList, renameColKey_substColKey ρ σ k, renameColKeyList_substColKeyList ρ σ ks]

theorem substColKey_renameColKey (σ : Nat → ColKey) (ρ : Nat → Nat) :
    ∀ (k : ColKey), substColKey σ (renameColKey ρ k) = substColKey (fun i => σ (ρ i)) k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem substColKeyList_renameColKeyList (σ : Nat → ColKey) (ρ : Nat → Nat) :
    ∀ (ks : List ColKey), substColKeyList σ (renameColKeyList ρ ks) = substColKeyList (fun i => σ (ρ i)) ks
  | [] => rfl
  | k :: ks => by simp [renameColKeyList, substColKeyList, substColKey_renameColKey σ ρ k, substColKeyList_renameColKeyList σ ρ ks]

theorem substColKey_substColKey (τ σ : Nat → ColKey) :
    ∀ (k : ColKey), substColKey τ (substColKey σ k) = substColKey (fun i => substColKey τ (σ i)) k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem substColKeyList_substColKeyList (τ σ : Nat → ColKey) :
    ∀ (ks : List ColKey), substColKeyList τ (substColKeyList σ ks) = substColKeyList (fun i => substColKey τ (σ i)) ks
  | [] => rfl
  | k :: ks => by simp [substColKeyList, substColKey_substColKey τ σ k, substColKeyList_substColKeyList τ σ ks]

theorem substColKeyList_eq_map (σ : Nat → ColKey) :
    ∀ (ks : List ColKey), substColKeyList σ ks = ks.map (substColKey σ)
  | [] => rfl
  | k :: ks => congrArg (substColKey σ k :: ·) (substColKeyList_eq_map σ ks)

theorem liftTySubstAll_ext {dt dk dr : Nat} {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) :
    ∀ i, liftTySubstAll dt dk dr σ1 i = liftTySubstAll dt dk dr σ2 i := by
  intro i; simp [liftTySubstAll, h]

theorem liftKeySubstAll_ext {dk : Nat} {σ1 σ2 : Nat → ColKey} (h : ∀ i, σ1 i = σ2 i) :
    ∀ i, liftKeySubstAll dk σ1 i = liftKeySubstAll dk σ2 i := by
  intro i; simp [liftKeySubstAll, h]

theorem liftRowSubstAll_ext {dt dk dr : Nat} {σ1 σ2 : Nat → Schema} (h : ∀ i, σ1 i = σ2 i) :
    ∀ i, liftRowSubstAll dt dk dr σ1 i = liftRowSubstAll dt dk dr σ2 i := by
  intro i; simp [liftRowSubstAll, h]

mutual
theorem substAll_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (t : Ty), substAll σT1 σK1 σR1 t = substAll σT2 σK2 σR2 t
  | .num | .str | .bool | .nothing | .top | .bot => rfl
  | .singStr k => congrArg Ty.singStr (substColKey_ext hK k)
  | .tvar i => hT i
  | .arrow ps r => by simp [substAll, substAllList_ext hT hK hR ps, substAll_ext hT hK hR r]
  | .meth s fn => by
    simp [substAll, substAll_ext hT hK hR s, substAll_ext hT hK hR fn]
  | .forall_ b => by
    simp [substAll, substAll_ext (liftTySubstAll_ext hT) hK (liftRowSubstAll_ext hR) b]
  | .forallKey av b => by
    simp [substAll, substColKeyList_ext hK av,
      substAll_ext (liftTySubstAll_ext hT) (liftKeySubstAll_ext hK) (liftRowSubstAll_ext hR) b]
  | .forallRow av b => by
    simp [substAll, substColKeyList_ext hK av,
      substAll_ext (liftTySubstAll_ext hT) hK (liftRowSubstAll_ext hR) b]
  | .mu b => by
    simp [substAll, substAll_ext (liftTySubstAll_ext hT) hK (liftRowSubstAll_ext hR) b]
  | .tuple ts => by simp [substAll, substAllList_ext hT hK hR ts]
  | .ref t => by simp [substAll, substAll_ext hT hK hR t]
  | .rawArray t => by simp [substAll, substAll_ext hT hK hR t]
  | .record fs => by simp [substAll, substAllFields_ext hT hK hR fs]
  | .openRec s => by simp [substAll, substAllSchema_ext hT hK hR s]
  | .table s => by simp [substAll, substAllSchema_ext hT hK hR s]
  | .row s => by simp [substAll, substAllSchema_ext hT hK hR s]
  | .data _ as_ => by simp [substAll, substAllVarList_ext hT hK hR as_]
  | .refine _ as_ _ u => by simp [substAll, substAllVarList_ext hT hK hR as_, substAll_ext hT hK hR u]
  | .union a b => by simp [substAll, substAll_ext hT hK hR a, substAll_ext hT hK hR b]

theorem substAllSchema_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (s : Schema), substAllSchema σT1 σK1 σR1 s = substAllSchema σT2 σK2 σR2 s
  | .mk es tl _ => by
    cases tl with
    | closed => simp [substAllSchema, substAllKeyFields_ext hT hK hR es]
    | slush t => simp [substAllSchema, substAllKeyFields_ext hT hK hR es, substAll_ext hT hK hR t]
    | rvar i => simp [substAllSchema, substAllKeyFields_ext hT hK hR es, hR i]

theorem substAllKeyFields_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (es : List (ColKey × Ty)), substAllKeyFields σT1 σK1 σR1 es = substAllKeyFields σT2 σK2 σR2 es
  | [] => rfl
  | (k, t) :: es => by
    simp [substAllKeyFields, substColKey_ext hK k, substAll_ext hT hK hR t, substAllKeyFields_ext hT hK hR es]

theorem substAllList_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (l : List Ty), substAllList σT1 σK1 σR1 l = substAllList σT2 σK2 σR2 l
  | [] => rfl
  | x :: xs => by simp [substAllList, substAll_ext hT hK hR x, substAllList_ext hT hK hR xs]

theorem substAllFields_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (f : List (PString × Ty)), substAllFields σT1 σK1 σR1 f = substAllFields σT2 σK2 σR2 f
  | [] => rfl
  | (_, t) :: fs => by simp [substAllFields, substAll_ext hT hK hR t, substAllFields_ext hT hK hR fs]

theorem substAllVarList_ext {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema}
    (hT : ∀ i, σT1 i = σT2 i) (hK : ∀ i, σK1 i = σK2 i) (hR : ∀ i, σR1 i = σR2 i) :
    ∀ (v : List (Variance × Ty)), substAllVarList σT1 σK1 σR1 v = substAllVarList σT2 σK2 σR2 v
  | [] => rfl
  | (_, t) :: vs => by simp [substAllVarList, substAll_ext hT hK hR t, substAllVarList_ext hT hK hR vs]
end

private theorem liftTySubstAll_id (dt dk dr : Nat) (i : Nat) :
    liftTySubstAll dt dk dr Ty.tvar i = Ty.tvar i := by
  dsimp only [liftTySubstAll, shiftAll, renameAll]
  split
  · rfl
  · exact congrArg Ty.tvar (by omega)

private theorem liftKeySubstAll_id (dk : Nat) (i : Nat) :
    liftKeySubstAll dk ColKey.kvar i = ColKey.kvar i := by
  dsimp only [liftKeySubstAll, shiftKey, renameColKey]
  split
  · rfl
  · exact congrArg ColKey.kvar (by omega)

private theorem liftRowSubstAll_id (dt dk dr : Nat) (i : Nat) :
    liftRowSubstAll dt dk dr idRowSubst i = idRowSubst i := by
  dsimp only [liftRowSubstAll, idRowSubst, shiftSchemaAll, renameAllSchema, renameAllKeyFields, renameAllRowTail]
  split
  · rfl
  · exact congrArg (fun r => Schema.mk [] (.rvar r) false) (by omega)

mutual
theorem substAll_id : ∀ (t : Ty), substAll Ty.tvar ColKey.kvar idRowSubst t = t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr _ => by simp [substAll, substColKey_id]
  | .arrow ps r => by simp [substAll, substAllList_id ps, substAll_id r]
  | .meth s fn => by simp [substAll, substAll_id s, substAll_id fn]
  | .forall_ b => by
    simp [substAll, substAll_ext (liftTySubstAll_id 1 0 0) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b, substAll_id b]
  | .forallKey av b => by
    simp [substAll, substColKeyList_id av,
      substAll_ext (liftTySubstAll_id 0 1 0) (liftKeySubstAll_id 1) (liftRowSubstAll_id 0 1 0) b, substAll_id b]
  | .forallRow av b => by
    simp [substAll, substColKeyList_id av,
      substAll_ext (liftTySubstAll_id 0 0 1) (fun _ => rfl) (liftRowSubstAll_id 0 0 1) b, substAll_id b]
  | .mu b => by
    simp [substAll, substAll_ext (liftTySubstAll_id 1 0 0) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b, substAll_id b]
  | .tuple ts => by simp [substAll, substAllList_id ts]
  | .ref t => by simp [substAll, substAll_id t]
  | .rawArray t => by simp [substAll, substAll_id t]
  | .record fs => by simp [substAll, substAllFields_id fs]
  | .openRec s => by simp [substAll, substAllSchema_id s]
  | .table s => by simp [substAll, substAllSchema_id s]
  | .row s => by simp [substAll, substAllSchema_id s]
  | .data _ as_ => by simp [substAll, substAllVarList_id as_]
  | .refine _ as_ _ u => by simp [substAll, substAllVarList_id as_, substAll_id u]
  | .union a b => by simp [substAll, substAll_id a, substAll_id b]

theorem substAllSchema_id : ∀ (s : Schema), substAllSchema Ty.tvar ColKey.kvar idRowSubst s = s
  | .mk es .closed _ => by simp [substAllSchema, substAllKeyFields_id es]
  | .mk es (.slush t) _ => by simp [substAllSchema, substAllKeyFields_id es, substAll_id t]
  | .mk es (.rvar _) _ => by simp [substAllSchema, idRowSubst, substAllKeyFields_id es]

theorem substAllKeyFields_id : ∀ (es : List (ColKey × Ty)), substAllKeyFields Ty.tvar ColKey.kvar idRowSubst es = es
  | [] => rfl
  | (k, t) :: es => by simp [substAllKeyFields, substColKey_id k, substAll_id t, substAllKeyFields_id es]

theorem substAllList_id : ∀ (l : List Ty), substAllList Ty.tvar ColKey.kvar idRowSubst l = l
  | [] => rfl
  | x :: xs => by simp [substAllList, substAll_id x, substAllList_id xs]

theorem substAllFields_id : ∀ (f : List (PString × Ty)), substAllFields Ty.tvar ColKey.kvar idRowSubst f = f
  | [] => rfl
  | (_, t) :: fs => by simp [substAllFields, substAll_id t, substAllFields_id fs]

theorem substAllVarList_id : ∀ (v : List (Variance × Ty)), substAllVarList Ty.tvar ColKey.kvar idRowSubst v = v
  | [] => rfl
  | (_, t) :: vs => by simp [substAllVarList, substAll_id t, substAllVarList_id vs]
end

theorem substTy_ext {σ1 σ2 : Nat → Ty} (h : ∀ i, σ1 i = σ2 i) (t : Ty) :
    substTy σ1 t = substTy σ2 t :=
  substAll_ext h (fun _ => rfl) (fun _ => rfl) t

theorem substTy_id (t : Ty) : substTy Ty.tvar t = t :=
  substAll_id t

private theorem lift_renameAll_tySubst_100 (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (i : Nat) :
    renameAll (liftTyRen 1 ρT) ρK ρR (liftTySubstAll 1 0 0 σT i) =
      liftTySubstAll 1 0 0 (fun j => renameAll ρT ρK ρR (σT j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftTySubstAll, shiftAll]
    simp only [hlt, ↓reduceIte, renameAll_comp]
    apply renameAll_ext
    · intro k; dsimp only [liftTyRen]; split
      · omega
      · simp only [Nat.add_sub_cancel]; omega
    · intro _; simp
    · intro _; simp

private theorem lift_renameAll_tySubst_010 (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (i : Nat) :
    renameAll ρT (liftTyRen 1 ρK) ρR (liftTySubstAll 0 1 0 σT i) =
      liftTySubstAll 0 1 0 (fun j => renameAll ρT ρK ρR (σT j)) i := by
  dsimp only [liftTySubstAll, shiftAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, renameAll_comp]
  apply renameAll_ext
  · intro _; simp
  · intro k; dsimp only [liftTyRen]; split
    · omega
    · simp only [Nat.add_sub_cancel]; omega
  · intro _; simp

private theorem lift_renameAll_tySubst_001 (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (i : Nat) :
    renameAll ρT ρK (liftTyRen 1 ρR) (liftTySubstAll 0 0 1 σT i) =
      liftTySubstAll 0 0 1 (fun j => renameAll ρT ρK ρR (σT j)) i := by
  dsimp only [liftTySubstAll, shiftAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, renameAll_comp]
  apply renameAll_ext
  · intro _; simp
  · intro _; simp
  · intro k; dsimp only [liftTyRen]; split
    · omega
    · simp only [Nat.add_sub_cancel]; omega

private theorem lift_renameColKey_keySubst_1 (ρK : Nat → Nat) (σK : Nat → ColKey) (i : Nat) :
    renameColKey (liftTyRen 1 ρK) (liftKeySubstAll 1 σK i) =
      liftKeySubstAll 1 (fun j => renameColKey ρK (σK j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftKeySubstAll, shiftKey]
    simp only [hlt, ↓reduceIte, renameColKey_comp]
    apply renameColKey_ext
    intro k; dsimp only [liftTyRen]; split
    · omega
    · simp only [Nat.add_sub_cancel]; omega

private theorem lift_renameAll_rowSubst_100 (ρT ρK ρR : Nat → Nat) (σR : Nat → Schema) (i : Nat) :
    renameAllSchema (liftTyRen 1 ρT) ρK ρR (liftRowSubstAll 1 0 0 σR i) =
      liftRowSubstAll 1 0 0 (fun j => renameAllSchema ρT ρK ρR (σR j)) i := by
  dsimp only [liftRowSubstAll, shiftSchemaAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, renameAllSchema_comp]
  apply renameAllSchema_ext
  · intro k; dsimp only [liftTyRen]; split
    · omega
    · simp only [Nat.add_sub_cancel]; omega
  · intro _; simp
  · intro _; simp

private theorem lift_renameAll_rowSubst_010 (ρT ρK ρR : Nat → Nat) (σR : Nat → Schema) (i : Nat) :
    renameAllSchema ρT (liftTyRen 1 ρK) ρR (liftRowSubstAll 0 1 0 σR i) =
      liftRowSubstAll 0 1 0 (fun j => renameAllSchema ρT ρK ρR (σR j)) i := by
  dsimp only [liftRowSubstAll, shiftSchemaAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, renameAllSchema_comp]
  apply renameAllSchema_ext
  · intro _; simp
  · intro k; dsimp only [liftTyRen]; split
    · omega
    · simp only [Nat.add_sub_cancel]; omega
  · intro _; simp

private theorem lift_renameAll_rowSubst_001 (ρT ρK ρR : Nat → Nat) (σR : Nat → Schema) (i : Nat) :
    renameAllSchema ρT ρK (liftTyRen 1 ρR) (liftRowSubstAll 0 0 1 σR i) =
      liftRowSubstAll 0 0 1 (fun j => renameAllSchema ρT ρK ρR (σR j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [hlt, ↓reduceIte, renameAllSchema_comp]
    apply renameAllSchema_ext
    · intro _; simp
    · intro _; simp
    · intro k; dsimp only [liftTyRen]; split
      · omega
      · simp only [Nat.add_sub_cancel]; omega

theorem renameAllKeyFields_append (ρT ρK ρR : Nat → Nat) :
    ∀ (es1 es2 : List (ColKey × Ty)),
      renameAllKeyFields ρT ρK ρR (es1 ++ es2) =
        renameAllKeyFields ρT ρK ρR es1 ++ renameAllKeyFields ρT ρK ρR es2
  | [], _ => rfl
  | (_, _) :: rest, es2 => by
    simp [renameAllKeyFields, renameAllKeyFields_append ρT ρK ρR rest es2]

mutual
theorem renameAll_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (t : Ty), renameAll ρT ρK ρR (substAll σT σK σR t) =
      substAll (fun i => renameAll ρT ρK ρR (σT i))
               (fun i => renameColKey ρK (σK i))
               (fun i => renameAllSchema ρT ρK ρR (σR i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr _ => by simp [substAll, renameAll, renameColKey_substColKey]
  | .arrow ps r => by
    simp [substAll, renameAll, renameAllList_substAll ρT ρK ρR σT σK σR ps, renameAll_substAll ρT ρK ρR σT σK σR r]
  | .meth s fn => by
    simp [substAll, renameAll, renameAll_substAll ρT ρK ρR σT σK σR s, renameAll_substAll ρT ρK ρR σT σK σR fn]
  | .forall_ b => by
    simp only [substAll, renameAll,
      renameAll_substAll (liftTyRen 1 ρT) ρK ρR (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) b]
    exact congrArg Ty.forall_ (substAll_ext (lift_renameAll_tySubst_100 ρT ρK ρR σT)
      (fun _ => rfl) (lift_renameAll_rowSubst_100 ρT ρK ρR σR) b)
  | .forallKey av b => by
    simp only [substAll, renameAll, renameColKeyList_substColKeyList ρK σK av,
      renameAll_substAll ρT (liftTyRen 1 ρK) ρR (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) b]
    exact congrArg (Ty.forallKey _) (substAll_ext (lift_renameAll_tySubst_010 ρT ρK ρR σT)
      (lift_renameColKey_keySubst_1 ρK σK) (lift_renameAll_rowSubst_010 ρT ρK ρR σR) b)
  | .forallRow av b => by
    simp only [substAll, renameAll, renameColKeyList_substColKeyList ρK σK av,
      renameAll_substAll ρT ρK (liftTyRen 1 ρR) (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) b]
    exact congrArg (Ty.forallRow _) (substAll_ext (lift_renameAll_tySubst_001 ρT ρK ρR σT)
      (fun _ => rfl) (lift_renameAll_rowSubst_001 ρT ρK ρR σR) b)
  | .mu b => by
    simp only [substAll, renameAll,
      renameAll_substAll (liftTyRen 1 ρT) ρK ρR (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) b]
    exact congrArg Ty.mu (substAll_ext (lift_renameAll_tySubst_100 ρT ρK ρR σT)
      (fun _ => rfl) (lift_renameAll_rowSubst_100 ρT ρK ρR σR) b)
  | .tuple ts => by simp [substAll, renameAll, renameAllList_substAll ρT ρK ρR σT σK σR ts]
  | .ref t => by simp [substAll, renameAll, renameAll_substAll ρT ρK ρR σT σK σR t]
  | .rawArray t => by simp [substAll, renameAll, renameAll_substAll ρT ρK ρR σT σK σR t]
  | .record fs => by simp [substAll, renameAll, renameAllFields_substAll ρT ρK ρR σT σK σR fs]
  | .openRec s => by simp [substAll, renameAll, renameAllSchema_substAll ρT ρK ρR σT σK σR s]
  | .table s => by simp [substAll, renameAll, renameAllSchema_substAll ρT ρK ρR σT σK σR s]
  | .row s => by simp [substAll, renameAll, renameAllSchema_substAll ρT ρK ρR σT σK σR s]
  | .data _ as_ => by simp [substAll, renameAll, renameAllVarList_substAll ρT ρK ρR σT σK σR as_]
  | .refine _ as_ _ u => by
    simp [substAll, renameAll, renameAllVarList_substAll ρT ρK ρR σT σK σR as_, renameAll_substAll ρT ρK ρR σT σK σR u]
  | .union a b => by
    simp [substAll, renameAll, renameAll_substAll ρT ρK ρR σT σK σR a, renameAll_substAll ρT ρK ρR σT σK σR b]

theorem renameAllSchema_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (s : Schema), renameAllSchema ρT ρK ρR (substAllSchema σT σK σR s) =
      substAllSchema (fun i => renameAll ρT ρK ρR (σT i))
                     (fun i => renameColKey ρK (σK i))
                     (fun i => renameAllSchema ρT ρK ρR (σR i)) s
  | .mk es .closed _ => by
    simp [substAllSchema, renameAllSchema, renameAllRowTail, renameAllKeyFields_substAll ρT ρK ρR σT σK σR es]
  | .mk es (.slush t) _ => by
    simp [substAllSchema, renameAllSchema, renameAllRowTail,
      renameAllKeyFields_substAll ρT ρK ρR σT σK σR es, renameAll_substAll ρT ρK ρR σT σK σR t]
  | .mk es (.rvar i) _ => by
    cases hri : σR i with
    | mk res rtl rord =>
      simp [substAllSchema, hri, renameAllSchema, renameAllKeyFields_append,
        renameAllKeyFields_substAll ρT ρK ρR σT σK σR es]

theorem renameAllKeyFields_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)), renameAllKeyFields ρT ρK ρR (substAllKeyFields σT σK σR es) =
      substAllKeyFields (fun i => renameAll ρT ρK ρR (σT i))
                        (fun i => renameColKey ρK (σK i))
                        (fun i => renameAllSchema ρT ρK ρR (σR i)) es
  | [] => rfl
  | (k, t) :: es => by
    simp [substAllKeyFields, renameAllKeyFields, renameColKey_substColKey ρK σK k,
      renameAll_substAll ρT ρK ρR σT σK σR t, renameAllKeyFields_substAll ρT ρK ρR σT σK σR es]

theorem renameAllList_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (l : List Ty), renameAllList ρT ρK ρR (substAllList σT σK σR l) =
      substAllList (fun i => renameAll ρT ρK ρR (σT i))
                   (fun i => renameColKey ρK (σK i))
                   (fun i => renameAllSchema ρT ρK ρR (σR i)) l
  | [] => rfl
  | x :: xs => by
    simp [substAllList, renameAllList, renameAll_substAll ρT ρK ρR σT σK σR x,
      renameAllList_substAll ρT ρK ρR σT σK σR xs]

theorem renameAllFields_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (f : List (PString × Ty)), renameAllFields ρT ρK ρR (substAllFields σT σK σR f) =
      substAllFields (fun i => renameAll ρT ρK ρR (σT i))
                     (fun i => renameColKey ρK (σK i))
                     (fun i => renameAllSchema ρT ρK ρR (σR i)) f
  | [] => rfl
  | (_, t) :: fs => by
    simp [substAllFields, renameAllFields, renameAll_substAll ρT ρK ρR σT σK σR t,
      renameAllFields_substAll ρT ρK ρR σT σK σR fs]

theorem renameAllVarList_substAll (ρT ρK ρR : Nat → Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (v : List (Variance × Ty)), renameAllVarList ρT ρK ρR (substAllVarList σT σK σR v) =
      substAllVarList (fun i => renameAll ρT ρK ρR (σT i))
                      (fun i => renameColKey ρK (σK i))
                      (fun i => renameAllSchema ρT ρK ρR (σR i)) v
  | [] => rfl
  | (_, t) :: vs => by
    simp [substAllVarList, renameAllVarList, renameAll_substAll ρT ρK ρR σT σK σR t,
      renameAllVarList_substAll ρT ρK ρR σT σK σR vs]
end

private theorem lift_substAll_ren_ty_100 (σT : Nat → Ty) (ρT : Nat → Nat) (i : Nat) :
    liftTySubstAll 1 0 0 σT (liftTyRen 1 ρT i) = liftTySubstAll 1 0 0 (fun j => σT (ρT j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, liftTySubstAll, hlt]
  · have hnl : ¬ (1 + ρT (i - 1) < 1) := by omega
    simp [liftTyRen, liftTySubstAll, hlt, hnl]

private theorem lift_substAll_ren_key_1 (σK : Nat → ColKey) (ρK : Nat → Nat) (i : Nat) :
    liftKeySubstAll 1 σK (liftTyRen 1 ρK i) = liftKeySubstAll 1 (fun j => σK (ρK j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, liftKeySubstAll, hlt]
  · have hnl : ¬ (1 + ρK (i - 1) < 1) := by omega
    simp [liftTyRen, liftKeySubstAll, hlt, hnl]

private theorem lift_substAll_ren_row_001 (σR : Nat → Schema) (ρR : Nat → Nat) (i : Nat) :
    liftRowSubstAll 0 0 1 σR (liftTyRen 1 ρR i) = liftRowSubstAll 0 0 1 (fun j => σR (ρR j)) i := by
  by_cases hlt : i < 1
  · simp [liftTyRen, liftRowSubstAll, hlt]
  · have hnl : ¬ (1 + ρR (i - 1) < 1) := by omega
    simp [liftTyRen, liftRowSubstAll, hlt, hnl]

mutual
theorem substAll_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), substAll σT σK σR (renameAll ρT ρK ρR t) =
      substAll (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr _ => by simp [renameAll, substAll, substColKey_renameColKey]
  | .arrow ps r => by
    simp [renameAll, substAll, substAllList_renameAll σT σK σR ρT ρK ρR ps, substAll_renameAll σT σK σR ρT ρK ρR r]
  | .meth s fn => by
    simp [renameAll, substAll, substAll_renameAll σT σK σR ρT ρK ρR s, substAll_renameAll σT σK σR ρT ρK ρR fn]
  | .forall_ b => by
    simp only [renameAll, substAll,
      substAll_renameAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) (liftTyRen 1 ρT) ρK ρR b]
    exact congrArg Ty.forall_ (substAll_ext (lift_substAll_ren_ty_100 σT ρT)
      (fun _ => rfl) (fun i => by simp [liftRowSubstAll]) b)
  | .forallKey av b => by
    simp only [renameAll, substAll, substColKeyList_renameColKeyList σK ρK av,
      substAll_renameAll (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) ρT (liftTyRen 1 ρK) ρR b]
    exact congrArg (Ty.forallKey _) (substAll_ext (fun i => by simp [liftTySubstAll])
      (lift_substAll_ren_key_1 σK ρK) (fun i => by simp [liftRowSubstAll]) b)
  | .forallRow av b => by
    simp only [renameAll, substAll, substColKeyList_renameColKeyList σK ρK av,
      substAll_renameAll (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) ρT ρK (liftTyRen 1 ρR) b]
    exact congrArg (Ty.forallRow _) (substAll_ext (fun i => by simp [liftTySubstAll])
      (fun _ => rfl) (lift_substAll_ren_row_001 σR ρR) b)
  | .mu b => by
    simp only [renameAll, substAll,
      substAll_renameAll (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) (liftTyRen 1 ρT) ρK ρR b]
    exact congrArg Ty.mu (substAll_ext (lift_substAll_ren_ty_100 σT ρT)
      (fun _ => rfl) (fun i => by simp [liftRowSubstAll]) b)
  | .tuple ts => by simp [renameAll, substAll, substAllList_renameAll σT σK σR ρT ρK ρR ts]
  | .ref t => by simp [renameAll, substAll, substAll_renameAll σT σK σR ρT ρK ρR t]
  | .rawArray t => by simp [renameAll, substAll, substAll_renameAll σT σK σR ρT ρK ρR t]
  | .record fs => by simp [renameAll, substAll, substAllFields_renameAll σT σK σR ρT ρK ρR fs]
  | .openRec s => by simp [renameAll, substAll, substAllSchema_renameAll σT σK σR ρT ρK ρR s]
  | .table s => by simp [renameAll, substAll, substAllSchema_renameAll σT σK σR ρT ρK ρR s]
  | .row s => by simp [renameAll, substAll, substAllSchema_renameAll σT σK σR ρT ρK ρR s]
  | .data _ as_ => by simp [renameAll, substAll, substAllVarList_renameAll σT σK σR ρT ρK ρR as_]
  | .refine _ as_ _ u => by
    simp [renameAll, substAll, substAllVarList_renameAll σT σK σR ρT ρK ρR as_, substAll_renameAll σT σK σR ρT ρK ρR u]
  | .union a b => by
    simp [renameAll, substAll, substAll_renameAll σT σK σR ρT ρK ρR a, substAll_renameAll σT σK σR ρT ρK ρR b]

theorem substAllSchema_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (s : Schema), substAllSchema σT σK σR (renameAllSchema ρT ρK ρR s) =
      substAllSchema (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) s
  | .mk es .closed _ => by
    simp [renameAllSchema, renameAllRowTail, substAllSchema, substAllKeyFields_renameAll σT σK σR ρT ρK ρR es]
  | .mk es (.slush t) _ => by
    simp [renameAllSchema, renameAllRowTail, substAllSchema,
      substAllKeyFields_renameAll σT σK σR ρT ρK ρR es, substAll_renameAll σT σK σR ρT ρK ρR t]
  | .mk es (.rvar _) _ => by
    simp [renameAllSchema, renameAllRowTail, substAllSchema, substAllKeyFields_renameAll σT σK σR ρT ρK ρR es]

theorem substAllKeyFields_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)), substAllKeyFields σT σK σR (renameAllKeyFields ρT ρK ρR es) =
      substAllKeyFields (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) es
  | [] => rfl
  | (k, t) :: es => by
    simp [renameAllKeyFields, substAllKeyFields, substColKey_renameColKey σK ρK k,
      substAll_renameAll σT σK σR ρT ρK ρR t, substAllKeyFields_renameAll σT σK σR ρT ρK ρR es]

theorem substAllList_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (l : List Ty), substAllList σT σK σR (renameAllList ρT ρK ρR l) =
      substAllList (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) l
  | [] => rfl
  | x :: xs => by
    simp [renameAllList, substAllList, substAll_renameAll σT σK σR ρT ρK ρR x,
      substAllList_renameAll σT σK σR ρT ρK ρR xs]

theorem substAllFields_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (f : List (PString × Ty)), substAllFields σT σK σR (renameAllFields ρT ρK ρR f) =
      substAllFields (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) f
  | [] => rfl
  | (_, t) :: fs => by
    simp [renameAllFields, substAllFields, substAll_renameAll σT σK σR ρT ρK ρR t,
      substAllFields_renameAll σT σK σR ρT ρK ρR fs]

theorem substAllVarList_renameAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (ρT ρK ρR : Nat → Nat) :
    ∀ (v : List (Variance × Ty)), substAllVarList σT σK σR (renameAllVarList ρT ρK ρR v) =
      substAllVarList (fun i => σT (ρT i)) (fun i => σK (ρK i)) (fun i => σR (ρR i)) v
  | [] => rfl
  | (_, t) :: vs => by
    simp [renameAllVarList, substAllVarList, substAll_renameAll σT σK σR ρT ρK ρR t,
      substAllVarList_renameAll σT σK σR ρT ρK ρR vs]
end

theorem substAllKeyFields_append (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es1 es2 : List (ColKey × Ty)),
      substAllKeyFields σT σK σR (es1 ++ es2) =
        substAllKeyFields σT σK σR es1 ++ substAllKeyFields σT σK σR es2
  | [], _ => rfl
  | (_, _) :: rest, es2 => by
    simp [substAllKeyFields, substAllKeyFields_append σT σK σR rest es2]

private theorem lift_substAll_ty_100 (τT σT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema) (i : Nat) :
    substAll (liftTySubstAll 1 0 0 τT) τK (liftRowSubstAll 1 0 0 τR) (liftTySubstAll 1 0 0 σT i) =
      liftTySubstAll 1 0 0 (fun j => substAll τT τK τR (σT j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftTySubstAll, shiftAll]
    simp only [hlt, ↓reduceIte, substAll_renameAll, renameAll_substAll]
    apply substAll_ext
    · intro k; dsimp only [liftTySubstAll, shiftAll]; split
      · omega
      · simp
    · intro k; simp [renameColKey_id]
    · intro _; simp [liftRowSubstAll, shiftSchemaAll]

private theorem lift_substAll_ty_010 (τT σT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema) (i : Nat) :
    substAll (liftTySubstAll 0 1 0 τT) (liftKeySubstAll 1 τK) (liftRowSubstAll 0 1 0 τR) (liftTySubstAll 0 1 0 σT i) =
      liftTySubstAll 0 1 0 (fun j => substAll τT τK τR (σT j)) i := by
  dsimp only [liftTySubstAll, shiftAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAll_renameAll, renameAll_substAll]
  apply substAll_ext
  · intro _; simp [liftTySubstAll, shiftAll]
  · intro k; dsimp only [liftKeySubstAll, shiftKey]; split
    · omega
    · simp
  · intro _; simp [liftRowSubstAll, shiftSchemaAll]

private theorem lift_substAll_ty_001 (τT σT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema) (i : Nat) :
    substAll (liftTySubstAll 0 0 1 τT) τK (liftRowSubstAll 0 0 1 τR) (liftTySubstAll 0 0 1 σT i) =
      liftTySubstAll 0 0 1 (fun j => substAll τT τK τR (σT j)) i := by
  dsimp only [liftTySubstAll, shiftAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAll_renameAll, renameAll_substAll]
  apply substAll_ext
  · intro _; simp [liftTySubstAll, shiftAll]
  · intro k; simp [renameColKey_id]
  · intro k; dsimp only [liftRowSubstAll, shiftSchemaAll]; split
    · omega
    · simp

private theorem lift_substColKey_1 (τK σK : Nat → ColKey) (i : Nat) :
    substColKey (liftKeySubstAll 1 τK) (liftKeySubstAll 1 σK i) =
      liftKeySubstAll 1 (fun j => substColKey τK (σK j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftKeySubstAll, shiftKey]
    simp only [hlt, ↓reduceIte, substColKey_renameColKey, renameColKey_substColKey]
    apply substColKey_ext
    intro k; dsimp only [liftKeySubstAll, shiftKey]; split
    · omega
    · simp

private theorem lift_substAll_row_100 (τT : Nat → Ty) (τK : Nat → ColKey) (τR σR : Nat → Schema) (i : Nat) :
    substAllSchema (liftTySubstAll 1 0 0 τT) τK (liftRowSubstAll 1 0 0 τR) (liftRowSubstAll 1 0 0 σR i) =
      liftRowSubstAll 1 0 0 (fun j => substAllSchema τT τK τR (σR j)) i := by
  dsimp only [liftRowSubstAll, shiftSchemaAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAllSchema_renameAll, renameAllSchema_substAll]
  apply substAllSchema_ext
  · intro k; dsimp only [liftTySubstAll, shiftAll]; split
    · omega
    · simp
  · intro k; simp [renameColKey_id]
  · intro _; simp [liftRowSubstAll, shiftSchemaAll]

private theorem lift_substAll_row_010 (τT : Nat → Ty) (τK : Nat → ColKey) (τR σR : Nat → Schema) (i : Nat) :
    substAllSchema (liftTySubstAll 0 1 0 τT) (liftKeySubstAll 1 τK) (liftRowSubstAll 0 1 0 τR) (liftRowSubstAll 0 1 0 σR i) =
      liftRowSubstAll 0 1 0 (fun j => substAllSchema τT τK τR (σR j)) i := by
  dsimp only [liftRowSubstAll, shiftSchemaAll]
  simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAllSchema_renameAll, renameAllSchema_substAll]
  apply substAllSchema_ext
  · intro _; simp [liftTySubstAll, shiftAll]
  · intro k; dsimp only [liftKeySubstAll, shiftKey]; split
    · omega
    · simp
  · intro _; simp [liftRowSubstAll, shiftSchemaAll]

private theorem lift_substAll_row_001 (τT : Nat → Ty) (τK : Nat → ColKey) (τR σR : Nat → Schema) (i : Nat) :
    substAllSchema (liftTySubstAll 0 0 1 τT) τK (liftRowSubstAll 0 0 1 τR) (liftRowSubstAll 0 0 1 σR i) =
      liftRowSubstAll 0 0 1 (fun j => substAllSchema τT τK τR (σR j)) i := by
  by_cases hlt : i < 1
  · have hi0 : i = 0 := by omega
    subst hi0; rfl
  · dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [hlt, ↓reduceIte, substAllSchema_renameAll, renameAllSchema_substAll]
    apply substAllSchema_ext
    · intro _; simp [liftTySubstAll, shiftAll]
    · intro k; simp [renameColKey_id]
    · intro k; dsimp only [liftRowSubstAll, shiftSchemaAll]; split
      · omega
      · simp

mutual
theorem substAll_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (t : Ty), substAll τT τK τR (substAll σT σK σR t) =
      substAll (fun i => substAll τT τK τR (σT i))
               (fun i => substColKey τK (σK i))
               (fun i => substAllSchema τT τK τR (σR i)) t
  | .num | .str | .bool | .nothing | .top | .bot | .tvar _ => rfl
  | .singStr _ => by simp [substAll, substColKey_substColKey]
  | .arrow ps r => by
    simp [substAll, substAllList_substAll τT σT τK σK τR σR ps, substAll_substAll τT σT τK σK τR σR r]
  | .meth s fn => by
    simp [substAll, substAll_substAll τT σT τK σK τR σR s, substAll_substAll τT σT τK σK τR σR fn]
  | .forall_ b => by
    simp only [substAll,
      substAll_substAll (liftTySubstAll 1 0 0 τT) (liftTySubstAll 1 0 0 σT) τK σK (liftRowSubstAll 1 0 0 τR) (liftRowSubstAll 1 0 0 σR) b]
    exact congrArg Ty.forall_ (substAll_ext (lift_substAll_ty_100 τT σT τK τR)
      (fun _ => rfl) (lift_substAll_row_100 τT τK τR σR) b)
  | .forallKey av b => by
    simp only [substAll, substColKeyList_substColKeyList τK σK av,
      substAll_substAll (liftTySubstAll 0 1 0 τT) (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 τK) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 τR) (liftRowSubstAll 0 1 0 σR) b]
    exact congrArg (Ty.forallKey _) (substAll_ext (lift_substAll_ty_010 τT σT τK τR)
      (lift_substColKey_1 τK σK) (lift_substAll_row_010 τT τK τR σR) b)
  | .forallRow av b => by
    simp only [substAll, substColKeyList_substColKeyList τK σK av,
      substAll_substAll (liftTySubstAll 0 0 1 τT) (liftTySubstAll 0 0 1 σT) τK σK (liftRowSubstAll 0 0 1 τR) (liftRowSubstAll 0 0 1 σR) b]
    exact congrArg (Ty.forallRow _) (substAll_ext (lift_substAll_ty_001 τT σT τK τR)
      (fun _ => rfl) (lift_substAll_row_001 τT τK τR σR) b)
  | .mu b => by
    simp only [substAll,
      substAll_substAll (liftTySubstAll 1 0 0 τT) (liftTySubstAll 1 0 0 σT) τK σK (liftRowSubstAll 1 0 0 τR) (liftRowSubstAll 1 0 0 σR) b]
    exact congrArg Ty.mu (substAll_ext (lift_substAll_ty_100 τT σT τK τR)
      (fun _ => rfl) (lift_substAll_row_100 τT τK τR σR) b)
  | .tuple ts => by simp [substAll, substAllList_substAll τT σT τK σK τR σR ts]
  | .ref t => by simp [substAll, substAll_substAll τT σT τK σK τR σR t]
  | .rawArray t => by simp [substAll, substAll_substAll τT σT τK σK τR σR t]
  | .record fs => by simp [substAll, substAllFields_substAll τT σT τK σK τR σR fs]
  | .openRec s => by simp [substAll, substAllSchema_substAll τT σT τK σK τR σR s]
  | .table s => by simp [substAll, substAllSchema_substAll τT σT τK σK τR σR s]
  | .row s => by simp [substAll, substAllSchema_substAll τT σT τK σK τR σR s]
  | .data _ as_ => by simp [substAll, substAllVarList_substAll τT σT τK σK τR σR as_]
  | .refine _ as_ _ u => by
    simp [substAll, substAllVarList_substAll τT σT τK σK τR σR as_, substAll_substAll τT σT τK σK τR σR u]
  | .union a b => by
    simp [substAll, substAll_substAll τT σT τK σK τR σR a, substAll_substAll τT σT τK σK τR σR b]

theorem substAllSchema_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (s : Schema), substAllSchema τT τK τR (substAllSchema σT σK σR s) =
      substAllSchema (fun i => substAll τT τK τR (σT i))
                     (fun i => substColKey τK (σK i))
                     (fun i => substAllSchema τT τK τR (σR i)) s
  | .mk es .closed _ => by
    simp [substAllSchema, substAllKeyFields_substAll τT σT τK σK τR σR es]
  | .mk es (.slush t) _ => by
    simp [substAllSchema, substAllKeyFields_substAll τT σT τK σK τR σR es, substAll_substAll τT σT τK σK τR σR t]
  | .mk es (.rvar i) _ => by
    cases hri : σR i with
    | mk res rtl rord =>
      cases rtl with
      | closed =>
        simp [substAllSchema, hri, substAllKeyFields_append, substAllKeyFields_substAll τT σT τK σK τR σR es]
      | slush rt =>
        simp [substAllSchema, hri, substAllKeyFields_append, substAllKeyFields_substAll τT σT τK σK τR σR es]
      | rvar j =>
        cases hrj : τR j with
        | mk rres rrtl rrord =>
          simp [substAllSchema, hri, hrj, substAllKeyFields_append, List.append_assoc,
            substAllKeyFields_substAll τT σT τK σK τR σR es]

theorem substAllKeyFields_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)), substAllKeyFields τT τK τR (substAllKeyFields σT σK σR es) =
      substAllKeyFields (fun i => substAll τT τK τR (σT i))
                        (fun i => substColKey τK (σK i))
                        (fun i => substAllSchema τT τK τR (σR i)) es
  | [] => rfl
  | (k, t) :: es => by
    simp [substAllKeyFields, substColKey_substColKey τK σK k,
      substAll_substAll τT σT τK σK τR σR t, substAllKeyFields_substAll τT σT τK σK τR σR es]

theorem substAllList_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (l : List Ty), substAllList τT τK τR (substAllList σT σK σR l) =
      substAllList (fun i => substAll τT τK τR (σT i))
                   (fun i => substColKey τK (σK i))
                   (fun i => substAllSchema τT τK τR (σR i)) l
  | [] => rfl
  | x :: xs => by
    simp [substAllList, substAll_substAll τT σT τK σK τR σR x, substAllList_substAll τT σT τK σK τR σR xs]

theorem substAllFields_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (f : List (PString × Ty)), substAllFields τT τK τR (substAllFields σT σK σR f) =
      substAllFields (fun i => substAll τT τK τR (σT i))
                     (fun i => substColKey τK (σK i))
                     (fun i => substAllSchema τT τK τR (σR i)) f
  | [] => rfl
  | (_, t) :: fs => by
    simp [substAllFields, substAll_substAll τT σT τK σK τR σR t, substAllFields_substAll τT σT τK σK τR σR fs]

theorem substAllVarList_substAll (τT σT : Nat → Ty) (τK σK : Nat → ColKey) (τR σR : Nat → Schema) :
    ∀ (v : List (Variance × Ty)), substAllVarList τT τK τR (substAllVarList σT σK σR v) =
      substAllVarList (fun i => substAll τT τK τR (σT i))
                      (fun i => substColKey τK (σK i))
                      (fun i => substAllSchema τT τK τR (σR i)) v
  | [] => rfl
  | (_, t) :: vs => by
    simp [substAllVarList, substAll_substAll τT σT τK σK τR σR t, substAllVarList_substAll τT σT τK σK τR σR vs]
end

theorem renameTy_substTy (ρ : Nat → Nat) (σ : Nat → Ty) (t : Ty) :
    renameTy ρ (substTy σ t) = substTy (fun i => renameTy ρ (σ i)) t := by
  unfold renameTy substTy
  rw [renameAll_substAll]
  apply substAll_ext
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

theorem substTy_renameTy (σ : Nat → Ty) (ρ : Nat → Nat) (t : Ty) :
    substTy σ (renameTy ρ t) = substTy (fun i => σ (ρ i)) t := by
  unfold renameTy substTy
  rw [substAll_renameAll]

theorem substTy_substTy (τ σ : Nat → Ty) (t : Ty) :
    substTy τ (substTy σ t) = substTy (fun i => substTy τ (σ i)) t := by
  unfold substTy
  rw [substAll_substAll]
  apply substAll_ext
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

theorem renameAllSchema_withOrdered (ρT ρK ρR : Nat → Nat) (s : Schema) (ord : Bool) :
    renameAllSchema ρT ρK ρR (s.withOrdered ord) = (renameAllSchema ρT ρK ρR s).withOrdered ord := by
  cases s; rfl

theorem substAllSchema_withOrdered (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (s : Schema) (ord : Bool) :
    substAllSchema σT σK σR (s.withOrdered ord) = (substAllSchema σT σK σR s).withOrdered ord := by
  cases s with
  | mk es tl _ =>
    cases tl with
    | closed => rfl
    | slush _ => rfl
    | rvar i =>
      cases hri : σR i <;> simp [Schema.withOrdered, substAllSchema, hri]

theorem renameAll_substTy0 (ρT ρK ρR : Nat → Nat) (u b : Ty) :
    renameAll ρT ρK ρR (substTy0 u b) =
      substTy0 (renameAll ρT ρK ρR u) (renameAll (liftTyRen 1 ρT) ρK ρR b) := by
  unfold substTy0 substTyList substTy
  rw [renameAll_substAll, substAll_renameAll]
  apply substAll_ext
  · intro i
    cases i with
    | zero => rfl
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      simp [liftTyRen, hnl, renameAll]
  · intro _; rfl
  · intro _; rfl

private theorem substAllSchema_shiftTy1_cancel (σ0 : Nat → Ty) (hσ : ∀ k, σ0 (k + 1) = .tvar k) :
    ∀ (s : Schema),
      substAllSchema σ0 ColKey.kvar idRowSubst (renameAllSchema (fun k => k + 1) (fun k => k) (fun k => k) s) = s
  | s => by
    rw [substAllSchema_renameAll]
    calc substAllSchema (fun k => σ0 (k + 1)) ColKey.kvar idRowSubst s
      _ = substAllSchema Ty.tvar ColKey.kvar idRowSubst s := substAllSchema_ext hσ (fun _ => rfl) (fun _ => rfl) s
      _ = s := substAllSchema_id s

theorem substAll_substTy0 (τT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema)
    (hR_ord : ∀ i, (τR i).ordered = false) (u b : Ty) :
    substAll τT τK τR (substTy0 u b) =
      substTy0 (substAll τT τK τR u)
               (substAll (liftTySubstAll 1 0 0 τT) τK (liftRowSubstAll 1 0 0 τR) b) := by
  unfold substTy0 substTyList substTy
  rw [substAll_substAll, substAll_substAll]
  apply substAll_ext
  · intro i
    cases i with
    | zero => rfl
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [liftTySubstAll, shiftAll]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, substAll_renameAll]
      symm
      calc substAll (fun k => match [substAll τT τK τR u][k + 1]? with | some v => v | none => .tvar k)
             ColKey.kvar idRowSubst (τT j)
        _ = substAll Ty.tvar ColKey.kvar idRowSubst (τT j) :=
            substAll_ext (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) (τT j)
        _ = τT j := substAll_id (τT j)
  · intro i; exact (substColKey_id (τK i)).symm
  · intro i
    dsimp only [idRowSubst, substAllSchema, substAllKeyFields, liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.nil_append, Nat.add_zero]
    rw [substAllSchema_renameAll]
    have hc : substAllSchema
        (fun i => match [substAll τT τK τR u][i + 1]? with | some u => u | none => .tvar (i + 1 - [substAll τT τK τR u].length))
        ColKey.kvar idRowSubst (τR i) = τR i := by
      calc substAllSchema (fun i => match [substAll τT τK τR u][i + 1]? with | some u => u | none => .tvar (i + 1 - [substAll τT τK τR u].length))
             ColKey.kvar idRowSubst (τR i)
        _ = substAllSchema Ty.tvar ColKey.kvar idRowSubst (τR i) :=
            substAllSchema_ext (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) (τR i)
        _ = τR i := substAllSchema_id (τR i)
    have hord := hR_ord i
    cases hri : τR i with
    | mk res rtl rord =>
      rw [hri] at hc hord
      simp [Schema.ordered] at hord
      subst hord
      exact hc.symm

theorem renameAll_substKey0 (ρT ρK ρR : Nat → Nat) (k0 : ColKey) (b : Ty) :
    renameAll ρT ρK ρR (substKey0 k0 b) =
      substKey0 (renameColKey ρK k0) (renameAll ρT (liftTyRen 1 ρK) ρR b) := by
  unfold substKey0
  rw [renameAll_substAll, substAll_renameAll]
  apply substAll_ext
  · intro _; rfl
  · intro i
    cases i with
    | zero => rfl
    | succ j =>
      dsimp only [liftTyRen, substKeyEnv0, renameColKey]
      have hnl : ¬ (j + 1 < 1) := by omega
      have hadd : 1 + ρK j = (ρK j).succ := Nat.one_add (ρK j)
      simp [hnl, hadd]
  · intro _; rfl

theorem substAll_substKey0 (τT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema)
    (hR_ord : ∀ i, (τR i).ordered = false) (k0 : ColKey) (b : Ty) :
    substAll τT τK τR (substKey0 k0 b) =
      substKey0 (substColKey τK k0)
                (substAll (liftTySubstAll 0 1 0 τT) (liftKeySubstAll 1 τK) (liftRowSubstAll 0 1 0 τR) b) := by
  unfold substKey0
  rw [substAll_substAll, substAll_substAll]
  apply substAll_ext
  · intro i
    dsimp only [liftTySubstAll, shiftAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAll_renameAll]
    symm
    exact substAll_id (τT i)
  · intro i
    cases i with
    | zero => rfl
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [substKeyEnv0, liftKeySubstAll, shiftKey]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, substColKey_renameColKey]
      symm
      exact substColKey_id (τK j)
  · intro i
    dsimp only [idRowSubst, substAllSchema, substAllKeyFields, liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.nil_append, Nat.add_zero]
    rw [substAllSchema_renameAll]
    have hc : substAllSchema Ty.tvar ColKey.kvar idRowSubst (τR i) = τR i := substAllSchema_id (τR i)
    have hc' : substAllSchema Ty.tvar (fun k => substKeyEnv0 (substColKey τK k0) (k + 1)) idRowSubst (τR i) = τR i := by
      calc substAllSchema Ty.tvar (fun k => substKeyEnv0 (substColKey τK k0) (k + 1)) idRowSubst (τR i)
        _ = substAllSchema Ty.tvar ColKey.kvar idRowSubst (τR i) :=
            substAllSchema_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (τR i)
        _ = τR i := hc
    have hord := hR_ord i
    cases hri : τR i with
    | mk res rtl rord =>
      rw [hri] at hc' hord
      simp [Schema.ordered] at hord
      subst hord
      rw [hc']

theorem renameAll_substRow0 (ρT ρK ρR : Nat → Nat) (s0 : Schema) (b : Ty) :
    renameAll ρT ρK ρR (substRow0 s0 b) =
      substRow0 (renameAllSchema ρT ρK ρR s0) (renameAll ρT ρK (liftTyRen 1 ρR) b) := by
  unfold substRow0
  rw [renameAll_substAll, substAll_renameAll]
  apply substAll_ext
  · intro _; rfl
  · intro _; rfl
  · intro i
    cases i with
    | zero =>
      dsimp only [liftTyRen, substRowEnv0]
      simp [renameAllSchema_withOrdered]
    | succ j =>
      dsimp only [liftTyRen, substRowEnv0, renameAllSchema, renameAllKeyFields, renameAllRowTail]
      have hnl : ¬ (j + 1 < 1) := by omega
      have hadd : 1 + ρR j = (ρR j).succ := Nat.one_add (ρR j)
      simp [hnl, hadd]

theorem substAll_substRow0 (τT : Nat → Ty) (τK : Nat → ColKey) (τR : Nat → Schema)
    (hR_ord : ∀ i, (τR i).ordered = false) (s0 : Schema) (b : Ty) :
    substAll τT τK τR (substRow0 s0 b) =
      substRow0 (substAllSchema τT τK τR s0)
                (substAll (liftTySubstAll 0 0 1 τT) τK (liftRowSubstAll 0 0 1 τR) b) := by
  unfold substRow0
  rw [substAll_substAll, substAll_substAll]
  apply substAll_ext
  · intro i
    dsimp only [liftTySubstAll, shiftAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, substAll_renameAll]
    symm
    exact substAll_id (τT i)
  · intro i; exact (substColKey_id (τK i)).symm
  · intro i
    cases i with
    | zero =>
      have hl0 : liftRowSubstAll 0 0 1 τR 0 = .mk [] (.rvar 0) false := rfl
      rw [hl0]
      cases hs0 : s0 with
      | mk es0 tl0 ord0 =>
        cases tl0 with
        | closed => rfl
        | slush _ => rfl
        | rvar r0 =>
          cases hr0 : τR r0 with
          | mk res rtl rord =>
            simp [Schema.withOrdered, substAllSchema, substRowEnv0, substAllKeyFields, hr0]
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [substRowEnv0, liftRowSubstAll, shiftSchemaAll, substAllSchema, substAllKeyFields]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel, List.nil_append, Nat.add_zero]
      rw [substAllSchema_renameAll]
      have hc : substAllSchema Ty.tvar ColKey.kvar idRowSubst (τR j) = τR j := substAllSchema_id (τR j)
      have hc' : substAllSchema Ty.tvar ColKey.kvar (fun k => substRowEnv0 (substAllSchema τT τK τR s0) (k + 1)) (τR j) = τR j := by
        calc substAllSchema Ty.tvar ColKey.kvar (fun k => substRowEnv0 (substAllSchema τT τK τR s0) (k + 1)) (τR j)
          _ = substAllSchema Ty.tvar ColKey.kvar idRowSubst (τR j) :=
              substAllSchema_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (τR j)
          _ = τR j := hc
      have hord := hR_ord j
      cases hrj : τR j with
      | mk res rtl rord =>
        rw [hrj] at hc' hord
        simp [Schema.ordered] at hord
        subst hord
        rw [hc']

theorem renameTy_substTy0 (ρ : Nat → Nat) (u b : Ty) :
    renameTy ρ (substTy0 u b) = substTy0 (renameTy ρ u) (renameTy (liftTyRen 1 ρ) b) :=
  renameAll_substTy0 ρ (fun i => i) (fun i => i) u b

theorem substTy_substTy0 (τ : Nat → Ty) (u b : Ty) :
    substTy τ (substTy0 u b) = substTy0 (substTy τ u) (substTy (liftTySubst 1 τ) b) :=
  substAll_substTy0 τ ColKey.kvar idRowSubst (fun _ => rfl) u b

theorem substTy0_shiftAll1 (u t : Ty) : substTy0 u (shiftAll 1 0 0 t) = t := by
  unfold substTy0 substTyList substTy shiftAll
  rw [substAll_renameAll]
  calc substAll (fun i => match [u][i + 1]? with | some v => v | none => .tvar i) ColKey.kvar idRowSubst t
    _ = substAll Ty.tvar ColKey.kvar idRowSubst t := substAll_ext (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) t
    _ = t := substAll_id t

theorem substKey0_shiftAll1 (k0 : ColKey) (t : Ty) : substKey0 k0 (shiftAll 0 1 0 t) = t := by
  unfold substKey0 shiftAll
  rw [substAll_renameAll]
  exact substAll_id t

theorem substRow0_shiftAll1 (s0 : Schema) (t : Ty) : substRow0 s0 (shiftAll 0 0 1 t) = t := by
  unfold substRow0 shiftAll
  rw [substAll_renameAll]
  exact substAll_id t

theorem substTy0_shiftTy1 (u t : Ty) : substTy0 u (shiftTy 1 t) = t :=
  substTy0_shiftAll1 u t

def freeColKey (nk : Nat) : ColKey → Bool
  | .lit _ => true
  | .kvar i => i < nk

def freeColKeyList (nk : Nat) : List ColKey → Bool
  | [] => true
  | k :: ks => freeColKey nk k && freeColKeyList nk ks

mutual
def freeFrom (nt nk nr : Nat) : Ty → Bool
  | .num | .str | .bool | .nothing | .top | .bot => true
  | .singStr k => freeColKey nk k
  | .tvar i => i < nt
  | .arrow ps r => freeFromList nt nk nr ps && freeFrom nt nk nr r
  | .meth s fn => freeFrom nt nk nr s && freeFrom nt nk nr fn
  | .forall_ b => freeFrom (nt + 1) nk nr b
  | .forallKey av b => freeColKeyList nk av && freeFrom nt (nk + 1) nr b
  | .forallRow av b => freeColKeyList nk av && freeFrom nt nk (nr + 1) b
  | .mu b => freeFrom (nt + 1) nk nr b
  | .tuple ts => freeFromList nt nk nr ts
  | .ref t | .rawArray t => freeFrom nt nk nr t
  | .record fs => freeFromFields nt nk nr fs
  | .openRec s | .table s | .row s => freeFromSchema nt nk nr s
  | .data _ as_ => freeFromVars nt nk nr as_
  | .refine _ as_ _ u => freeFromVars nt nk nr as_ && freeFrom nt nk nr u
  | .union a b => freeFrom nt nk nr a && freeFrom nt nk nr b

def freeFromRowTail (nt nk nr : Nat) : RowTail → Bool
  | .closed => true
  | .slush t => freeFrom nt nk nr t
  | .rvar r => r < nr

def freeFromSchema (nt nk nr : Nat) : Schema → Bool
  | .mk es tl _ => freeFromKeyFields nt nk nr es && freeFromRowTail nt nk nr tl

def freeFromKeyFields (nt nk nr : Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (k, t) :: es => freeColKey nk k && freeFrom nt nk nr t && freeFromKeyFields nt nk nr es

def freeFromList (nt nk nr : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => freeFrom nt nk nr t && freeFromList nt nk nr ts

def freeFromFields (nt nk nr : Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => freeFrom nt nk nr t && freeFromFields nt nk nr fs

def freeFromVars (nt nk nr : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: vs => freeFrom nt nk nr t && freeFromVars nt nk nr vs
end

abbrev tvarFreeFrom (lo : Nat) : Ty → Bool := freeFrom lo 0 0
abbrev tvarFreeFromList (lo : Nat) : List Ty → Bool := freeFromList lo 0 0
abbrev tvarFreeFromFields (lo : Nat) : List (PString × Ty) → Bool := freeFromFields lo 0 0
abbrev tvarFreeFromVars (lo : Nat) : List (Variance × Ty) → Bool := freeFromVars lo 0 0

private theorem lift_ren_freeFrom {lo : Nat} {ρ1 ρ2 : Nat → Nat} (heq : ∀ i < lo, ρ1 i = ρ2 i) :
    ∀ i < lo + 1, liftTyRen 1 ρ1 i = liftTyRen 1 ρ2 i := by
  intro i hlt
  cases i with
  | zero => rfl
  | succ j =>
    have hj : j < lo := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftTyRen, hnl, heq j hj]

theorem renameColKey_eq_of_free {nk : Nat} {ρ1 ρ2 : Nat → Nat} (heq : ∀ i < nk, ρ1 i = ρ2 i) :
    ∀ {k : ColKey}, freeColKey nk k = true → renameColKey ρ1 k = renameColKey ρ2 k
  | .lit _, _ => rfl
  | .kvar i, h => by simp [freeColKey] at h; exact congrArg ColKey.kvar (heq i h)

theorem renameColKeyList_eq_of_free {nk : Nat} {ρ1 ρ2 : Nat → Nat} (heq : ∀ i < nk, ρ1 i = ρ2 i) :
    ∀ {ks : List ColKey}, freeColKeyList nk ks = true → renameColKeyList ρ1 ks = renameColKeyList ρ2 ks
  | [], _ => rfl
  | k :: ks, h => by
    simp [freeColKeyList] at h
    simp [renameColKeyList, renameColKey_eq_of_free heq h.1, renameColKeyList_eq_of_free heq h.2]

mutual
theorem renameAll_eq_of_freeFrom :
    ∀ {t : Ty} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFrom nt nk nr t = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAll ρT1 ρK1 ρR1 t = renameAll ρT2 ρK2 ρR2 t
  | .num, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .str, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bool, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .top, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .singStr k, _, _, _, _, _, _, _, _, _, hf, _, hK, _ =>
    congrArg Ty.singStr (renameColKey_eq_of_free hK hf)
  | .tvar i, _, _, _, _, _, _, _, _, _, hf, hT, _, _ => by
    simp [freeFrom] at hf; exact congrArg Ty.tvar (hT i hf)
  | .arrow ps r, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAllList_eq_of_freeFrom (l := ps) hf.1 hT hK hR,
      renameAll_eq_of_freeFrom (t := r) hf.2 hT hK hR]
  | .meth s fn, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAll_eq_of_freeFrom (t := s) hf.1 hT hK hR,
      renameAll_eq_of_freeFrom (t := fn) hf.2 hT hK hR]
  | .forall_ b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAll_eq_of_freeFrom (t := b) hf (lift_ren_freeFrom hT) hK hR]
  | .forallKey av b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameColKeyList_eq_of_free hK hf.1,
      renameAll_eq_of_freeFrom (t := b) hf.2 hT (lift_ren_freeFrom hK) hR]
  | .forallRow av b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameColKeyList_eq_of_free hK hf.1,
      renameAll_eq_of_freeFrom (t := b) hf.2 hT hK (lift_ren_freeFrom hR)]
  | .mu b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAll_eq_of_freeFrom (t := b) hf (lift_ren_freeFrom hT) hK hR]
  | .tuple ts, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllList_eq_of_freeFrom (l := ts) hf hT hK hR]
  | .ref t, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAll_eq_of_freeFrom (t := t) hf hT hK hR]
  | .rawArray t, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAll_eq_of_freeFrom (t := t) hf hT hK hR]
  | .record fs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllFields_eq_of_freeFrom (f := fs) hf hT hK hR]
  | .openRec s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .table s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .row s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .data _ as_, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [renameAll, renameAllVarList_eq_of_freeFrom (v := as_) hf hT hK hR]
  | .refine _ as_ _ u, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAllVarList_eq_of_freeFrom (v := as_) hf.1 hT hK hR,
      renameAll_eq_of_freeFrom (t := u) hf.2 hT hK hR]
  | .union a b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [renameAll, renameAll_eq_of_freeFrom (t := a) hf.1 hT hK hR,
      renameAll_eq_of_freeFrom (t := b) hf.2 hT hK hR]

theorem renameAllRowTail_eq_of_freeFrom :
    ∀ {tl : RowTail} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromRowTail nt nk nr tl = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllRowTail ρT1 ρK1 ρR1 tl = renameAllRowTail ρT2 ρK2 ρR2 tl
  | .closed, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .slush t, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromRowTail] at hf
    simp [renameAllRowTail, renameAll_eq_of_freeFrom (t := t) hf hT hK hR]
  | .rvar r, _, _, _, _, _, _, _, _, _, hf, _, _, hR => by
    simp [freeFromRowTail] at hf
    exact congrArg RowTail.rvar (hR r hf)

theorem renameAllSchema_eq_of_freeFrom :
    ∀ {s : Schema} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromSchema nt nk nr s = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllSchema ρT1 ρK1 ρR1 s = renameAllSchema ρT2 ρK2 ρR2 s
  | .mk es tl _, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromSchema] at hf
    simp [renameAllSchema, renameAllKeyFields_eq_of_freeFrom (es := es) hf.1 hT hK hR,
      renameAllRowTail_eq_of_freeFrom (tl := tl) hf.2 hT hK hR]

theorem renameAllKeyFields_eq_of_freeFrom :
    ∀ {es : List (ColKey × Ty)} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromKeyFields nt nk nr es = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllKeyFields ρT1 ρK1 ρR1 es = renameAllKeyFields ρT2 ρK2 ρR2 es
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: es, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromKeyFields] at hf
    simp [renameAllKeyFields, renameColKey_eq_of_free hK hf.1.1,
      renameAll_eq_of_freeFrom (t := t) hf.1.2 hT hK hR,
      renameAllKeyFields_eq_of_freeFrom (es := es) hf.2 hT hK hR]

theorem renameAllList_eq_of_freeFrom :
    ∀ {l : List Ty} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromList nt nk nr l = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllList ρT1 ρK1 ρR1 l = renameAllList ρT2 ρK2 ρR2 l
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromList] at hf
    simp [renameAllList, renameAll_eq_of_freeFrom (t := x) hf.1 hT hK hR,
      renameAllList_eq_of_freeFrom (l := xs) hf.2 hT hK hR]

theorem renameAllFields_eq_of_freeFrom :
    ∀ {f : List (PString × Ty)} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromFields nt nk nr f = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllFields ρT1 ρK1 ρR1 f = renameAllFields ρT2 ρK2 ρR2 f
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: fs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromFields] at hf
    simp [renameAllFields, renameAll_eq_of_freeFrom (t := t) hf.1 hT hK hR,
      renameAllFields_eq_of_freeFrom (f := fs) hf.2 hT hK hR]

theorem renameAllVarList_eq_of_freeFrom :
    ∀ {v : List (Variance × Ty)} {nt nk nr : Nat} {ρT1 ρT2 ρK1 ρK2 ρR1 ρR2 : Nat → Nat},
      freeFromVars nt nk nr v = true →
      (∀ i < nt, ρT1 i = ρT2 i) → (∀ i < nk, ρK1 i = ρK2 i) → (∀ i < nr, ρR1 i = ρR2 i) →
      renameAllVarList ρT1 ρK1 ρR1 v = renameAllVarList ρT2 ρK2 ρR2 v
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: vs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromVars] at hf
    simp [renameAllVarList, renameAll_eq_of_freeFrom (t := t) hf.1 hT hK hR,
      renameAllVarList_eq_of_freeFrom (v := vs) hf.2 hT hK hR]
end

theorem substColKey_eq_of_free {nk : Nat} {σ1 σ2 : Nat → ColKey} (heq : ∀ i < nk, σ1 i = σ2 i) :
    ∀ {k : ColKey}, freeColKey nk k = true → substColKey σ1 k = substColKey σ2 k
  | .lit _, _ => rfl
  | .kvar i, h => by simp [freeColKey] at h; exact heq i h

theorem substColKeyList_eq_of_free {nk : Nat} {σ1 σ2 : Nat → ColKey} (heq : ∀ i < nk, σ1 i = σ2 i) :
    ∀ {ks : List ColKey}, freeColKeyList nk ks = true → substColKeyList σ1 ks = substColKeyList σ2 ks
  | [], _ => rfl
  | _ :: ks, h => by
    simp [freeColKeyList] at h
    simp [substColKeyList, substColKey_eq_of_free heq h.1, substColKeyList_eq_of_free (ks := ks) heq h.2]

private theorem lift_tySubst_free_100 {nt : Nat} {σ1 σ2 : Nat → Ty} (heq : ∀ i < nt, σ1 i = σ2 i) :
    ∀ i < nt + 1, liftTySubstAll 1 0 0 σ1 i = liftTySubstAll 1 0 0 σ2 i := by
  intro i hlt; cases i with
  | zero => rfl
  | succ j =>
    have hj : j < nt := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftTySubstAll, hnl, heq j hj]

private theorem lift_tySubst_free_010 {nt : Nat} {σ1 σ2 : Nat → Ty} (heq : ∀ i < nt, σ1 i = σ2 i) :
    ∀ i < nt, liftTySubstAll 0 1 0 σ1 i = liftTySubstAll 0 1 0 σ2 i := by
  intro i hi; simp [liftTySubstAll, heq i hi]

private theorem lift_tySubst_free_001 {nt : Nat} {σ1 σ2 : Nat → Ty} (heq : ∀ i < nt, σ1 i = σ2 i) :
    ∀ i < nt, liftTySubstAll 0 0 1 σ1 i = liftTySubstAll 0 0 1 σ2 i := by
  intro i hi; simp [liftTySubstAll, heq i hi]

private theorem lift_keySubst_free_1 {nk : Nat} {σ1 σ2 : Nat → ColKey} (heq : ∀ i < nk, σ1 i = σ2 i) :
    ∀ i < nk + 1, liftKeySubstAll 1 σ1 i = liftKeySubstAll 1 σ2 i := by
  intro i hlt; cases i with
  | zero => rfl
  | succ j =>
    have hj : j < nk := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftKeySubstAll, hnl, heq j hj]

private theorem lift_rowSubst_free_100 {nr : Nat} {σ1 σ2 : Nat → Schema} (heq : ∀ i < nr, σ1 i = σ2 i) :
    ∀ i < nr, liftRowSubstAll 1 0 0 σ1 i = liftRowSubstAll 1 0 0 σ2 i := by
  intro i hi; simp [liftRowSubstAll, heq i hi]

private theorem lift_rowSubst_free_010 {nr : Nat} {σ1 σ2 : Nat → Schema} (heq : ∀ i < nr, σ1 i = σ2 i) :
    ∀ i < nr, liftRowSubstAll 0 1 0 σ1 i = liftRowSubstAll 0 1 0 σ2 i := by
  intro i hi; simp [liftRowSubstAll, heq i hi]

private theorem lift_rowSubst_free_001 {nr : Nat} {σ1 σ2 : Nat → Schema} (heq : ∀ i < nr, σ1 i = σ2 i) :
    ∀ i < nr + 1, liftRowSubstAll 0 0 1 σ1 i = liftRowSubstAll 0 0 1 σ2 i := by
  intro i hlt; cases i with
  | zero => rfl
  | succ j =>
    have hj : j < nr := Nat.lt_of_succ_lt_succ hlt
    have hnl : ¬ (j + 1 < 1) := by omega
    simp [liftRowSubstAll, hnl, heq j hj]

mutual
theorem substAll_eq_of_freeFrom :
    ∀ {t : Ty} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFrom nt nk nr t = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAll σT1 σK1 σR1 t = substAll σT2 σK2 σR2 t
  | .num, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .str, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bool, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .top, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .singStr k, _, _, _, _, _, _, _, _, _, hf, _, hK, _ =>
    congrArg Ty.singStr (substColKey_eq_of_free hK hf)
  | .tvar i, _, _, _, _, _, _, _, _, _, hf, hT, _, _ => by
    simp [freeFrom] at hf; exact hT i hf
  | .arrow ps r, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAllList_eq_of_freeFrom (l := ps) hf.1 hT hK hR,
      substAll_eq_of_freeFrom (t := r) hf.2 hT hK hR]
  | .meth s fn, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAll_eq_of_freeFrom (t := s) hf.1 hT hK hR,
      substAll_eq_of_freeFrom (t := fn) hf.2 hT hK hR]
  | .forall_ b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAll_eq_of_freeFrom (t := b) hf (lift_tySubst_free_100 hT) hK (lift_rowSubst_free_100 hR)]
  | .forallKey av b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substColKeyList_eq_of_free hK hf.1,
      substAll_eq_of_freeFrom (t := b) hf.2 (lift_tySubst_free_010 hT) (lift_keySubst_free_1 hK) (lift_rowSubst_free_010 hR)]
  | .forallRow av b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substColKeyList_eq_of_free hK hf.1,
      substAll_eq_of_freeFrom (t := b) hf.2 (lift_tySubst_free_001 hT) hK (lift_rowSubst_free_001 hR)]
  | .mu b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAll_eq_of_freeFrom (t := b) hf (lift_tySubst_free_100 hT) hK (lift_rowSubst_free_100 hR)]
  | .tuple ts, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllList_eq_of_freeFrom (l := ts) hf hT hK hR]
  | .ref t, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAll_eq_of_freeFrom (t := t) hf hT hK hR]
  | .rawArray t, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAll_eq_of_freeFrom (t := t) hf hT hK hR]
  | .record fs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllFields_eq_of_freeFrom (f := fs) hf hT hK hR]
  | .openRec s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .table s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .row s, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllSchema_eq_of_freeFrom (s := s) hf hT hK hR]
  | .data _ as_, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf; simp [substAll, substAllVarList_eq_of_freeFrom (v := as_) hf hT hK hR]
  | .refine _ as_ _ u, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAllVarList_eq_of_freeFrom (v := as_) hf.1 hT hK hR,
      substAll_eq_of_freeFrom (t := u) hf.2 hT hK hR]
  | .union a b, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFrom] at hf
    simp [substAll, substAll_eq_of_freeFrom (t := a) hf.1 hT hK hR,
      substAll_eq_of_freeFrom (t := b) hf.2 hT hK hR]

theorem substAllSchema_eq_of_freeFrom :
    ∀ {s : Schema} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFromSchema nt nk nr s = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAllSchema σT1 σK1 σR1 s = substAllSchema σT2 σK2 σR2 s
  | .mk es .closed _, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromSchema, freeFromRowTail] at hf
    simp [substAllSchema, substAllKeyFields_eq_of_freeFrom (es := es) hf hT hK hR]
  | .mk es (.slush t) _, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromSchema, freeFromRowTail] at hf
    simp [substAllSchema, substAllKeyFields_eq_of_freeFrom (es := es) hf.1 hT hK hR,
      substAll_eq_of_freeFrom (t := t) hf.2 hT hK hR]
  | .mk es (.rvar r) _, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromSchema, freeFromRowTail] at hf
    simp [substAllSchema, substAllKeyFields_eq_of_freeFrom (es := es) hf.1 hT hK hR, hR r hf.2]

theorem substAllKeyFields_eq_of_freeFrom :
    ∀ {es : List (ColKey × Ty)} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFromKeyFields nt nk nr es = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAllKeyFields σT1 σK1 σR1 es = substAllKeyFields σT2 σK2 σR2 es
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: es, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromKeyFields] at hf
    simp [substAllKeyFields, substColKey_eq_of_free hK hf.1.1,
      substAll_eq_of_freeFrom (t := t) hf.1.2 hT hK hR,
      substAllKeyFields_eq_of_freeFrom (es := es) hf.2 hT hK hR]

theorem substAllList_eq_of_freeFrom :
    ∀ {l : List Ty} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFromList nt nk nr l = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAllList σT1 σK1 σR1 l = substAllList σT2 σK2 σR2 l
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromList] at hf
    simp [substAllList, substAll_eq_of_freeFrom (t := x) hf.1 hT hK hR,
      substAllList_eq_of_freeFrom (l := xs) hf.2 hT hK hR]

theorem substAllFields_eq_of_freeFrom :
    ∀ {f : List (PString × Ty)} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFromFields nt nk nr f = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAllFields σT1 σK1 σR1 f = substAllFields σT2 σK2 σR2 f
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: fs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromFields] at hf
    simp [substAllFields, substAll_eq_of_freeFrom (t := t) hf.1 hT hK hR,
      substAllFields_eq_of_freeFrom (f := fs) hf.2 hT hK hR]

theorem substAllVarList_eq_of_freeFrom :
    ∀ {v : List (Variance × Ty)} {nt nk nr : Nat} {σT1 σT2 : Nat → Ty} {σK1 σK2 : Nat → ColKey} {σR1 σR2 : Nat → Schema},
      freeFromVars nt nk nr v = true →
      (∀ i < nt, σT1 i = σT2 i) → (∀ i < nk, σK1 i = σK2 i) → (∀ i < nr, σR1 i = σR2 i) →
      substAllVarList σT1 σK1 σR1 v = substAllVarList σT2 σK2 σR2 v
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: vs, _, _, _, _, _, _, _, _, _, hf, hT, hK, hR => by
    simp [freeFromVars] at hf
    simp [substAllVarList, substAll_eq_of_freeFrom (t := t) hf.1 hT hK hR,
      substAllVarList_eq_of_freeFrom (v := vs) hf.2 hT hK hR]
end

theorem renameAll_closed {t : Ty} (hf : freeFrom 0 0 0 t = true) (ρT ρK ρR : Nat → Nat) :
    renameAll ρT ρK ρR t = t := by
  calc renameAll ρT ρK ρR t
    _ = renameAll (fun i => i) (fun i => i) (fun i => i) t :=
        renameAll_eq_of_freeFrom hf (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    _ = t := renameAll_id t

theorem substAll_closed {t : Ty} (hf : freeFrom 0 0 0 t = true)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    substAll σT σK σR t = t := by
  calc substAll σT σK σR t
    _ = substAll Ty.tvar ColKey.kvar idRowSubst t :=
        substAll_eq_of_freeFrom hf (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    _ = t := substAll_id t

theorem substTy_eq_of_freeFrom {t : Ty} {lo : Nat} {σ1 σ2 : Nat → Ty}
    (hf : tvarFreeFrom lo t = true) (heq : ∀ i < lo, σ1 i = σ2 i) :
    substTy σ1 t = substTy σ2 t :=
  substAll_eq_of_freeFrom hf heq (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))

theorem lookupField_renameAllFields (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)) (k : PString),
      lookupField (renameAllFields ρT ρK ρR fs) k = (lookupField fs k).map (renameAll ρT ρK ρR)
  | [], _ => rfl
  | (_, _) :: rest, k => by
    simp only [renameAllFields, lookupField]
    split
    · rfl
    · exact lookupField_renameAllFields ρT ρK ρR rest k

theorem lookupField_substAllFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Ty)) (k : PString),
      lookupField (substAllFields σT σK σR fs) k = (lookupField fs k).map (substAll σT σK σR)
  | [], _ => rfl
  | (_, _) :: rest, k => by
    simp only [substAllFields, lookupField]
    split
    · rfl
    · exact lookupField_substAllFields σT σK σR rest k

theorem lookupField_renameTyFields (ρ : Nat → Nat) (fs : List (PString × Ty)) (k : PString) :
    lookupField (renameTyFields ρ fs) k = (lookupField fs k).map (renameTy ρ) :=
  lookupField_renameAllFields ρ (fun i => i) (fun i => i) fs k

theorem lookupField_substTyFields (σ : Nat → Ty) (fs : List (PString × Ty)) (k : PString) :
    lookupField (substTyFields σ fs) k = (lookupField fs k).map (substTy σ) :=
  lookupField_substAllFields σ ColKey.kvar idRowSubst fs k

theorem renameColKey_beq_of_inj {ρK : Nat → Nat} (hinj : ∀ i j, ρK i = ρK j → i = j) :
    ∀ (k1 k2 : ColKey), (renameColKey ρK k1 == renameColKey ρK k2) = (k1 == k2)
  | .lit _, .lit _ => rfl
  | .lit _, .kvar _ => rfl
  | .kvar _, .lit _ => rfl
  | .kvar i, .kvar j => by
    simp only [renameColKey]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ρK i ≠ ρK j := fun h => hij (hinj i j h)
      have hb1 : (ColKey.kvar (ρK i) == ColKey.kvar (ρK j)) = false := by
        cases h : (ColKey.kvar (ρK i) == ColKey.kvar (ρK j))
        · rfl
        · have heq := ColKey.kvar.inj (LawfulBEq.eq_of_beq h)
          exact absurd heq hne
      have hb2 : (ColKey.kvar i == ColKey.kvar j) = false := by
        cases h : (ColKey.kvar i == ColKey.kvar j)
        · rfl
        · have heq := LawfulBEq.eq_of_beq h
          cases heq
          exact absurd rfl hij
      rw [hb1, hb2]

theorem lookupColKey_renameAllKeyFields {ρT ρK ρR : Nat → Nat} (hinj : ∀ i j, ρK i = ρK j → i = j) :
    ∀ (es : List (ColKey × Ty)) (k : ColKey),
      lookupColKey (renameAllKeyFields ρT ρK ρR es) (renameColKey ρK k) =
        (lookupColKey es k).map (renameAll ρT ρK ρR)
  | [], _ => rfl
  | (k', _) :: rest, k => by
    simp only [renameAllKeyFields, lookupColKey, renameColKey_beq_of_inj hinj k' k]
    split
    · rfl
    · exact lookupColKey_renameAllKeyFields hinj rest k


theorem noSurfaceMeth_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), noSurfaceMeth (renameAll ρT ρK ρR t) = noSurfaceMeth t
  | .meth _ _ => rfl
  | .forall_ b => noSurfaceMeth_renameAll (liftTyRen 1 ρT) ρK ρR b
  | .forallKey _ b => noSurfaceMeth_renameAll ρT (liftTyRen 1 ρK) ρR b
  | .forallRow _ b => noSurfaceMeth_renameAll ρT ρK (liftTyRen 1 ρR) b
  | .refine _ _ _ u => noSurfaceMeth_renameAll ρT ρK ρR u
  | .union a b => by
    simp [renameAll, noSurfaceMeth, noSurfaceMeth_renameAll ρT ρK ρR a, noSurfaceMeth_renameAll ρT ρK ρR b]
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ | .arrow _ _ | .mu _
  | .tuple _ | .record _ | .openRec _ | .table _ | .row _ | .ref _ | .rawArray _ | .data _ _ => rfl

theorem nonMethFieldTy_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), nonMethFieldTy (renameAll ρT ρK ρR t) = nonMethFieldTy t
  | .top | .tvar _ | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _ => rfl
  | .mu b => nonMethFieldTy_renameAll (liftTyRen 1 ρT) ρK ρR b
  | .refine _ _ _ u => nonMethFieldTy_renameAll ρT ρK ρR u
  | .union a b => by
    simp [renameAll, nonMethFieldTy, nonMethFieldTy_renameAll ρT ρK ρR a, nonMethFieldTy_renameAll ρT ρK ρR b]
  | .num | .str | .singStr _ | .bool | .nothing | .bot
  | .tuple _ | .record _ | .openRec _ | .table _ | .row _ | .ref _ | .rawArray _ | .data _ _ => rfl

theorem isCallableMethFnTy_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), isCallableMethFnTy (renameAll ρT ρK ρR t) = isCallableMethFnTy t
  | .arrow _ _ => rfl
  | .forall_ b => isCallableMethFnTy_renameAll (liftTyRen 1 ρT) ρK ρR b
  | .forallKey _ b => isCallableMethFnTy_renameAll ρT (liftTyRen 1 ρK) ρR b
  | .forallRow _ b => isCallableMethFnTy_renameAll ρT ρK (liftTyRen 1 ρR) b
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ | .meth _ _ | .mu _
  | .tuple _ | .record _ | .openRec _ | .table _ | .row _ | .ref _ | .rawArray _ | .data _ _ | .refine _ _ _ _ | .union _ _ => rfl

theorem noMuOrTvarOnUnionSpine_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), noMuOrTvarOnUnionSpine (renameAll ρT ρK ρR t) = noMuOrTvarOnUnionSpine t
  | .mu _ | .tvar _ => rfl
  | .union a b => by
    simp [renameAll, noMuOrTvarOnUnionSpine, noMuOrTvarOnUnionSpine_renameAll ρT ρK ρR a, noMuOrTvarOnUnionSpine_renameAll ρT ρK ρR b]
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot
  | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .tuple _ | .record _ | .openRec _ | .table _ | .row _ | .ref _ | .rawArray _ | .data _ _ | .refine _ _ _ _ => rfl

theorem validMethSelfTy_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (t : Ty), validMethSelfTy (renameAll ρT ρK ρR t) = validMethSelfTy t
  | .mu _ => rfl
  | .tvar _ => rfl
  | .union a b => by
    simp [renameAll, validMethSelfTy, noMuOrTvarOnUnionSpine,
      noMuOrTvarOnUnionSpine_renameAll ρT ρK ρR a, noMuOrTvarOnUnionSpine_renameAll ρT ρK ρR b]
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot
  | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .tuple _ | .record _ | .openRec _ | .table _ | .row _ | .ref _ | .rawArray _ | .data _ _ | .refine _ _ _ _ => rfl

theorem noSurfaceMethFields_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)), noSurfaceMethFields (renameAllFields ρT ρK ρR fs) = noSurfaceMethFields fs
  | [] => rfl
  | (_, t) :: rest => by
    simp [renameAllFields, noSurfaceMethFields, noSurfaceMeth_renameAll, noSurfaceMethFields_renameAll ρT ρK ρR rest]

theorem noSurfaceMethKeyFields_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)), noSurfaceMethKeyFields (renameAllKeyFields ρT ρK ρR es) = noSurfaceMethKeyFields es
  | [] => rfl
  | (_, t) :: rest => by
    simp [renameAllKeyFields, noSurfaceMethKeyFields, noSurfaceMeth_renameAll, noSurfaceMethKeyFields_renameAll ρT ρK ρR rest]

theorem allNonMethFields_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)), allNonMethFields (renameAllFields ρT ρK ρR fs) = allNonMethFields fs
  | [] => rfl
  | (_, t) :: rest => by
    simp [renameAllFields, allNonMethFields, nonMethFieldTy_renameAll, allNonMethFields_renameAll ρT ρK ρR rest]

theorem allNonMethKeyFields_renameAll (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)), allNonMethKeyFields (renameAllKeyFields ρT ρK ρR es) = allNonMethKeyFields es
  | [] => rfl
  | (_, t) :: rest => by
    simp [renameAllKeyFields, allNonMethKeyFields, nonMethFieldTy_renameAll, allNonMethKeyFields_renameAll ρT ρK ρR rest]

private theorem noSurfaceMeth_liftTySubstAll (dt dk dr : Nat) {σT : Nat → Ty}
    (hT : ∀ i, noSurfaceMeth (σT i) = true) (i : Nat) :
    noSurfaceMeth (liftTySubstAll dt dk dr σT i) = true := by
  unfold liftTySubstAll
  split
  · rfl
  · unfold shiftAll
    rw [noSurfaceMeth_renameAll]
    exact hT _

private theorem noSurfaceMeth_substAll_aux :
    ∀ {t : Ty} {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema),
      (∀ i, noSurfaceMeth (σT i) = true) →
      noSurfaceMeth t = true →
      noSurfaceMeth (substAll σT σK σR t) = true
  | .tvar i, _, _, _, hT, _ => hT i
  | .meth _ _, _, _, _, _, h => by simp [noSurfaceMeth] at h
  | .forall_ b, _, σK, σR, hT, h =>
    noSurfaceMeth_substAll_aux (t := b) σK (liftRowSubstAll 1 0 0 σR)
      (noSurfaceMeth_liftTySubstAll 1 0 0 hT) h
  | .forallKey _ b, _, σK, σR, hT, h =>
    noSurfaceMeth_substAll_aux (t := b) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR)
      (noSurfaceMeth_liftTySubstAll 0 1 0 hT) h
  | .forallRow _ b, _, σK, σR, hT, h =>
    noSurfaceMeth_substAll_aux (t := b) σK (liftRowSubstAll 0 0 1 σR)
      (noSurfaceMeth_liftTySubstAll 0 0 1 hT) h
  | .refine _ _ _ u, _, σK, σR, hT, h => noSurfaceMeth_substAll_aux (t := u) σK σR hT h
  | .union a b, _, σK, σR, hT, h => by
    simp [noSurfaceMeth] at h
    simp [substAll, noSurfaceMeth,
      noSurfaceMeth_substAll_aux σK σR hT h.1, noSurfaceMeth_substAll_aux σK σR hT h.2]
  | .num, _, _, _, _, _ | .str, _, _, _, _, _ | .singStr _, _, _, _, _, _
  | .bool, _, _, _, _, _ | .nothing, _, _, _, _, _ | .top, _, _, _, _, _ | .bot, _, _, _, _, _
  | .arrow _ _, _, _, _, _, _ | .mu _, _, _, _, _, _ | .tuple _, _, _, _, _, _ | .record _, _, _, _, _, _
  | .openRec _, _, _, _, _, _ | .table _, _, _, _, _, _ | .row _, _, _, _, _, _
  | .ref _, _, _, _, _, _ | .rawArray _, _, _, _, _, _ | .data _ _, _, _, _, _, _ => rfl

theorem noSurfaceMeth_substAll {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hT : ∀ i, noSurfaceMeth (σT i) = true) :
    ∀ {t : Ty}, noSurfaceMeth t = true → noSurfaceMeth (substAll σT σK σR t) = true :=
  fun h => noSurfaceMeth_substAll_aux σK σR hT h

private theorem nonMethFieldTy_substAll_aux :
    ∀ {t : Ty} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      nonMethFieldTy t = true → nonMethFieldTy (substAll σT σK σR t) = true
  | .top, _, _, _, h | .tvar _, _, _, _, h | .arrow _ _, _, _, _, h | .meth _ _, _, _, _, h
  | .forall_ _, _, _, _, h | .forallKey _ _, _, _, _, h | .forallRow _ _, _, _, _, h => by
    simp [nonMethFieldTy] at h
  | .mu b, σT, σK, σR, h =>
    nonMethFieldTy_substAll_aux (t := b) (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) h
  | .refine _ _ _ u, σT, σK, σR, h => nonMethFieldTy_substAll_aux (t := u) σT σK σR h
  | .union a b, σT, σK, σR, h => by
    simp [nonMethFieldTy] at h
    simp [substAll, nonMethFieldTy,
      nonMethFieldTy_substAll_aux σT σK σR h.1, nonMethFieldTy_substAll_aux σT σK σR h.2]
  | .num, _, _, _, _ | .str, _, _, _, _ | .singStr _, _, _, _, _ | .bool, _, _, _, _
  | .nothing, _, _, _, _ | .bot, _, _, _, _ | .tuple _, _, _, _, _ | .record _, _, _, _, _
  | .openRec _, _, _, _, _ | .table _, _, _, _, _ | .row _, _, _, _, _
  | .ref _, _, _, _, _ | .rawArray _, _, _, _, _ | .data _ _, _, _, _, _ => rfl

theorem nonMethFieldTy_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {t : Ty}, nonMethFieldTy t = true → nonMethFieldTy (substAll σT σK σR t) = true :=
  fun h => nonMethFieldTy_substAll_aux σT σK σR h

theorem isCallableMethFnTy_substAll :
    ∀ {t : Ty} (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      isCallableMethFnTy t = true → isCallableMethFnTy (substAll σT σK σR t) = true
  | .arrow _ _, _, _, _, _ => rfl
  | .forall_ b, _, _, _, h => isCallableMethFnTy_substAll (t := b) _ _ _ h
  | .forallKey _ b, _, _, _, h => isCallableMethFnTy_substAll (t := b) _ _ _ h
  | .forallRow _ b, _, _, _, h => isCallableMethFnTy_substAll (t := b) _ _ _ h
  | .num, _, _, _, h | .str, _, _, _, h | .singStr _, _, _, _, h | .bool, _, _, _, h
  | .nothing, _, _, _, h | .top, _, _, _, h | .bot, _, _, _, h | .tvar _, _, _, _, h
  | .meth _ _, _, _, _, h | .mu _, _, _, _, h | .tuple _, _, _, _, h | .record _, _, _, _, h
  | .openRec _, _, _, _, h | .table _, _, _, _, h | .row _, _, _, _, h | .ref _, _, _, _, h
  | .rawArray _, _, _, _, h | .data _ _, _, _, _, h | .refine _ _ _ _, _, _, _, h | .union _ _, _, _, _, h => by
    simp [isCallableMethFnTy] at h
termination_by t => sizeOf t

theorem noMuOrTvarOnUnionSpine_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {t : Ty}, noMuOrTvarOnUnionSpine t = true → noMuOrTvarOnUnionSpine (substAll σT σK σR t) = true
  | .mu _, h | .tvar _, h => by simp [noMuOrTvarOnUnionSpine] at h
  | .union a b, h => by
    simp [noMuOrTvarOnUnionSpine] at h
    simp [substAll, noMuOrTvarOnUnionSpine,
      noMuOrTvarOnUnionSpine_substAll σT σK σR h.1, noMuOrTvarOnUnionSpine_substAll σT σK σR h.2]
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .top, _ | .bot, _
  | .arrow _ _, _ | .meth _ _, _ | .forall_ _, _ | .forallKey _ _, _ | .forallRow _ _, _
  | .tuple _, _ | .record _, _ | .openRec _, _ | .table _, _ | .row _, _ | .ref _, _ | .rawArray _, _ | .data _ _, _ | .refine _ _ _ _, _ => rfl

theorem validMethSelfTy_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {t : Ty}, validMethSelfTy t = true → validMethSelfTy (substAll σT σK σR t) = true
  | .mu _, _ => rfl
  | .tvar _, h => by simp [validMethSelfTy, noMuOrTvarOnUnionSpine] at h
  | .union a b, h => by
    simp [validMethSelfTy, noMuOrTvarOnUnionSpine] at h
    simp [substAll, validMethSelfTy, noMuOrTvarOnUnionSpine,
      noMuOrTvarOnUnionSpine_substAll σT σK σR h.1, noMuOrTvarOnUnionSpine_substAll σT σK σR h.2]
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .top, _ | .bot, _
  | .arrow _ _, _ | .meth _ _, _ | .forall_ _, _ | .forallKey _ _, _ | .forallRow _ _, _
  | .tuple _, _ | .record _, _ | .openRec _, _ | .table _, _ | .row _, _ | .ref _, _ | .rawArray _, _ | .data _ _, _ | .refine _ _ _ _, _ => rfl

theorem noSurfaceMethFields_substAll {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hT : ∀ i, noSurfaceMeth (σT i) = true) :
    ∀ {fs : List (PString × Ty)}, noSurfaceMethFields fs = true → noSurfaceMethFields (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [noSurfaceMethFields] at h
    simp [substAllFields, noSurfaceMethFields, noSurfaceMeth_substAll σK σR hT h.1, noSurfaceMethFields_substAll σK σR hT h.2]

theorem noSurfaceMethKeyFields_substAll {σT : Nat → Ty} (σK : Nat → ColKey) (σR : Nat → Schema)
    (hT : ∀ i, noSurfaceMeth (σT i) = true) :
    ∀ {es : List (ColKey × Ty)}, noSurfaceMethKeyFields es = true → noSurfaceMethKeyFields (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [noSurfaceMethKeyFields] at h
    simp [substAllKeyFields, noSurfaceMethKeyFields, noSurfaceMeth_substAll σK σR hT h.1, noSurfaceMethKeyFields_substAll σK σR hT h.2]

theorem noSurfaceMethKeyFields_append :
    ∀ (es1 es2 : List (ColKey × Ty)),
      noSurfaceMethKeyFields (es1 ++ es2) = (noSurfaceMethKeyFields es1 && noSurfaceMethKeyFields es2)
  | [], _ => rfl
  | (_, t) :: rest, es2 => by
    simp [noSurfaceMethKeyFields, noSurfaceMethKeyFields_append rest es2, Bool.and_assoc]

theorem allNonMethFields_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {fs : List (PString × Ty)}, allNonMethFields fs = true → allNonMethFields (substAllFields σT σK σR fs) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [allNonMethFields] at h
    simp [substAllFields, allNonMethFields, nonMethFieldTy_substAll σT σK σR h.1, allNonMethFields_substAll σT σK σR h.2]

theorem allNonMethKeyFields_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {es : List (ColKey × Ty)}, allNonMethKeyFields es = true → allNonMethKeyFields (substAllKeyFields σT σK σR es) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [allNonMethKeyFields] at h
    simp [substAllKeyFields, allNonMethKeyFields, nonMethFieldTy_substAll σT σK σR h.1, allNonMethKeyFields_substAll σT σK σR h.2]

theorem lookupColKey_append (es1 es2 : List (ColKey × Ty)) (k : ColKey) :
    lookupColKey (es1 ++ es2) k =
      match lookupColKey es1 k with
      | some t => some t
      | none => lookupColKey es2 k := by
  induction es1 with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | mk k' t' =>
      simp only [List.cons_append, lookupColKey]
      split
      · rfl
      · exact ih

mutual
inductive Sub : Ty → Ty → Prop where
  | sub_refl {t} : Sub t t
  | sub_bot {t} : Sub .bot t
  | sub_top {t} : noSurfaceMeth t = true → Sub t .top
  | sub_sing_str {k} : Sub (.singStr k) .str
  | sub_arrow {ps1 ps2 r1 r2} :
      SubContraList ps1 ps2 →
      Sub r1 r2 →
      Sub (.arrow ps1 r1) (.arrow ps2 r2)
  | sub_meth {s1 s2 fn1 fn2} :
      Sub s2 s1 →
      Sub fn1 fn2 →
      Sub (.meth s1 fn1) (.meth s2 fn2)
  | sub_forall {b1 b2} :
      Sub b1 b2 →
      Sub (.forall_ b1) (.forall_ b2)
  | sub_forallKey {avoid b1 b2} :
      Sub b1 b2 →
      Sub (.forallKey avoid b1) (.forallKey avoid b2)
  | sub_forallRow {avoid b1 b2} :
      Sub b1 b2 →
      Sub (.forallRow avoid b1) (.forallRow avoid b2)
  | sub_tuple {ts1 ts2} :
      SubCovList ts1 ts2 →
      Sub (.tuple ts1) (.tuple ts2)
  | sub_ref {t1 t2} :
      Sub t1 t2 →
      Sub t2 t1 →
      Sub (.ref t1) (.ref t2)
  | sub_rawArray {t1 t2} :
      Sub t1 t2 →
      Sub t2 t1 →
      Sub (.rawArray t1) (.rawArray t2)
  | sub_data {id args1 args2} :
      SubDataArgs args1 args2 →
      Sub (.data id args1) (.data id args2)
  | sub_refine_unfold {id args vas u t} :
      Sub u t →
      Sub (.refine id args vas u) t
  | sub_refine_same {id args1 args2 vas1 vas2 u1 u2} :
      SubDataArgs args1 args2 →
      Sub u1 u2 →
      Sub (.refine id args1 vas1 u1) (.refine id args2 vas2 u2)
  | sub_record {fs1 fs2} :
      SubRecFields fs1 fs2 →
      Sub (.record fs1) (.record fs2)
  | sub_record_cov {fs1 fs2} :
      SubCovFields fs1 fs2 →
      Sub (.record fs1) (.record fs2)
  | sub_table {s1 s2} :
      SubSchema s1 s2 →
      Sub (.table s1) (.table s2)
  | sub_row {s1 s2} :
      SubSchema (s1.withOrdered false) (s2.withOrdered false) →
      Sub (.row s1) (.row s2)
  | sub_open_same {es1 es2 tl ord1 ord2} :
      noSurfaceMethKeyFields es1 = true →
      noSurfaceMethKeyFields es2 = true →
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SubKeyLookupInv es1 es2 →
      Sub (.openRec (.mk es1 tl ord1)) (.openRec (.mk es2 tl ord2))
  | sub_open_closed_inv {s1 es2 ord2} :
      noSurfaceMethKeyFields s1.entries = true →
      noSurfaceMethKeyFields es2 = true →
      SubKeyLookupInv s1.entries es2 →
      Sub (.openRec s1) (.openRec (.mk es2 .closed ord2))
  | sub_open_closed_cov {s1 es2 ord2} :
      noSurfaceMethKeyFields s1.entries = true →
      allNonMethKeyFields es2 = true →
      SubKeyLookup s1.entries es2 →
      Sub (.openRec s1) (.openRec (.mk es2 .closed ord2))
  | sub_rec_to_open {fs es ord} :
      noSurfaceMethKeyFields es = true →
      SubLitKeyObj fs es es →
      Sub (.record fs) (.openRec (.mk es .closed ord))
  | sub_open_to_rec {s fs} :
      noSurfaceMethKeyFields s.entries = true →
      allNonMethFields fs = true →
      SubOpenToRec s.entries fs →
      Sub (.openRec s) (.record fs)
  | sub_union_l {t u1 u2} :
      Sub t u1 →
      Sub t (.union u1 u2)
  | sub_union_r {t u1 u2} :
      Sub t u2 →
      Sub t (.union u1 u2)
  | sub_union_elim {t1 t2 u} :
      Sub t1 u →
      Sub t2 u →
      Sub (.union t1 t2) u
  | sub_trans {t1 t2 t3} :
      Sub t1 t2 →
      Sub t2 t3 →
      Sub t1 t3

inductive SubCovList : List Ty → List Ty → Prop where
  | nil : SubCovList [] []
  | cons {a b as_ bs} : Sub a b → SubCovList as_ bs → SubCovList (a :: as_) (b :: bs)

inductive SubContraList : List Ty → List Ty → Prop where
  | nil : SubContraList [] []
  | cons {a b as_ bs} : Sub b a → SubContraList as_ bs → SubContraList (a :: as_) (b :: bs)

inductive SubDataArgs : List (Variance × Ty) → List (Variance × Ty) → Prop where
  | nil : SubDataArgs [] []
  | cons_cov {t1 t2 as1 as2} : Sub t1 t2 → SubDataArgs as1 as2 → SubDataArgs ((.cov, t1) :: as1) ((.cov, t2) :: as2)
  | cons_contra {t1 t2 as1 as2} : Sub t2 t1 → SubDataArgs as1 as2 → SubDataArgs ((.contra, t1) :: as1) ((.contra, t2) :: as2)
  | cons_inv {t1 t2 as1 as2} : Sub t1 t2 → Sub t2 t1 → SubDataArgs as1 as2 → SubDataArgs ((.inv, t1) :: as1) ((.inv, t2) :: as2)
  | cons_bivar {t1 t2 as1 as2} : SubDataArgs as1 as2 → SubDataArgs ((.bivar, t1) :: as1) ((.bivar, t2) :: as2)

inductive SubCovFields : List (PString × Ty) → List (PString × Ty) → Prop where
  | nil : SubCovFields [] []
  | cons {k t1 t2 r1 r2} : Sub t1 t2 → SubCovFields r1 r2 → SubCovFields ((k, t1) :: r1) ((k, t2) :: r2)

inductive SubRecFields : List (PString × Ty) → List (PString × Ty) → Prop where
  | nil {fs1} : SubRecFields fs1 []
  | cons_keep {fs1 k t1 t2 rest} :
      lookupField fs1 k = some t1 →
      Sub t1 t2 →
      SubRecFields fs1 rest →
      SubRecFields fs1 ((k, t2) :: rest)

inductive SubLitKeyObj : List (PString × Ty) → List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {fs1 esFull} : SubLitKeyObj fs1 esFull []
  | cons_keep {fs1 esFull str2 t1 t2 rest} :
      lookupField fs1 str2 = some t1 →
      Sub t1 t2 →
      SubLitKeyObj fs1 esFull rest →
      SubLitKeyObj fs1 esFull ((.lit str2, t2) :: rest)
  | cons_erase_direct {fs1 esFull str2 t1 selfTy fnTy t2 rest} :
      lookupField fs1 str2 = some t1 →
      Sub t1 (.meth selfTy fnTy) →
      Sub (.openRec (.mk esFull .closed false)) selfTy →
      Sub fnTy t2 →
      SubLitKeyObj fs1 esFull rest →
      SubLitKeyObj fs1 esFull ((.lit str2, t2) :: rest)
  | cons_erase_mu {fs1 esFull str2 t1 selfTy fnTy muBody t2 rest} :
      lookupField fs1 str2 = some t1 →
      Sub t1 (.meth selfTy fnTy) →
      Sub (.mu muBody) selfTy →
      Sub (.openRec (.mk esFull .closed false)) (substTy0 (.mu muBody) muBody) →
      Sub fnTy t2 →
      SubLitKeyObj fs1 esFull rest →
      SubLitKeyObj fs1 esFull ((.lit str2, t2) :: rest)

inductive SubOpenToRec : List (ColKey × Ty) → List (PString × Ty) → Prop where
  | nil {es1} : SubOpenToRec es1 []
  | cons {es1 k t1 t2 rest} :
      lookupColKey es1 (.lit k) = some t1 →
      Sub t1 t2 →
      SubOpenToRec es1 rest →
      SubOpenToRec es1 ((k, t2) :: rest)

inductive SubKeyLookup : List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {es1} : SubKeyLookup es1 []
  | cons {es1 k2 t1 t2 rest} :
      lookupColKey es1 k2 = some t1 →
      Sub t1 t2 →
      SubKeyLookup es1 rest →
      SubKeyLookup es1 ((k2, t2) :: rest)

inductive SubKeyLookupInv : List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {es1} : SubKeyLookupInv es1 []
  | cons {es1 k2 t1 t2 rest} :
      lookupColKey es1 k2 = some t1 →
      Sub t1 t2 →
      Sub t2 t1 →
      SubKeyLookupInv es1 rest →
      SubKeyLookupInv es1 ((k2, t2) :: rest)

inductive SubSlushDropped : List (ColKey × Ty) → List (ColKey × Ty) → Ty → List (ColKey × Ty) → Prop where
  | nil {es1 es2 u2} : SubSlushDropped es1 es2 u2 []
  | cons_present {es1 es2 u2 k1 t0 rest} :
      (lookupColKey es2 k1).isSome = true →
      SubSlushDropped es1 es2 u2 rest →
      SubSlushDropped es1 es2 u2 ((k1, t0) :: rest)
  | cons_dropped {es1 es2 u2 k1 t0 t1 rest} :
      lookupColKey es2 k1 = none →
      lookupColKey es1 k1 = some t1 →
      Sub t1 u2 →
      SubSlushDropped es1 es2 u2 rest →
      SubSlushDropped es1 es2 u2 ((k1, t0) :: rest)

inductive SubTailSlush : RowTail → Ty → Prop where
  | closed {u2} : SubTailSlush .closed u2
  | slush {u1 u2} : Sub u1 u2 → SubTailSlush (.slush u1) u2
  | rvar {r u2} : Sub .top u2 → SubTailSlush (.rvar r) u2

inductive SubSchema : Schema → Schema → Prop where
  | refl {s} : SubSchema s s
  | ordered {es1 es2} :
      es1.map Prod.fst = es2.map Prod.fst →
      SubCovList (es1.map Prod.snd) (es2.map Prod.snd) →
      SubSchema (.mk es1 .closed true) (.mk es2 .closed true)
  | unordered_closed {es1 es2 ord1} :
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SubKeyLookup es1 es2 →
      SubSchema (.mk es1 .closed ord1) (.mk es2 .closed false)
  | unordered_rvar {es1 es2 ord1 r} :
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SubKeyLookup es1 es2 →
      SubSchema (.mk es1 (.rvar r) ord1) (.mk es2 (.rvar r) false)
  | unordered_slush {es1 es2 tl1 ord1 u2} :
      SubKeyLookup es1 es2 →
      SubSlushDropped es1 es2 u2 es1 →
      SubTailSlush tl1 u2 →
      SubSchema (.mk es1 tl1 ord1) (.mk es2 (.slush u2) false)
end

abbrev SchemaSub : Schema → Schema → Prop := SubSchema

def ValidSelf (recTy selfTy : Ty) : Prop :=
  Sub recTy selfTy ∨ ∃ muBody, Sub (.mu muBody) selfTy ∧ Sub recTy (substTy0 (.mu muBody) muBody)

theorem sub_trans {t1 t2 t3 : Ty} (h12 : Sub t1 t2) (h23 : Sub t2 t3) : Sub t1 t3 :=
  .sub_trans h12 h23

private def canBeArrowLike : Ty → Bool
  | .arrow _ _ => true
  | .top => true
  | .refine _ _ _ u => canBeArrowLike u
  | .union a b => canBeArrowLike a || canBeArrowLike b
  | _ => false

private theorem sub_preserves_arrowLike {t u : Ty} (h : Sub t u) :
    canBeArrowLike t = true → canBeArrowLike u = true := by
  refine Sub.rec
    (motive_1 := fun t u _ => canBeArrowLike t = true → canBeArrowLike u = true)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True)
    (motive_8 := fun _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True)
    (motive_13 := fun _ _ _ => True)
    (fun h => h)
    (fun h => by simp [canBeArrowLike] at h)
    (fun _ _ => rfl)
    (fun h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ ih ht => ih ht)
    (fun _ _ _ ihu ht => ihu ht)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ _ _ _ h => by simp [canBeArrowLike] at h)
    (fun _ ih ht => by simp [canBeArrowLike, ih ht])
    (fun _ ih ht => by simp [canBeArrowLike, ih ht])
    (fun _ _ ih1 ih2 ht => by
      simp [canBeArrowLike] at ht
      cases ht with
      | inl h1 => exact ih1 h1
      | inr h2 => exact ih2 h2)
    (fun _ _ ih1 ih2 ht => ih2 (ih1 ht))
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    trivial (fun _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    h

theorem not_sub_arrow_meth {ps1 : List Ty} {r1 s2 fn2 : Ty}
    (h : Sub (.arrow ps1 r1) (.meth s2 fn2)) : False := by
  have hc := sub_preserves_arrowLike h rfl
  simp [canBeArrowLike] at hc

private def canReachMeth : Ty → Bool
  | .bot => true
  | .meth _ _ => true
  | .refine _ _ _ u => canReachMeth u
  | .union a b => canReachMeth a && canReachMeth b
  | _ => false

private theorem sub_reflects_canReachMeth {t u : Ty} (h : Sub t u) :
    canReachMeth u = true → canReachMeth t = true := by
  refine Sub.rec
    (motive_1 := fun t u _ => canReachMeth u = true → canReachMeth t = true)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True)
    (motive_8 := fun _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True)
    (motive_13 := fun _ _ _ => True)
    (fun h => h)
    (fun _ => rfl)
    (fun _ h => by simp [canReachMeth] at h)
    (fun h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ ih hu => ih hu)
    (fun _ _ _ ihu hu => ihu hu)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ h => by simp [canReachMeth] at h)
    (fun _ _ _ _ h => by simp [canReachMeth] at h)
    (fun _ ih hu => by simp [canReachMeth] at hu; exact ih hu.1)
    (fun _ ih hu => by simp [canReachMeth] at hu; exact ih hu.2)
    (fun _ _ ih1 ih2 hu => by simp [canReachMeth, ih1 hu, ih2 hu])
    (fun _ _ ih1 ih2 hu => ih1 (ih2 hu))
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    trivial (fun _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    h

private theorem bot_of_canReachMeth_noSurfaceMeth :
    ∀ {t : Ty}, canReachMeth t = true → noSurfaceMeth t = true → Sub t .bot
  | .bot, _, _ => .sub_refl
  | .meth _ _, _, hnm => by simp [noSurfaceMeth] at hnm
  | .refine _ _ _ _, hcr, hnm => .sub_refine_unfold (bot_of_canReachMeth_noSurfaceMeth hcr hnm)
  | .union a b, hcr, hnm => by
    simp [canReachMeth] at hcr
    simp [noSurfaceMeth] at hnm
    exact .sub_union_elim
      (bot_of_canReachMeth_noSurfaceMeth hcr.1 hnm.1)
      (bot_of_canReachMeth_noSurfaceMeth hcr.2 hnm.2)
  | .num, hcr, _ | .str, hcr, _ | .singStr _, hcr, _ | .bool, hcr, _
  | .nothing, hcr, _ | .top, hcr, _ | .tvar _, hcr, _
  | .arrow _ _, hcr, _ | .forall_ _, hcr, _ | .forallKey _ _, hcr, _
  | .forallRow _ _, hcr, _ | .mu _, hcr, _ | .tuple _, hcr, _
  | .record _, hcr, _ | .openRec _, hcr, _ | .table _, hcr, _
  | .row _, hcr, _ | .ref _, hcr, _ | .rawArray _, hcr, _ | .data _ _, hcr, _ => by simp [canReachMeth] at hcr

theorem sub_to_meth_of_noSurfaceMeth {t s fn : Ty}
    (hsub : Sub t (.meth s fn)) (hnm : noSurfaceMeth t = true) : Sub t .bot :=
  bot_of_canReachMeth_noSurfaceMeth (sub_reflects_canReachMeth hsub rfl) hnm

inductive DataArgSub : (Variance × Ty) → (Variance × Ty) → Prop where
  | cov {t1 t2} : Sub t1 t2 → DataArgSub (.cov, t1) (.cov, t2)
  | contra {t1 t2} : Sub t2 t1 → DataArgSub (.contra, t1) (.contra, t2)
  | inv {t1 t2} : Sub t1 t2 → Sub t2 t1 → DataArgSub (.inv, t1) (.inv, t2)
  | bivar {t1 t2} : DataArgSub (.bivar, t1) (.bivar, t2)

theorem subCovList_refl : ∀ (ts : List Ty), SubCovList ts ts
  | [] => .nil
  | _ :: rest => .cons .sub_refl (subCovList_refl rest)

theorem subCovList_trans :
    ∀ {xs ys zs : List Ty}, SubCovList xs ys → SubCovList ys zs → SubCovList xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sub_trans h1 h2) (subCovList_trans hs1 hs2)

theorem subCovList_to_forall2 :
    ∀ {xs ys : List Ty}, SubCovList xs ys → List.Forall₂ Sub xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subCovList_to_forall2 hs)

theorem forall2_to_subCovList :
    ∀ {xs ys : List Ty}, List.Forall₂ Sub xs ys → SubCovList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall2_to_subCovList hs)

theorem subContraList_to_forall2 :
    ∀ {xs ys : List Ty}, SubContraList xs ys → List.Forall₂ (fun a b => Sub b a) xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subContraList_to_forall2 hs)

theorem forall2_to_subContraList :
    ∀ {xs ys : List Ty}, List.Forall₂ (fun a b => Sub b a) xs ys → SubContraList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall2_to_subContraList hs)

theorem subCovList_to_contra :
    ∀ {xs ys : List Ty}, SubCovList ys xs → SubContraList xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (subCovList_to_contra hs)

theorem subDataArgs_to_forall2 :
    ∀ {xs ys : List (Variance × Ty)}, SubDataArgs xs ys → List.Forall₂ DataArgSub xs ys
  | [], [], .nil => .nil
  | _, _, .cons_cov h hs => .cons (.cov h) (subDataArgs_to_forall2 hs)
  | _, _, .cons_contra h hs => .cons (.contra h) (subDataArgs_to_forall2 hs)
  | _, _, .cons_inv h1 h2 hs => .cons (.inv h1 h2) (subDataArgs_to_forall2 hs)
  | _, _, .cons_bivar hs => .cons .bivar (subDataArgs_to_forall2 hs)

theorem forall2_to_subDataArgs :
    ∀ {xs ys : List (Variance × Ty)}, List.Forall₂ DataArgSub xs ys → SubDataArgs xs ys
  | [], [], .nil => .nil
  | _, _, .cons (.cov h) hs => .cons_cov h (forall2_to_subDataArgs hs)
  | _, _, .cons (.contra h) hs => .cons_contra h (forall2_to_subDataArgs hs)
  | _, _, .cons (.inv h1 h2) hs => .cons_inv h1 h2 (forall2_to_subDataArgs hs)
  | _, _, .cons .bivar hs => .cons_bivar (forall2_to_subDataArgs hs)

theorem validSelf_contra_cov {r1 r2 s1 s2 : Ty}
    (hr : Sub r1 r2) (hs : Sub s1 s2) (hv : ValidSelf r2 s1) : ValidSelf r1 s2 := by
  rcases hv with hdir | ⟨muBody, hmu, hunf⟩
  · exact Or.inl (.sub_trans hr (.sub_trans hdir hs))
  · exact Or.inr ⟨muBody, .sub_trans hmu hs, .sub_trans hr hunf⟩

theorem subOpenToRec_to_forall :
    ∀ {es1 : List (ColKey × Ty)} {fs2 : List (PString × Ty)}, SubOpenToRec es1 fs2 →
      ∀ k t2, lookupField fs2 k = some t2 → ∃ t1, lookupColKey es1 (.lit k) = some t1 ∧ Sub t1 t2
  | _, [], .nil, _, _, h => by simp [lookupField] at h
  | _, (k', _) :: _, .cons hlk hsub hrest, k, t2, h => by
    simp only [lookupField] at h
    split at h
    · rename_i heq
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; cases h
      exact ⟨_, hlk, hsub⟩
    · exact subOpenToRec_to_forall hrest k t2 h

theorem subKeyLookup_to_forall :
    ∀ {es1 es2 : List (ColKey × Ty)}, SubKeyLookup es1 es2 →
      ∀ k2 t2, (k2, t2) ∈ es2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ Sub t1 t2
  | _, [], .nil, _, _, hm => by cases hm
  | _, (_, _) :: _, .cons hlk hsub hrest, k2, t2, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk, hsub⟩
    | inr h => exact subKeyLookup_to_forall hrest k2 t2 h

theorem subKeyLookupInv_to_forall :
    ∀ {es1 es2 : List (ColKey × Ty)}, SubKeyLookupInv es1 es2 →
      ∀ k2 t2, (k2, t2) ∈ es2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ Sub t1 t2 ∧ Sub t2 t1
  | _, [], .nil, _, _, hm => by cases hm
  | _, (_, _) :: _, .cons hlk hsub1 hsub2 hrest, k2, t2, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk, hsub1, hsub2⟩
    | inr h => exact subKeyLookupInv_to_forall hrest k2 t2 h

theorem forall_to_subKeyLookup (es1 : List (ColKey × Ty)) :
    ∀ (es2 : List (ColKey × Ty)),
      (∀ k2 t2, (k2, t2) ∈ es2 → ∃ t1, lookupColKey es1 k2 = some t1 ∧ Sub t1 t2) →
      SubKeyLookup es1 es2
  | [], _ => .nil
  | (k2, t2) :: rest, hall => by
    obtain ⟨t1, hlk, hsub⟩ := hall k2 t2 List.mem_cons_self
    exact .cons hlk hsub (forall_to_subKeyLookup es1 rest (fun k t hm => hall k t (List.mem_cons_of_mem _ hm)))

private theorem subSlushDropped_mem_inv {es1 es2 : List (ColKey × Ty)} {u2 : Ty} :
    ∀ {rem : List (ColKey × Ty)},
      SubSlushDropped es1 es2 u2 rem →
      ∀ {k1 t0}, (k1, t0) ∈ rem → lookupColKey es2 k1 = none →
      ∃ t1, lookupColKey es1 k1 = some t1 ∧ Sub t1 u2
  | [], .nil, _, _, hm, _ => by cases hm
  | (_, _) :: _, .cons_present hp hrest, _, _, hm, hnone => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; simp [hnone] at hp
    | inr h => exact subSlushDropped_mem_inv hrest h hnone
  | (_, _) :: _, .cons_dropped _ hlk1 hsub hrest, _, _, hm, hnone => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact ⟨_, hlk1, hsub⟩
    | inr h => exact subSlushDropped_mem_inv hrest h hnone

theorem subSlushDropped_to_forall {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hd : SubSlushDropped es1 es2 u2 es1) :
    ∀ k1 t1, lookupColKey es1 k1 = some t1 → lookupColKey es2 k1 = none → Sub t1 u2 := by
  intro k1 t1 hlk1 hnone
  obtain ⟨t1', hlk1', hsub⟩ := subSlushDropped_mem_inv hd (lookupColKey_mem hlk1) hnone
  rw [hlk1] at hlk1'
  cases hlk1'
  exact hsub

theorem forall_to_subSlushDropped_aux {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hall : ∀ k1 t1, lookupColKey es1 k1 = some t1 → lookupColKey es2 k1 = none → Sub t1 u2) :
    ∀ (rem : List (ColKey × Ty)), (∀ p ∈ rem, p ∈ es1) → SubSlushDropped es1 es2 u2 rem
  | [], _ => .nil
  | (k1, t0) :: rest, hsub_mem => by
    have htail := forall_to_subSlushDropped_aux hall rest (fun p hp => hsub_mem p (List.mem_cons_of_mem _ hp))
    cases hlk2 : lookupColKey es2 k1 with
    | some _ => exact .cons_present (by simp [hlk2]) htail
    | none =>
      have hm1 : (k1, t0) ∈ es1 := hsub_mem (k1, t0) List.mem_cons_self
      obtain ⟨t1, hlk1⟩ := lookupColKey_some_of_mem hm1
      exact .cons_dropped hlk2 hlk1 (hall k1 t1 hlk1 hlk2) htail

theorem forall_to_subSlushDropped {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hall : ∀ k1 t1, lookupColKey es1 k1 = some t1 → lookupColKey es2 k1 = none → Sub t1 u2) :
    SubSlushDropped es1 es2 u2 es1 :=
  forall_to_subSlushDropped_aux hall es1 (fun _ h => h)

private theorem ordered_lookupColKey :
    ∀ {es1 es2 : List (ColKey × Ty)},
      es1.map Prod.fst = es2.map Prod.fst →
      SubCovList (es1.map Prod.snd) (es2.map Prod.snd) →
      ∀ k t2, lookupColKey es2 k = some t2 → ∃ t1, lookupColKey es1 k = some t1 ∧ Sub t1 t2
  | [], [], _, _, _, _, hlk => by simp [lookupColKey] at hlk
  | _ :: _, [], hk, _, _, _, _ => by simp at hk
  | [], _ :: _, hk, _, _, _, _ => by simp at hk
  | (k1, v1) :: r1, (k2, v2) :: r2, hk, .cons hsub hcov, k, t2, hlk => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    simp only [lookupColKey] at hlk ⊢
    by_cases heq : (k1 == k) = true
    · simp [heq] at hlk ⊢
      subst hlk
      exact hsub
    · simp [heq] at hlk ⊢
      exact ordered_lookupColKey hr_eq hcov k t2 hlk

private theorem ordered_isSome_lookup :
    ∀ {es1 es2 : List (ColKey × Ty)},
      es1.map Prod.fst = es2.map Prod.fst →
      ∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true
  | [], [], _, _, hm => by cases hm
  | _ :: _, [], hk, _, _ => by simp at hk
  | [], _ :: _, hk, _, _ => by simp at hk
  | (k1, _) :: r1, (k2, _) :: r2, hk, p, hm => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    simp only [lookupColKey]
    cases List.mem_cons.mp hm with
    | inl h => subst h; simp
    | inr h =>
      split
      · rfl
      · exact ordered_isSome_lookup hr_eq p h

theorem subSchema_lookup_of_lookup {es1 es2 : List (ColKey × Ty)} {tl1 tl2 : RowTail} {ord1 ord2 : Bool}
    (hs : SubSchema (.mk es1 tl1 ord1) (.mk es2 tl2 ord2)) :
    ∀ k t2, lookupColKey es2 k = some t2 → ∃ t1, lookupColKey es1 k = some t1 ∧ Sub t1 t2 := by
  intro k t2 hlk2
  cases hs with
  | refl => exact ⟨t2, hlk2, .sub_refl⟩
  | ordered hk hcov => exact ordered_lookupColKey hk hcov k t2 hlk2
  | unordered_closed _ hkl => exact subKeyLookup_to_forall hkl k t2 (lookupColKey_mem hlk2)
  | unordered_rvar _ hkl => exact subKeyLookup_to_forall hkl k t2 (lookupColKey_mem hlk2)
  | unordered_slush hkl _ _ => exact subKeyLookup_to_forall hkl k t2 (lookupColKey_mem hlk2)

theorem subSchema_trans {s1 s2 s3 : Schema}
    (h12 : SubSchema s1 s2) (h23 : SubSchema s2 s3) : SubSchema s1 s3 := by
  cases h12 with
  | refl => exact h23
  | @ordered es1 es2 hk12 hcov12 =>
    cases h23 with
    | refl => exact .ordered hk12 hcov12
    | ordered hk23 hcov23 =>
      exact .ordered (hk12.trans hk23) (subCovList_trans hcov12 hcov23)
    | @unordered_closed _ es3 _ hpres23 hkl23 =>
      refine .unordered_closed ?_ ?_
      · intro p hp1
        have hs2 := ordered_isSome_lookup hk12 p hp1
        cases hlk2 : lookupColKey es2 p.1 with
        | none => simp [hlk2] at hs2
        | some t2 => exact hpres23 (p.1, t2) (lookupColKey_mem hlk2)
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := ordered_lookupColKey hk12 hcov12 k3 t2 hlk2
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
    | @unordered_slush _ es3 _ _ u3 hkl23 hd23 htl23 =>
      refine .unordered_slush ?_ ?_ .closed
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := ordered_lookupColKey hk12 hcov12 k3 t2 hlk2
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
      · refine forall_to_subSlushDropped (fun k1 t1 hlk1 hnone3 => ?_)
        have hs2 := ordered_isSome_lookup hk12 (k1, t1) (lookupColKey_mem hlk1)
        cases hlk2 : lookupColKey es2 k1 with
        | none => simp [hlk2] at hs2
        | some t2 =>
          obtain ⟨t1', hlk1', hsub12⟩ := ordered_lookupColKey hk12 hcov12 k1 t2 hlk2
          rw [hlk1] at hlk1'; cases hlk1'
          exact .sub_trans hsub12 (subSlushDropped_to_forall hd23 k1 t2 hlk2 hnone3)
  | @unordered_closed es1 es2 ord1 hpres12 hkl12 =>
    cases h23 with
    | refl => exact .unordered_closed hpres12 hkl12
    | @unordered_closed _ es3 _ hpres23 hkl23 =>
      refine .unordered_closed ?_ ?_
      · intro p hp1
        have hs2 := hpres12 p hp1
        cases hlk2 : lookupColKey es2 p.1 with
        | none => simp [hlk2] at hs2
        | some t2 => exact hpres23 (p.1, t2) (lookupColKey_mem hlk2)
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := subKeyLookup_to_forall hkl12 k3 t2 (lookupColKey_mem hlk2)
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
    | @unordered_slush _ es3 _ _ u3 hkl23 hd23 _ =>
      refine .unordered_slush ?_ ?_ .closed
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := subKeyLookup_to_forall hkl12 k3 t2 (lookupColKey_mem hlk2)
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
      · refine forall_to_subSlushDropped (fun k1 t1 hlk1 hnone3 => ?_)
        have hs2 := hpres12 (k1, t1) (lookupColKey_mem hlk1)
        cases hlk2 : lookupColKey es2 k1 with
        | none => simp [hlk2] at hs2
        | some t2 =>
          obtain ⟨t1', hlk1', hsub12⟩ := subKeyLookup_to_forall hkl12 k1 t2 (lookupColKey_mem hlk2)
          rw [hlk1] at hlk1'; cases hlk1'
          exact .sub_trans hsub12 (subSlushDropped_to_forall hd23 k1 t2 hlk2 hnone3)
  | @unordered_rvar es1 es2 ord1 r hpres12 hkl12 =>
    cases h23 with
    | refl => exact .unordered_rvar hpres12 hkl12
    | @unordered_rvar _ es3 _ _ hpres23 hkl23 =>
      refine .unordered_rvar ?_ ?_
      · intro p hp1
        have hs2 := hpres12 p hp1
        cases hlk2 : lookupColKey es2 p.1 with
        | none => simp [hlk2] at hs2
        | some t2 => exact hpres23 (p.1, t2) (lookupColKey_mem hlk2)
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := subKeyLookup_to_forall hkl12 k3 t2 (lookupColKey_mem hlk2)
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
    | @unordered_slush _ es3 _ _ u3 hkl23 hd23 htl23 =>
      refine .unordered_slush ?_ ?_ htl23
      · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
        obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
        obtain ⟨t1, hlk1, hsub12⟩ := subKeyLookup_to_forall hkl12 k3 t2 (lookupColKey_mem hlk2)
        exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
      · refine forall_to_subSlushDropped (fun k1 t1 hlk1 hnone3 => ?_)
        have hs2 := hpres12 (k1, t1) (lookupColKey_mem hlk1)
        cases hlk2 : lookupColKey es2 k1 with
        | none => simp [hlk2] at hs2
        | some t2 =>
          obtain ⟨t1', hlk1', hsub12⟩ := subKeyLookup_to_forall hkl12 k1 t2 (lookupColKey_mem hlk2)
          rw [hlk1] at hlk1'; cases hlk1'
          exact .sub_trans hsub12 (subSlushDropped_to_forall hd23 k1 t2 hlk2 hnone3)
  | @unordered_slush es1 es2 tl1 ord1 u2 hkl12 hd12 htl12 =>
    cases h23 with
    | refl => exact .unordered_slush hkl12 hd12 htl12
    | @unordered_slush _ es3 _ _ u3 hkl23 hd23 htl23 =>
      cases htl23 with
      | slush hu23 =>
        refine .unordered_slush ?_ ?_ ?_
        · refine forall_to_subKeyLookup es1 es3 (fun k3 t3 hm3 => ?_)
          obtain ⟨t2, hlk2, hsub23⟩ := subKeyLookup_to_forall hkl23 k3 t3 hm3
          obtain ⟨t1, hlk1, hsub12⟩ := subKeyLookup_to_forall hkl12 k3 t2 (lookupColKey_mem hlk2)
          exact ⟨t1, hlk1, .sub_trans hsub12 hsub23⟩
        · refine forall_to_subSlushDropped (fun k1 t1 hlk1 hnone3 => ?_)
          cases hlk2 : lookupColKey es2 k1 with
          | none => exact .sub_trans (subSlushDropped_to_forall hd12 k1 t1 hlk1 hlk2) hu23
          | some t2 =>
            obtain ⟨t1', hlk1', hsub12⟩ := subKeyLookup_to_forall hkl12 k1 t2 (lookupColKey_mem hlk2)
            rw [hlk1] at hlk1'; cases hlk1'
            exact .sub_trans hsub12 (subSlushDropped_to_forall hd23 k1 t2 hlk2 hnone3)
        · cases htl12 with
          | closed => exact .closed
          | slush hu12 => exact .slush (.sub_trans hu12 hu23)
          | rvar htop12 => exact .rvar (.sub_trans htop12 hu23)

def OpenSchemaSub (s1 s2 : Schema) : Prop :=
  (∀ k2 t2, lookupColKey s2.entries k2 = some t2 → ∃ t1, lookupColKey s1.entries k2 = some t1 ∧ Sub t1 t2) ∧
  match s2.tail with
  | .closed => True
  | .slush _ => True
  | .rvar r => s1.tail = .rvar r ∧ ∀ p ∈ s1.entries, (lookupColKey s2.entries p.1).isSome = true

theorem openSchemaSub_refl (s : Schema) : OpenSchemaSub s s := by
  cases s with
  | mk es tl ord =>
    refine ⟨fun _ t2 hlk => ⟨t2, hlk, .sub_refl⟩, ?_⟩
    cases tl with
    | closed => trivial
    | slush _ => trivial
    | rvar _ => exact ⟨rfl, fun p hp => isSome_lookupColKey_of_mem hp⟩

theorem openSchemaSub_trans {s1 s2 s3 : Schema}
    (h12 : OpenSchemaSub s1 s2) (h23 : OpenSchemaSub s2 s3) : OpenSchemaSub s1 s3 := by
  refine ⟨fun k3 t3 hlk3 => ?_, ?_⟩
  · obtain ⟨t2, hlk2, hs23⟩ := h23.1 k3 t3 hlk3
    obtain ⟨t1, hlk1, hs12⟩ := h12.1 k3 t2 hlk2
    exact ⟨t1, hlk1, .sub_trans hs12 hs23⟩
  · cases hs3t : s3.tail with
    | closed => trivial
    | slush _ => trivial
    | rvar r =>
      have ht23 := h23.2
      rw [hs3t] at ht23
      obtain ⟨hs2t, hpres23⟩ := ht23
      have ht12 := h12.2
      rw [hs2t] at ht12
      obtain ⟨hs1t, hpres12⟩ := ht12
      refine ⟨hs1t, fun p hp1 => ?_⟩
      have his2 := hpres12 p hp1
      cases hlk2 : lookupColKey s2.entries p.1 with
      | none => simp [hlk2] at his2
      | some t2 => exact hpres23 (p.1, t2) (lookupColKey_mem hlk2)

theorem subSchema_to_openSchemaSub {s1 s2 : Schema}
    (hs : SubSchema (s1.withOrdered false) (s2.withOrdered false)) : OpenSchemaSub s1 s2 := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    cases s2 with
    | mk es2 tl2 ord2 =>
      simp only [Schema.withOrdered] at hs
      refine ⟨subSchema_lookup_of_lookup hs, ?_⟩
      cases hs with
      | refl =>
        cases tl1 with
        | closed => trivial
        | slush _ => trivial
        | rvar _ => exact ⟨rfl, fun p hp => isSome_lookupColKey_of_mem hp⟩
      | unordered_closed _ _ => trivial
      | unordered_rvar hpres _ => exact ⟨rfl, hpres⟩
      | unordered_slush _ _ _ => trivial

inductive SubHead : Ty → Ty → Prop where
  | sh_bot {u} : SubHead .bot u
  | sh_top {t} : noSurfaceMeth t = true → SubHead t .top
  | sh_num : SubHead .num .num
  | sh_str : SubHead .str .str
  | sh_singStr {k} : SubHead (.singStr k) (.singStr k)
  | sh_sing_str {k} : SubHead (.singStr k) .str
  | sh_bool : SubHead .bool .bool
  | sh_nothing : SubHead .nothing .nothing
  | sh_tvar {i} : SubHead (.tvar i) (.tvar i)
  | sh_arrow {ps1 ps2 r1 r2} :
      List.Forall₂ (fun a b => Sub b a) ps1 ps2 →
      Sub r1 r2 →
      SubHead (.arrow ps1 r1) (.arrow ps2 r2)
  | sh_meth {s1 s2 fn1 fn2} :
      Sub s2 s1 →
      Sub fn1 fn2 →
      SubHead (.meth s1 fn1) (.meth s2 fn2)
  | sh_forall {b1 b2} :
      Sub b1 b2 →
      SubHead (.forall_ b1) (.forall_ b2)
  | sh_forallKey {avoid b1 b2} :
      Sub b1 b2 →
      SubHead (.forallKey avoid b1) (.forallKey avoid b2)
  | sh_forallRow {avoid b1 b2} :
      Sub b1 b2 →
      SubHead (.forallRow avoid b1) (.forallRow avoid b2)
  | sh_mu {b} : SubHead (.mu b) (.mu b)
  | sh_tuple {ts1 ts2} :
      List.Forall₂ Sub ts1 ts2 →
      SubHead (.tuple ts1) (.tuple ts2)
  | sh_ref {t1 t2} :
      Sub t1 t2 →
      Sub t2 t1 →
      SubHead (.ref t1) (.ref t2)
  | sh_rawArray {t1 t2} :
      Sub t1 t2 →
      Sub t2 t1 →
      SubHead (.rawArray t1) (.rawArray t2)
  | sh_data {id args1 args2} :
      List.Forall₂ DataArgSub args1 args2 →
      SubHead (.data id args1) (.data id args2)
  | sh_refine_unfold {id args vas u t} :
      SubHead u t →
      SubHead (.refine id args vas u) t
  | sh_refine_same {id args1 args2 vas1 vas2 u1 u2} :
      List.Forall₂ DataArgSub args1 args2 →
      Sub u1 u2 →
      SubHead u1 u2 →
      SubHead (.refine id args1 vas1 u1) (.refine id args2 vas2 u2)
  | sh_record {fs1 fs2} :
      Sub (.record fs1) (.record fs2) →
      SubHead (.record fs1) (.record fs2)
  | sh_table {s1 s2} :
      SubSchema s1 s2 →
      SubHead (.table s1) (.table s2)
  | sh_row {s1 s2} :
      SubSchema (s1.withOrdered false) (s2.withOrdered false) →
      SubHead (.row s1) (.row s2)
  | sh_open {s1 s2} :
      Sub (.openRec s1) (.openRec s2) →
      SubHead (.openRec s1) (.openRec s2)
  | sh_rec_to_open {fs1 s2} :
      Sub (.record fs1) (.openRec s2) →
      SubHead (.record fs1) (.openRec s2)
  | sh_open_to_rec {s1 fs2} :
      Sub (.openRec s1) (.record fs2) →
      SubHead (.openRec s1) (.record fs2)
  | sh_union_l {t u1 u2} :
      SubHead t u1 →
      SubHead t (.union u1 u2)
  | sh_union_r {t u1 u2} :
      SubHead t u2 →
      SubHead t (.union u1 u2)
  | sh_union_elim {t1 t2 u} :
      SubHead t1 u →
      SubHead t2 u →
      SubHead (.union t1 t2) u

private theorem forall2_refl_sub : ∀ (ts : List Ty), List.Forall₂ Sub ts ts
  | [] => .nil
  | _ :: ts => .cons .sub_refl (forall2_refl_sub ts)

private theorem forall2_refl_contra : ∀ (ts : List Ty), List.Forall₂ (fun a b => Sub b a) ts ts
  | [] => .nil
  | _ :: ts => .cons .sub_refl (forall2_refl_contra ts)

private theorem forall2_refl_dataArgs : ∀ (as_ : List (Variance × Ty)), List.Forall₂ DataArgSub as_ as_
  | [] => .nil
  | (.cov, _) :: rest => .cons (.cov .sub_refl) (forall2_refl_dataArgs rest)
  | (.contra, _) :: rest => .cons (.contra .sub_refl) (forall2_refl_dataArgs rest)
  | (.inv, _) :: rest => .cons (.inv .sub_refl .sub_refl) (forall2_refl_dataArgs rest)
  | (.bivar, _) :: rest => .cons .bivar (forall2_refl_dataArgs rest)

theorem subHead_refl : ∀ (t : Ty), SubHead t t
  | .num => .sh_num
  | .str => .sh_str
  | .singStr _ => .sh_singStr
  | .bool => .sh_bool
  | .nothing => .sh_nothing
  | .top => .sh_top rfl
  | .bot => .sh_bot
  | .tvar _ => .sh_tvar
  | .arrow ps _ => .sh_arrow (forall2_refl_contra ps) .sub_refl
  | .meth _ _ => .sh_meth .sub_refl .sub_refl
  | .forall_ _ => .sh_forall .sub_refl
  | .forallKey _ _ => .sh_forallKey .sub_refl
  | .forallRow _ _ => .sh_forallRow .sub_refl
  | .mu _ => .sh_mu
  | .tuple ts => .sh_tuple (forall2_refl_sub ts)
  | .ref _ => .sh_ref .sub_refl .sub_refl
  | .rawArray _ => .sh_rawArray .sub_refl .sub_refl
  | .data _ as_ => .sh_data (forall2_refl_dataArgs as_)
  | .refine _ as_ _ u => .sh_refine_same (forall2_refl_dataArgs as_) .sub_refl (subHead_refl u)
  | .record _ => .sh_record .sub_refl
  | .openRec _ => .sh_open .sub_refl
  | .table _ => .sh_table .refl
  | .row _ => .sh_row .refl
  | .union t1 t2 => .sh_union_elim (.sh_union_l (subHead_refl t1)) (.sh_union_r (subHead_refl t2))

private theorem forall2_trans_sub :
    ∀ {xs ys zs : List Ty}, List.Forall₂ Sub xs ys → List.Forall₂ Sub ys zs → List.Forall₂ Sub xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sub_trans h1 h2) (forall2_trans_sub hs1 hs2)

private theorem forall2_trans_contra :
    ∀ {xs ys zs : List Ty},
      List.Forall₂ (fun a b => Sub b a) xs ys →
      List.Forall₂ (fun a b => Sub b a) ys zs →
      List.Forall₂ (fun a b => Sub b a) xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sub_trans h2 h1) (forall2_trans_contra hs1 hs2)

private theorem dataArgSub_trans {a b c : Variance × Ty}
    (h1 : DataArgSub a b) (h2 : DataArgSub b c) : DataArgSub a c := by
  cases h1 with
  | cov s1 => cases h2 with | cov s2 => exact .cov (.sub_trans s1 s2)
  | contra s1 => cases h2 with | contra s2 => exact .contra (.sub_trans s2 s1)
  | inv s1a s1b => cases h2 with | inv s2a s2b => exact .inv (.sub_trans s1a s2a) (.sub_trans s2b s1b)
  | bivar => cases h2 with | bivar => exact .bivar

private theorem forall2_trans_dataArgs :
    ∀ {xs ys zs : List (Variance × Ty)},
      List.Forall₂ DataArgSub xs ys →
      List.Forall₂ DataArgSub ys zs →
      List.Forall₂ DataArgSub xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (dataArgSub_trans h1 h2) (forall2_trans_dataArgs hs1 hs2)

private def isNonBotNonUnion : Ty → Bool
  | .bot => false
  | .union _ _ => false
  | .refine _ _ _ _ => false
  | _ => true

private def unionSize : Ty → Nat
  | .union a b => 1 + unionSize a + unionSize b
  | .refine _ _ _ u => 1 + unionSize u
  | _ => 0

theorem sub_noSurfaceMeth_left {t u : Ty} (h : Sub t u) :
    noSurfaceMeth u = true → noSurfaceMeth t = true := by
  refine Sub.rec
    (motive_1 := fun t u _ => noSurfaceMeth u = true → noSurfaceMeth t = true)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True)
    (motive_8 := fun _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True)
    (motive_13 := fun _ _ _ => True)
    (fun h => h)
    (fun _ => rfl)
    (fun hnm _ => hnm)
    (fun _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ h => by simp [noSurfaceMeth] at h)
    (fun _ ih hu => ih hu)
    (fun _ ih hu => ih hu)
    (fun _ ih hu => ih hu)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ ih hu => ih hu)
    (fun _ _ _ ihu hu => ihu hu)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ ih hu => by simp [noSurfaceMeth] at hu; exact ih hu.1)
    (fun _ ih hu => by simp [noSurfaceMeth] at hu; exact ih hu.2)
    (fun _ _ ih1 ih2 hu => by simp [noSurfaceMeth, ih1 hu, ih2 hu])
    (fun _ _ ih1 ih2 hu => ih1 (ih2 hu))
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    trivial (fun _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    h

theorem subHead_noSurfaceMeth_left :
    ∀ {t u : Ty}, SubHead t u → noSurfaceMeth u = true → noSurfaceMeth t = true
  | _, .top, .sh_top hnm, _ => hnm
  | .meth _ _, .meth _ _, .sh_meth _ _, hnm => by simp [noSurfaceMeth] at hnm
  | .forall_ b1, .forall_ b2, .sh_forall hb, hnm => sub_noSurfaceMeth_left (t := b1) (u := b2) hb hnm
  | .forallKey _ b1, .forallKey _ b2, .sh_forallKey hb, hnm => sub_noSurfaceMeth_left (t := b1) (u := b2) hb hnm
  | .forallRow _ b1, .forallRow _ b2, .sh_forallRow hb, hnm => sub_noSurfaceMeth_left (t := b1) (u := b2) hb hnm
  | .refine _ _ _ u, v, .sh_refine_unfold hu, hnm => subHead_noSurfaceMeth_left (t := u) (u := v) hu hnm
  | .refine _ _ _ u1, .refine _ _ _ u2, .sh_refine_same _ _ hsh, hnm => subHead_noSurfaceMeth_left (t := u1) (u := u2) hsh hnm
  | _, .union _ _, .sh_union_l hl, hnm => by
    simp [noSurfaceMeth] at hnm
    exact subHead_noSurfaceMeth_left hl hnm.1
  | _, .union _ _, .sh_union_r hr, hnm => by
    simp [noSurfaceMeth] at hnm
    exact subHead_noSurfaceMeth_left hr hnm.2
  | .union _ _, _, .sh_union_elim ha hb, hnm => by
    simp [noSurfaceMeth, subHead_noSurfaceMeth_left ha hnm, subHead_noSurfaceMeth_left hb hnm]
  | .bot, _, _, _ | .num, _, _, _ | .str, _, _, _ | .singStr _, _, _, _ | .bool, _, _, _
  | .nothing, _, _, _ | .top, _, _, _ | .tvar _, _, _, _ | .arrow _ _, _, _, _ | .mu _, _, _, _
  | .tuple _, _, _, _ | .ref _, _, _, _ | .rawArray _, _, _, _ | .data _ _, _, _, _
  | .record _, _, _, _ | .table _, _, _, _ | .row _, _, _, _ | .openRec _, _, _, _ => rfl

private theorem subHead_union_r1 {u1 u2 : Ty} : ∀ {t : Ty}, SubHead t u1 → SubHead t (.union u1 u2)
  | .union _ _, .sh_union_elim ha hb => .sh_union_elim (subHead_union_r1 ha) (subHead_union_r1 hb)
  | .union _ _, .sh_union_l hl => .sh_union_l (.sh_union_l hl)
  | .union _ _, .sh_union_r hr => .sh_union_l (.sh_union_r hr)
  | .union _ _, .sh_top hnm => .sh_union_l (.sh_top hnm)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .record _, h | .openRec _, h | .table _, h | .row _, h | .ref _, h | .rawArray _, h
  | .data _ _, h | .refine _ _ _ _, h =>
    .sh_union_l h

private theorem subHead_union_r2 {u1 u2 : Ty} : ∀ {t : Ty}, SubHead t u2 → SubHead t (.union u1 u2)
  | .union _ _, .sh_union_elim ha hb => .sh_union_elim (subHead_union_r2 ha) (subHead_union_r2 hb)
  | .union _ _, .sh_union_l hl => .sh_union_r (.sh_union_l hl)
  | .union _ _, .sh_union_r hr => .sh_union_r (.sh_union_r hr)
  | .union _ _, .sh_top hnm => .sh_union_r (.sh_top hnm)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .record _, h | .openRec _, h | .table _, h | .row _, h | .ref _, h | .rawArray _, h
  | .data _ _, h | .refine _ _ _ _, h =>
    .sh_union_r h

private theorem subHead_trans_aux :
    ∀ n : Nat, ∀ t1 t2 t3 : Ty,
      1 + unionSize t1 + unionSize t2 + unionSize t3 ≤ n →
      SubHead t1 t2 → SubHead t2 t3 → SubHead t1 t3
  | 0, _, _, _, hsz, _, _ => by omega
  | n + 1, t1, t2, t3, hsz, h12, h23 => by
    have ih := subHead_trans_aux n
    cases hnb1 : isNonBotNonUnion t1 with
    | false =>
      cases t1 with
      | bot => exact .sh_bot
      | union a b =>
        cases h12 with
        | sh_union_elim ha hb =>
          exact .sh_union_elim
            (ih a t2 t3 (by simp only [unionSize] at hsz; omega) ha h23)
            (ih b t2 t3 (by simp only [unionSize] at hsz; omega) hb h23)
        | sh_top hnm =>
          simp [noSurfaceMeth] at hnm
          exact .sh_union_elim
            (ih a .top t3 (by simp only [unionSize] at hsz ⊢; omega) (.sh_top hnm.1) h23)
            (ih b .top t3 (by simp only [unionSize] at hsz ⊢; omega) (.sh_top hnm.2) h23)
        | sh_union_l h1 =>
          cases h23 with
          | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left (.sh_union_l h1) hnm2)
          | sh_union_l hu1 =>
            exact subHead_union_r1 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu1)
          | sh_union_r hu2 =>
            exact subHead_union_r2 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu2)
          | sh_union_elim hm1 _ =>
            exact ih (.union a b) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h1 hm1
        | sh_union_r h2 =>
          cases h23 with
          | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left (.sh_union_r h2) hnm2)
          | sh_union_l hu1 =>
            exact subHead_union_r1 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu1)
          | sh_union_r hu2 =>
            exact subHead_union_r2 (ih (.union a b) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu2)
          | sh_union_elim _ hm2 =>
            exact ih (.union a b) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h2 hm2
      | refine id1 as1 va1 u1 =>
        cases h12 with
        | sh_refine_unfold hu1 =>
          exact .sh_refine_unfold (ih u1 t2 t3 (by simp only [unionSize] at hsz; omega) hu1 h23)
        | sh_top hnm =>
          exact .sh_refine_unfold (ih u1 .top t3 (by simp only [unionSize] at hsz ⊢; omega) (.sh_top hnm) h23)
        | sh_union_l h1 =>
          cases h23 with
          | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left (.sh_union_l h1) hnm2)
          | sh_union_l hu1 =>
            exact .sh_union_l (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu1)
          | sh_union_r hu2 =>
            exact .sh_union_r (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_l h1) hu2)
          | sh_union_elim hm1 _ =>
            exact ih (.refine id1 as1 va1 u1) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h1 hm1
        | sh_union_r h2 =>
          cases h23 with
          | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left (.sh_union_r h2) hnm2)
          | sh_union_l hu1 =>
            exact .sh_union_l (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu1)
          | sh_union_r hu2 =>
            exact .sh_union_r (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_union_r h2) hu2)
          | sh_union_elim _ hm2 =>
            exact ih (.refine id1 as1 va1 u1) _ t3 (by simp only [unionSize] at hsz ⊢; omega) h2 hm2
        | sh_refine_same has12 hsub12 hsh12 =>
          cases h23 with
          | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left (.sh_refine_same has12 hsub12 hsh12) hnm2)
          | sh_union_l hu1 =>
            exact .sh_union_l (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_refine_same has12 hsub12 hsh12) hu1)
          | sh_union_r hu2 =>
            exact .sh_union_r (ih (.refine id1 as1 va1 u1) _ _ (by simp only [unionSize] at hsz ⊢; omega) (.sh_refine_same has12 hsub12 hsh12) hu2)
          | sh_refine_unfold hu23 =>
            exact .sh_refine_unfold (ih u1 _ t3 (by simp only [unionSize] at hsz; omega) hsh12 hu23)
          | sh_refine_same has23 hsub23 hsh23 =>
            exact .sh_refine_same (forall2_trans_dataArgs has12 has23) (.sub_trans hsub12 hsub23)
              (ih u1 _ _ (by simp only [unionSize] at hsz; omega) hsh12 hsh23)
      | _ => simp [isNonBotNonUnion] at hnb1
    | true =>
      cases h23 with
      | sh_top hnm2 => exact .sh_top (subHead_noSurfaceMeth_left h12 hnm2)
      | sh_union_l hu1 =>
        exact subHead_union_r1 (ih t1 t2 _ (by simp only [unionSize] at hsz; omega) h12 hu1)
      | sh_union_r hu2 =>
        exact subHead_union_r2 (ih t1 t2 _ (by simp only [unionSize] at hsz; omega) h12 hu2)
      | sh_union_elim hm1 hm2 =>
        cases h12 with
        | sh_union_l h1 =>
          exact ih t1 _ t3 (by simp only [unionSize] at hsz; omega) h1 hm1
        | sh_union_r h2 =>
          exact ih t1 _ t3 (by simp only [unionSize] at hsz; omega) h2 hm2
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_refine_unfold _ | sh_refine_same _ _ _ =>
        cases h12 <;> simp [isNonBotNonUnion] at hnb1
      | sh_bot =>
        cases h12 <;> simp [isNonBotNonUnion] at hnb1
      | sh_num => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_num
      | sh_str =>
        cases h12 with
        | sh_str => exact .sh_str
        | sh_sing_str => exact .sh_sing_str
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_singStr =>
        cases h12 with
        | sh_singStr => exact .sh_singStr
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_sing_str =>
        cases h12 with
        | sh_singStr => exact .sh_sing_str
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_bool => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_bool
      | sh_nothing => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_nothing
      | sh_tvar => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_tvar
      | sh_mu => cases h12 <;> simp [isNonBotNonUnion] at hnb1; exact .sh_mu
      | sh_forall hb23 =>
        cases h12 with
        | sh_forall hb12 => exact .sh_forall (.sub_trans hb12 hb23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_forallKey hb23 =>
        cases h12 with
        | sh_forallKey hb12 => exact .sh_forallKey (.sub_trans hb12 hb23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_forallRow hb23 =>
        cases h12 with
        | sh_forallRow hb12 => exact .sh_forallRow (.sub_trans hb12 hb23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_arrow hps23 hr23 =>
        cases h12 with
        | sh_arrow hps12 hr12 =>
          exact .sh_arrow (forall2_trans_contra hps12 hps23) (.sub_trans hr12 hr23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_meth hs23 hfn23 =>
        cases h12 with
        | sh_meth hs12 hfn12 =>
          exact .sh_meth (.sub_trans hs23 hs12) (.sub_trans hfn12 hfn23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_tuple hts23 =>
        cases h12 with
        | sh_tuple hts12 => exact .sh_tuple (forall2_trans_sub hts12 hts23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_ref ha23 hb23 =>
        cases h12 with
        | sh_ref ha12 hb12 => exact .sh_ref (.sub_trans ha12 ha23) (.sub_trans hb23 hb12)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_rawArray ha23 hb23 =>
        cases h12 with
        | sh_rawArray ha12 hb12 => exact .sh_rawArray (.sub_trans ha12 ha23) (.sub_trans hb23 hb12)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_data has23 =>
        cases h12 with
        | sh_data has12 => exact .sh_data (forall2_trans_dataArgs has12 has23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_table hs23 =>
        cases h12 with
        | sh_table hs12 => exact .sh_table (subSchema_trans hs12 hs23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_row hs23 =>
        cases h12 with
        | sh_row hs12 => exact .sh_row (subSchema_trans hs12 hs23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_record hsub23 =>
        cases h12 with
        | sh_record hsub12 => exact .sh_record (.sub_trans hsub12 hsub23)
        | sh_open_to_rec hsub12 => exact .sh_open_to_rec (.sub_trans hsub12 hsub23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_open hsub23 =>
        cases h12 with
        | sh_open hsub12 => exact .sh_open (.sub_trans hsub12 hsub23)
        | sh_rec_to_open hsub12 => exact .sh_rec_to_open (.sub_trans hsub12 hsub23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_rec_to_open hsub23 =>
        cases h12 with
        | sh_record hsub12 => exact .sh_rec_to_open (.sub_trans hsub12 hsub23)
        | sh_open_to_rec hsub12 => exact .sh_open (.sub_trans hsub12 hsub23)
        | _ => simp [isNonBotNonUnion] at hnb1
      | sh_open_to_rec hsub23 =>
        cases h12 with
        | sh_open hsub12 => exact .sh_open_to_rec (.sub_trans hsub12 hsub23)
        | sh_rec_to_open hsub12 => exact .sh_record (.sub_trans hsub12 hsub23)
        | _ => simp [isNonBotNonUnion] at hnb1

theorem subHead_trans {t1 t2 t3 : Ty} (h12 : SubHead t1 t2) (h23 : SubHead t2 t3) : SubHead t1 t3 :=
  subHead_trans_aux (1 + unionSize t1 + unionSize t2 + unionSize t3) t1 t2 t3 (Nat.le_refl _) h12 h23

theorem sub_to_subHead {t u : Ty} (h : Sub t u) : SubHead t u := by
  refine Sub.rec
    (motive_1 := fun t u _ => SubHead t u)
    (motive_2 := fun _ _ _ => True)
    (motive_3 := fun _ _ _ => True)
    (motive_4 := fun _ _ _ => True)
    (motive_5 := fun _ _ _ => True)
    (motive_6 := fun _ _ _ => True)
    (motive_7 := fun _ _ _ _ => True)
    (motive_8 := fun _ _ _ => True)
    (motive_9 := fun _ _ _ => True)
    (motive_10 := fun _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun _ _ _ => True)
    (motive_13 := fun _ _ _ => True)
    (fun {t} => subHead_refl t)
    .sh_bot
    (fun hnm => .sh_top hnm)
    .sh_sing_str
    (fun hps hr _ _ => .sh_arrow (subContraList_to_forall2 hps) hr)
    (fun hs hfn _ _ => .sh_meth hs hfn)
    (fun hb _ => .sh_forall hb)
    (fun hb _ => .sh_forallKey hb)
    (fun hb _ => .sh_forallRow hb)
    (fun hts _ => .sh_tuple (subCovList_to_forall2 hts))
    (fun h1 h2 _ _ => .sh_ref h1 h2)
    (fun h1 h2 _ _ => .sh_rawArray h1 h2)
    (fun has _ => .sh_data (subDataArgs_to_forall2 has))
    (fun _ ih => .sh_refine_unfold ih)
    (fun has hu _ ihu => .sh_refine_same (subDataArgs_to_forall2 has) hu ihu)
    (fun hfs _ => .sh_record (.sub_record hfs))
    (fun hcf _ => .sh_record (.sub_record_cov hcf))
    (fun hs _ => .sh_table hs)
    (fun hs _ => .sh_row hs)
    (fun hnm1 hnm2 hpres hkl _ => .sh_open (.sub_open_same hnm1 hnm2 hpres hkl))
    (fun hnm1 hnm2 hkl _ => .sh_open (.sub_open_closed_inv hnm1 hnm2 hkl))
    (fun hnm1 hanm2 hkl _ => .sh_open (.sub_open_closed_cov hnm1 hanm2 hkl))
    (fun hnms hlko _ => .sh_rec_to_open (.sub_rec_to_open hnms hlko))
    (fun hnms hanm hotr _ => .sh_open_to_rec (.sub_open_to_rec hnms hanm hotr))
    (fun _ ih => .sh_union_l ih)
    (fun _ ih => .sh_union_r ih)
    (fun _ _ ih1 ih2 => .sh_union_elim ih1 ih2)
    (fun _ _ ih1 ih2 => subHead_trans ih1 ih2)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ => trivial)
    trivial (fun _ _ _ _ _ _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    trivial (fun _ _ => trivial) (fun _ _ => trivial)
    trivial (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    h

theorem sub_singStr_inv {k1 k2 : ColKey} (h : Sub (.singStr k1) (.singStr k2)) : k1 = k2 := by
  cases sub_to_subHead h with
  | sh_singStr => rfl

theorem sub_arrow_inv {ps1 ps2 : List Ty} {r1 r2 : Ty}
    (h : Sub (.arrow ps1 r1) (.arrow ps2 r2)) :
    List.Forall₂ (fun a b => Sub b a) ps1 ps2 ∧ Sub r1 r2 ∧ ps1.length = ps2.length := by
  cases sub_to_subHead h with
  | sh_arrow hps hr => exact ⟨hps, hr, hps.length_eq⟩

theorem sub_meth_inv {s1 s2 fn1 fn2 : Ty}
    (h : Sub (.meth s1 fn1) (.meth s2 fn2)) :
    Sub s2 s1 ∧ Sub fn1 fn2 := by
  cases sub_to_subHead h with
  | sh_meth hs hfn => exact ⟨hs, hfn⟩

theorem sub_forall_inv {b1 b2 : Ty} (h : Sub (.forall_ b1) (.forall_ b2)) : Sub b1 b2 := by
  cases sub_to_subHead h with
  | sh_forall hb => exact hb

theorem sub_forallKey_inv {av1 av2 : List ColKey} {b1 b2 : Ty}
    (h : Sub (.forallKey av1 b1) (.forallKey av2 b2)) : av1 = av2 ∧ Sub b1 b2 := by
  cases sub_to_subHead h with
  | sh_forallKey hb => exact ⟨rfl, hb⟩

theorem sub_forallRow_inv {av1 av2 : List ColKey} {b1 b2 : Ty}
    (h : Sub (.forallRow av1 b1) (.forallRow av2 b2)) : av1 = av2 ∧ Sub b1 b2 := by
  cases sub_to_subHead h with
  | sh_forallRow hb => exact ⟨rfl, hb⟩

theorem sub_mu_inv {b1 b2 : Ty} (h : Sub (.mu b1) (.mu b2)) : b1 = b2 := by
  cases sub_to_subHead h with
  | sh_mu => rfl

theorem sub_tuple_inv {ts1 ts2 : List Ty} (h : Sub (.tuple ts1) (.tuple ts2)) :
    List.Forall₂ Sub ts1 ts2 ∧ ts1.length = ts2.length := by
  cases sub_to_subHead h with
  | sh_tuple hts => exact ⟨hts, hts.length_eq⟩

theorem sub_ref_inv {t1 t2 : Ty} (h : Sub (.ref t1) (.ref t2)) :
    Sub t1 t2 ∧ Sub t2 t1 := by
  cases sub_to_subHead h with
  | sh_ref h1 h2 => exact ⟨h1, h2⟩

theorem sub_rawArray_inv {t1 t2 : Ty} (h : Sub (.rawArray t1) (.rawArray t2)) :
    Sub t1 t2 ∧ Sub t2 t1 := by
  cases sub_to_subHead h with
  | sh_rawArray h1 h2 => exact ⟨h1, h2⟩

theorem sub_data_inv {id1 id2 : Nat} {args1 args2 : List (Variance × Ty)}
    (h : Sub (.data id1 args1) (.data id2 args2)) :
    id1 = id2 ∧ List.Forall₂ DataArgSub args1 args2 := by
  cases sub_to_subHead h with
  | sh_data has => exact ⟨rfl, has⟩

theorem sub_table_inv {s1 s2 : Schema} (h : Sub (.table s1) (.table s2)) : SubSchema s1 s2 := by
  cases sub_to_subHead h with
  | sh_table hs => exact hs

theorem sub_row_inv {s1 s2 : Schema} (h : Sub (.row s1) (.row s2)) :
    SubSchema (s1.withOrdered false) (s2.withOrdered false) := by
  cases sub_to_subHead h with
  | sh_row hs => exact hs

private theorem subHead_meth_to_sub {s fn : Ty} :
    ∀ {u : Ty}, SubHead (.meth s fn) u → Sub (.meth s fn) u
  | .top, .sh_top hnm => by simp [noSurfaceMeth] at hnm
  | .meth _ _, .sh_meth hs hfn => .sub_meth hs hfn
  | .union _ _, .sh_union_l hl => .sub_union_l (subHead_meth_to_sub hl)
  | .union _ _, .sh_union_r hr => .sub_union_r (subHead_meth_to_sub hr)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .forall_ _, h | .forallKey _ _, h | .forallRow _ _, h
  | .mu _, h | .tuple _, h | .record _, h | .openRec _, h | .table _, h | .row _, h | .ref _, h | .rawArray _, h
  | .data _ _, h | .refine _ _ _ _, h => by cases h

theorem sub_meth_noSurfaceMeth {s fn : Ty} :
    ∀ {T : Ty}, Sub (.meth s fn) T → noSurfaceMeth T = true → Sub .top T
  | .top, _, _ => .sub_refl
  | .meth _ _, _, hnm => by simp [noSurfaceMeth] at hnm
  | .union _ _, h, hnm => by
    simp [noSurfaceMeth] at hnm
    cases sub_to_subHead h with
    | sh_union_l h1 =>
      exact .sub_union_l (sub_meth_noSurfaceMeth (subHead_meth_to_sub h1) hnm.1)
    | sh_union_r h2 =>
      exact .sub_union_r (sub_meth_noSurfaceMeth (subHead_meth_to_sub h2) hnm.2)
  | .num, h, _ | .str, h, _ | .singStr _, h, _ | .bool, h, _ | .nothing, h, _ | .bot, h, _
  | .tvar _, h, _ | .arrow _ _, h, _ | .forall_ _, h, _ | .forallKey _ _, h, _ | .forallRow _ _, h, _
  | .mu _, h, _ | .tuple _, h, _ | .record _, h, _ | .openRec _, h, _ | .table _, h, _ | .row _, h, _ | .ref _, h, _ | .rawArray _, h, _
  | .data _ _, h, _ | .refine _ _ _ _, h, _ => by
    cases sub_to_subHead h

private theorem liftTyRen_inj_1 {ρK : Nat → Nat} (hinj : ∀ i j, ρK i = ρK j → i = j) :
    ∀ i j, liftTyRen 1 ρK i = liftTyRen 1 ρK j → i = j
  | 0, 0, _ => rfl
  | 0, j + 1, h => by
    have hz : liftTyRen 1 ρK 0 = 0 := rfl
    have hs : liftTyRen 1 ρK (j + 1) = 1 + ρK j := by
      have hnl : ¬ (j + 1 < 1) := by omega
      simp [liftTyRen, hnl]
    rw [hz, hs] at h
    omega
  | i + 1, 0, h => by
    have hz : liftTyRen 1 ρK 0 = 0 := rfl
    have hs : liftTyRen 1 ρK (i + 1) = 1 + ρK i := by
      have hnl : ¬ (i + 1 < 1) := by omega
      simp [liftTyRen, hnl]
    rw [hs, hz] at h
    omega
  | i + 1, j + 1, h => by
    have hnl1 : ¬ (i + 1 < 1) := by omega
    have hnl2 : ¬ (j + 1 < 1) := by omega
    simp [liftTyRen, hnl1, hnl2] at h
    exact congrArg Nat.succ (hinj i j h)

theorem renameAllKeyFields_fst (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)),
      (renameAllKeyFields ρT ρK ρR es).map Prod.fst = (es.map Prod.fst).map (renameColKey ρK)
  | [] => rfl
  | (k, _) :: rest => congrArg (renameColKey ρK k :: ·) (renameAllKeyFields_fst ρT ρK ρR rest)

theorem renameAllKeyFields_snd (ρT ρK ρR : Nat → Nat) :
    ∀ (es : List (ColKey × Ty)),
      (renameAllKeyFields ρT ρK ρR es).map Prod.snd = renameAllList ρT ρK ρR (es.map Prod.snd)
  | [] => rfl
  | (_, t) :: rest => congrArg (renameAll ρT ρK ρR t :: ·) (renameAllKeyFields_snd ρT ρK ρR rest)

theorem renameAllFields_map_lit (ρT ρK ρR : Nat → Nat) :
    ∀ (fs : List (PString × Ty)),
      (renameAllFields ρT ρK ρR fs).map (fun (k, t) => (ColKey.lit k, t)) =
        renameAllKeyFields ρT ρK ρR (fs.map (fun (k, t) => (ColKey.lit k, t)))
  | [] => rfl
  | (k, t) :: rest =>
    congrArg ((ColKey.lit k, renameAll ρT ρK ρR t) :: ·) (renameAllFields_map_lit ρT ρK ρR rest)

theorem isSome_lookupColKey_renameAll {ρT ρK ρR : Nat → Nat} (hinj : ∀ i j, ρK i = ρK j → i = j)
    {es : List (ColKey × Ty)} {k : ColKey}
    (h : (lookupColKey es k).isSome = true) :
    (lookupColKey (renameAllKeyFields ρT ρK ρR es) (renameColKey ρK k)).isSome = true := by
  rw [lookupColKey_renameAllKeyFields hinj]
  cases hlk : lookupColKey es k with
  | none => simp [hlk] at h
  | some _ => rfl

theorem sub_renameAll {t u : Ty} (h : Sub t u)
    (ρT ρK ρR : Nat → Nat) (hinj : ∀ i j, ρK i = ρK j → i = j) :
    Sub (renameAll ρT ρK ρR t) (renameAll ρT ρK ρR u) := by
  revert ρT ρK ρR hinj
  refine Sub.rec
    (motive_1 := fun t u _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      Sub (renameAll ρT ρK ρR t) (renameAll ρT ρK ρR u))
    (motive_2 := fun xs ys _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubCovList (renameAllList ρT ρK ρR xs) (renameAllList ρT ρK ρR ys))
    (motive_3 := fun xs ys _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubContraList (renameAllList ρT ρK ρR xs) (renameAllList ρT ρK ρR ys))
    (motive_4 := fun xs ys _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubDataArgs (renameAllVarList ρT ρK ρR xs) (renameAllVarList ρT ρK ρR ys))
    (motive_5 := fun fs1 fs2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubCovFields (renameAllFields ρT ρK ρR fs1) (renameAllFields ρT ρK ρR fs2))
    (motive_6 := fun fs1 fs2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubRecFields (renameAllFields ρT ρK ρR fs1) (renameAllFields ρT ρK ρR fs2))
    (motive_7 := fun fs1 esFull rem _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubLitKeyObj (renameAllFields ρT ρK ρR fs1) (renameAllKeyFields ρT ρK ρR esFull) (renameAllKeyFields ρT ρK ρR rem))
    (motive_8 := fun es1 fs2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubOpenToRec (renameAllKeyFields ρT ρK ρR es1) (renameAllFields ρT ρK ρR fs2))
    (motive_9 := fun es1 es2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubKeyLookup (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2))
    (motive_10 := fun es1 es2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubKeyLookupInv (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2))
    (motive_11 := fun es1 es2 u2 rem _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubSlushDropped (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2)
        (renameAll ρT ρK ρR u2) (renameAllKeyFields ρT ρK ρR rem))
    (motive_12 := fun tl1 u2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubTailSlush (renameAllRowTail ρT ρK ρR tl1) (renameAll ρT ρK ρR u2))
    (motive_13 := fun s1 s2 _ => ∀ (ρT ρK ρR : Nat → Nat), (∀ (i j : Nat), ρK i = ρK j → i = j) →
      SubSchema (renameAllSchema ρT ρK ρR s1) (renameAllSchema ρT ρK ρR s2))
    (fun _ _ _ _ => .sub_refl)
    (fun _ _ _ _ => .sub_bot)
    (fun hnm ρT ρK ρR _ => .sub_top ((noSurfaceMeth_renameAll ρT ρK ρR _).trans hnm))
    (fun _ _ _ _ => .sub_sing_str)
    (fun _ _ ihps ihr ρT ρK ρR hi => .sub_arrow (ihps ρT ρK ρR hi) (ihr ρT ρK ρR hi))
    (fun _ _ ihs ihfn ρT ρK ρR hi => .sub_meth (ihs ρT ρK ρR hi) (ihfn ρT ρK ρR hi))
    (fun _ ihb ρT ρK ρR hi => .sub_forall (ihb (liftTyRen 1 ρT) ρK ρR hi))
    (fun _ ihb ρT ρK ρR hi => .sub_forallKey (ihb ρT (liftTyRen 1 ρK) ρR (liftTyRen_inj_1 hi)))
    (fun _ ihb ρT ρK ρR hi => .sub_forallRow (ihb ρT ρK (liftTyRen 1 ρR) hi))
    (fun _ ihts ρT ρK ρR hi => .sub_tuple (ihts ρT ρK ρR hi))
    (fun _ _ ih1 ih2 ρT ρK ρR hi => .sub_ref (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi))
    (fun _ _ ih1 ih2 ρT ρK ρR hi => .sub_rawArray (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi))
    (fun _ ihas ρT ρK ρR hi => .sub_data (ihas ρT ρK ρR hi))
    (fun _ ih ρT ρK ρR hi => .sub_refine_unfold (ih ρT ρK ρR hi))
    (fun _ _ ihas ihu ρT ρK ρR hi => .sub_refine_same (ihas ρT ρK ρR hi) (ihu ρT ρK ρR hi))
    (fun _ ihfs ρT ρK ρR hi => .sub_record (ihfs ρT ρK ρR hi))
    (fun _ ihcf ρT ρK ρR hi => .sub_record_cov (ihcf ρT ρK ρR hi))
    (fun _ ihs ρT ρK ρR hi => .sub_table (ihs ρT ρK ρR hi))
    (fun _ ihs ρT ρK ρR hi => by
      have hs' := ihs ρT ρK ρR hi
      rw [renameAllSchema_withOrdered, renameAllSchema_withOrdered] at hs'
      exact .sub_row hs')
    (fun {es1 es2 _ _ _} hnm1 hnm2 hpres _ ihkl ρT ρK ρR hi => by
      have hnm1' : noSurfaceMethKeyFields (renameAllKeyFields ρT ρK ρR es1) = true := by
        rw [noSurfaceMethKeyFields_renameAll]; exact hnm1
      have hnm2' : noSurfaceMethKeyFields (renameAllKeyFields ρT ρK ρR es2) = true := by
        rw [noSurfaceMethKeyFields_renameAll]; exact hnm2
      have hpres' : ∀ p ∈ renameAllKeyFields ρT ρK ρR es1,
          (lookupColKey (renameAllKeyFields ρT ρK ρR es2) p.1).isSome = true := by
        intro p hp
        have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l →
            ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
          intro l hm
          induction l with
          | nil => cases hm
          | cons hd tl ihl =>
            cases hd with
            | mk k0 t0 =>
              cases List.mem_cons.mp hm with
              | inl h => subst h; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
              | inr h =>
                obtain ⟨p0, hp0, heqk⟩ := ihl h
                exact ⟨p0, List.mem_cons_of_mem _ hp0, heqk⟩
        obtain ⟨p0, hp0, heqk⟩ := hmem hp
        rw [heqk]
        exact isSome_lookupColKey_renameAll hi (hpres p0 hp0)
      exact .sub_open_same hnm1' hnm2' hpres' (ihkl ρT ρK ρR hi))
    (fun {s1 es2 _} hnm1 hnm2 _ ihkl ρT ρK ρR hi => by
      have hnm1' : noSurfaceMethKeyFields (renameAllSchema ρT ρK ρR s1).entries = true := by
        cases s1; simp [renameAllSchema, Schema.entries, noSurfaceMethKeyFields_renameAll]; exact hnm1
      have hnm2' : noSurfaceMethKeyFields (renameAllKeyFields ρT ρK ρR es2) = true := by
        rw [noSurfaceMethKeyFields_renameAll]; exact hnm2
      have hkl' : SubKeyLookupInv (renameAllSchema ρT ρK ρR s1).entries (renameAllKeyFields ρT ρK ρR es2) := by
        cases s1; exact ihkl ρT ρK ρR hi
      exact .sub_open_closed_inv hnm1' hnm2' hkl')
    (fun {s1 es2 _} hnm1 hanm2 _ ihkl ρT ρK ρR hi => by
      have hnm1' : noSurfaceMethKeyFields (renameAllSchema ρT ρK ρR s1).entries = true := by
        cases s1; simp [renameAllSchema, Schema.entries, noSurfaceMethKeyFields_renameAll]; exact hnm1
      have hanm2' : allNonMethKeyFields (renameAllKeyFields ρT ρK ρR es2) = true := by
        rw [allNonMethKeyFields_renameAll]; exact hanm2
      have hkl' : SubKeyLookup (renameAllSchema ρT ρK ρR s1).entries (renameAllKeyFields ρT ρK ρR es2) := by
        cases s1; exact ihkl ρT ρK ρR hi
      exact .sub_open_closed_cov hnm1' hanm2' hkl')
    (fun {_ es _} hnms _ ihlko ρT ρK ρR hi => by
      have hnms' : noSurfaceMethKeyFields (renameAllKeyFields ρT ρK ρR es) = true := by
        rw [noSurfaceMethKeyFields_renameAll]; exact hnms
      exact .sub_rec_to_open hnms' (ihlko ρT ρK ρR hi))
    (fun {s fs} hnms hanm _ ihotr ρT ρK ρR hi => by
      have hnms' : noSurfaceMethKeyFields (renameAllSchema ρT ρK ρR s).entries = true := by
        cases s; simp [renameAllSchema, Schema.entries, noSurfaceMethKeyFields_renameAll]; exact hnms
      have hanm' : allNonMethFields (renameAllFields ρT ρK ρR fs) = true := by
        rw [allNonMethFields_renameAll]; exact hanm
      have hotr' : SubOpenToRec (renameAllSchema ρT ρK ρR s).entries (renameAllFields ρT ρK ρR fs) := by
        cases s; exact ihotr ρT ρK ρR hi
      exact .sub_open_to_rec hnms' hanm' hotr')
    (fun _ ih ρT ρK ρR hi => .sub_union_l (ih ρT ρK ρR hi))
    (fun _ ih ρT ρK ρR hi => .sub_union_r (ih ρT ρK ρR hi))
    (fun _ _ ih1 ih2 ρT ρK ρR hi => .sub_union_elim (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi))
    (fun _ _ ih1 ih2 ρT ρK ρR hi => .sub_trans (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun _ _ ih ihs ρT ρK ρR hi => .cons (ih ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun _ _ ih ihs ρT ρK ρR hi => .cons (ih ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun _ _ ih ihs ρT ρK ρR hi => .cons_cov (ih ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ _ ih ihs ρT ρK ρR hi => .cons_contra (ih ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ _ _ ih1 ih2 ihs ρT ρK ρR hi => .cons_inv (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ ihs ρT ρK ρR hi => .cons_bivar (ihs ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun _ _ ih ihs ρT ρK ρR hi => .cons (ih ρT ρK ρR hi) (ihs ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {fs1 k t1 _ _} hlk _ _ ih ihrest ρT ρK ρR hi => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) k = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {fs1 _ str2 t1 _ _} hlk _ _ ih ihrest ρT ρK ρR hi => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun {fs1 _ str2 t1 _ _ _ _} hlk _ _ _ _ ihm ihself iharr ihrest ρT ρK ρR hi => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_erase_direct hlk' (ihm ρT ρK ρR hi) (ihself ρT ρK ρR hi) (iharr ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun {fs1 _ str2 t1 _ _ _ _ _} hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest ρT ρK ρR hi => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      have hunf' := ihunf ρT ρK ρR hi
      rw [renameAll_substTy0] at hunf'
      exact .cons_erase_mu hlk' (ihm ρT ρK ρR hi) (ihmu ρT ρK ρR hi) hunf' (iharr ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {es1 k t1 _ _} hlk _ _ ih ihrest ρT ρK ρR hi => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (.lit k) = some (renameAll ρT ρK ρR t1) := by
        have h0 := lookupColKey_renameAllKeyFields (ρT := ρT) (ρR := ρR) hi es1 (.lit k)
        simp [renameColKey, hlk] at h0
        exact h0
      exact .cons hlk' (ih ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {es1 k2 t1 _ _} hlk _ _ ih ihrest ρT ρK ρR hi => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k2) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hi, hlk]; rfl
      exact .cons hlk' (ih ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {es1 k2 t1 _ _} hlk _ _ _ ih1 ih2 ihrest ρT ρK ρR hi => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k2) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hi, hlk]; rfl
      exact .cons hlk' (ih1 ρT ρK ρR hi) (ih2 ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .nil)
    (fun {_ es2 _ k1 _ _} hp _ ihrest ρT ρK ρR hi =>
      .cons_present (isSome_lookupColKey_renameAll hi hp) (ihrest ρT ρK ρR hi))
    (fun {es1 es2 _ k1 _ t1 _} hnone hlk1 _ _ ihsub ihrest ρT ρK ρR hi => by
      have hnone' : lookupColKey (renameAllKeyFields ρT ρK ρR es2) (renameColKey ρK k1) = none := by
        rw [lookupColKey_renameAllKeyFields hi, hnone]; rfl
      have hlk1' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k1) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hi, hlk1]; rfl
      exact .cons_dropped hnone' hlk1' (ihsub ρT ρK ρR hi) (ihrest ρT ρK ρR hi))
    (fun _ _ _ _ => .closed)
    (fun _ ih ρT ρK ρR hi => .slush (ih ρT ρK ρR hi))
    (fun _ ih ρT ρK ρR hi => .rvar (ih ρT ρK ρR hi))
    (fun _ _ _ _ => .refl)
    (fun {es1 es2} hk _ ihcov ρT ρK ρR hi => by
      have hk' : (renameAllKeyFields ρT ρK ρR es1).map Prod.fst = (renameAllKeyFields ρT ρK ρR es2).map Prod.fst := by
        rw [renameAllKeyFields_fst, renameAllKeyFields_fst, hk]
      have hcov' : SubCovList ((renameAllKeyFields ρT ρK ρR es1).map Prod.snd) ((renameAllKeyFields ρT ρK ρR es2).map Prod.snd) := by
        rw [renameAllKeyFields_snd, renameAllKeyFields_snd]
        exact ihcov ρT ρK ρR hi
      exact .ordered hk' hcov')
    (fun {es1 es2 _} hpres _ ihkl ρT ρK ρR hi => by
      refine .unordered_closed (fun p hp => ?_) (ihkl ρT ρK ρR hi)
      have hmem_rename : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l →
          ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd tl ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl h => subst h; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr h =>
              obtain ⟨p0, hp0, heqk⟩ := ihl h
              exact ⟨p0, List.mem_cons_of_mem _ hp0, heqk⟩
      obtain ⟨p0, hp0, heqk⟩ := hmem_rename hp
      rw [heqk]
      exact isSome_lookupColKey_renameAll hi (hpres p0 hp0))
    (fun {es1 es2 _ _} hpres _ ihkl ρT ρK ρR hi => by
      refine .unordered_rvar (fun p hp => ?_) (ihkl ρT ρK ρR hi)
      have hmem_rename : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l →
          ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd tl ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl h => subst h; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr h =>
              obtain ⟨p0, hp0, heqk⟩ := ihl h
              exact ⟨p0, List.mem_cons_of_mem _ hp0, heqk⟩
      obtain ⟨p0, hp0, heqk⟩ := hmem_rename hp
      rw [heqk]
      exact isSome_lookupColKey_renameAll hi (hpres p0 hp0))
    (fun _ _ _ ihkl ihd ihtl ρT ρK ρR hi =>
      .unordered_slush (ihkl ρT ρK ρR hi) (ihd ρT ρK ρR hi) (ihtl ρT ρK ρR hi))
    h

theorem sub_renameTy {t u : Ty} (h : Sub t u) (ρ : Nat → Nat) :
    Sub (renameTy ρ t) (renameTy ρ u) :=
  sub_renameAll h ρ (fun i => i) (fun i => i) (fun _ _ hij => hij)

private theorem shiftKey1_ne_zero : ∀ (k : ColKey), shiftKey 1 k ≠ .kvar 0
  | .lit _, h => by cases h
  | .kvar i, h => by simp [shiftKey, renameColKey] at h

private theorem shiftKeyList1_not_contains_zero :
    ∀ (ks : List ColKey), (shiftKeyList 1 ks).contains (.kvar 0) = false
  | [] => rfl
  | k :: rest => by
    dsimp only [shiftKeyList, renameColKeyList]
    rw [List.contains_cons]
    have hne : (ColKey.kvar 0 == shiftKey 1 k) = false := by
      cases hb : (ColKey.kvar 0 == shiftKey 1 k)
      · rfl
      · exact False.elim (shiftKey1_ne_zero k (LawfulBEq.eq_of_beq hb).symm)
    have hne' : (ColKey.kvar 0 == renameColKey (fun i => i + 1) k) = false := hne
    rw [hne', Bool.false_or]
    exact shiftKeyList1_not_contains_zero rest

private theorem shiftKeyList1_contains_succ (i : Nat) :
    ∀ (ks : List ColKey), (shiftKeyList 1 ks).contains (.kvar (i + 1)) = ks.contains (.kvar i)
  | [] => rfl
  | k :: rest => by
    dsimp only [shiftKeyList, renameColKeyList]
    rw [List.contains_cons, List.contains_cons]
    have hbeq : (ColKey.kvar (i + 1) == renameColKey (fun n => n + 1) k) = (ColKey.kvar i == k) :=
      renameColKey_beq_of_inj (fun _ _ h => by dsimp at h; omega) (.kvar i) k
    have hrest : (renameColKeyList (fun n => n + 1) rest).contains (.kvar (i + 1)) = rest.contains (.kvar i) :=
      shiftKeyList1_contains_succ i rest
    rw [hbeq, hrest]

theorem wfKeyCtx_enterKey {ΓK : List (List ColKey)} (avoid : List ColKey)
    (hwf : WfKeyCtx ΓK = true) :
    WfKeyCtx ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) = true := by
  simp only [WfKeyCtx, List.all_eq_true]
  intro idx hmem
  simp only [List.length_cons, List.length_map, List.mem_range] at hmem
  cases idx with
  | zero =>
    have hz := shiftKeyList1_not_contains_zero avoid
    simp only [List.getElem?_cons_zero, Bool.not_eq_true']
    exact hz
  | succ i =>
    have hi : i < ΓK.length := Nat.lt_of_succ_lt_succ hmem
    have hc := List.all_eq_true.mp hwf i (List.mem_range.mpr hi)
    cases hg : ΓK[i]? with
    | none =>
      rw [List.getElem?_eq_getElem hi] at hg
      cases hg
    | some av =>
      simp [hg] at hc ⊢
      have hc' : av.contains (.kvar i) = false := by simp [hc]
      have hs := shiftKeyList1_contains_succ i av
      rw [hc'] at hs
      simp at hs
      exact hs

theorem contains_renameColKeyList {ρK : Nat → Nat} (hinj : ∀ i j, ρK i = ρK j → i = j) :
    ∀ (ks : List ColKey) (k : ColKey),
      (renameColKeyList ρK ks).contains (renameColKey ρK k) = ks.contains k
  | [], _ => rfl
  | k' :: rest, k => by
    simp only [renameColKeyList, List.contains_cons, renameColKey_beq_of_inj hinj k k',
      contains_renameColKeyList hinj rest]

theorem mem_of_mem_shiftKeyList1 :
    ∀ {ks : List ColKey} {k : ColKey}, k ∈ shiftKeyList 1 ks → ∃ k0 ∈ ks, k = shiftKey 1 k0
  | [], _, hm => by cases hm
  | k0 :: rest, _, hm => by
    simp only [shiftKeyList, renameColKeyList] at hm
    cases List.mem_cons.mp hm with
    | inl h => exact ⟨k0, List.mem_cons_self, h⟩
    | inr h =>
      obtain ⟨k1, hk1, heq⟩ := mem_of_mem_shiftKeyList1 h
      exact ⟨k1, List.mem_cons_of_mem _ hk1, heq⟩

theorem shiftKey1_renameColKey (ρK : Nat → Nat) (k : ColKey) :
    shiftKey 1 (renameColKey ρK k) = renameColKey (liftTyRen 1 ρK) (shiftKey 1 k) := by
  cases k with
  | lit _ => rfl
  | kvar i =>
    dsimp only [shiftKey, renameColKey, liftTyRen]
    have hnl : ¬ (i + 1 < 1) := by omega
    simp [hnl]; omega

theorem shiftKeyList1_renameColKeyList (ρK : Nat → Nat) :
    ∀ (ks : List ColKey),
      shiftKeyList 1 (renameColKeyList ρK ks) = renameColKeyList (liftTyRen 1 ρK) (shiftKeyList 1 ks)
  | [] => rfl
  | k :: rest => by
    dsimp only [shiftKeyList, renameColKeyList]
    have h1 : renameColKey (fun i => i + 1) (renameColKey ρK k) =
        renameColKey (liftTyRen 1 ρK) (renameColKey (fun i => i + 1) k) := shiftKey1_renameColKey ρK k
    have h2 : renameColKeyList (fun i => i + 1) (renameColKeyList ρK rest) =
        renameColKeyList (liftTyRen 1 ρK) (renameColKeyList (fun i => i + 1) rest) :=
      shiftKeyList1_renameColKeyList ρK rest
    rw [h1, h2]

def AllRenValid (ΓK ΓR ΓK' ΓR' : List (List ColKey)) (ρK ρR : Nat → Nat) : Prop :=
  (∀ i j, ρK i = ρK j → i = j) ∧
  (∀ k1 k2, KeyApart ΓK k1 k2 = true → KeyApart ΓK' (renameColKey ρK k1) (renameColKey ρK k2) = true) ∧
  (∀ r k, RowApart ΓR r k = true → RowApart ΓR' (ρR r) (renameColKey ρK k) = true)

theorem allRenValid_id (ΓK ΓR : List (List ColKey)) :
    AllRenValid ΓK ΓR ΓK ΓR (fun i => i) (fun i => i) :=
  ⟨fun _ _ h => h,
   fun k1 k2 h => by rwa [renameColKey_id, renameColKey_id],
   fun _ k h => by rwa [renameColKey_id]⟩

theorem keyApart_shift1 (ΓK : List (List ColKey)) (av0 : List ColKey) :
    ∀ {k1 k2 : ColKey}, KeyApart ΓK k1 k2 = true →
      KeyApart (av0 :: ΓK.map (shiftKeyList 1)) (shiftKey 1 k1) (shiftKey 1 k2) = true
  | .lit s1, .lit s2, h => h
  | .lit s1, .kvar j, h => by
    simp only [KeyApart] at h
    dsimp only [shiftKey, renameColKey]
    have hadd : j + 1 = Nat.succ j := rfl
    simp only [KeyApart, hadd, List.getElem?_cons_succ, List.getElem?_map]
    cases hg : ΓK[j]? with
    | none => simp [hg] at h
    | some av =>
      simp only [hg, Option.map_some, Option.getD_some] at h ⊢
      have hc := contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => by omega) av (.lit s1)
      exact hc.trans h
  | .kvar i, .lit s2, h => by
    simp only [KeyApart, Bool.or_false] at h
    dsimp only [shiftKey, renameColKey]
    have hadd : i + 1 = Nat.succ i := rfl
    simp only [KeyApart, hadd, List.getElem?_cons_succ, List.getElem?_map, Bool.or_false]
    cases hg : ΓK[i]? with
    | none => simp [hg] at h
    | some av =>
      simp only [hg, Option.map_some, Option.getD_some] at h ⊢
      have hc := contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => by omega) av (.lit s2)
      exact hc.trans h
  | .kvar i, .kvar j, h => by
    simp only [KeyApart, Bool.or_eq_true] at h
    dsimp only [shiftKey, renameColKey]
    simp only [KeyApart, List.getElem?_cons_succ, List.getElem?_map, Bool.or_eq_true]
    rcases h with h1 | h2
    · left
      cases hg : ΓK[i]? with
      | none => simp [hg] at h1
      | some av =>
        simp only [hg, Option.map_some, Option.getD_some] at h1 ⊢
        have hc := contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => by omega) av (.kvar j)
        exact hc.trans h1
    · right
      cases hg : ΓK[j]? with
      | none => simp [hg] at h2
      | some av =>
        simp only [hg, Option.map_some, Option.getD_some] at h2 ⊢
        have hc := contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => by omega) av (.kvar i)
        exact hc.trans h2

theorem rowApart_shift1 (ΓR : List (List ColKey)) {r : Nat} {k : ColKey}
    (h : RowApart ΓR r k = true) :
    RowApart (ΓR.map (shiftKeyList 1)) r (shiftKey 1 k) = true := by
  simp only [RowApart, List.getElem?_map] at h ⊢
  cases hg : ΓR[r]? with
  | none => simp [hg] at h
  | some av =>
    simp only [hg, Option.map_some, Option.getD_some] at h ⊢
    have hc := contains_renameColKeyList (ρK := fun n => n + 1) (fun _ _ he => by omega) av k
    exact hc.trans h

theorem allRenValid_shiftKey1 (ΓK ΓR : List (List ColKey)) (avoid : List ColKey) :
    AllRenValid ΓK ΓR ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (fun i => i + 1) (fun i => i) :=
  ⟨fun i j h => by dsimp at h; omega,
   fun _ _ h => keyApart_shift1 ΓK (shiftKeyList 1 avoid) h,
   fun _ _ h => rowApart_shift1 ΓR h⟩

theorem allRenValid_shiftRow1 (ΓK ΓR : List (List ColKey)) (avoid : List ColKey) :
    AllRenValid ΓK ΓR ΓK (avoid :: ΓR) (fun i => i) (fun i => i + 1) :=
  ⟨fun _ _ h => h,
   fun _ _ h => by rwa [renameColKey_id, renameColKey_id],
   fun r k h => by
     rw [renameColKey_id]
     simp [RowApart] at h ⊢
     exact h⟩

private theorem contains_mem_iff {ks : List ColKey} {k : ColKey} :
    ks.contains k = true ↔ k ∈ ks := List.contains_iff_mem

private theorem liftKey_mem_helper {ΓK ΓK' : List (List ColKey)} {ρK : Nat → Nat}
    (hK : ∀ k1 k2, KeyApart ΓK k1 k2 = true → KeyApart ΓK' (renameColKey ρK k1) (renameColKey ρK k2) = true)
    (av0' : List ColKey) (i : Nat) (k2 : ColKey) {av : List ColKey}
    (hg : ΓK[i]? = some av) (hcont : (shiftKeyList 1 av).contains k2 = true) :
    KeyApart (av0' :: ΓK'.map (shiftKeyList 1))
      (renameColKey (liftTyRen 1 ρK) (.kvar (i + 1)))
      (renameColKey (liftTyRen 1 ρK) k2) = true := by
  obtain ⟨k2_0, hk2_0, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hcont)
  have hap0 : KeyApart ΓK (.kvar i) k2_0 = true := by
    simp only [KeyApart, hg, Option.map_some, Option.getD_some, Bool.or_eq_true]
    exact Or.inl (contains_mem_iff.mpr hk2_0)
  have hap' := keyApart_shift1 ΓK' av0' (hK (.kvar i) k2_0 hap0)
  rw [shiftKey1_renameColKey ρK (.kvar i), shiftKey1_renameColKey ρK k2_0] at hap'
  exact hap'

theorem allRenValid_liftKey {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρK ρR : Nat → Nat}
    (av : List ColKey) (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR) :
    AllRenValid
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1))
      (ΓR.map (shiftKeyList 1))
      ((shiftKeyList 1 (renameColKeyList ρK av)) :: ΓK'.map (shiftKeyList 1))
      (ΓR'.map (shiftKeyList 1))
      (liftTyRen 1 ρK) ρR := by
  obtain ⟨hinj, hK, hR⟩ := hv
  have hinj' := liftTyRen_inj_1 hinj
  refine ⟨hinj', ?_, ?_⟩
  · intro k1 k2 hap
    let av0' := shiftKeyList 1 (renameColKeyList ρK av)
    have h_one_dir : ∀ (idx : Nat) (other : ColKey),
        (((shiftKeyList 1 av :: ΓK.map (shiftKeyList 1))[idx]?.map (·.contains other)).getD false) = true →
        KeyApart (av0' :: ΓK'.map (shiftKeyList 1))
          (renameColKey (liftTyRen 1 ρK) (.kvar idx))
          (renameColKey (liftTyRen 1 ρK) other) = true := by
      intro idx other hdir
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hdir
        have hcont' : (renameColKeyList (liftTyRen 1 ρK) (shiftKeyList 1 av)).contains
            (renameColKey (liftTyRen 1 ρK) other) = true := by
          rw [contains_renameColKeyList hinj']
          exact hdir
        rw [← shiftKeyList1_renameColKeyList] at hcont'
        have hz : renameColKey (liftTyRen 1 ρK) (.kvar 0) = .kvar 0 := rfl
        rw [hz]
        simp only [KeyApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some, Bool.or_eq_true]
        exact Or.inl hcont'
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hdir
        cases hg : ΓK[i]? with
        | none => simp [hg] at hdir
        | some avi =>
          simp only [hg, Option.map_some, Option.getD_some] at hdir
          exact liftKey_mem_helper hK av0' i other hg hdir
    cases k1 with
    | lit s1 =>
      cases k2 with
      | lit s2 => exact hap
      | kvar j =>
        simp only [KeyApart] at hap
        rw [keyApart_symm]
        exact h_one_dir j (.lit s1) hap
    | kvar i =>
      cases k2 with
      | lit s2 =>
        simp only [KeyApart, Bool.or_false] at hap
        exact h_one_dir i (.lit s2) hap
      | kvar j =>
        simp only [KeyApart, Bool.or_eq_true] at hap
        rcases hap with h1 | h2
        · exact h_one_dir i (.kvar j) h1
        · rw [keyApart_symm]
          exact h_one_dir j (.kvar i) h2
  · intro r k hr
    simp only [RowApart, List.getElem?_map] at hr ⊢
    cases hgr : ΓR[r]? with
    | none => simp [hgr] at hr
    | some avr =>
      simp only [hgr, Option.map_some, Option.getD_some] at hr
      obtain ⟨k0, hk0, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hr)
      have hr0 : RowApart ΓR r k0 = true := by
        simp only [RowApart, hgr, Option.map_some, Option.getD_some]
        exact contains_mem_iff.mpr hk0
      have hr' := rowApart_shift1 ΓR' (hR r k0 hr0)
      simp only [RowApart, List.getElem?_map] at hr'
      rwa [shiftKey1_renameColKey ρK k0] at hr'

theorem allRenValid_liftRow {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρK ρR : Nat → Nat}
    (av : List ColKey) (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR) :
    AllRenValid ΓK (av :: ΓR) ΓK' ((renameColKeyList ρK av) :: ΓR') ρK (liftTyRen 1 ρR) := by
  obtain ⟨hinj, hK, hR⟩ := hv
  refine ⟨hinj, hK, ?_⟩
  intro r k hr
  cases r with
  | zero =>
    have hz : liftTyRen 1 ρR 0 = 0 := rfl
    rw [hz]
    simp only [RowApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hr ⊢
    rwa [contains_renameColKeyList hinj]
  | succ r0 =>
    have hnl : ¬ (r0 + 1 < 1) := by omega
    have hadd : 1 + ρR r0 = (ρR r0).succ := Nat.one_add (ρR r0)
    simp only [RowApart, List.getElem?_cons_succ, liftTyRen, hnl, ↓reduceIte, Nat.add_sub_cancel, hadd] at hr ⊢
    exact hR r0 k hr

theorem pairwiseKeyApart_map {ΓK ΓK' : List (List ColKey)} {f : ColKey → ColKey}
    (hf : ∀ k1 k2, KeyApart ΓK k1 k2 = true → KeyApart ΓK' (f k1) (f k2) = true) :
    ∀ {ks : List ColKey}, pairwiseKeyApart ΓK ks = true → pairwiseKeyApart ΓK' (ks.map f) = true
  | [], _ => rfl
  | k :: rest, h => by
    simp only [pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at h
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, pairwiseKeyApart_map hf h.2⟩
    intro fk hfk
    obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hfk
    exact hf k k2 (h.1 k2 hk2)

mutual
theorem sepTy_renameAll :
    ∀ {t : Ty} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepTy ΓK ΓR t = true → SepTy ΓK' ΓR' (renameAll ρT ρK ρR t) = true
  | .num, _, _, _, _, _, _, _, _, _ | .str, _, _, _, _, _, _, _, _, _
  | .singStr _, _, _, _, _, _, _, _, _, _ | .bool, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _ | .top, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _ | .tvar _, _, _, _, _, _, _, _, _, _ => rfl
  | .arrow ps r, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTyList_renameAll (l := ps) hv hs.1, sepTy_renameAll (t := r) hv hs.2]
  | .meth s fn, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := s) hv hs.1.1, sepTy_renameAll (t := fn) hv hs.1.2,
      isCallableMethFnTy_renameAll, hs.2]
  | .forall_ b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := b) hv hs]
  | .forallKey av b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := b) (allRenValid_liftKey av hv) hs]
  | .forallRow av b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := b) (allRenValid_liftRow av hv) hs]
  | .mu b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := b) hv hs]
  | .tuple ts, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTyList_renameAll (l := ts) hv hs]
  | .ref t, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := t) hv hs]
  | .rawArray t, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := t) hv hs]
  | .record fs, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTyFields_renameAll (f := fs) hv hs]
  | .openRec s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepSchema_renameAll (s := s) hv hs]
  | .table s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepSchema_renameAll (s := s) hv hs]
  | .row s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepSchema_renameAll (s := s) hv hs]
  | .data _ as_, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTyVars_renameAll (v := as_) hv hs]
  | .refine _ as_ _ u, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTyVars_renameAll (v := as_) hv hs.1, sepTy_renameAll (t := u) hv hs.2]
  | .union a b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [renameAll, SepTy, sepTy_renameAll (t := a) hv hs.1, sepTy_renameAll (t := b) hv hs.2]

theorem sepRowTail_renameAll :
    ∀ {tl : RowTail} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepRowTail ΓK ΓR tl = true →
      SepRowTail ΓK' ΓR' (renameAllRowTail ρT ρK ρR tl) = true
  | .closed, _, _, _, _, _, _, _, _, _ | .rvar _, _, _, _, _, _, _, _, _, _ => rfl
  | .slush t, _, _, _, _, _, _, _, hv, hs => by
    simp [SepRowTail] at hs
    simp [renameAllRowTail, SepRowTail, sepTy_renameAll (t := t) hv hs.1, noSurfaceMeth_renameAll, hs.2]

theorem sepSchema_renameAll :
    ∀ {s : Schema} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepSchema ΓK ΓR s = true →
      SepSchema ΓK' ΓR' (renameAllSchema ρT ρK ρR s) = true
  | .mk es tl ord, _, _, _, _, ρT, ρK, ρR, hv, hs => by
    simp only [SepSchema, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hpw, hnm⟩, hkf⟩, hrt⟩, htl⟩ := hs
    simp only [renameAllSchema, SepSchema, renameAllKeyFields_fst, noSurfaceMethKeyFields_renameAll, Bool.and_eq_true]
    refine ⟨⟨⟨⟨pairwiseKeyApart_map hv.2.1 hpw, hnm⟩, sepKeyFields_renameAll (es := es) hv hkf⟩,
      sepRowTail_renameAll (tl := tl) hv hrt⟩, ?_⟩
    cases tl with
    | closed => trivial
    | slush _ => exact htl
    | rvar r =>
      simp only [renameAllRowTail, Bool.and_eq_true, List.all_eq_true] at htl ⊢
      refine ⟨htl.1, fun p hp => ?_⟩
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l →
          ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl h => subst h; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr h =>
              obtain ⟨p0, hp0, heq⟩ := ihl h
              exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨⟨k0, t0⟩, hp0, heqk⟩ := hmem hp
      cases p with
      | mk pk pt =>
        simp at heqk
        subst heqk
        exact hv.2.2 r k0 (htl.2 (k0, t0) hp0)

theorem sepKeyFields_renameAll :
    ∀ {es : List (ColKey × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepKeyFields ΓK ΓR es = true →
      SepKeyFields ΓK' ΓR' (renameAllKeyFields ρT ρK ρR es) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepKeyFields] at hs
    simp [renameAllKeyFields, SepKeyFields, sepTy_renameAll (t := t) hv hs.1,
      sepKeyFields_renameAll (es := rest) hv hs.2]

theorem sepTyList_renameAll :
    ∀ {l : List Ty} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepTyList ΓK ΓR l = true →
      SepTyList ΓK' ΓR' (renameAllList ρT ρK ρR l) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | t :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyList] at hs
    simp [renameAllList, SepTyList, sepTy_renameAll (t := t) hv hs.1,
      sepTyList_renameAll (l := rest) hv hs.2]

theorem sepTyFields_renameAll :
    ∀ {f : List (PString × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepTyFields ΓK ΓR f = true →
      SepTyFields ΓK' ΓR' (renameAllFields ρT ρK ρR f) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyFields] at hs
    simp [renameAllFields, SepTyFields, sepTy_renameAll (t := t) hv hs.1,
      sepTyFields_renameAll (f := rest) hv hs.2]

theorem sepTyVars_renameAll :
    ∀ {v : List (Variance × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat},
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepTyVars ΓK ΓR v = true →
      SepTyVars ΓK' ΓR' (renameAllVarList ρT ρK ρR v) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyVars] at hs
    simp [renameAllVarList, SepTyVars, sepTy_renameAll (t := t) hv hs.1,
      sepTyVars_renameAll (v := rest) hv hs.2]
end

theorem substAllKeyFields_fst (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)),
      (substAllKeyFields σT σK σR es).map Prod.fst = (es.map Prod.fst).map (substColKey σK)
  | [] => rfl
  | (k, _) :: rest => congrArg (substColKey σK k :: ·) (substAllKeyFields_fst σT σK σR rest)

theorem substAllKeyFields_snd (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es : List (ColKey × Ty)),
      (substAllKeyFields σT σK σR es).map Prod.snd = substAllList σT σK σR (es.map Prod.snd)
  | [] => rfl
  | (_, t) :: rest => congrArg (substAll σT σK σR t :: ·) (substAllKeyFields_snd σT σK σR rest)

theorem substAllFields_map_lit (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs : List (PString × Ty)),
      (substAllFields σT σK σR fs).map (fun (k, t) => (ColKey.lit k, t)) =
        substAllKeyFields σT σK σR (fs.map (fun (k, t) => (ColKey.lit k, t)))
  | [] => rfl
  | (k, t) :: rest =>
    congrArg ((ColKey.lit k, substAll σT σK σR t) :: ·) (substAllFields_map_lit σT σK σR rest)

theorem pairwiseKeyApart_append {ΓK : List (List ColKey)} {xs ys : List ColKey}
    (hx : pairwiseKeyApart ΓK xs = true)
    (hy : pairwiseKeyApart ΓK ys = true)
    (hxy : ∀ x ∈ xs, ∀ y ∈ ys, KeyApart ΓK x y = true) :
    pairwiseKeyApart ΓK (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons k rest ih =>
    simp only [pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hx
    simp only [List.cons_append, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ih hx.2 (fun x hx_mem y hy_mem => hxy x (List.mem_cons_of_mem _ hx_mem) y hy_mem)⟩
    intro z hz
    cases List.mem_append.mp hz with
    | inl hzr => exact hx.1 z hzr
    | inr hzy => exact hxy k List.mem_cons_self z hzy

theorem sepKeyFields_append {ΓK ΓR : List (List ColKey)} :
    ∀ (es1 es2 : List (ColKey × Ty)),
      SepKeyFields ΓK ΓR (es1 ++ es2) = (SepKeyFields ΓK ΓR es1 && SepKeyFields ΓK ΓR es2)
  | [], _ => rfl
  | (_, t) :: rest, es2 => by
    simp [SepKeyFields, sepKeyFields_append rest es2, Bool.and_assoc]

theorem shiftKey1_substColKey (σK : Nat → ColKey) (k : ColKey) :
    shiftKey 1 (substColKey σK k) = substColKey (liftKeySubstAll 1 σK) (shiftKey 1 k) := by
  cases k with
  | lit _ => rfl
  | kvar i =>
    dsimp only [shiftKey, renameColKey, substColKey, liftKeySubstAll]
    have hnl : ¬ (i + 1 < 1) := by omega
    simp [hnl]

theorem shiftKeyList1_substColKeyList (σK : Nat → ColKey) :
    ∀ (ks : List ColKey),
      shiftKeyList 1 (substColKeyList σK ks) = substColKeyList (liftKeySubstAll 1 σK) (shiftKeyList 1 ks)
  | [] => rfl
  | k :: rest => by
    dsimp only [shiftKeyList, renameColKeyList, substColKeyList]
    have h1 : renameColKey (fun i => i + 1) (substColKey σK k) =
        substColKey (liftKeySubstAll 1 σK) (renameColKey (fun i => i + 1) k) := shiftKey1_substColKey σK k
    have h2 : renameColKeyList (fun i => i + 1) (substColKeyList σK rest) =
        substColKeyList (liftKeySubstAll 1 σK) (renameColKeyList (fun i => i + 1) rest) :=
      shiftKeyList1_substColKeyList σK rest
    rw [h1, h2]

theorem contains_substColKeyList {σK : Nat → ColKey} :
    ∀ {ks : List ColKey} {k : ColKey},
      ks.contains k = true → (substColKeyList σK ks).contains (substColKey σK k) = true
  | [], _, h => by simp at h
  | k' :: rest, k, h => by
    rw [List.contains_cons] at h
    dsimp only [substColKeyList]
    rw [List.contains_cons]
    rcases (Bool.or_eq_true _ _).mp h with heq | hrest
    · have hk : k = k' := LawfulBEq.eq_of_beq heq
      subst hk
      simp
    · exact (Bool.or_eq_true _ _).mpr (Or.inr (contains_substColKeyList hrest))

def AllSubstValid (ΓK ΓR ΓK' ΓR' : List (List ColKey))
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Prop :=
  WfKeyCtx ΓK' = true ∧
  (∀ i, SepTy ΓK' ΓR' (σT i) = true ∧ noSurfaceMeth (σT i) = true) ∧
  (∀ k1 k2, KeyApart ΓK k1 k2 = true → KeyApart ΓK' (substColKey σK k1) (substColKey σK k2) = true) ∧
  (∀ r, (σR r).ordered = false) ∧
  (∀ r, SepSchema ΓK' ΓR' (σR r) = true) ∧
  (∀ r k, RowApart ΓR r k = true → KeyApartFromSchema ΓK' ΓR' (substColKey σK k) (σR r) = true)

theorem keyApartFromSchema_renameAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {ρT ρK ρR : Nat → Nat}
    (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR) {k : ColKey} {s : Schema}
    (h : KeyApartFromSchema ΓK ΓR k s = true) :
    KeyApartFromSchema ΓK' ΓR' (renameColKey ρK k) (renameAllSchema ρT ρK ρR s) = true := by
  cases s with
  | mk es tl ord =>
    simp only [KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true] at h
    simp only [renameAllSchema, KeyApartFromSchema, Schema.entries, Schema.tail, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, ?_⟩
    · intro p hp
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l →
          ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr hh =>
              obtain ⟨p0, hp0, heq⟩ := ihl hh
              exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨⟨k0, t0⟩, hp0, heqk⟩ := hmem hp
      cases p with
      | mk pk pt =>
        simp at heqk
        subst heqk
        exact hv.2.1 k k0 (h.1 (k0, t0) hp0)
    · cases tl with
      | closed => trivial
      | slush _ => cases h.2
      | rvar r => exact hv.2.2 r k h.2

theorem allSubstValid_liftTy {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    AllSubstValid ΓK ΓR ΓK' ΓR' (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) := by
  obtain ⟨hwf, hT, hK, hRo, hRs, hRa⟩ := hv
  refine ⟨hwf, ?_, hK, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [liftTySubstAll, shiftAll]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨sepTy_renameAll (allRenValid_id ΓK' ΓR') (hT j).1,
             (noSurfaceMeth_renameAll _ _ _ _).trans (hT j).2⟩
  · intro r
    dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    cases hsr : σR r with
    | mk es tl ord =>
      have ho := hRo r
      rw [hsr] at ho
      exact ho
  · intro r
    dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hren : AllRenValid ΓK' ΓR' ΓK' ΓR' (fun i => i + 0) (fun i => i + 0) :=
      ⟨fun _ _ h => Nat.add_right_cancel h,
       fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk,
       fun _ k0 hr => by cases k0 <;> simpa [renameColKey] using hr⟩
    exact sepSchema_renameAll hren (hRs r)
  · intro r k hr
    dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hren : AllRenValid ΓK' ΓR' ΓK' ΓR' (fun i => i + 0) (fun i => i + 0) :=
      ⟨fun _ _ h => Nat.add_right_cancel h,
       fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk,
       fun _ k0 hr0 => by cases k0 <;> simpa [renameColKey] using hr0⟩
    have hka := keyApartFromSchema_renameAll (ρT := fun i => i + 1) hren (hRa r k hr)
    have hkz : renameColKey (fun i => i + 0) (substColKey σK k) = substColKey σK k :=
      shiftKey_zero _
    rwa [hkz] at hka

theorem allSubstValid_liftKey {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (av : List ColKey) (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    AllSubstValid
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1))
      (ΓR.map (shiftKeyList 1))
      ((shiftKeyList 1 (substColKeyList σK av)) :: ΓK'.map (shiftKeyList 1))
      (ΓR'.map (shiftKeyList 1))
      (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) := by
  obtain ⟨hwf, hT, hK, hRo, hRs, hRa⟩ := hv
  let av' := substColKeyList σK av
  have hrenK : AllRenValid ΓK' ΓR' ((shiftKeyList 1 av') :: ΓK'.map (shiftKeyList 1)) (ΓR'.map (shiftKeyList 1))
      (fun i => i + 1) (fun i => i + 0) :=
    ⟨fun _ _ h => Nat.add_right_cancel h,
     fun _ _ hk => keyApart_shift1 ΓK' (shiftKeyList 1 av') hk,
     fun _ _ hr => rowApart_shift1 ΓR' hr⟩
  refine ⟨wfKeyCtx_enterKey av' hwf, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp only [liftTySubstAll, shiftAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact ⟨sepTy_renameAll hrenK (hT i).1,
           (noSurfaceMeth_renameAll _ _ _ _).trans (hT i).2⟩
  · intro k1 k2 hap
    let av0' := shiftKeyList 1 av'
    have h_one_dir : ∀ (idx : Nat) (other : ColKey),
        (((shiftKeyList 1 av :: ΓK.map (shiftKeyList 1))[idx]?.map (·.contains other)).getD false) = true →
        KeyApart (av0' :: ΓK'.map (shiftKeyList 1))
          (substColKey (liftKeySubstAll 1 σK) (.kvar idx))
          (substColKey (liftKeySubstAll 1 σK) other) = true := by
      intro idx other hdir
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hdir
        have hcont' : (substColKeyList (liftKeySubstAll 1 σK) (shiftKeyList 1 av)).contains
            (substColKey (liftKeySubstAll 1 σK) other) = true :=
          contains_substColKeyList hdir
        rw [← shiftKeyList1_substColKeyList] at hcont'
        have hz : substColKey (liftKeySubstAll 1 σK) (.kvar 0) = .kvar 0 := rfl
        rw [hz]
        simp only [KeyApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some, Bool.or_eq_true]
        exact Or.inl hcont'
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hdir
        cases hg : ΓK[i]? with
        | none => simp [hg] at hdir
        | some avi =>
          simp only [hg, Option.map_some, Option.getD_some] at hdir
          obtain ⟨k2_0, hk2_0, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hdir)
          have hap0 : KeyApart ΓK (.kvar i) k2_0 = true := by
            simp only [KeyApart, hg, Option.map_some, Option.getD_some, Bool.or_eq_true]
            exact Or.inl (contains_mem_iff.mpr hk2_0)
          have hap' := keyApart_shift1 ΓK' av0' (hK (.kvar i) k2_0 hap0)
          rw [shiftKey1_substColKey σK (.kvar i), shiftKey1_substColKey σK k2_0] at hap'
          exact hap'
    cases k1 with
    | lit s1 =>
      cases k2 with
      | lit s2 => exact hap
      | kvar j =>
        simp only [KeyApart] at hap
        rw [keyApart_symm]
        exact h_one_dir j (.lit s1) hap
    | kvar i =>
      cases k2 with
      | lit s2 =>
        simp only [KeyApart, Bool.or_false] at hap
        exact h_one_dir i (.lit s2) hap
      | kvar j =>
        simp only [KeyApart, Bool.or_eq_true] at hap
        rcases hap with h1 | h2
        · exact h_one_dir i (.kvar j) h1
        · rw [keyApart_symm]
          exact h_one_dir j (.kvar i) h2
  · intro r
    dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    cases hsr : σR r with
    | mk es tl ord =>
      have ho := hRo r
      rw [hsr] at ho
      exact ho
  · intro r
    dsimp only [liftRowSubstAll, shiftSchemaAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact sepSchema_renameAll hrenK (hRs r)
  · intro r k hr
    simp only [RowApart, List.getElem?_map] at hr
    cases hgr : ΓR[r]? with
    | none => simp [hgr] at hr
    | some avr =>
      simp only [hgr, Option.map_some, Option.getD_some] at hr
      obtain ⟨k0, hk0, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hr)
      have hr0 : RowApart ΓR r k0 = true := by
        simp only [RowApart, hgr, Option.map_some, Option.getD_some]
        exact contains_mem_iff.mpr hk0
      have hka := keyApartFromSchema_renameAll (ρT := fun i => i + 0) hrenK (hRa r k0 hr0)
      dsimp only [liftRowSubstAll, shiftSchemaAll]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      have hk_eq : renameColKey (fun i => i + 1) (substColKey σK k0) =
          substColKey (liftKeySubstAll 1 σK) (shiftKey 1 k0) := shiftKey1_substColKey σK k0
      rwa [hk_eq] at hka

theorem allSubstValid_liftRow {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (av : List ColKey) (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    AllSubstValid ΓK (av :: ΓR) ΓK' ((substColKeyList σK av) :: ΓR')
      (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) := by
  obtain ⟨hwf, hT, hK, hRo, hRs, hRa⟩ := hv
  let av' := substColKeyList σK av
  have hrenR : AllRenValid ΓK' ΓR' ΓK' (av' :: ΓR') (fun i => i + 0) (fun i => i + 1) :=
    ⟨fun _ _ h => Nat.add_right_cancel h,
     fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk,
     fun r0 k0 hr => by
       have hz : renameColKey (fun i => i + 0) k0 = k0 := shiftKey_zero k0
       rw [hz]
       simp [RowApart] at hr ⊢
       exact hr⟩
  refine ⟨hwf, ?_, hK, ?_, ?_, ?_⟩
  · intro i
    dsimp only [liftTySubstAll, shiftAll]
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    exact ⟨sepTy_renameAll hrenR (hT i).1,
           (noSurfaceMeth_renameAll _ _ _ _).trans (hT i).2⟩
  · intro r
    cases r with
    | zero => rfl
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [liftRowSubstAll, shiftSchemaAll]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
      cases hsr : σR j with
      | mk es tl ord =>
        have ho := hRo j
        rw [hsr] at ho
        exact ho
  · intro r
    cases r with
    | zero => rfl
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      dsimp only [liftRowSubstAll, shiftSchemaAll]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
      exact sepSchema_renameAll hrenR (hRs j)
  · intro r k hr
    cases r with
    | zero =>
      simp only [RowApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hr
      have hcont := contains_substColKeyList (σK := σK) hr
      have hl0 : liftRowSubstAll 0 0 1 σR 0 = .mk [] (.rvar 0) false := rfl
      rw [hl0]
      simp only [KeyApartFromSchema, Schema.entries, Schema.tail, List.all_nil, Bool.true_and,
        RowApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
      exact hcont
    | succ j =>
      have hnl : ¬ (j + 1 < 1) := by omega
      simp only [RowApart, List.getElem?_cons_succ] at hr
      dsimp only [liftRowSubstAll, shiftSchemaAll]
      simp only [hnl, ↓reduceIte, Nat.add_sub_cancel]
      have hka := keyApartFromSchema_renameAll (ρT := fun i => i + 0) hrenR (hRa j k hr)
      have hkz : renameColKey (fun i => i + 0) (substColKey σK k) = substColKey σK k :=
        shiftKey_zero _
      rwa [hkz] at hka

theorem allSubstValid_substTy0 {ΓK ΓR : List (List ColKey)} {u : Ty}
    (hwf : WfKeyCtx ΓK = true) (hsep : SepTy ΓK ΓR u = true) (hnm : noSurfaceMeth u = true) :
    AllSubstValid ΓK ΓR ΓK ΓR
      (fun i => match [u][i]? with | some v => v | none => .tvar (i - 1))
      ColKey.kvar idRowSubst := by
  refine ⟨hwf, ?_, fun k1 k2 hk => by rwa [substColKey_id, substColKey_id],
    fun _ => rfl, fun _ => rfl, ?_⟩
  · intro i
    cases i with
    | zero => exact ⟨hsep, hnm⟩
    | succ _ => exact ⟨rfl, rfl⟩
  · intro r k hr
    rw [substColKey_id]
    simp [idRowSubst, KeyApartFromSchema, Schema.entries, Schema.tail, hr]

private theorem substKeyEnv0_shiftKey1 (k0 : ColKey) (x : ColKey) :
    substColKey (substKeyEnv0 k0) (shiftKey 1 x) = x := by
  cases x <;> rfl

theorem allSubstValid_substKey0 {ΓK ΓR : List (List ColKey)} {av : List ColKey} {k0 : ColKey}
    (hwf : WfKeyCtx ΓK = true)
    (hap : av.all (KeyApart ΓK k0) = true) :
    AllSubstValid
      ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1))
      (ΓR.map (shiftKeyList 1))
      ΓK ΓR
      Ty.tvar (substKeyEnv0 k0) idRowSubst := by
  refine ⟨hwf, fun _ => ⟨rfl, rfl⟩, ?_, fun _ => rfl, fun _ => rfl, ?_⟩
  · intro k1 k2 hka
    have h_one_dir : ∀ (idx : Nat) (other : ColKey),
        (((shiftKeyList 1 av :: ΓK.map (shiftKeyList 1))[idx]?.map (·.contains other)).getD false) = true →
        KeyApart ΓK (substColKey (substKeyEnv0 k0) (.kvar idx)) (substColKey (substKeyEnv0 k0) other) = true := by
      intro idx other hdir
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hdir
        obtain ⟨a, ha, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hdir)
        rw [substKeyEnv0_shiftKey1]
        exact List.all_eq_true.mp hap a ha
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_map] at hdir
        cases hg : ΓK[i]? with
        | none => simp [hg] at hdir
        | some avi =>
          simp only [hg, Option.map_some, Option.getD_some] at hdir
          obtain ⟨b, hb, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hdir)
          rw [substKeyEnv0_shiftKey1]
          have hz : substColKey (substKeyEnv0 k0) (.kvar (i + 1)) = .kvar i := rfl
          rw [hz]
          simp only [KeyApart, hg, Option.map_some, Option.getD_some, Bool.or_eq_true]
          exact Or.inl (contains_mem_iff.mpr hb)
    cases k1 with
    | lit s1 =>
      cases k2 with
      | lit s2 => exact hka
      | kvar j =>
        simp only [KeyApart] at hka
        rw [keyApart_symm]
        exact h_one_dir j (.lit s1) hka
    | kvar i =>
      cases k2 with
      | lit s2 =>
        simp only [KeyApart, Bool.or_false] at hka
        exact h_one_dir i (.lit s2) hka
      | kvar j =>
        simp only [KeyApart, Bool.or_eq_true] at hka
        rcases hka with h1 | h2
        · exact h_one_dir i (.kvar j) h1
        · rw [keyApart_symm]
          exact h_one_dir j (.kvar i) h2
  · intro r k hr
    simp only [RowApart, List.getElem?_map] at hr
    cases hgr : ΓR[r]? with
    | none => simp [hgr] at hr
    | some avr =>
      simp only [hgr, Option.map_some, Option.getD_some] at hr
      obtain ⟨k_r, hk_r, rfl⟩ := mem_of_mem_shiftKeyList1 (contains_mem_iff.mp hr)
      rw [substKeyEnv0_shiftKey1]
      simp only [idRowSubst, KeyApartFromSchema, Schema.entries, Schema.tail, List.all_nil,
        Bool.true_and, RowApart, hgr, Option.map_some, Option.getD_some]
      exact contains_mem_iff.mpr hk_r

theorem allSubstValid_substRow0 {ΓK ΓR : List (List ColKey)} {av : List ColKey} {s0 : Schema}
    (hwf : WfKeyCtx ΓK = true)
    (hsep : SepSchema ΓK ΓR s0 = true)
    (hap : av.all (fun ak => KeyApartFromSchema ΓK ΓR ak s0) = true) :
    AllSubstValid ΓK (av :: ΓR) ΓK ΓR Ty.tvar ColKey.kvar (substRowEnv0 s0) := by
  refine ⟨hwf, fun _ => ⟨rfl, rfl⟩,
    fun k1 k2 hk => by rwa [substColKey_id, substColKey_id],
    ?_, ?_, ?_⟩
  · intro r
    cases r with
    | zero => cases s0; rfl
    | succ _ => rfl
  · intro r
    cases r with
    | zero => exact sepSchema_withOrdered hsep
    | succ _ => rfl
  · intro r k hr
    rw [substColKey_id]
    cases r with
    | zero =>
      simp only [RowApart, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at hr
      have hka := List.all_eq_true.mp hap k (contains_mem_iff.mp hr)
      cases s0 with
      | mk es tl ord => exact hka
    | succ j =>
      have hr' : RowApart ΓR j k = true := by simpa [RowApart] using hr
      simp [substRowEnv0, KeyApartFromSchema, Schema.entries, Schema.tail, hr']

mutual
theorem sepTy_substAll :
    ∀ {t : Ty} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepTy ΓK ΓR t = true →
      SepTy ΓK' ΓR' (substAll σT σK σR t) = true
  | .num, _, _, _, _, _, _, _, _, _ | .str, _, _, _, _, _, _, _, _, _
  | .singStr _, _, _, _, _, _, _, _, _, _ | .bool, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _ | .top, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _ => rfl
  | .tvar i, _, _, _, _, _, _, _, hv, _ => (hv.2.1 i).1
  | .arrow ps r, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTyList_substAll (l := ps) hv hs.1, sepTy_substAll (t := r) hv hs.2]
  | .meth s fn, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := s) hv hs.1.1, sepTy_substAll (t := fn) hv hs.1.2,
      isCallableMethFnTy_substAll _ _ _ hs.2]
  | .forall_ b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := b) (allSubstValid_liftTy hv) hs]
  | .forallKey av b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := b) (allSubstValid_liftKey av hv) hs]
  | .forallRow av b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := b) (allSubstValid_liftRow av hv) hs]
  | .mu b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := b) (allSubstValid_liftTy hv) hs]
  | .tuple ts, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTyList_substAll (l := ts) hv hs]
  | .ref t, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := t) hv hs]
  | .rawArray t, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := t) hv hs]
  | .record fs, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTyFields_substAll (f := fs) hv hs]
  | .openRec s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepSchema_substAll (s := s) hv hs]
  | .table s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepSchema_substAll (s := s) hv hs]
  | .row s, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepSchema_substAll (s := s) hv hs]
  | .data _ as_, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTyVars_substAll (v := as_) hv hs]
  | .refine _ as_ _ u, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTyVars_substAll (v := as_) hv hs.1, sepTy_substAll (t := u) hv hs.2]
  | .union a b, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTy] at hs
    simp [substAll, SepTy, sepTy_substAll (t := a) hv hs.1, sepTy_substAll (t := b) hv hs.2]

theorem sepSchema_substAll :
    ∀ {s : Schema} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepSchema ΓK ΓR s = true →
      SepSchema ΓK' ΓR' (substAllSchema σT σK σR s) = true
  | .mk es tl ord, ΓK, ΓR, ΓK', ΓR', σT, σK, σR, hv, hs => by
    have hT := hv.2.1
    have hK := hv.2.2.1
    have hRs := hv.2.2.2.2.1
    have hRa := hv.2.2.2.2.2
    simp only [SepSchema, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hpw, hnm⟩, hkf⟩, hrt⟩, htl⟩ := hs
    have hT_nm : ∀ i, noSurfaceMeth (σT i) = true := fun i => (hT i).2
    have hpw_es' : pairwiseKeyApart ΓK' ((substAllKeyFields σT σK σR es).map Prod.fst) = true := by
      rw [substAllKeyFields_fst]
      exact pairwiseKeyApart_map hK hpw
    have hnm_es' : noSurfaceMethKeyFields (substAllKeyFields σT σK σR es) = true :=
      noSurfaceMethKeyFields_substAll σK σR hT_nm hnm
    have hkf_es' := sepKeyFields_substAll (es := es) hv hkf
    cases tl with
    | closed =>
      simp only [substAllSchema, SepSchema, SepRowTail, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hpw_es', hnm_es'⟩, hkf_es'⟩, trivial⟩, trivial⟩
    | slush u =>
      simp only [SepRowTail, Bool.and_eq_true] at hrt
      simp only [substAllSchema, SepSchema, SepRowTail, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hpw_es', hnm_es'⟩, hkf_es'⟩, ⟨sepTy_substAll (t := u) hv hrt.1,
        noSurfaceMeth_substAll σK σR hT_nm hrt.2⟩⟩, htl⟩
    | rvar r =>
      simp only [Bool.and_eq_true, List.all_eq_true] at htl
      obtain ⟨hnotord, hr_all⟩ := htl
      have hsr_sep := hRs r
      cases hsr : σR r with
      | mk res rtl rord =>
        rw [hsr] at hsr_sep
        simp only [SepSchema, Bool.and_eq_true] at hsr_sep
        obtain ⟨⟨⟨⟨hpw_res, hnm_res⟩, hkf_res⟩, hrt_rtl⟩, htl_rtl⟩ := hsr_sep
        have hmem_subst : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
            p ∈ substAllKeyFields σT σK σR l → ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
          intro l p hm
          induction l with
          | nil => cases hm
          | cons hd rest ihl =>
            cases hd with
            | mk k0 t0 =>
              cases List.mem_cons.mp hm with
              | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
              | inr hh =>
                obtain ⟨p0, hp0, heq⟩ := ihl hh
                exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
        have hcross : ∀ x ∈ (substAllKeyFields σT σK σR es).map Prod.fst,
            ∀ y ∈ res.map Prod.fst, KeyApart ΓK' x y = true := by
          intro x hx y hy
          obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hx
          obtain ⟨⟨k0, t0⟩, hp0, heqk⟩ := hmem_subst hp1
          obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
          have hka := hRa r k0 (hr_all (k0, t0) hp0)
          rw [hsr] at hka
          simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
          rw [heqk]
          exact hka.1 (ky, ty) hpy
        simp only [substAllSchema, hsr, SepSchema, List.map_append, noSurfaceMethKeyFields_append,
          sepKeyFields_append, Bool.and_eq_true]
        refine ⟨⟨⟨⟨pairwiseKeyApart_append hpw_es' hpw_res hcross, ⟨hnm_es', hnm_res⟩⟩,
          ⟨hkf_es', hkf_res⟩⟩, hrt_rtl⟩, ?_⟩
        cases rtl with
        | closed => trivial
        | slush _ => exact hnotord
        | rvar r2 =>
          simp only [Bool.and_eq_true, List.all_eq_true] at htl_rtl ⊢
          refine ⟨hnotord, fun p hp => ?_⟩
          cases List.mem_append.mp hp with
          | inl hp_es =>
            obtain ⟨⟨k0, t0⟩, hp0, heqk⟩ := hmem_subst hp_es
            have hka := hRa r k0 (hr_all (k0, t0) hp0)
            rw [hsr] at hka
            simp only [KeyApartFromSchema, Schema.tail, Bool.and_eq_true] at hka
            cases p with
            | mk pk pt => simp at heqk; subst heqk; exact hka.2
          | inr hp_res => exact htl_rtl.2 p hp_res

theorem sepKeyFields_substAll :
    ∀ {es : List (ColKey × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepKeyFields ΓK ΓR es = true →
      SepKeyFields ΓK' ΓR' (substAllKeyFields σT σK σR es) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepKeyFields] at hs
    simp [substAllKeyFields, SepKeyFields, sepTy_substAll (t := t) hv hs.1,
      sepKeyFields_substAll (es := rest) hv hs.2]

theorem sepTyList_substAll :
    ∀ {l : List Ty} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepTyList ΓK ΓR l = true →
      SepTyList ΓK' ΓR' (substAllList σT σK σR l) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | t :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyList] at hs
    simp [substAllList, SepTyList, sepTy_substAll (t := t) hv hs.1,
      sepTyList_substAll (l := rest) hv hs.2]

theorem sepTyFields_substAll :
    ∀ {f : List (PString × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepTyFields ΓK ΓR f = true →
      SepTyFields ΓK' ΓR' (substAllFields σT σK σR f) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyFields] at hs
    simp [substAllFields, SepTyFields, sepTy_substAll (t := t) hv hs.1,
      sepTyFields_substAll (f := rest) hv hs.2]

theorem sepTyVars_substAll :
    ∀ {v : List (Variance × Ty)} {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR → SepTyVars ΓK ΓR v = true →
      SepTyVars ΓK' ΓR' (substAllVarList σT σK σR v) = true
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: rest, _, _, _, _, _, _, _, hv, hs => by
    simp [SepTyVars] at hs
    simp [substAllVarList, SepTyVars, sepTy_substAll (t := t) hv hs.1,
      sepTyVars_substAll (v := rest) hv hs.2]
end

theorem sepTy_substTy0 {ΓK ΓR : List (List ColKey)} {u b : Ty}
    (hwf : WfKeyCtx ΓK = true) (hu : SepTy ΓK ΓR u = true) (hnm : noSurfaceMeth u = true)
    (hb : SepTy ΓK ΓR b = true) :
    SepTy ΓK ΓR (substTy0 u b) = true :=
  sepTy_substAll (allSubstValid_substTy0 hwf hu hnm) hb

theorem lookupColKey_of_mem_pairwise {ΓK : List (List ColKey)} (hwf : WfKeyCtx ΓK = true) :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      (k, t) ∈ es →
      lookupColKey es k = some t
  | [], _, _, _, hm => by cases hm
  | (k', t') :: rest, k, t, hpw, hm => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hpw
    simp only [lookupColKey]
    cases List.mem_cons.mp hm with
    | inl heq =>
      cases heq
      simp
    | inr hrest =>
      have hk_mem : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, t), hrest, rfl⟩
      have hne : k' ≠ k := keyApart_ne hwf (hpw.1 k hk_mem)
      have hb : (k' == k) = false := by
        cases h : (k' == k)
        · rfl
        · exact False.elim (hne (LawfulBEq.eq_of_beq h))
      rw [hb]
      exact lookupColKey_of_mem_pairwise hwf hpw.2 hrest

theorem lookupColKey_none_of_apart {ΓK : List (List ColKey)} (hwf : WfKeyCtx ΓK = true) :
    ∀ {es : List (ColKey × Ty)} {k : ColKey},
      (∀ x ∈ es.map Prod.fst, KeyApart ΓK x k = true) →
      lookupColKey es k = none
  | [], _, _ => rfl
  | (k', _) :: rest, k, hall => by
    simp only [lookupColKey]
    have hne : k' ≠ k := keyApart_ne hwf (hall k' List.mem_cons_self)
    have hb : (k' == k) = false := by
      cases h : (k' == k)
      · rfl
      · exact False.elim (hne (LawfulBEq.eq_of_beq h))
    rw [hb]
    exact lookupColKey_none_of_apart hwf (fun x hx => hall x (List.mem_cons_of_mem _ hx))

theorem lookupColKey_substAll_some {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t1 : Ty},
      pairwiseKeyApart ΓK (es.map Prod.fst) = true →
      lookupColKey es k = some t1 →
      lookupColKey (substAllKeyFields σT σK σR es) (substColKey σK k) = some (substAll σT σK σR t1)
  | [], _, _, _, hlk => by simp [lookupColKey] at hlk
  | (k', t') :: rest, k, t1, hpw, hlk => by
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hpw
    simp only [lookupColKey] at hlk
    simp only [substAllKeyFields, lookupColKey]
    by_cases heq : (k' == k) = true
    · simp only [heq, ↓reduceIte] at hlk
      have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk
      cases hlk
      simp
    · simp only [heq] at hlk
      have hk_mem : k ∈ rest.map Prod.fst := List.mem_map.mpr ⟨(k, t1), lookupColKey_mem hlk, rfl⟩
      have hap' := hv.2.2.1 k' k (hpw.1 k hk_mem)
      have hne' : substColKey σK k' ≠ substColKey σK k := keyApart_ne hv.1 hap'
      have hb' : (substColKey σK k' == substColKey σK k) = false := by
        cases h : (substColKey σK k' == substColKey σK k)
        · rfl
        · exact False.elim (hne' (LawfulBEq.eq_of_beq h))
      rw [hb']
      exact lookupColKey_substAll_some hv hpw.2 hlk

theorem isSome_lookupColKey_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ {es : List (ColKey × Ty)} {k : ColKey},
      (lookupColKey es k).isSome = true →
      (lookupColKey (substAllKeyFields σT σK σR es) (substColKey σK k)).isSome = true
  | [], _, h => by simp [lookupColKey] at h
  | (k', t') :: rest, k, h => by
    simp only [lookupColKey] at h
    simp only [substAllKeyFields, lookupColKey]
    by_cases heq : (k' == k) = true
    · have hkk : k' = k := LawfulBEq.eq_of_beq heq
      subst hkk; simp
    · simp only [heq] at h
      by_cases heq' : (substColKey σK k' == substColKey σK k) = true
      · simp [heq']
      · simp only [heq']
        exact isSome_lookupColKey_substAll σT σK σR h

theorem isSome_lookupColKey_append_left {es1 es2 : List (ColKey × Ty)} {k : ColKey}
    (h : (lookupColKey es1 k).isSome = true) :
    (lookupColKey (es1 ++ es2) k).isSome = true := by
  rw [lookupColKey_append]
  cases hlk : lookupColKey es1 k with
  | none => simp [hlk] at h
  | some _ => rfl

theorem isSome_lookupColKey_append_right {es1 es2 : List (ColKey × Ty)} {k : ColKey}
    (h : (lookupColKey es2 k).isSome = true) :
    (lookupColKey (es1 ++ es2) k).isSome = true := by
  rw [lookupColKey_append]
  cases hlk : lookupColKey es1 k with
  | some _ => rfl
  | none => exact h

mutual
inductive SepSub : List (List ColKey) → List (List ColKey) → Ty → Ty → Prop where
  | sep_refl {ΓK ΓR t} :
      SepTy ΓK ΓR t = true →
      SepSub ΓK ΓR t t
  | sep_bot {ΓK ΓR t} :
      SepTy ΓK ΓR t = true →
      SepSub ΓK ΓR .bot t
  | sep_top {ΓK ΓR t} :
      SepTy ΓK ΓR t = true →
      noSurfaceMeth t = true →
      SepSub ΓK ΓR t .top
  | sep_sing_str {ΓK ΓR k} :
      SepSub ΓK ΓR (.singStr k) .str
  | sep_arrow {ΓK ΓR ps1 ps2 r1 r2} :
      SepContraList ΓK ΓR ps1 ps2 →
      SepSub ΓK ΓR r1 r2 →
      SepSub ΓK ΓR (.arrow ps1 r1) (.arrow ps2 r2)
  | sep_meth {ΓK ΓR s1 s2 fn1 fn2} :
      isCallableMethFnTy fn1 = true →
      isCallableMethFnTy fn2 = true →
      SepSub ΓK ΓR s2 s1 →
      SepSub ΓK ΓR fn1 fn2 →
      SepSub ΓK ΓR (.meth s1 fn1) (.meth s2 fn2)
  | sep_forall {ΓK ΓR b1 b2} :
      SepSub ΓK ΓR b1 b2 →
      SepSub ΓK ΓR (.forall_ b1) (.forall_ b2)
  | sep_forallKey {ΓK ΓR avoid b1 b2} :
      SepSub ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b1 b2 →
      SepSub ΓK ΓR (.forallKey avoid b1) (.forallKey avoid b2)
  | sep_forallRow {ΓK ΓR avoid b1 b2} :
      SepSub ΓK (avoid :: ΓR) b1 b2 →
      SepSub ΓK ΓR (.forallRow avoid b1) (.forallRow avoid b2)
  | sep_tuple {ΓK ΓR ts1 ts2} :
      SepCovList ΓK ΓR ts1 ts2 →
      SepSub ΓK ΓR (.tuple ts1) (.tuple ts2)
  | sep_ref {ΓK ΓR t1 t2} :
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t1 →
      SepSub ΓK ΓR (.ref t1) (.ref t2)
  | sep_rawArray {ΓK ΓR t1 t2} :
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t1 →
      SepSub ΓK ΓR (.rawArray t1) (.rawArray t2)
  | sep_data {ΓK ΓR id args1 args2} :
      SepDataArgs ΓK ΓR args1 args2 →
      SepSub ΓK ΓR (.data id args1) (.data id args2)
  | sep_refine_unfold {ΓK ΓR id args vas u t} :
      SepTyVars ΓK ΓR args = true →
      SepSub ΓK ΓR u t →
      SepSub ΓK ΓR (.refine id args vas u) t
  | sep_refine_same {ΓK ΓR id args1 args2 vas1 vas2 u1 u2} :
      SepDataArgs ΓK ΓR args1 args2 →
      SepSub ΓK ΓR u1 u2 →
      SepSub ΓK ΓR (.refine id args1 vas1 u1) (.refine id args2 vas2 u2)
  | sep_record {ΓK ΓR fs1 fs2} :
      SepTyFields ΓK ΓR fs1 = true →
      SepRecFields ΓK ΓR fs1 fs2 →
      SepSub ΓK ΓR (.record fs1) (.record fs2)
  | sep_table {ΓK ΓR s1 s2} :
      SepSchemaSub ΓK ΓR s1 s2 →
      SepSub ΓK ΓR (.table s1) (.table s2)
  | sep_row {ΓK ΓR s1 s2} :
      SepSchema ΓK ΓR s1 = true →
      SepSchema ΓK ΓR s2 = true →
      SepSchemaSub ΓK ΓR (s1.withOrdered false) (s2.withOrdered false) →
      SepSub ΓK ΓR (.row s1) (.row s2)
  | sep_open_same {ΓK ΓR es1 es2 tl ord1 ord2} :
      SepSchema ΓK ΓR (.mk es1 tl ord1) = true →
      SepSchema ΓK ΓR (.mk es2 tl ord2) = true →
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SepKeyLookupInv ΓK ΓR es1 es2 →
      SepSub ΓK ΓR (.openRec (.mk es1 tl ord1)) (.openRec (.mk es2 tl ord2))
  | sep_open_closed_inv {ΓK ΓR s1 es2 ord2} :
      SepSchema ΓK ΓR s1 = true →
      SepSchema ΓK ΓR (.mk es2 .closed ord2) = true →
      SepKeyLookupInv ΓK ΓR s1.entries es2 →
      SepSub ΓK ΓR (.openRec s1) (.openRec (.mk es2 .closed ord2))
  | sep_open_closed_cov {ΓK ΓR s1 es2 ord2} :
      SepSchema ΓK ΓR s1 = true →
      SepSchema ΓK ΓR (.mk es2 .closed ord2) = true →
      allNonMethKeyFields es2 = true →
      SepKeyLookup ΓK ΓR s1.entries es2 →
      SepSub ΓK ΓR (.openRec s1) (.openRec (.mk es2 .closed ord2))
  | sep_rec_to_open {ΓK ΓR fs es ord} :
      SepTyFields ΓK ΓR fs = true →
      SepSchema ΓK ΓR (.mk es .closed ord) = true →
      SepLitKeyObj ΓK ΓR fs es es →
      SepSub ΓK ΓR (.record fs) (.openRec (.mk es .closed ord))
  | sep_open_to_rec {ΓK ΓR s fs} :
      SepSchema ΓK ΓR s = true →
      allNonMethFields fs = true →
      SepOpenToRec ΓK ΓR s.entries fs →
      SepSub ΓK ΓR (.openRec s) (.record fs)
  | sep_union_l {ΓK ΓR t u1 u2} :
      SepTy ΓK ΓR u2 = true →
      SepSub ΓK ΓR t u1 →
      SepSub ΓK ΓR t (.union u1 u2)
  | sep_union_r {ΓK ΓR t u1 u2} :
      SepTy ΓK ΓR u1 = true →
      SepSub ΓK ΓR t u2 →
      SepSub ΓK ΓR t (.union u1 u2)
  | sep_union_elim {ΓK ΓR t1 t2 u} :
      SepSub ΓK ΓR t1 u →
      SepSub ΓK ΓR t2 u →
      SepSub ΓK ΓR (.union t1 t2) u
  | sep_trans {ΓK ΓR t1 t2 t3} :
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t3 →
      SepSub ΓK ΓR t1 t3

inductive SepCovList : List (List ColKey) → List (List ColKey) → List Ty → List Ty → Prop where
  | nil {ΓK ΓR} : SepCovList ΓK ΓR [] []
  | cons {ΓK ΓR a b as_ bs} : SepSub ΓK ΓR a b → SepCovList ΓK ΓR as_ bs → SepCovList ΓK ΓR (a :: as_) (b :: bs)

inductive SepContraList : List (List ColKey) → List (List ColKey) → List Ty → List Ty → Prop where
  | nil {ΓK ΓR} : SepContraList ΓK ΓR [] []
  | cons {ΓK ΓR a b as_ bs} : SepSub ΓK ΓR b a → SepContraList ΓK ΓR as_ bs → SepContraList ΓK ΓR (a :: as_) (b :: bs)

inductive SepDataArgs : List (List ColKey) → List (List ColKey) → List (Variance × Ty) → List (Variance × Ty) → Prop where
  | nil {ΓK ΓR} : SepDataArgs ΓK ΓR [] []
  | cons_cov {ΓK ΓR t1 t2 as1 as2} : SepSub ΓK ΓR t1 t2 → SepDataArgs ΓK ΓR as1 as2 → SepDataArgs ΓK ΓR ((.cov, t1) :: as1) ((.cov, t2) :: as2)
  | cons_contra {ΓK ΓR t1 t2 as1 as2} : SepSub ΓK ΓR t2 t1 → SepDataArgs ΓK ΓR as1 as2 → SepDataArgs ΓK ΓR ((.contra, t1) :: as1) ((.contra, t2) :: as2)
  | cons_inv {ΓK ΓR t1 t2 as1 as2} : SepSub ΓK ΓR t1 t2 → SepSub ΓK ΓR t2 t1 → SepDataArgs ΓK ΓR as1 as2 → SepDataArgs ΓK ΓR ((.inv, t1) :: as1) ((.inv, t2) :: as2)
  | cons_bivar {ΓK ΓR t1 t2 as1 as2} :
      SepTy ΓK ΓR t1 = true → SepTy ΓK ΓR t2 = true →
      SepDataArgs ΓK ΓR as1 as2 → SepDataArgs ΓK ΓR ((.bivar, t1) :: as1) ((.bivar, t2) :: as2)

inductive SepRecFields : List (List ColKey) → List (List ColKey) → List (PString × Ty) → List (PString × Ty) → Prop where
  | nil {ΓK ΓR fs1} : SepRecFields ΓK ΓR fs1 []
  | cons_keep {ΓK ΓR fs1 k t1 t2 rest} :
      lookupField fs1 k = some t1 →
      SepSub ΓK ΓR t1 t2 →
      SepRecFields ΓK ΓR fs1 rest →
      SepRecFields ΓK ΓR fs1 ((k, t2) :: rest)

inductive SepLitKeyObj : List (List ColKey) → List (List ColKey) → List (PString × Ty) → List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {ΓK ΓR fs1 esFull} : SepLitKeyObj ΓK ΓR fs1 esFull []
  | cons_keep {ΓK ΓR fs1 esFull str2 t1 t2 rest} :
      lookupField fs1 str2 = some t1 →
      SepSub ΓK ΓR t1 t2 →
      SepLitKeyObj ΓK ΓR fs1 esFull rest →
      SepLitKeyObj ΓK ΓR fs1 esFull ((.lit str2, t2) :: rest)
  | cons_erase_direct {ΓK ΓR fs1 esFull str2 t1 selfTy fnTy t2 rest} :
      lookupField fs1 str2 = some t1 →
      SepSub ΓK ΓR t1 (.meth selfTy fnTy) →
      SepSub ΓK ΓR (.openRec (.mk esFull .closed false)) selfTy →
      SepSub ΓK ΓR fnTy t2 →
      SepLitKeyObj ΓK ΓR fs1 esFull rest →
      SepLitKeyObj ΓK ΓR fs1 esFull ((.lit str2, t2) :: rest)
  | cons_erase_mu {ΓK ΓR fs1 esFull str2 t1 selfTy fnTy muBody t2 rest} :
      lookupField fs1 str2 = some t1 →
      SepSub ΓK ΓR t1 (.meth selfTy fnTy) →
      SepSub ΓK ΓR (.mu muBody) selfTy →
      SepSub ΓK ΓR (.openRec (.mk esFull .closed false)) (substTy0 (.mu muBody) muBody) →
      SepSub ΓK ΓR fnTy t2 →
      SepLitKeyObj ΓK ΓR fs1 esFull rest →
      SepLitKeyObj ΓK ΓR fs1 esFull ((.lit str2, t2) :: rest)

inductive SepOpenToRec : List (List ColKey) → List (List ColKey) → List (ColKey × Ty) → List (PString × Ty) → Prop where
  | nil {ΓK ΓR es1} : SepOpenToRec ΓK ΓR es1 []
  | cons {ΓK ΓR es1 k t1 t2 rest} :
      lookupColKey es1 (.lit k) = some t1 →
      SepSub ΓK ΓR t1 t2 →
      SepOpenToRec ΓK ΓR es1 rest →
      SepOpenToRec ΓK ΓR es1 ((k, t2) :: rest)

inductive SepKeyLookup : List (List ColKey) → List (List ColKey) → List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {ΓK ΓR es1} : SepKeyLookup ΓK ΓR es1 []
  | cons {ΓK ΓR es1 k2 t1 t2 rest} :
      lookupColKey es1 k2 = some t1 →
      SepSub ΓK ΓR t1 t2 →
      SepKeyLookup ΓK ΓR es1 rest →
      SepKeyLookup ΓK ΓR es1 ((k2, t2) :: rest)

inductive SepKeyLookupInv : List (List ColKey) → List (List ColKey) → List (ColKey × Ty) → List (ColKey × Ty) → Prop where
  | nil {ΓK ΓR es1} : SepKeyLookupInv ΓK ΓR es1 []
  | cons {ΓK ΓR es1 k2 t1 t2 rest} :
      lookupColKey es1 k2 = some t1 →
      SepSub ΓK ΓR t1 t2 →
      SepSub ΓK ΓR t2 t1 →
      SepKeyLookupInv ΓK ΓR es1 rest →
      SepKeyLookupInv ΓK ΓR es1 ((k2, t2) :: rest)

inductive SepSlushDropped : List (List ColKey) → List (List ColKey) → List (ColKey × Ty) → List (ColKey × Ty) → Ty → List (ColKey × Ty) → Prop where
  | nil {ΓK ΓR es1 es2 u2} : SepSlushDropped ΓK ΓR es1 es2 u2 []
  | cons_present {ΓK ΓR es1 es2 u2 k1 t0 rest} :
      (lookupColKey es2 k1).isSome = true →
      SepSlushDropped ΓK ΓR es1 es2 u2 rest →
      SepSlushDropped ΓK ΓR es1 es2 u2 ((k1, t0) :: rest)
  | cons_dropped {ΓK ΓR es1 es2 u2 k1 t0 t1 rest} :
      lookupColKey es2 k1 = none →
      lookupColKey es1 k1 = some t1 →
      SepSub ΓK ΓR t1 u2 →
      SepSlushDropped ΓK ΓR es1 es2 u2 rest →
      SepSlushDropped ΓK ΓR es1 es2 u2 ((k1, t0) :: rest)

inductive SepTailSlush : List (List ColKey) → List (List ColKey) → RowTail → Ty → Prop where
  | closed {ΓK ΓR u2} : SepTailSlush ΓK ΓR .closed u2
  | slush {ΓK ΓR u1 u2} : SepSub ΓK ΓR u1 u2 → SepTailSlush ΓK ΓR (.slush u1) u2
  | rvar {ΓK ΓR r u2} : SepSub ΓK ΓR .top u2 → SepTailSlush ΓK ΓR (.rvar r) u2

inductive SepSchemaSub : List (List ColKey) → List (List ColKey) → Schema → Schema → Prop where
  | refl {ΓK ΓR s} :
      SepSchema ΓK ΓR s = true →
      SepSchemaSub ΓK ΓR s s
  | ordered {ΓK ΓR es1 es2} :
      SepSchema ΓK ΓR (.mk es1 .closed true) = true →
      SepSchema ΓK ΓR (.mk es2 .closed true) = true →
      es1.map Prod.fst = es2.map Prod.fst →
      SepCovList ΓK ΓR (es1.map Prod.snd) (es2.map Prod.snd) →
      SepSchemaSub ΓK ΓR (.mk es1 .closed true) (.mk es2 .closed true)
  | unordered_closed {ΓK ΓR es1 es2 ord1} :
      SepSchema ΓK ΓR (.mk es1 .closed ord1) = true →
      SepSchema ΓK ΓR (.mk es2 .closed false) = true →
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SepKeyLookup ΓK ΓR es1 es2 →
      SepSchemaSub ΓK ΓR (.mk es1 .closed ord1) (.mk es2 .closed false)
  | unordered_rvar {ΓK ΓR es1 es2 ord1 r} :
      SepSchema ΓK ΓR (.mk es1 (.rvar r) ord1) = true →
      SepSchema ΓK ΓR (.mk es2 (.rvar r) false) = true →
      (∀ p ∈ es1, (lookupColKey es2 p.1).isSome = true) →
      SepKeyLookup ΓK ΓR es1 es2 →
      SepSchemaSub ΓK ΓR (.mk es1 (.rvar r) ord1) (.mk es2 (.rvar r) false)
  | unordered_slush {ΓK ΓR es1 es2 tl1 ord1 u2} :
      SepSchema ΓK ΓR (.mk es1 tl1 ord1) = true →
      SepSchema ΓK ΓR (.mk es2 (.slush u2) false) = true →
      SepKeyLookup ΓK ΓR es1 es2 →
      SepSlushDropped ΓK ΓR es1 es2 u2 es1 →
      SepTailSlush ΓK ΓR tl1 u2 →
      SepSchemaSub ΓK ΓR (.mk es1 tl1 ord1) (.mk es2 (.slush u2) false)
end

abbrev ContextualSub (ΓK ΓR : List (List ColKey)) (S T : Ty) : Prop :=
  SepSub ΓK ΓR S T

theorem sepSub_to_sub {ΓK ΓR : List (List ColKey)} {t u : Ty} (h : SepSub ΓK ΓR t u) : Sub t u := by
  refine SepSub.rec
    (motive_1 := fun _ _ t u _ => Sub t u)
    (motive_2 := fun _ _ xs ys _ => SubCovList xs ys)
    (motive_3 := fun _ _ xs ys _ => SubContraList xs ys)
    (motive_4 := fun _ _ xs ys _ => SubDataArgs xs ys)
    (motive_5 := fun _ _ fs1 fs2 _ => SubRecFields fs1 fs2)
    (motive_6 := fun _ _ fs1 esFull rem _ => SubLitKeyObj fs1 esFull rem)
    (motive_7 := fun _ _ es1 fs2 _ => SubOpenToRec es1 fs2)
    (motive_8 := fun _ _ es1 es2 _ => SubKeyLookup es1 es2)
    (motive_9 := fun _ _ es1 es2 _ => SubKeyLookupInv es1 es2)
    (motive_10 := fun _ _ es1 es2 u2 rem _ => SubSlushDropped es1 es2 u2 rem)
    (motive_11 := fun _ _ tl1 u2 _ => SubTailSlush tl1 u2)
    (motive_12 := fun _ _ s1 s2 _ => SubSchema s1 s2)
    (fun _ => .sub_refl)
    (fun _ => .sub_bot)
    (fun _ hnm => .sub_top hnm)
    .sub_sing_str
    (fun _ _ ihps ihr => .sub_arrow ihps ihr)
    (fun _ _ _ _ ihs ihfn => .sub_meth ihs ihfn)
    (fun _ ihb => .sub_forall ihb)
    (fun _ ihb => .sub_forallKey ihb)
    (fun _ ihb => .sub_forallRow ihb)
    (fun _ ihts => .sub_tuple ihts)
    (fun _ _ ih1 ih2 => .sub_ref ih1 ih2)
    (fun _ _ ih1 ih2 => .sub_rawArray ih1 ih2)
    (fun _ ihas => .sub_data ihas)
    (fun _ _ ih => .sub_refine_unfold ih)
    (fun _ _ ihas ihu => .sub_refine_same ihas ihu)
    (fun _ _ ihfs => .sub_record ihfs)
    (fun _ ihs => .sub_table ihs)
    (fun _ _ _ ihs => .sub_row ihs)
    (fun {_ _ es1 es2 _ _ _} hs1 hs2 hpres _ ihkl => by
      have hnm1 : noSurfaceMethKeyFields es1 = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.2
      have hnm2 : noSurfaceMethKeyFields es2 = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.2
      exact .sub_open_same hnm1 hnm2 hpres ihkl)
    (fun {_ _ s1 es2 _} hs1 hs2 _ ihkl => by
      have hnm1 : noSurfaceMethKeyFields s1.entries = true := by
        cases s1; simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.2
      have hnm2 : noSurfaceMethKeyFields es2 = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.2
      exact .sub_open_closed_inv hnm1 hnm2 ihkl)
    (fun {_ _ s1 _ _} hs1 _ hanm2 _ ihkl => by
      have hnm1 : noSurfaceMethKeyFields s1.entries = true := by
        cases s1; simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.2
      exact .sub_open_closed_cov hnm1 hanm2 ihkl)
    (fun {_ _ _ es _} _ hseps _ ihlko => by
      have hnms : noSurfaceMethKeyFields es = true := by
        simp only [SepSchema, Bool.and_eq_true] at hseps; exact hseps.1.1.1.2
      exact .sub_rec_to_open hnms ihlko)
    (fun {_ _ s _} hseps hanm _ ihotr => by
      have hnms : noSurfaceMethKeyFields s.entries = true := by
        cases s; simp only [SepSchema, Bool.and_eq_true] at hseps; exact hseps.1.1.1.2
      exact .sub_open_to_rec hnms hanm ihotr)
    (fun _ _ ih => .sub_union_l ih)
    (fun _ _ ih => .sub_union_r ih)
    (fun _ _ ih1 ih2 => .sub_union_elim ih1 ih2)
    (fun _ _ ih1 ih2 => .sub_trans ih1 ih2)
    .nil
    (fun _ _ ih ihs => .cons ih ihs)
    .nil
    (fun _ _ ih ihs => .cons ih ihs)
    .nil
    (fun _ _ ih ihs => .cons_cov ih ihs)
    (fun _ _ ih ihs => .cons_contra ih ihs)
    (fun _ _ _ ih1 ih2 ihs => .cons_inv ih1 ih2 ihs)
    (fun _ _ _ ihs => .cons_bivar ihs)
    .nil
    (fun hlk _ _ ih ihrest => .cons_keep hlk ih ihrest)
    .nil
    (fun hlk _ _ ih ihrest => .cons_keep hlk ih ihrest)
    (fun hlk _ _ _ _ ihm ihself iharr ihrest => .cons_erase_direct hlk ihm ihself iharr ihrest)
    (fun hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest => .cons_erase_mu hlk ihm ihmu ihunf iharr ihrest)
    .nil
    (fun hlk _ _ ih ihrest => .cons hlk ih ihrest)
    .nil
    (fun hlk _ _ ih ihrest => .cons hlk ih ihrest)
    .nil
    (fun hlk _ _ _ ih1 ih2 ihrest => .cons hlk ih1 ih2 ihrest)
    .nil
    (fun hp _ ihrest => .cons_present hp ihrest)
    (fun hnone hlk1 _ _ ihsub ihrest => .cons_dropped hnone hlk1 ihsub ihrest)
    .closed
    (fun _ ih => .slush ih)
    (fun _ ih => .rvar ih)
    (fun _ => .refl)
    (fun _ _ hk _ ihcov => .ordered hk ihcov)
    (fun _ _ hpres _ ihkl => .unordered_closed hpres ihkl)
    (fun _ _ hpres _ ihkl => .unordered_rvar hpres ihkl)
    (fun _ _ _ _ _ ihkl ihd ihtl => .unordered_slush ihkl ihd ihtl)
    h

theorem contextualSub_to_sub {ΓK ΓR : List (List ColKey)} {S T : Ty}
    (h : ContextualSub ΓK ΓR S T) : Sub S T :=
  sepSub_to_sub h

theorem sepSub_sepTy {ΓK ΓR : List (List ColKey)} {t u : Ty} (h : SepSub ΓK ΓR t u) :
    SepTy ΓK ΓR t = true ∧ SepTy ΓK ΓR u = true := by
  refine SepSub.rec
    (motive_1 := fun ΓK ΓR t u _ => SepTy ΓK ΓR t = true ∧ SepTy ΓK ΓR u = true)
    (motive_2 := fun ΓK ΓR xs ys _ => SepTyList ΓK ΓR xs = true ∧ SepTyList ΓK ΓR ys = true)
    (motive_3 := fun ΓK ΓR xs ys _ => SepTyList ΓK ΓR xs = true ∧ SepTyList ΓK ΓR ys = true)
    (motive_4 := fun ΓK ΓR xs ys _ => SepTyVars ΓK ΓR xs = true ∧ SepTyVars ΓK ΓR ys = true)
    (motive_5 := fun ΓK ΓR _ fs2 _ => SepTyFields ΓK ΓR fs2 = true)
    (motive_6 := fun _ _ _ _ _ _ => True)
    (motive_7 := fun ΓK ΓR _ fs2 _ => SepTyFields ΓK ΓR fs2 = true)
    (motive_8 := fun _ _ _ _ _ => True)
    (motive_9 := fun _ _ _ _ _ => True)
    (motive_10 := fun _ _ _ _ _ _ _ => True)
    (motive_11 := fun _ _ _ _ _ => True)
    (motive_12 := fun ΓK ΓR s1 s2 _ => SepSchema ΓK ΓR s1 = true ∧ SepSchema ΓK ΓR s2 = true)
    (fun ht => ⟨ht, ht⟩)
    (fun ht => ⟨rfl, ht⟩)
    (fun ht _ => ⟨ht, rfl⟩)
    ⟨rfl, rfl⟩
    (fun _ _ ihps ihr => by simp [SepTy, ihps.1, ihps.2, ihr.1, ihr.2])
    (fun hc1 hc2 _ _ ihs ihfn => by simp [SepTy, ihs.1, ihs.2, ihfn.1, ihfn.2, hc1, hc2])
    (fun _ ihb => ihb)
    (fun _ ihb => ihb)
    (fun _ ihb => ihb)
    (fun _ ihts => ihts)
    (fun _ _ ih1 _ => ih1)
    (fun _ _ ih1 _ => ih1)
    (fun _ ihas => ihas)
    (fun hargs _ ih => ⟨by simp [SepTy, hargs, ih.1], ih.2⟩)
    (fun _ _ ihas ihu => ⟨by simp [SepTy, ihas.1, ihu.1], by simp [SepTy, ihas.2, ihu.2]⟩)
    (fun hfs1 _ ihfs2 => ⟨hfs1, ihfs2⟩)
    (fun _ ihs => ihs)
    (fun hs1 hs2 _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ _ => ⟨hs1, hs2⟩)
    (fun hfs hseps _ _ => ⟨hfs, hseps⟩)
    (fun hseps _ _ ihfs2 => ⟨hseps, ihfs2⟩)
    (fun hu2 _ ih => by simp [SepTy, ih.1, ih.2, hu2])
    (fun hu1 _ ih => by simp [SepTy, ih.1, hu1, ih.2])
    (fun _ _ ih1 ih2 => by simp [SepTy, ih1.1, ih2.1, ih1.2])
    (fun _ _ ih1 ih2 => ⟨ih1.1, ih2.2⟩)
    ⟨rfl, rfl⟩
    (fun _ _ ih ihs => by simp [SepTyList, ih.1, ih.2, ihs.1, ihs.2])
    ⟨rfl, rfl⟩
    (fun _ _ ih ihs => by simp [SepTyList, ih.2, ih.1, ihs.1, ihs.2])
    ⟨rfl, rfl⟩
    (fun _ _ ih ihs => by simp [SepTyVars, ih.1, ih.2, ihs.1, ihs.2])
    (fun _ _ ih ihs => by simp [SepTyVars, ih.2, ih.1, ihs.1, ihs.2])
    (fun _ _ _ ih1 _ ihs => by simp [SepTyVars, ih1.1, ih1.2, ihs.1, ihs.2])
    (fun ht1 ht2 _ ihs => by simp [SepTyVars, ht1, ht2, ihs.1, ihs.2])
    rfl
    (fun _ _ _ ih ihrest => by simp [SepTyFields, ih.2, ihrest])
    trivial
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
    rfl
    (fun _ _ _ ih ihrest => by simp [SepTyFields, ih.2, ihrest])
    trivial
    (fun _ _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ _ _ _ => trivial)
    trivial
    (fun _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
    trivial
    (fun _ _ => trivial)
    (fun _ _ => trivial)
    (fun hs => ⟨hs, hs⟩)
    (fun hs1 hs2 _ _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ _ => ⟨hs1, hs2⟩)
    (fun hs1 hs2 _ _ _ _ _ _ => ⟨hs1, hs2⟩)
    h

theorem sepSub_renameAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {t u : Ty}
    (h : SepSub ΓK ΓR t u) (ρT ρK ρR : Nat → Nat)
    (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR) :
    SepSub ΓK' ΓR' (renameAll ρT ρK ρR t) (renameAll ρT ρK ρR u) := by
  exact SepSub.rec
    (motive_1 := fun ΓK ΓR t u _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepSub ΓK' ΓR' (renameAll ρT ρK ρR t) (renameAll ρT ρK ρR u))
    (motive_2 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepCovList ΓK' ΓR' (renameAllList ρT ρK ρR xs) (renameAllList ρT ρK ρR ys))
    (motive_3 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepContraList ΓK' ΓR' (renameAllList ρT ρK ρR xs) (renameAllList ρT ρK ρR ys))
    (motive_4 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepDataArgs ΓK' ΓR' (renameAllVarList ρT ρK ρR xs) (renameAllVarList ρT ρK ρR ys))
    (motive_5 := fun ΓK ΓR fs1 fs2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepRecFields ΓK' ΓR' (renameAllFields ρT ρK ρR fs1) (renameAllFields ρT ρK ρR fs2))
    (motive_6 := fun ΓK ΓR fs1 esFull rem _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepLitKeyObj ΓK' ΓR' (renameAllFields ρT ρK ρR fs1) (renameAllKeyFields ρT ρK ρR esFull) (renameAllKeyFields ρT ρK ρR rem))
    (motive_7 := fun ΓK ΓR es1 fs2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepOpenToRec ΓK' ΓR' (renameAllKeyFields ρT ρK ρR es1) (renameAllFields ρT ρK ρR fs2))
    (motive_8 := fun ΓK ΓR es1 es2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepKeyLookup ΓK' ΓR' (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2))
    (motive_9 := fun ΓK ΓR es1 es2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepKeyLookupInv ΓK' ΓR' (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2))
    (motive_10 := fun ΓK ΓR es1 es2 u2 rem _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR →
      SepSlushDropped ΓK' ΓR' (renameAllKeyFields ρT ρK ρR es1) (renameAllKeyFields ρT ρK ρR es2)
        (renameAll ρT ρK ρR u2) (renameAllKeyFields ρT ρK ρR rem))
    (motive_11 := fun ΓK ΓR tl1 u2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepTailSlush ΓK' ΓR' (renameAllRowTail ρT ρK ρR tl1) (renameAll ρT ρK ρR u2))
    (motive_12 := fun ΓK ΓR s1 s2 _ => ∀ (ΓK' ΓR' : List (List ColKey)) (ρT ρK ρR : Nat → Nat),
      AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR → SepSchemaSub ΓK' ΓR' (renameAllSchema ρT ρK ρR s1) (renameAllSchema ρT ρK ρR s2))
    (fun ht _ _ _ _ _ hv => .sep_refl (sepTy_renameAll hv ht))
    (fun ht _ _ _ _ _ hv => .sep_bot (sepTy_renameAll hv ht))
    (fun ht hnm _ _ ρT ρK ρR hv => .sep_top (sepTy_renameAll hv ht) ((noSurfaceMeth_renameAll ρT ρK ρR _).trans hnm))
    (fun _ _ _ _ _ _ => .sep_sing_str)
    (fun _ _ ihps ihr _ _ ρT ρK ρR hv => .sep_arrow (ihps _ _ ρT ρK ρR hv) (ihr _ _ ρT ρK ρR hv))
    (fun hc1 hc2 _ _ ihs ihfn _ _ ρT ρK ρR hv =>
      .sep_meth ((isCallableMethFnTy_renameAll ρT ρK ρR _).trans hc1)
        ((isCallableMethFnTy_renameAll ρT ρK ρR _).trans hc2)
        (ihs _ _ ρT ρK ρR hv) (ihfn _ _ ρT ρK ρR hv))
    (fun _ ihb _ _ ρT ρK ρR hv => .sep_forall (ihb _ _ (liftTyRen 1 ρT) ρK ρR hv))
    (fun {_ _ av _ _} _ ihb _ _ ρT ρK ρR hv =>
      .sep_forallKey (ihb _ _ ρT (liftTyRen 1 ρK) ρR (allRenValid_liftKey av hv)))
    (fun {_ _ av _ _} _ ihb _ _ ρT ρK ρR hv =>
      .sep_forallRow (ihb _ _ ρT ρK (liftTyRen 1 ρR) (allRenValid_liftRow av hv)))
    (fun _ ihts _ _ ρT ρK ρR hv => .sep_tuple (ihts _ _ ρT ρK ρR hv))
    (fun _ _ ih1 ih2 _ _ ρT ρK ρR hv => .sep_ref (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv))
    (fun _ _ ih1 ih2 _ _ ρT ρK ρR hv => .sep_rawArray (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv))
    (fun _ ihas _ _ ρT ρK ρR hv => .sep_data (ihas _ _ ρT ρK ρR hv))
    (fun hargs _ ih _ _ ρT ρK ρR hv => .sep_refine_unfold (sepTyVars_renameAll hv hargs) (ih _ _ ρT ρK ρR hv))
    (fun _ _ ihas ihu _ _ ρT ρK ρR hv => .sep_refine_same (ihas _ _ ρT ρK ρR hv) (ihu _ _ ρT ρK ρR hv))
    (fun hfs1 _ ihfs _ _ ρT ρK ρR hv => .sep_record (sepTyFields_renameAll hv hfs1) (ihfs _ _ ρT ρK ρR hv))
    (fun _ ihs _ _ ρT ρK ρR hv => .sep_table (ihs _ _ ρT ρK ρR hv))
    (fun hs1 hs2 _ ihs _ _ ρT ρK ρR hv => by
      have hs' := ihs _ _ ρT ρK ρR hv
      rw [renameAllSchema_withOrdered, renameAllSchema_withOrdered] at hs'
      exact .sep_row (sepSchema_renameAll hv hs1) (sepSchema_renameAll hv hs2) hs')
    (fun {_ _ es1 es2 tl ord1 ord2} hs1 hs2 hpres _ ihkl _ _ ρT ρK ρR hv => by
      have hpres' : ∀ p ∈ renameAllKeyFields ρT ρK ρR es1,
          (lookupColKey (renameAllKeyFields ρT ρK ρR es2) p.1).isSome = true := by
        intro p hp
        have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l → ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
          intro l hm
          induction l with
          | nil => cases hm
          | cons hd rest ihl =>
            cases hd with
            | mk k0 t0 =>
              cases List.mem_cons.mp hm with
              | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
              | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
        obtain ⟨p0, hp0, heqk⟩ := hmem hp
        rw [heqk]
        exact isSome_lookupColKey_renameAll hv.1 (hpres p0 hp0)
      exact .sep_open_same
        (sepSchema_renameAll (s := .mk es1 tl ord1) hv hs1)
        (sepSchema_renameAll (s := .mk es2 tl ord2) hv hs2)
        hpres' (ihkl _ _ ρT ρK ρR hv))
    (fun {_ _ s1 es2 ord2} hs1 hs2 _ ihkl ΓK' ΓR' ρT ρK ρR hv => by
      have hkl' : SepKeyLookupInv ΓK' ΓR' (renameAllSchema ρT ρK ρR s1).entries (renameAllKeyFields ρT ρK ρR es2) := by
        cases s1; exact ihkl ΓK' ΓR' ρT ρK ρR hv
      exact .sep_open_closed_inv (sepSchema_renameAll hv hs1)
        (sepSchema_renameAll (s := .mk es2 .closed ord2) hv hs2) hkl')
    (fun {_ _ s1 es2 ord2} hs1 hs2 hanm2 _ ihkl ΓK' ΓR' ρT ρK ρR hv => by
      have hanm2' : allNonMethKeyFields (renameAllKeyFields ρT ρK ρR es2) = true := by
        rw [allNonMethKeyFields_renameAll]; exact hanm2
      have hkl' : SepKeyLookup ΓK' ΓR' (renameAllSchema ρT ρK ρR s1).entries (renameAllKeyFields ρT ρK ρR es2) := by
        cases s1; exact ihkl ΓK' ΓR' ρT ρK ρR hv
      exact .sep_open_closed_cov (sepSchema_renameAll hv hs1)
        (sepSchema_renameAll (s := .mk es2 .closed ord2) hv hs2) hanm2' hkl')
    (fun {_ _ _ es ord} hfs hseps _ ihlko _ _ ρT ρK ρR hv =>
      .sep_rec_to_open (sepTyFields_renameAll hv hfs)
        (sepSchema_renameAll (s := .mk es .closed ord) hv hseps) (ihlko _ _ ρT ρK ρR hv))
    (fun {_ _ s fs} hseps hanm _ ihotr ΓK' ΓR' ρT ρK ρR hv => by
      have hanm' : allNonMethFields (renameAllFields ρT ρK ρR fs) = true := by
        rw [allNonMethFields_renameAll]; exact hanm
      have hotr' : SepOpenToRec ΓK' ΓR' (renameAllSchema ρT ρK ρR s).entries (renameAllFields ρT ρK ρR fs) := by
        cases s; exact ihotr ΓK' ΓR' ρT ρK ρR hv
      exact .sep_open_to_rec (sepSchema_renameAll hv hseps) hanm' hotr')
    (fun hu2 _ ih _ _ ρT ρK ρR hv => .sep_union_l (sepTy_renameAll hv hu2) (ih _ _ ρT ρK ρR hv))
    (fun hu1 _ ih _ _ ρT ρK ρR hv => .sep_union_r (sepTy_renameAll hv hu1) (ih _ _ ρT ρK ρR hv))
    (fun _ _ ih1 ih2 _ _ ρT ρK ρR hv => .sep_union_elim (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv))
    (fun _ _ ih1 ih2 _ _ ρT ρK ρR hv => .sep_trans (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ ρT ρK ρR hv => .cons (ih _ _ ρT ρK ρR hv) (ihs _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ ρT ρK ρR hv => .cons (ih _ _ ρT ρK ρR hv) (ihs _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ ρT ρK ρR hv => .cons_cov (ih _ _ ρT ρK ρR hv) (ihs _ _ ρT ρK ρR hv))
    (fun _ _ ih ihs _ _ ρT ρK ρR hv => .cons_contra (ih _ _ ρT ρK ρR hv) (ihs _ _ ρT ρK ρR hv))
    (fun _ _ _ ih1 ih2 ihs _ _ ρT ρK ρR hv =>
      .cons_inv (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv) (ihs _ _ ρT ρK ρR hv))
    (fun ht1 ht2 _ ihs _ _ ρT ρK ρR hv =>
      .cons_bivar (sepTy_renameAll hv ht1) (sepTy_renameAll hv ht2) (ihs _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ fs1 k t1 _ _} hlk _ _ ih ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) k = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ fs1 _ str2 t1 _ _} hlk _ _ ih ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun {_ _ fs1 _ str2 t1 _ _ _ _} hlk _ _ _ _ ihm ihself iharr ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      exact .cons_erase_direct hlk' (ihm _ _ ρT ρK ρR hv) (ihself _ _ ρT ρK ρR hv)
        (iharr _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun {_ _ fs1 _ str2 t1 _ _ _ _ _} hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupField (renameAllFields ρT ρK ρR fs1) str2 = some (renameAll ρT ρK ρR t1) := by
        rw [lookupField_renameAllFields, hlk]; rfl
      have hunf' := ihunf _ _ ρT ρK ρR hv
      rw [renameAll_substTy0] at hunf'
      exact .cons_erase_mu hlk' (ihm _ _ ρT ρK ρR hv) (ihmu _ _ ρT ρK ρR hv) hunf'
        (iharr _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k t1 _ _} hlk _ _ ih ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (.lit k) = some (renameAll ρT ρK ρR t1) := by
        have h0 := lookupColKey_renameAllKeyFields (ρT := ρT) (ρR := ρR) hv.1 es1 (.lit k)
        simp [renameColKey, hlk] at h0
        exact h0
      exact .cons hlk' (ih _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k2 t1 _ _} hlk _ _ ih ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k2) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hv.1, hlk]; rfl
      exact .cons hlk' (ih _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k2 t1 _ _} hlk _ _ _ ih1 ih2 ihrest _ _ ρT ρK ρR hv => by
      have hlk' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k2) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hv.1, hlk]; rfl
      exact .cons hlk' (ih1 _ _ ρT ρK ρR hv) (ih2 _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ _ es2 _ k1 _ _} hp _ ihrest _ _ ρT ρK ρR hv =>
      .cons_present (isSome_lookupColKey_renameAll hv.1 hp) (ihrest _ _ ρT ρK ρR hv))
    (fun {_ _ es1 es2 _ k1 _ t1 _} hnone hlk1 _ _ ihsub ihrest _ _ ρT ρK ρR hv => by
      have hnone' : lookupColKey (renameAllKeyFields ρT ρK ρR es2) (renameColKey ρK k1) = none := by
        rw [lookupColKey_renameAllKeyFields hv.1, hnone]; rfl
      have hlk1' : lookupColKey (renameAllKeyFields ρT ρK ρR es1) (renameColKey ρK k1) = some (renameAll ρT ρK ρR t1) := by
        rw [lookupColKey_renameAllKeyFields hv.1, hlk1]; rfl
      exact .cons_dropped hnone' hlk1' (ihsub _ _ ρT ρK ρR hv) (ihrest _ _ ρT ρK ρR hv))
    (fun _ _ _ _ _ _ => .closed)
    (fun _ ih _ _ ρT ρK ρR hv => .slush (ih _ _ ρT ρK ρR hv))
    (fun _ ih _ _ ρT ρK ρR hv => .rvar (ih _ _ ρT ρK ρR hv))
    (fun hs _ _ _ _ _ hv => .refl (sepSchema_renameAll hv hs))
    (fun {_ _ es1 es2} hs1 hs2 hk _ ihcov ΓK' ΓR' ρT ρK ρR hv => by
      have hk' : (renameAllKeyFields ρT ρK ρR es1).map Prod.fst = (renameAllKeyFields ρT ρK ρR es2).map Prod.fst := by
        rw [renameAllKeyFields_fst, renameAllKeyFields_fst, hk]
      have hcov' : SepCovList ΓK' ΓR' ((renameAllKeyFields ρT ρK ρR es1).map Prod.snd) ((renameAllKeyFields ρT ρK ρR es2).map Prod.snd) := by
        rw [renameAllKeyFields_snd, renameAllKeyFields_snd]
        exact ihcov ΓK' ΓR' ρT ρK ρR hv
      exact .ordered (sepSchema_renameAll hv hs1) (sepSchema_renameAll hv hs2) hk' hcov')
    (fun {_ _ es1 _ _} hs1 hs2 hpres _ ihkl _ _ ρT ρK ρR hv => by
      refine .unordered_closed (sepSchema_renameAll hv hs1) (sepSchema_renameAll hv hs2) (fun p hp => ?_) (ihkl _ _ ρT ρK ρR hv)
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l → ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨p0, hp0, heqk⟩ := hmem hp
      rw [heqk]
      exact isSome_lookupColKey_renameAll hv.1 (hpres p0 hp0))
    (fun {_ _ es1 _ _ _} hs1 hs2 hpres _ ihkl _ _ ρT ρK ρR hv => by
      refine .unordered_rvar (sepSchema_renameAll hv hs1) (sepSchema_renameAll hv hs2) (fun p hp => ?_) (ihkl _ _ ρT ρK ρR hv)
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ renameAllKeyFields ρT ρK ρR l → ∃ p0 ∈ l, p.1 = renameColKey ρK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨p0, hp0, heqk⟩ := hmem hp
      rw [heqk]
      exact isSome_lookupColKey_renameAll hv.1 (hpres p0 hp0))
    (fun hs1 hs2 _ _ _ ihkl ihd ihtl _ _ ρT ρK ρR hv =>
      .unordered_slush (sepSchema_renameAll hv hs1) (sepSchema_renameAll hv hs2)
        (ihkl _ _ ρT ρK ρR hv) (ihd _ _ ρT ρK ρR hv) (ihtl _ _ ρT ρK ρR hv))
    h ΓK' ΓR' ρT ρK ρR hv

private theorem sepKeyLookup_append_left {ΓK ΓR : List (List ColKey)}
    {es1 res : List (ColKey × Ty)} :
    ∀ {es2 : List (ColKey × Ty)},
      SepKeyLookup ΓK ΓR es1 es2 → SepKeyLookup ΓK ΓR (es1 ++ res) es2
  | [], .nil => .nil
  | (_, _) :: _, .cons hlk hsub hrest =>
    .cons (by rw [lookupColKey_append, hlk]) hsub (sepKeyLookup_append_left hrest)

private theorem sepKeyLookup_append_refl_right {ΓK ΓR : List (List ColKey)}
    (hwf : WfKeyCtx ΓK = true)
    {es1 res : List (ColKey × Ty)}
    (hpw_res : pairwiseKeyApart ΓK (res.map Prod.fst) = true)
    (hkf_res : SepKeyFields ΓK ΓR res = true)
    (hapart : ∀ x ∈ es1.map Prod.fst, ∀ y ∈ res.map Prod.fst, KeyApart ΓK x y = true) :
    ∀ {rem : List (ColKey × Ty)},
      (∀ p ∈ rem, p ∈ res) →
      SepKeyLookup ΓK ΓR (es1 ++ res) rem
  | [], _ => .nil
  | (k, t) :: rest, hmem => by
    have hp : (k, t) ∈ res := hmem (k, t) List.mem_cons_self
    have hk_res : k ∈ res.map Prod.fst := List.mem_map.mpr ⟨(k, t), hp, rfl⟩
    have hnone : lookupColKey es1 k = none :=
      lookupColKey_none_of_apart hwf (fun x hx => hapart x hx k hk_res)
    have hsome : lookupColKey res k = some t :=
      lookupColKey_of_mem_pairwise hwf hpw_res hp
    have hlk : lookupColKey (es1 ++ res) k = some t := by
      rw [lookupColKey_append, hnone]; exact hsome
    have hsep_t : SepTy ΓK ΓR t = true := sepTy_of_lookupColKey hkf_res hsome
    exact .cons hlk (.sep_refl hsep_t)
      (sepKeyLookup_append_refl_right hwf hpw_res hkf_res hapart (fun p hp' => hmem p (List.mem_cons_of_mem _ hp')))

private theorem sepKeyLookup_append_both {ΓK ΓR : List (List ColKey)} :
    ∀ {es0 b1 b2 : List (ColKey × Ty)},
      SepKeyLookup ΓK ΓR es0 b1 →
      SepKeyLookup ΓK ΓR es0 b2 →
      SepKeyLookup ΓK ΓR es0 (b1 ++ b2)
  | _, [], _, _, h2 => h2
  | _, _ :: _, _, .cons hlk hsub hrest, h2 =>
    .cons hlk hsub (sepKeyLookup_append_both hrest h2)

private theorem sepKeyLookupInv_append_left {ΓK ΓR : List (List ColKey)}
    {es1 res : List (ColKey × Ty)} :
    ∀ {es2 : List (ColKey × Ty)},
      SepKeyLookupInv ΓK ΓR es1 es2 → SepKeyLookupInv ΓK ΓR (es1 ++ res) es2
  | [], .nil => .nil
  | (_, _) :: _, .cons hlk hsub1 hsub2 hrest =>
    .cons (by rw [lookupColKey_append, hlk]) hsub1 hsub2 (sepKeyLookupInv_append_left hrest)

private theorem sepKeyLookupInv_append_refl_right {ΓK ΓR : List (List ColKey)}
    (hwf : WfKeyCtx ΓK = true)
    {es1 res : List (ColKey × Ty)}
    (hpw_res : pairwiseKeyApart ΓK (res.map Prod.fst) = true)
    (hkf_res : SepKeyFields ΓK ΓR res = true)
    (hapart : ∀ x ∈ es1.map Prod.fst, ∀ y ∈ res.map Prod.fst, KeyApart ΓK x y = true) :
    ∀ {rem : List (ColKey × Ty)},
      (∀ p ∈ rem, p ∈ res) →
      SepKeyLookupInv ΓK ΓR (es1 ++ res) rem
  | [], _ => .nil
  | (k, t) :: rest, hmem => by
    have hp : (k, t) ∈ res := hmem (k, t) List.mem_cons_self
    have hk_res : k ∈ res.map Prod.fst := List.mem_map.mpr ⟨(k, t), hp, rfl⟩
    have hnone : lookupColKey es1 k = none :=
      lookupColKey_none_of_apart hwf (fun x hx => hapart x hx k hk_res)
    have hsome : lookupColKey res k = some t :=
      lookupColKey_of_mem_pairwise hwf hpw_res hp
    have hlk : lookupColKey (es1 ++ res) k = some t := by
      rw [lookupColKey_append, hnone]; exact hsome
    have hsep_t : SepTy ΓK ΓR t = true := sepTy_of_lookupColKey hkf_res hsome
    exact .cons hlk (.sep_refl hsep_t) (.sep_refl hsep_t)
      (sepKeyLookupInv_append_refl_right hwf hpw_res hkf_res hapart (fun p hp' => hmem p (List.mem_cons_of_mem _ hp')))

private theorem sepKeyLookupInv_append_both {ΓK ΓR : List (List ColKey)} :
    ∀ {es0 b1 b2 : List (ColKey × Ty)},
      SepKeyLookupInv ΓK ΓR es0 b1 →
      SepKeyLookupInv ΓK ΓR es0 b2 →
      SepKeyLookupInv ΓK ΓR es0 (b1 ++ b2)
  | _, [], _, _, h2 => h2
  | _, _ :: _, _, .cons hlk hsub1 hsub2 hrest, h2 =>
    .cons hlk hsub1 hsub2 (sepKeyLookupInv_append_both hrest h2)

private theorem sepSlushDropped_all_present {ΓK ΓR : List (List ColKey)}
    {es1 es2 : List (ColKey × Ty)} {u2 : Ty} :
    ∀ {rem : List (ColKey × Ty)},
      (∀ p ∈ rem, (lookupColKey es2 p.1).isSome = true) →
      SepSlushDropped ΓK ΓR es1 es2 u2 rem
  | [], _ => .nil
  | p :: _, hall =>
    .cons_present (hall p List.mem_cons_self)
      (sepSlushDropped_all_present (fun q hq => hall q (List.mem_cons_of_mem _ hq)))

private theorem sepSlushDropped_subst_closed {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true) :
    ∀ {rem : List (ColKey × Ty)},
      (∀ {k1 t0 t1}, (k1, t0) ∈ rem → lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 →
        SepSub ΓK' ΓR' (substAll σT σK σR t1) (substAll σT σK σR u2)) →
      (∀ p ∈ rem, p ∈ es1) →
      SepSlushDropped ΓK' ΓR' (substAllKeyFields σT σK σR es1) (substAllKeyFields σT σK σR es2)
        (substAll σT σK σR u2) (substAllKeyFields σT σK σR rem)
  | [], _, _ => .nil
  | (k1, t0) :: rest, hdrop, hmem => by
    dsimp only [substAllKeyFields]
    have htail := sepSlushDropped_subst_closed hv hpw1
      (fun hm hn hlk => hdrop (List.mem_cons_of_mem _ hm) hn hlk)
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
    cases hlk2' : lookupColKey (substAllKeyFields σT σK σR es2) (substColKey σK k1) with
    | some _ => exact .cons_present (by simp [hlk2']) htail
    | none =>
      have hnone2 : lookupColKey es2 k1 = none := by
        cases h2 : lookupColKey es2 k1 with
        | none => rfl
        | some _ =>
          have his := isSome_lookupColKey_substAll σT σK σR (es := es2) (k := k1) (by simp [h2])
          simp [hlk2'] at his
      obtain ⟨t1, hlk1⟩ := lookupColKey_some_of_mem (hmem (k1, t0) List.mem_cons_self)
      have hlk1' := lookupColKey_substAll_some hv hpw1 hlk1
      exact .cons_dropped hlk2' hlk1' (hdrop List.mem_cons_self hnone2 hlk1) htail

private theorem sepSlushDropped_subst_rvar {ΓK ΓR ΓK' ΓR' : List (List ColKey)}
    {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema}
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR)
    {es1 es2 res : List (ColKey × Ty)} {u2 : Ty}
    (hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true)
    (hpw_res : pairwiseKeyApart ΓK' (res.map Prod.fst) = true)
    (hnm_res : noSurfaceMethKeyFields res = true)
    (hkf_res : SepKeyFields ΓK' ΓR' res = true)
    (hcross : ∀ x ∈ (substAllKeyFields σT σK σR es1).map Prod.fst, ∀ y ∈ res.map Prod.fst, KeyApart ΓK' x y = true)
    (htop_u2 : SepSub ΓK' ΓR' .top (substAll σT σK σR u2))
    (hdrop : ∀ {k1 t0 t1}, (k1, t0) ∈ es1 → lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 →
      SepSub ΓK' ΓR' (substAll σT σK σR t1) (substAll σT σK σR u2)) :
    SepSlushDropped ΓK' ΓR'
      (substAllKeyFields σT σK σR es1 ++ res)
      (substAllKeyFields σT σK σR es2)
      (substAll σT σK σR u2)
      (substAllKeyFields σT σK σR es1 ++ res) := by
  let es1' := substAllKeyFields σT σK σR es1
  let es2' := substAllKeyFields σT σK σR es2
  let u2' := substAll σT σK σR u2
  have h_part2 : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ res) →
      SepSlushDropped ΓK' ΓR' (es1' ++ res) es2' u2' rem := by
    intro rem hmem
    induction rem with
    | nil => exact .nil
    | cons hd rest ihr =>
      cases hd with
      | mk kr tr =>
        have htail := ihr (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
        cases hlk2 : lookupColKey es2' kr with
        | some _ => exact .cons_present (by simp [hlk2]) htail
        | none =>
          have hp_res : (kr, tr) ∈ res := hmem (kr, tr) List.mem_cons_self
          have hkr_res : kr ∈ res.map Prod.fst := List.mem_map.mpr ⟨(kr, tr), hp_res, rfl⟩
          have hnone1 : lookupColKey es1' kr = none :=
            lookupColKey_none_of_apart hv.1 (fun x hx => hcross x hx kr hkr_res)
          have hsome_res : lookupColKey res kr = some tr :=
            lookupColKey_of_mem_pairwise hv.1 hpw_res hp_res
          have hlk_all : lookupColKey (es1' ++ res) kr = some tr := by
            rw [lookupColKey_append, hnone1]; exact hsome_res
          have hsep_tr : SepTy ΓK' ΓR' tr = true := sepTy_of_lookupColKey hkf_res hsome_res
          have hnm_tr : noSurfaceMeth tr = true := noSurfaceMeth_of_lookupColKey hnm_res hsome_res
          exact .cons_dropped hlk2 hlk_all (.sep_trans (.sep_top hsep_tr hnm_tr) htop_u2) htail
  have h_part1 : ∀ {rem : List (ColKey × Ty)},
      (∀ {k1 t0 t1}, (k1, t0) ∈ rem → lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 →
        SepSub ΓK' ΓR' (substAll σT σK σR t1) u2') →
      (∀ p ∈ rem, p ∈ es1) →
      SepSlushDropped ΓK' ΓR' (es1' ++ res) es2' u2' (substAllKeyFields σT σK σR rem ++ res) := by
    intro rem hd_rem hm_rem
    induction rem with
    | nil => exact h_part2 (fun _ hp => hp)
    | cons hd rest ihr =>
      cases hd with
      | mk k1 t0 =>
        dsimp only [substAllKeyFields, List.cons_append]
        have htail := ihr
          (fun hm hn hlk => hd_rem (List.mem_cons_of_mem _ hm) hn hlk)
          (fun p hp => hm_rem p (List.mem_cons_of_mem _ hp))
        cases hlk2' : lookupColKey es2' (substColKey σK k1) with
        | some _ => exact .cons_present (by simp [hlk2']) htail
        | none =>
          have hnone2 : lookupColKey es2 k1 = none := by
            cases h2 : lookupColKey es2 k1 with
            | none => rfl
            | some _ =>
              have his := isSome_lookupColKey_substAll σT σK σR (es := es2) (k := k1) (by simp [h2])
              simp [es2', hlk2'] at his
          obtain ⟨t1, hlk1⟩ := lookupColKey_some_of_mem (hm_rem (k1, t0) List.mem_cons_self)
          have hlk1' := lookupColKey_substAll_some hv hpw1 hlk1
          have hlk_all : lookupColKey (es1' ++ res) (substColKey σK k1) = some (substAll σT σK σR t1) := by
            rw [lookupColKey_append, hlk1']
          exact .cons_dropped hlk2' hlk_all (hd_rem List.mem_cons_self hnone2 hlk1) htail
  exact h_part1 hdrop (fun _ hp => hp)

theorem sepSub_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {t u : Ty}
    (h : SepSub ΓK ΓR t u)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    SepSub ΓK' ΓR' (substAll σT σK σR t) (substAll σT σK σR u) := by
  exact SepSub.rec
    (motive_1 := fun ΓK ΓR t u _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepSub ΓK' ΓR' (substAll σT σK σR t) (substAll σT σK σR u))
    (motive_2 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepCovList ΓK' ΓR' (substAllList σT σK σR xs) (substAllList σT σK σR ys))
    (motive_3 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepContraList ΓK' ΓR' (substAllList σT σK σR xs) (substAllList σT σK σR ys))
    (motive_4 := fun ΓK ΓR xs ys _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepDataArgs ΓK' ΓR' (substAllVarList σT σK σR xs) (substAllVarList σT σK σR ys))
    (motive_5 := fun ΓK ΓR fs1 fs2 _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepRecFields ΓK' ΓR' (substAllFields σT σK σR fs1) (substAllFields σT σK σR fs2))
    (motive_6 := fun ΓK ΓR fs1 esFull rem _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepLitKeyObj ΓK' ΓR' (substAllFields σT σK σR fs1) (substAllKeyFields σT σK σR esFull) (substAllKeyFields σT σK σR rem))
    (motive_7 := fun ΓK ΓR es1 fs2 _ =>
      pairwiseKeyApart ΓK (es1.map Prod.fst) = true →
      ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      ∀ (res : List (ColKey × Ty)),
      SepOpenToRec ΓK' ΓR' (substAllKeyFields σT σK σR es1 ++ res) (substAllFields σT σK σR fs2))
    (motive_8 := fun ΓK ΓR es1 es2 _ =>
      pairwiseKeyApart ΓK (es1.map Prod.fst) = true →
      ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepKeyLookup ΓK' ΓR' (substAllKeyFields σT σK σR es1) (substAllKeyFields σT σK σR es2))
    (motive_9 := fun ΓK ΓR es1 es2 _ =>
      pairwiseKeyApart ΓK (es1.map Prod.fst) = true →
      ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepKeyLookupInv ΓK' ΓR' (substAllKeyFields σT σK σR es1) (substAllKeyFields σT σK σR es2))
    (motive_10 := fun ΓK ΓR es1 es2 u2 rem _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      ∀ {k1 t0 t1}, (k1, t0) ∈ rem → lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 →
      SepSub ΓK' ΓR' (substAll σT σK σR t1) (substAll σT σK σR u2))
    (motive_11 := fun ΓK ΓR tl1 u2 _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      match tl1 with
      | .closed => True
      | .slush u1 => SepSub ΓK' ΓR' (substAll σT σK σR u1) (substAll σT σK σR u2)
      | .rvar _ => SepSub ΓK' ΓR' .top (substAll σT σK σR u2))
    (motive_12 := fun ΓK ΓR s1 s2 _ => ∀ (ΓK' ΓR' : List (List ColKey))
      (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR →
      SepSchemaSub ΓK' ΓR' (substAllSchema σT σK σR s1) (substAllSchema σT σK σR s2))
    (fun ht _ _ _ _ _ hv => .sep_refl (sepTy_substAll hv ht))
    (fun ht _ _ _ _ _ hv => .sep_bot (sepTy_substAll hv ht))
    (fun ht hnm _ _ σT σK σR hv => .sep_top (sepTy_substAll hv ht) (noSurfaceMeth_substAll σK σR (fun i => (hv.2.1 i).2) hnm))
    (fun _ _ _ _ _ _ => .sep_sing_str)
    (fun _ _ ihps ihr _ _ σT σK σR hv => .sep_arrow (ihps _ _ σT σK σR hv) (ihr _ _ σT σK σR hv))
    (fun hc1 hc2 _ _ ihs ihfn _ _ σT σK σR hv =>
      .sep_meth (isCallableMethFnTy_substAll σT σK σR hc1)
        (isCallableMethFnTy_substAll σT σK σR hc2)
        (ihs _ _ σT σK σR hv) (ihfn _ _ σT σK σR hv))
    (fun _ ihb _ _ σT σK σR hv => .sep_forall (ihb _ _ _ _ _ (allSubstValid_liftTy hv)))
    (fun {_ _ av _ _} _ ihb _ _ σT σK σR hv =>
      .sep_forallKey (ihb _ _ _ _ _ (allSubstValid_liftKey av hv)))
    (fun {_ _ av _ _} _ ihb _ _ σT σK σR hv =>
      .sep_forallRow (ihb _ _ _ _ _ (allSubstValid_liftRow av hv)))
    (fun _ ihts _ _ σT σK σR hv => .sep_tuple (ihts _ _ σT σK σR hv))
    (fun _ _ ih1 ih2 _ _ σT σK σR hv => .sep_ref (ih1 _ _ σT σK σR hv) (ih2 _ _ σT σK σR hv))
    (fun _ _ ih1 ih2 _ _ σT σK σR hv => .sep_rawArray (ih1 _ _ σT σK σR hv) (ih2 _ _ σT σK σR hv))
    (fun _ ihas _ _ σT σK σR hv => .sep_data (ihas _ _ σT σK σR hv))
    (fun hargs _ ih _ _ σT σK σR hv => .sep_refine_unfold (sepTyVars_substAll hv hargs) (ih _ _ σT σK σR hv))
    (fun _ _ ihas ihu _ _ σT σK σR hv => .sep_refine_same (ihas _ _ σT σK σR hv) (ihu _ _ σT σK σR hv))
    (fun hfs1 _ ihfs _ _ σT σK σR hv => .sep_record (sepTyFields_substAll hv hfs1) (ihfs _ _ σT σK σR hv))
    (fun _ ihs _ _ σT σK σR hv => .sep_table (ihs _ _ σT σK σR hv))
    (fun hs1 hs2 _ ihs _ _ σT σK σR hv => by
      have hs' := ihs _ _ σT σK σR hv
      rw [substAllSchema_withOrdered, substAllSchema_withOrdered] at hs'
      exact .sep_row (sepSchema_substAll hv hs1) (sepSchema_substAll hv hs2) hs')
    (fun {ΓK0 ΓR0 es1 es2 tl ord1 ord2} hs1 hs2 hpres _ ihkl ΓK' ΓR' σT σK σR hv => by
      have hpw1 : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
      have hs1' := sepSchema_substAll (s := .mk es1 tl ord1) hv hs1
      have hs2' := sepSchema_substAll (s := .mk es2 tl ord2) hv hs2
      have hkl_es := ihkl hpw1 ΓK' ΓR' σT σK σR hv
      have hmem_subst : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
          p ∈ substAllKeyFields σT σK σR l → ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
        intro l p hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      cases tl with
      | closed =>
        refine .sep_open_same hs1' hs2' (fun p hp => ?_) hkl_es
        obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp
        rw [heqk]
        exact isSome_lookupColKey_substAll σT σK σR (hpres p0 hp0)
      | slush u =>
        refine .sep_open_same hs1' hs2' (fun p hp => ?_) hkl_es
        obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp
        rw [heqk]
        exact isSome_lookupColKey_substAll σT σK σR (hpres p0 hp0)
      | rvar r =>
        have hr_all : ∀ p ∈ es1, RowApart ΓR0 r p.1 = true := by
          simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hs1
          intro p hp; exact hs1.2.2 p hp
        have hsr_sep := hv.2.2.2.2.1 r
        cases hsr : σR r with
        | mk res rtl rord =>
          rw [hsr] at hsr_sep
          simp only [SepSchema, Bool.and_eq_true] at hsr_sep
          obtain ⟨⟨⟨⟨hpw_res, _⟩, hkf_res⟩, _⟩, _⟩ := hsr_sep
          have hcross : ∀ x ∈ (substAllKeyFields σT σK σR es1).map Prod.fst,
              ∀ y ∈ res.map Prod.fst, KeyApart ΓK' x y = true := by
            intro x hx y hy
            obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hx
            obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp1
            obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
            have hka := hv.2.2.2.2.2 r p0.1 (hr_all p0 hp0)
            rw [hsr] at hka
            simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
            rw [heqk]
            exact hka.1 (ky, ty) hpy
          have hkl_all : SepKeyLookupInv ΓK' ΓR' (substAllKeyFields σT σK σR es1 ++ res) (substAllKeyFields σT σK σR es2 ++ res) :=
            sepKeyLookupInv_append_both
              (sepKeyLookupInv_append_left hkl_es)
              (sepKeyLookupInv_append_refl_right hv.1 hpw_res hkf_res hcross (fun _ hp => hp))
          have hpres_all : ∀ p ∈ substAllKeyFields σT σK σR es1 ++ res,
              (lookupColKey (substAllKeyFields σT σK σR es2 ++ res) p.1).isSome = true := by
            intro p hp
            cases List.mem_append.mp hp with
            | inl hp1 =>
              obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp1
              rw [heqk]
              exact isSome_lookupColKey_append_left (isSome_lookupColKey_substAll σT σK σR (hpres p0 hp0))
            | inr hp2 =>
              exact isSome_lookupColKey_append_right (isSome_lookupColKey_of_mem hp2)
          simp only [substAll, substAllSchema, hsr] at hs1' hs2' ⊢
          exact .sep_open_same hs1' hs2' hpres_all hkl_all)
    (fun {ΓK0 _ s1 es2 ord2} hs1 hs2 _ ihkl ΓK' ΓR' σT σK σR hv => by
      cases s1 with
      | mk es1 tl1 ord1 =>
        have hpw : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
          simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
        have hs1' := sepSchema_substAll (s := .mk es1 tl1 ord1) hv hs1
        have hs2' := sepSchema_substAll (s := .mk es2 .closed ord2) hv hs2
        have h0 := ihkl hpw ΓK' ΓR' σT σK σR hv
        cases tl1 with
        | closed => exact .sep_open_closed_inv hs1' hs2' h0
        | slush _ => exact .sep_open_closed_inv hs1' hs2' h0
        | rvar r =>
          cases hsr : σR r with
          | mk res rtl rord =>
            have hkl' : SepKeyLookupInv ΓK' ΓR'
                (substAllSchema σT σK σR (.mk es1 (.rvar r) ord1)).entries
                (substAllKeyFields σT σK σR es2) := by
              simp [substAllSchema, hsr, Schema.entries]
              exact sepKeyLookupInv_append_left h0
            exact .sep_open_closed_inv hs1' hs2' hkl')
    (fun {ΓK0 _ s1 es2 ord2} hs1 hs2 hanm2 _ ihkl ΓK' ΓR' σT σK σR hv => by
      cases s1 with
      | mk es1 tl1 ord1 =>
        have hpw : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
          simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
        have hs1' := sepSchema_substAll (s := .mk es1 tl1 ord1) hv hs1
        have hs2' := sepSchema_substAll (s := .mk es2 .closed ord2) hv hs2
        have hanm2' := allNonMethKeyFields_substAll σT σK σR hanm2
        have h0 := ihkl hpw ΓK' ΓR' σT σK σR hv
        cases tl1 with
        | closed => exact .sep_open_closed_cov hs1' hs2' hanm2' h0
        | slush _ => exact .sep_open_closed_cov hs1' hs2' hanm2' h0
        | rvar r =>
          cases hsr : σR r with
          | mk res rtl rord =>
            have hkl' : SepKeyLookup ΓK' ΓR'
                (substAllSchema σT σK σR (.mk es1 (.rvar r) ord1)).entries
                (substAllKeyFields σT σK σR es2) := by
              simp [substAllSchema, hsr, Schema.entries]
              exact sepKeyLookup_append_left h0
            exact .sep_open_closed_cov hs1' hs2' hanm2' hkl')
    (fun {_ _ _ es ord} hfs hseps _ ihlko _ _ σT σK σR hv =>
      .sep_rec_to_open (sepTyFields_substAll hv hfs)
        (sepSchema_substAll (s := .mk es .closed ord) hv hseps) (ihlko _ _ σT σK σR hv))
    (fun {ΓK0 _ s fs} hseps hanm _ ihotr ΓK' ΓR' σT σK σR hv => by
      cases s with
      | mk es tl ord =>
        have hpw : pairwiseKeyApart ΓK0 (es.map Prod.fst) = true := by
          simp only [SepSchema, Bool.and_eq_true] at hseps; exact hseps.1.1.1.1
        have hseps' := sepSchema_substAll (s := .mk es tl ord) hv hseps
        have hanm' := allNonMethFields_substAll σT σK σR hanm
        cases tl with
        | closed =>
          have h0 := ihotr hpw ΓK' ΓR' σT σK σR hv []
          rw [List.append_nil] at h0
          exact .sep_open_to_rec hseps' hanm' h0
        | slush _ =>
          have h0 := ihotr hpw ΓK' ΓR' σT σK σR hv []
          rw [List.append_nil] at h0
          exact .sep_open_to_rec hseps' hanm' h0
        | rvar r =>
          cases hsr : σR r with
          | mk res rtl rord =>
            have h0 := ihotr hpw ΓK' ΓR' σT σK σR hv res
            have hotr' : SepOpenToRec ΓK' ΓR' (substAllSchema σT σK σR (.mk es (.rvar r) ord)).entries (substAllFields σT σK σR fs) := by
              simp [substAllSchema, hsr, Schema.entries]
              exact h0
            exact .sep_open_to_rec hseps' hanm' hotr')
    (fun hu2 _ ih _ _ σT σK σR hv => .sep_union_l (sepTy_substAll hv hu2) (ih _ _ σT σK σR hv))
    (fun hu1 _ ih _ _ σT σK σR hv => .sep_union_r (sepTy_substAll hv hu1) (ih _ _ σT σK σR hv))
    (fun _ _ ih1 ih2 _ _ σT σK σR hv => .sep_union_elim (ih1 _ _ σT σK σR hv) (ih2 _ _ σT σK σR hv))
    (fun _ _ ih1 ih2 _ _ σT σK σR hv => .sep_trans (ih1 _ _ σT σK σR hv) (ih2 _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ σT σK σR hv => .cons (ih _ _ σT σK σR hv) (ihs _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ σT σK σR hv => .cons (ih _ _ σT σK σR hv) (ihs _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun _ _ ih ihs _ _ σT σK σR hv => .cons_cov (ih _ _ σT σK σR hv) (ihs _ _ σT σK σR hv))
    (fun _ _ ih ihs _ _ σT σK σR hv => .cons_contra (ih _ _ σT σK σR hv) (ihs _ _ σT σK σR hv))
    (fun _ _ _ ih1 ih2 ihs _ _ σT σK σR hv =>
      .cons_inv (ih1 _ _ σT σK σR hv) (ih2 _ _ σT σK σR hv) (ihs _ _ σT σK σR hv))
    (fun ht1 ht2 _ ihs _ _ σT σK σR hv =>
      .cons_bivar (sepTy_substAll hv ht1) (sepTy_substAll hv ht2) (ihs _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ fs1 k t1 _ _} hlk _ _ ih ihrest _ _ σT σK σR hv => by
      have hlk' : lookupField (substAllFields σT σK σR fs1) k = some (substAll σT σK σR t1) := by
        rw [lookupField_substAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih _ _ σT σK σR hv) (ihrest _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ => .nil)
    (fun {_ _ fs1 _ str2 t1 _ _} hlk _ _ ih ihrest _ _ σT σK σR hv => by
      have hlk' : lookupField (substAllFields σT σK σR fs1) str2 = some (substAll σT σK σR t1) := by
        rw [lookupField_substAllFields, hlk]; rfl
      exact .cons_keep hlk' (ih _ _ σT σK σR hv) (ihrest _ _ σT σK σR hv))
    (fun {_ _ fs1 _ str2 t1 _ _ _ _} hlk _ _ _ _ ihm ihself iharr ihrest _ _ σT σK σR hv => by
      have hlk' : lookupField (substAllFields σT σK σR fs1) str2 = some (substAll σT σK σR t1) := by
        rw [lookupField_substAllFields, hlk]; rfl
      exact .cons_erase_direct hlk' (ihm _ _ σT σK σR hv) (ihself _ _ σT σK σR hv)
        (iharr _ _ σT σK σR hv) (ihrest _ _ σT σK σR hv))
    (fun {_ _ fs1 _ str2 t1 _ _ _ _ _} hlk _ _ _ _ _ ihm ihmu ihunf iharr ihrest _ _ σT σK σR hv => by
      have hlk' : lookupField (substAllFields σT σK σR fs1) str2 = some (substAll σT σK σR t1) := by
        rw [lookupField_substAllFields, hlk]; rfl
      have hunf' := ihunf _ _ σT σK σR hv
      rw [substAll_substTy0 _ _ _ hv.2.2.2.1] at hunf'
      exact .cons_erase_mu hlk' (ihm _ _ σT σK σR hv) (ihmu _ _ σT σK σR hv) hunf'
        (iharr _ _ σT σK σR hv) (ihrest _ _ σT σK σR hv))
    (fun _ _ _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k t1 _ _} hlk _ _ ih ihrest hpw ΓK' ΓR' σT σK σR hv res => by
      have hlk1 := lookupColKey_substAll_some hv hpw hlk
      dsimp only [substColKey] at hlk1
      have hlk' : lookupColKey (substAllKeyFields σT σK σR es1 ++ res) (.lit k) = some (substAll σT σK σR t1) := by
        rw [lookupColKey_append, hlk1]
      exact .cons hlk' (ih ΓK' ΓR' σT σK σR hv) (ihrest hpw ΓK' ΓR' σT σK σR hv res))
    (fun _ _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k2 t1 _ _} hlk _ _ ih ihrest hpw ΓK' ΓR' σT σK σR hv =>
      .cons (lookupColKey_substAll_some hv hpw hlk) (ih ΓK' ΓR' σT σK σR hv) (ihrest hpw ΓK' ΓR' σT σK σR hv))
    (fun _ _ _ _ _ _ _ => .nil)
    (fun {_ _ es1 k2 t1 _ _} hlk _ _ _ ih1 ih2 ihrest hpw ΓK' ΓR' σT σK σR hv =>
      .cons (lookupColKey_substAll_some hv hpw hlk) (ih1 ΓK' ΓR' σT σK σR hv) (ih2 ΓK' ΓR' σT σK σR hv) (ihrest hpw ΓK' ΓR' σT σK σR hv))
    (fun _ _ _ _ _ _ => by
      intro _ _ _ hm _ _
      cases hm)
    (fun hp _ ihrest ΓK' ΓR' σT σK σR hv => by
      intro _ _ _ hm hn hlk
      cases List.mem_cons.mp hm with
      | inl hh => cases hh; simp [hn] at hp
      | inr hh => exact ihrest ΓK' ΓR' σT σK σR hv hh hn hlk)
    (fun _ hlk1 _ _ ihsub ihrest ΓK' ΓR' σT σK σR hv => by
      intro _ _ _ hm hn hlk
      cases List.mem_cons.mp hm with
      | inl hh =>
        cases hh
        rw [hlk1] at hlk
        cases hlk
        exact ihsub ΓK' ΓR' σT σK σR hv
      | inr hh => exact ihrest ΓK' ΓR' σT σK σR hv hh hn hlk)
    (fun _ _ _ _ _ _ => trivial)
    (fun _ ih ΓK' ΓR' σT σK σR hv => ih ΓK' ΓR' σT σK σR hv)
    (fun _ ih ΓK' ΓR' σT σK σR hv => ih ΓK' ΓR' σT σK σR hv)
    (fun hs _ _ _ _ _ hv => .refl (sepSchema_substAll hv hs))
    (fun {_ _ es1 es2} hs1 hs2 hk _ ihcov ΓK' ΓR' σT σK σR hv => by
      have hk' : (substAllKeyFields σT σK σR es1).map Prod.fst = (substAllKeyFields σT σK σR es2).map Prod.fst := by
        rw [substAllKeyFields_fst, substAllKeyFields_fst, hk]
      have hcov' : SepCovList ΓK' ΓR' ((substAllKeyFields σT σK σR es1).map Prod.snd) ((substAllKeyFields σT σK σR es2).map Prod.snd) := by
        rw [substAllKeyFields_snd, substAllKeyFields_snd]
        exact ihcov ΓK' ΓR' σT σK σR hv
      exact .ordered (sepSchema_substAll hv hs1) (sepSchema_substAll hv hs2) hk' hcov')
    (fun {ΓK0 _ es1 es2 ord1} hs1 hs2 hpres _ ihkl ΓK' ΓR' σT σK σR hv => by
      have hpw1 : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
      refine .unordered_closed (sepSchema_substAll hv hs1) (sepSchema_substAll hv hs2) (fun p hp => ?_) (ihkl hpw1 ΓK' ΓR' σT σK σR hv)
      have hmem : ∀ {l : List (ColKey × Ty)}, p ∈ substAllKeyFields σT σK σR l → ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
        intro l hm
        induction l with
        | nil => cases hm
        | cons hd rest ihl =>
          cases hd with
          | mk k0 t0 =>
            cases List.mem_cons.mp hm with
            | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
            | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
      obtain ⟨p0, hp0, heqk⟩ := hmem hp
      rw [heqk]
      exact isSome_lookupColKey_substAll σT σK σR (hpres p0 hp0))
    (fun {ΓK0 ΓR0 es1 es2 ord1 r} hs1 hs2 hpres _ ihkl ΓK' ΓR' σT σK σR hv => by
      have hpw1 : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
      have hr_all : ∀ p ∈ es1, RowApart ΓR0 r p.1 = true := by
        simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hs1
        intro p hp; exact hs1.2.2 p hp
      have hs1' := sepSchema_substAll hv hs1
      have hs2' := sepSchema_substAll hv hs2
      have hkl_es := ihkl hpw1 ΓK' ΓR' σT σK σR hv
      have hsr_sep := hv.2.2.2.2.1 r
      cases hsr : σR r with
      | mk res rtl rord =>
        rw [hsr] at hsr_sep
        simp only [SepSchema, Bool.and_eq_true] at hsr_sep
        obtain ⟨⟨⟨⟨hpw_res, _⟩, hkf_res⟩, hrt_rtl⟩, _⟩ := hsr_sep
        have hmem_subst : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
            p ∈ substAllKeyFields σT σK σR l → ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
          intro l p hm
          induction l with
          | nil => cases hm
          | cons hd rest ihl =>
            cases hd with
            | mk k0 t0 =>
              cases List.mem_cons.mp hm with
              | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
              | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
        have hcross : ∀ x ∈ (substAllKeyFields σT σK σR es1).map Prod.fst,
            ∀ y ∈ res.map Prod.fst, KeyApart ΓK' x y = true := by
          intro x hx y hy
          obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hx
          obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp1
          obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
          have hka := hv.2.2.2.2.2 r p0.1 (hr_all p0 hp0)
          rw [hsr] at hka
          simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
          rw [heqk]
          exact hka.1 (ky, ty) hpy
        have hkl_all : SepKeyLookup ΓK' ΓR' (substAllKeyFields σT σK σR es1 ++ res) (substAllKeyFields σT σK σR es2 ++ res) :=
          sepKeyLookup_append_both
            (sepKeyLookup_append_left hkl_es)
            (sepKeyLookup_append_refl_right hv.1 hpw_res hkf_res hcross (fun _ hp => hp))
        have hpres_all : ∀ p ∈ substAllKeyFields σT σK σR es1 ++ res,
            (lookupColKey (substAllKeyFields σT σK σR es2 ++ res) p.1).isSome = true := by
          intro p hp
          cases List.mem_append.mp hp with
          | inl hp1 =>
            obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp1
            rw [heqk]
            exact isSome_lookupColKey_append_left (isSome_lookupColKey_substAll σT σK σR (hpres p0 hp0))
          | inr hp2 =>
            exact isSome_lookupColKey_append_right (isSome_lookupColKey_of_mem hp2)
        simp only [substAllSchema, hsr] at hs1' hs2' ⊢
        cases rtl with
        | closed => exact .unordered_closed hs1' hs2' hpres_all hkl_all
        | rvar r2 => exact .unordered_rvar hs1' hs2' hpres_all hkl_all
        | slush u =>
          simp only [SepRowTail, Bool.and_eq_true] at hrt_rtl
          exact .unordered_slush hs1' hs2' hkl_all
            (sepSlushDropped_all_present hpres_all)
            (.slush (.sep_refl hrt_rtl.1)))
    (fun {ΓK0 ΓR0 es1 es2 tl1 ord1 u2} hs1 hs2 _ _ _ ihkl ihd ihtl ΓK' ΓR' σT σK σR hv => by
      have hpw1 : pairwiseKeyApart ΓK0 (es1.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
      have hs1' := sepSchema_substAll hv hs1
      have hs2' := sepSchema_substAll hv hs2
      have hkl_es := ihkl hpw1 ΓK' ΓR' σT σK σR hv
      have hd_es : ∀ {k1 t0 t1}, (k1, t0) ∈ es1 → lookupColKey es2 k1 = none → lookupColKey es1 k1 = some t1 →
          SepSub ΓK' ΓR' (substAll σT σK σR t1) (substAll σT σK σR u2) :=
        fun hm hn hlk => ihd ΓK' ΓR' σT σK σR hv hm hn hlk
      have htl_es := ihtl ΓK' ΓR' σT σK σR hv
      cases tl1 with
      | closed =>
        exact .unordered_slush hs1' hs2' hkl_es
          (sepSlushDropped_subst_closed hv hpw1 hd_es (fun _ hp => hp)) .closed
      | slush u1 =>
        exact .unordered_slush hs1' hs2' hkl_es
          (sepSlushDropped_subst_closed hv hpw1 hd_es (fun _ hp => hp)) (.slush htl_es)
      | rvar r =>
        have hr_all : ∀ p ∈ es1, RowApart ΓR0 r p.1 = true := by
          simp only [SepSchema, Bool.and_eq_true, List.all_eq_true] at hs1
          intro p hp; exact hs1.2.2 p hp
        have hsr_sep := hv.2.2.2.2.1 r
        cases hsr : σR r with
        | mk res rtl rord =>
          rw [hsr] at hsr_sep
          simp only [SepSchema, Bool.and_eq_true] at hsr_sep
          obtain ⟨⟨⟨⟨hpw_res, hnm_res⟩, hkf_res⟩, hrt_rtl⟩, _⟩ := hsr_sep
          have hmem_subst : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
              p ∈ substAllKeyFields σT σK σR l → ∃ p0 ∈ l, p.1 = substColKey σK p0.1 := by
            intro l p hm
            induction l with
            | nil => cases hm
            | cons hd rest ihl =>
              cases hd with
              | mk k0 t0 =>
                cases List.mem_cons.mp hm with
                | inl hh => subst hh; exact ⟨(k0, t0), List.mem_cons_self, rfl⟩
                | inr hh => obtain ⟨p0, hp0, heq⟩ := ihl hh; exact ⟨p0, List.mem_cons_of_mem _ hp0, heq⟩
          have hcross : ∀ x ∈ (substAllKeyFields σT σK σR es1).map Prod.fst,
              ∀ y ∈ res.map Prod.fst, KeyApart ΓK' x y = true := by
            intro x hx y hy
            obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hx
            obtain ⟨p0, hp0, heqk⟩ := hmem_subst hp1
            obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
            have hka := hv.2.2.2.2.2 r p0.1 (hr_all p0 hp0)
            rw [hsr] at hka
            simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
            rw [heqk]
            exact hka.1 (ky, ty) hpy
          have htl' : SepTailSlush ΓK' ΓR' rtl (substAll σT σK σR u2) := by
            cases rtl with
            | closed => exact .closed
            | rvar _ => exact .rvar htl_es
            | slush ur =>
              simp only [SepRowTail, Bool.and_eq_true] at hrt_rtl
              exact .slush (.sep_trans (.sep_top hrt_rtl.1 hrt_rtl.2) htl_es)
          simp only [substAllSchema, hsr] at hs1' hs2' ⊢
          exact .unordered_slush hs1' hs2'
            (sepKeyLookup_append_left hkl_es)
            (sepSlushDropped_subst_rvar hv hpw1 hpw_res hnm_res hkf_res hcross htl_es hd_es)
            htl')
    h ΓK' ΓR' σT σK σR hv

theorem contextualSub_renameAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {S T : Ty}
    (h : ContextualSub ΓK ΓR S T) (ρT ρK ρR : Nat → Nat)
    (hv : AllRenValid ΓK ΓR ΓK' ΓR' ρK ρR) :
    ContextualSub ΓK' ΓR' (renameAll ρT ρK ρR S) (renameAll ρT ρK ρR T) :=
  sepSub_renameAll h ρT ρK ρR hv

theorem contextualSub_substAll {ΓK ΓR ΓK' ΓR' : List (List ColKey)} {S T : Ty}
    (h : ContextualSub ΓK ΓR S T)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    (hv : AllSubstValid ΓK ΓR ΓK' ΓR' σT σK σR) :
    ContextualSub ΓK' ΓR' (substAll σT σK σR S) (substAll σT σK σR T) :=
  sepSub_substAll h σT σK σR hv

def distinctColKeys : List ColKey → Bool
  | [] => true
  | k :: ks => !(ks.contains k) && distinctColKeys ks

theorem distinctColKeys_of_pairwise {ΓK : List (List ColKey)} (hwf : WfKeyCtx ΓK = true) :
    ∀ {ks : List ColKey}, pairwiseKeyApart ΓK ks = true → distinctColKeys ks = true
  | [], _ => rfl
  | k :: rest, h => by
    simp only [pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at h
    simp only [distinctColKeys, Bool.and_eq_true]
    refine ⟨?_, distinctColKeys_of_pairwise hwf h.2⟩
    cases hc : rest.contains k
    · rfl
    · exact False.elim (keyApart_ne hwf (h.1 k (contains_mem_iff.mp hc)) rfl)

mutual
def tvarOnlyBelow (lo : Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot => true
  | .tvar i => i < lo
  | .arrow ps r => tvarOnlyBelowList lo ps && tvarOnlyBelow lo r
  | .meth s fn => tvarOnlyBelow lo s && tvarOnlyBelow lo fn
  | .forall_ b => tvarOnlyBelow (lo + 1) b
  | .forallKey _ b => tvarOnlyBelow lo b
  | .forallRow _ b => tvarOnlyBelow lo b
  | .mu b => tvarOnlyBelow (lo + 1) b
  | .tuple ts => tvarOnlyBelowList lo ts
  | .ref t | .rawArray t => tvarOnlyBelow lo t
  | .record fs => tvarOnlyBelowFields lo fs
  | .openRec s | .table s | .row s => tvarOnlyBelowSchema lo s
  | .data _ as_ => tvarOnlyBelowVars lo as_
  | .refine _ as_ _ u => tvarOnlyBelowVars lo as_ && tvarOnlyBelow lo u
  | .union a b => tvarOnlyBelow lo a && tvarOnlyBelow lo b

def tvarOnlyBelowSchema (lo : Nat) : Schema → Bool
  | .mk es tl _ =>
    tvarOnlyBelowKeyFields lo es &&
    match tl with
    | .slush u => tvarOnlyBelow lo u
    | _ => true

def tvarOnlyBelowKeyFields (lo : Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => tvarOnlyBelow lo t && tvarOnlyBelowKeyFields lo rest

def tvarOnlyBelowList (lo : Nat) : List Ty → Bool
  | [] => true
  | t :: rest => tvarOnlyBelow lo t && tvarOnlyBelowList lo rest

def tvarOnlyBelowFields (lo : Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => tvarOnlyBelow lo t && tvarOnlyBelowFields lo rest

def tvarOnlyBelowVars (lo : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => tvarOnlyBelow lo t && tvarOnlyBelowVars lo rest
end

mutual
theorem substTy_eq_of_tvarOnlyBelow :
    ∀ {t : Ty} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelow lo t = true → (∀ i < lo, σ1 i = σ2 i) → substTy σ1 t = substTy σ2 t
  | .num, _, _, _, _, _ | .str, _, _, _, _, _ | .singStr _, _, _, _, _, _
  | .bool, _, _, _, _, _ | .nothing, _, _, _, _, _ | .top, _, _, _, _, _ | .bot, _, _, _, _, _ => rfl
  | .tvar i, _, _, _, hf, heq => by simp [tvarOnlyBelow] at hf; exact heq i hf
  | .arrow ps r, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have hps := substTyListMap_eq_of_tvarOnlyBelow (l := ps) hf.1 heq
    have hr := substTy_eq_of_tvarOnlyBelow (t := r) hf.2 heq
    dsimp only [substTy, substTyListMap] at hps hr
    simp only [substTy, substAll, hps, hr]
  | .meth s fn, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have hs := substTy_eq_of_tvarOnlyBelow (t := s) hf.1 heq
    have hfn := substTy_eq_of_tvarOnlyBelow (t := fn) hf.2 heq
    dsimp only [substTy] at hs hfn
    simp only [substTy, substAll, hs, hfn]
  | .forall_ b, _, σ1, σ2, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have h1 := substTy_eq_of_tvarOnlyBelow (t := b) (σ1 := liftTySubstAll 1 0 0 σ1) (σ2 := liftTySubstAll 1 0 0 σ2) hf (lift_tySubst_free_100 heq)
    simp only [substTy, substAll]
    rw [substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b]
    rw [substAll_ext (σT1 := liftTySubstAll 1 0 0 σ2) (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b]
    exact congrArg Ty.forall_ h1
  | .forallKey av b, _, σ1, σ2, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have h1 := substTy_eq_of_tvarOnlyBelow (t := b) (σ1 := liftTySubstAll 0 1 0 σ1) (σ2 := liftTySubstAll 0 1 0 σ2) hf (lift_tySubst_free_010 heq)
    simp only [substTy, substAll, substColKeyList_id]
    rw [substAll_ext (fun _ => rfl) (liftKeySubstAll_id 1) (liftRowSubstAll_id 0 1 0) b]
    rw [substAll_ext (σT1 := liftTySubstAll 0 1 0 σ2) (fun _ => rfl) (liftKeySubstAll_id 1) (liftRowSubstAll_id 0 1 0) b]
    exact congrArg (Ty.forallKey av) h1
  | .forallRow av b, _, σ1, σ2, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have h1 := substTy_eq_of_tvarOnlyBelow (t := b) (σ1 := liftTySubstAll 0 0 1 σ1) (σ2 := liftTySubstAll 0 0 1 σ2) hf (lift_tySubst_free_001 heq)
    simp only [substTy, substAll, substColKeyList_id]
    rw [substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 0 0 1) b]
    rw [substAll_ext (σT1 := liftTySubstAll 0 0 1 σ2) (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 0 0 1) b]
    exact congrArg (Ty.forallRow av) h1
  | .mu b, _, σ1, σ2, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have h1 := substTy_eq_of_tvarOnlyBelow (t := b) (σ1 := liftTySubstAll 1 0 0 σ1) (σ2 := liftTySubstAll 1 0 0 σ2) hf (lift_tySubst_free_100 heq)
    simp only [substTy, substAll]
    rw [substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b]
    rw [substAll_ext (σT1 := liftTySubstAll 1 0 0 σ2) (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b]
    exact congrArg Ty.mu h1
  | .tuple ts, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.tuple (substTyListMap_eq_of_tvarOnlyBelow (l := ts) hf heq)
  | .ref t, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.ref (substTy_eq_of_tvarOnlyBelow (t := t) hf heq)
  | .rawArray t, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.rawArray (substTy_eq_of_tvarOnlyBelow (t := t) hf heq)
  | .record fs, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.record (substTyFields_eq_of_tvarOnlyBelow (f := fs) hf heq)
  | .openRec s, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.openRec (substTySchema_eq_of_tvarOnlyBelow (s := s) hf heq)
  | .table s, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.table (substTySchema_eq_of_tvarOnlyBelow (s := s) hf heq)
  | .row s, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg Ty.row (substTySchema_eq_of_tvarOnlyBelow (s := s) hf heq)
  | .data id as_, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    exact congrArg (Ty.data id) (substTyVars_eq_of_tvarOnlyBelow (v := as_) hf heq)
  | .refine id as_ vas u, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have has := substTyVars_eq_of_tvarOnlyBelow (v := as_) hf.1 heq
    have hu := substTy_eq_of_tvarOnlyBelow (t := u) hf.2 heq
    dsimp only [substTy] at hu
    simp only [substTy, substAll, has, hu]
  | .union a b, _, _, _, hf, heq => by
    simp [tvarOnlyBelow] at hf
    have ha := substTy_eq_of_tvarOnlyBelow (t := a) hf.1 heq
    have hb := substTy_eq_of_tvarOnlyBelow (t := b) hf.2 heq
    dsimp only [substTy] at ha hb
    simp only [substTy, substAll, ha, hb]

theorem substTySchema_eq_of_tvarOnlyBelow :
    ∀ {s : Schema} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelowSchema lo s = true → (∀ i < lo, σ1 i = σ2 i) →
      substAllSchema σ1 ColKey.kvar idRowSubst s = substAllSchema σ2 ColKey.kvar idRowSubst s
  | .mk es .closed ord, _, _, _, hf, heq => by
    simp [tvarOnlyBelowSchema] at hf
    simp [substAllSchema, substTyKeyFields_eq_of_tvarOnlyBelow (es := es) hf heq]
  | .mk es (.slush u) ord, _, _, _, hf, heq => by
    simp [tvarOnlyBelowSchema] at hf
    have hu := substTy_eq_of_tvarOnlyBelow (t := u) hf.2 heq
    dsimp only [substTy] at hu
    simp [substAllSchema, substTyKeyFields_eq_of_tvarOnlyBelow (es := es) hf.1 heq, hu]
  | .mk es (.rvar r) ord, _, _, _, hf, heq => by
    simp [tvarOnlyBelowSchema] at hf
    simp [substAllSchema, idRowSubst, substTyKeyFields_eq_of_tvarOnlyBelow (es := es) hf heq]

theorem substTyKeyFields_eq_of_tvarOnlyBelow :
    ∀ {es : List (ColKey × Ty)} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelowKeyFields lo es = true → (∀ i < lo, σ1 i = σ2 i) →
      substAllKeyFields σ1 ColKey.kvar idRowSubst es = substAllKeyFields σ2 ColKey.kvar idRowSubst es
  | [], _, _, _, _, _ => rfl
  | (k, t) :: rest, _, _, _, hf, heq => by
    simp [tvarOnlyBelowKeyFields] at hf
    have ht := substTy_eq_of_tvarOnlyBelow (t := t) hf.1 heq
    dsimp only [substTy] at ht
    simp [substAllKeyFields, ht, substTyKeyFields_eq_of_tvarOnlyBelow (es := rest) hf.2 heq]

theorem substTyListMap_eq_of_tvarOnlyBelow :
    ∀ {l : List Ty} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelowList lo l = true → (∀ i < lo, σ1 i = σ2 i) →
      substAllList σ1 ColKey.kvar idRowSubst l = substAllList σ2 ColKey.kvar idRowSubst l
  | [], _, _, _, _, _ => rfl
  | t :: rest, _, _, _, hf, heq => by
    simp [tvarOnlyBelowList] at hf
    have ht := substTy_eq_of_tvarOnlyBelow (t := t) hf.1 heq
    dsimp only [substTy] at ht
    simp [substAllList, ht, substTyListMap_eq_of_tvarOnlyBelow (l := rest) hf.2 heq]

theorem substTyFields_eq_of_tvarOnlyBelow :
    ∀ {f : List (PString × Ty)} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelowFields lo f = true → (∀ i < lo, σ1 i = σ2 i) →
      substAllFields σ1 ColKey.kvar idRowSubst f = substAllFields σ2 ColKey.kvar idRowSubst f
  | [], _, _, _, _, _ => rfl
  | (k, t) :: rest, _, _, _, hf, heq => by
    simp [tvarOnlyBelowFields] at hf
    have ht := substTy_eq_of_tvarOnlyBelow (t := t) hf.1 heq
    dsimp only [substTy] at ht
    simp [substAllFields, ht, substTyFields_eq_of_tvarOnlyBelow (f := rest) hf.2 heq]

theorem substTyVars_eq_of_tvarOnlyBelow :
    ∀ {v : List (Variance × Ty)} {lo : Nat} {σ1 σ2 : Nat → Ty},
      tvarOnlyBelowVars lo v = true → (∀ i < lo, σ1 i = σ2 i) →
      substAllVarList σ1 ColKey.kvar idRowSubst v = substAllVarList σ2 ColKey.kvar idRowSubst v
  | [], _, _, _, _, _ => rfl
  | (vr, t) :: rest, _, _, _, hf, heq => by
    simp [tvarOnlyBelowVars] at hf
    have ht := substTy_eq_of_tvarOnlyBelow (t := t) hf.1 heq
    dsimp only [substTy] at ht
    simp [substAllVarList, ht, substTyVars_eq_of_tvarOnlyBelow (v := rest) hf.2 heq]
end

mutual
def checkVariance (pol : Bool) (vr : Variance) (vIdx : Nat) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot => true
  | .tvar i =>
    if i == vIdx then
      match vr with
      | .cov => pol
      | .contra => !pol
      | .inv => true
      | .bivar => false
    else true
  | .arrow ps r => checkVarianceList (!pol) vr vIdx ps && checkVariance pol vr vIdx r
  | .meth s fn => checkVariance (!pol) vr vIdx s && checkVariance pol vr vIdx fn
  | .forall_ b => checkVariance pol vr (vIdx + 1) b
  | .forallKey _ b => checkVariance pol vr vIdx b
  | .forallRow _ b => checkVariance pol vr vIdx b
  | .mu b => tvarOnlyBelow 1 b
  | .tuple ts => checkVarianceList pol vr vIdx ts
  | .ref t | .rawArray t => checkVariance pol vr vIdx t && checkVariance (!pol) vr vIdx t
  | .record fs => checkVarianceFields pol vr vIdx fs
  | .openRec s => !isSlushTail s.tail && checkVarianceSchema pol vr vIdx s && checkVarianceSchema (!pol) vr vIdx s
  | .table s | .row s => checkVarianceSchema pol vr vIdx s
  | .data _ as_ => checkVarianceDataArgs pol vr vIdx as_
  | .refine _ as_ _ u => checkVarianceDataArgs pol vr vIdx as_ && checkVariance pol vr vIdx u
  | .union a b => checkVariance pol vr vIdx a && checkVariance pol vr vIdx b

def checkVarianceSchema (pol : Bool) (vr : Variance) (vIdx : Nat) : Schema → Bool
  | .mk es tl ord =>
    distinctColKeys (es.map Prod.fst) &&
    noSurfaceMethKeyFields es &&
    checkVarianceKeyFields pol vr vIdx es &&
    match tl with
    | .closed => true
    | .slush u => !ord && checkVariance pol vr vIdx u
    | .rvar _ => !ord

def checkVarianceKeyFields (pol : Bool) (vr : Variance) (vIdx : Nat) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => checkVariance pol vr vIdx t && checkVarianceKeyFields pol vr vIdx rest

def checkVarianceList (pol : Bool) (vr : Variance) (vIdx : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => checkVariance pol vr vIdx t && checkVarianceList pol vr vIdx ts

def checkVarianceFields (pol : Bool) (vr : Variance) (vIdx : Nat) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: fs => checkVariance pol vr vIdx t && checkVarianceFields pol vr vIdx fs

def checkVarianceDataArgs (pol : Bool) (vr : Variance) (vIdx : Nat) : List (Variance × Ty) → Bool
  | [] => true
  | (.cov, t) :: rest => checkVariance pol vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.contra, t) :: rest => checkVariance (!pol) vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.inv, t) :: rest =>
    checkVariance true vr vIdx t && checkVariance false vr vIdx t && checkVarianceDataArgs pol vr vIdx rest
  | (.bivar, _) :: rest => checkVarianceDataArgs pol vr vIdx rest
end

def VarEnvRel (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty) : Prop :=
  (∀ j < depth, σ1 j = .tvar j ∧ σ2 j = .tvar j) ∧
  (∀ k, ∀ _ : k < vars.length, DataArgSub (vars[k], σ1 (depth + k)) (vars[k], σ2 (depth + k))) ∧
  (∀ i, depth + vars.length ≤ i → σ1 i = σ2 i) ∧
  (∀ i, noSurfaceMeth (σ1 i) = true ∧ noSurfaceMeth (σ2 i) = true)

private theorem varEnvRel_lift_100 {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : VarEnvRel depth vars σ1 σ2) :
    VarEnvRel (depth + 1) vars (liftTySubst 1 σ1) (liftTySubst 1 σ2) := by
  obtain ⟨hdep, hvars, hhi, hnm⟩ := hrel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ m =>
      have hm : m < depth := Nat.lt_of_succ_lt_succ hj
      obtain ⟨h1, h2⟩ := hdep m hm
      have hnl : ¬ (m + 1 < 1) := by omega
      simp [liftTySubst, liftTySubstAll, hnl, h1, h2, shiftAll, renameAll]
  · intro k hk
    have hnl : ¬ (depth + 1 + k < 1) := by omega
    have hidx : depth + 1 + k - 1 = depth + k := by omega
    simp only [liftTySubst, liftTySubstAll, hnl, ↓reduceIte, hidx]
    have hd := hvars k hk
    cases hvk : vars[k] <;> rw [hvk] at hd
    · cases hd with | cov hs => exact .cov (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | contra hs => exact .contra (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | inv hsa hsb =>
      exact .inv (sub_renameAll hsa _ _ _ (fun _ _ h => Nat.add_right_cancel h))
                 (sub_renameAll hsb _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · exact .bivar
  · intro i hi
    have hnl : ¬ (i < 1) := by omega
    have hi' : depth + vars.length ≤ i - 1 := by omega
    simp [liftTySubst, liftTySubstAll, hnl, hhi (i - 1) hi']
  · intro i
    dsimp only [liftTySubst, liftTySubstAll]
    split
    · exact ⟨rfl, rfl⟩
    · simp [shiftAll, noSurfaceMeth_renameAll, (hnm (i - 1)).1, (hnm (i - 1)).2]

private theorem varEnvRel_shift_010 {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : VarEnvRel depth vars σ1 σ2) :
    VarEnvRel depth vars (liftTySubstAll 0 1 0 σ1) (liftTySubstAll 0 1 0 σ2) := by
  obtain ⟨hdep, hvars, hhi, hnm⟩ := hrel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := hdep j hj
    simp [liftTySubstAll, h1, h2, shiftAll, renameAll]
  · intro k hk
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hd := hvars k hk
    cases hvk : vars[k] <;> rw [hvk] at hd
    · cases hd with | cov hs => exact .cov (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | contra hs => exact .contra (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | inv hsa hsb =>
      exact .inv (sub_renameAll hsa _ _ _ (fun _ _ h => Nat.add_right_cancel h))
                 (sub_renameAll hsb _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · exact .bivar
  · intro i hi
    simp [liftTySubstAll, hhi i hi]
  · intro i
    simp [liftTySubstAll, shiftAll, noSurfaceMeth_renameAll, (hnm i).1, (hnm i).2]

private theorem varEnvRel_shift_001 {depth : Nat} {vars : List Variance} {σ1 σ2 : Nat → Ty}
    (hrel : VarEnvRel depth vars σ1 σ2) :
    VarEnvRel depth vars (liftTySubstAll 0 0 1 σ1) (liftTySubstAll 0 0 1 σ2) := by
  obtain ⟨hdep, hvars, hhi, hnm⟩ := hrel
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := hdep j hj
    simp [liftTySubstAll, h1, h2, shiftAll, renameAll]
  · intro k hk
    simp only [liftTySubstAll, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hd := hvars k hk
    cases hvk : vars[k] <;> rw [hvk] at hd
    · cases hd with | cov hs => exact .cov (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | contra hs => exact .contra (sub_renameAll hs _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · cases hd with | inv hsa hsb =>
      exact .inv (sub_renameAll hsa _ _ _ (fun _ _ h => Nat.add_right_cancel h))
                 (sub_renameAll hsb _ _ _ (fun _ _ h => Nat.add_right_cancel h))
    · exact .bivar
  · intro i hi
    simp [liftTySubstAll, hhi i hi]
  · intro i
    simp [liftTySubstAll, shiftAll, noSurfaceMeth_renameAll, (hnm i).1, (hnm i).2]

private theorem distinct_cov_to_subKeyLookup :
    ∀ {es1 es2 : List (ColKey × Ty)},
      distinctColKeys (es1.map Prod.fst) = true →
      es1.map Prod.fst = es2.map Prod.fst →
      SubCovList (es1.map Prod.snd) (es2.map Prod.snd) →
      SubKeyLookup es1 es2
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, hk, _ => by simp at hk
  | [], _ :: _, _, hk, _ => by simp at hk
  | (k1, v1) :: r1, (k2, v2) :: r2, hd, hk, .cons hsub hcov => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    rw [List.map_cons] at hd
    unfold distinctColKeys at hd
    rw [Bool.and_eq_true] at hd
    have hrest := distinct_cov_to_subKeyLookup hd.2 hr_eq hcov
    have hshift : ∀ {rem : List (ColKey × Ty)},
        (∀ p ∈ rem, p.1 ∈ r2.map Prod.fst) →
        SubKeyLookup r1 rem → SubKeyLookup ((k1, v1) :: r1) rem := by
      intro rem
      induction rem with
      | nil => intro _ _; exact .nil
      | cons hd' tail' iht =>
        intro hmem hkl
        cases hd' with
        | mk k2' t2' =>
          cases hkl with
          | cons hlk' hs' hkl' =>
            have hk'_in_r2 : k2' ∈ r2.map Prod.fst := hmem (k2', t2') List.mem_cons_self
            have hk'_in_r1 : k2' ∈ r1.map Prod.fst := hr_eq ▸ hk'_in_r2
            have hne : (k1 == k2') = false := by
              cases hb : (k1 == k2')
              · rfl
              · have heq : k1 = k2' := LawfulBEq.eq_of_beq hb
                subst heq
                have hc : (r1.map Prod.fst).contains k1 = true := contains_mem_iff.mpr hk'_in_r1
                have hnot := hd.1
                rw [hc] at hnot
                cases hnot
            exact .cons (by simp [lookupColKey, hne, hlk']) hs'
              (iht (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hkl')
    exact .cons (by simp [lookupColKey]) hsub (hshift (fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩) hrest)

private theorem distinct_inv_to_subKeyLookupInv :
    ∀ {es1 es2 : List (ColKey × Ty)},
      distinctColKeys (es1.map Prod.fst) = true →
      es1.map Prod.fst = es2.map Prod.fst →
      SubCovList (es1.map Prod.snd) (es2.map Prod.snd) →
      SubCovList (es2.map Prod.snd) (es1.map Prod.snd) →
      SubKeyLookupInv es1 es2
  | [], [], _, _, _, _ => .nil
  | _ :: _, [], _, hk, _, _ => by simp at hk
  | [], _ :: _, _, hk, _, _ => by simp at hk
  | (k1, v1) :: r1, (k2, v2) :: r2, hd, hk, .cons hsub12 hcov12, .cons hsub21 hcov21 => by
    simp at hk
    obtain ⟨hk_eq, hr_eq⟩ := hk
    subst hk_eq
    rw [List.map_cons] at hd
    unfold distinctColKeys at hd
    rw [Bool.and_eq_true] at hd
    have hrest := distinct_inv_to_subKeyLookupInv hd.2 hr_eq hcov12 hcov21
    have hshift : ∀ {rem : List (ColKey × Ty)},
        (∀ p ∈ rem, p.1 ∈ r2.map Prod.fst) →
        SubKeyLookupInv r1 rem → SubKeyLookupInv ((k1, v1) :: r1) rem := by
      intro rem
      induction rem with
      | nil => intro _ _; exact .nil
      | cons hd' tail' iht =>
        intro hmem hkl
        cases hd' with
        | mk k2' t2' =>
          cases hkl with
          | cons hlk' hs1' hs2' hkl' =>
            have hk'_in_r2 : k2' ∈ r2.map Prod.fst := hmem (k2', t2') List.mem_cons_self
            have hk'_in_r1 : k2' ∈ r1.map Prod.fst := hr_eq ▸ hk'_in_r2
            have hne : (k1 == k2') = false := by
              cases hb : (k1 == k2')
              · rfl
              · have heq : k1 = k2' := LawfulBEq.eq_of_beq hb
                subst heq
                have hc : (r1.map Prod.fst).contains k1 = true := contains_mem_iff.mpr hk'_in_r1
                have hnot := hd.1
                rw [hc] at hnot
                cases hnot
            exact .cons (by simp [lookupColKey, hne, hlk']) hs1' hs2'
              (iht (fun p hp => hmem p (List.mem_cons_of_mem _ hp)) hkl')
    exact .cons (by simp [lookupColKey]) hsub12 hsub21 (hshift (fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩) hrest)

private theorem subSchema_of_cov_same_keys {es1 es2 : List (ColKey × Ty)} {tl1 tl2 : RowTail} {ord : Bool}
    (hd : distinctColKeys (es1.map Prod.fst) = true)
    (hk : es1.map Prod.fst = es2.map Prod.fst)
    (hcov : SubCovList (es1.map Prod.snd) (es2.map Prod.snd))
    (htl : match tl1, tl2 with
      | .closed, .closed => True
      | .rvar r1, .rvar r2 => r1 = r2 ∧ ord = false
      | .slush u1, .slush u2 => Sub u1 u2 ∧ ord = false
      | _, _ => False) :
    SubSchema (.mk es1 tl1 ord) (.mk es2 tl2 ord) := by
  have hkl := distinct_cov_to_subKeyLookup hd hk hcov
  have hpres := ordered_isSome_lookup hk
  cases tl1 with
  | closed =>
    cases tl2 with
    | closed =>
      cases ord with
      | true => exact .ordered hk hcov
      | false => exact .unordered_closed hpres hkl
    | slush _ => cases htl
    | rvar _ => cases htl
  | rvar r1 =>
    cases tl2 with
    | closed => cases htl
    | slush _ => cases htl
    | rvar r2 =>
      obtain ⟨rfl, rfl⟩ := htl
      exact .unordered_rvar hpres hkl
  | slush u1 =>
    cases tl2 with
    | closed => cases htl
    | rvar _ => cases htl
    | slush u2 =>
      obtain ⟨hsub_u, rfl⟩ := htl
      have hdrop : SubSlushDropped es1 es2 u2 es1 :=
        forall_to_subSlushDropped (fun k1 t1 hlk1 hnone2 => by
          have his := hpres (k1, t1) (lookupColKey_mem hlk1)
          simp [hnone2] at his)
      exact .unordered_slush hkl hdrop (.slush hsub_u)

mutual
theorem variance_subst :
    ∀ (t : Ty) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVariance pol vars[k] (depth + k) t = true) →
      (if pol then Sub (substTy σ1 t) (substTy σ2 t) else Sub (substTy σ2 t) (substTy σ1 t))
  | .num, pol, _, _, _, _, _, _ | .str, pol, _, _, _, _, _, _ | .singStr _, pol, _, _, _, _, _, _
  | .bool, pol, _, _, _, _, _, _ | .nothing, pol, _, _, _, _, _, _
  | .top, pol, _, _, _, _, _, _ | .bot, pol, _, _, _, _, _, _ => by
    cases pol <;> exact .sub_refl
  | .tvar i, pol, depth, vars, σ1, σ2, hrel, hchk => by
    obtain ⟨hdep, hvars, hhi, _⟩ := hrel
    by_cases hltD : i < depth
    · obtain ⟨e1, e2⟩ := hdep i hltD
      cases pol <;> simp [substTy, substAll, e1, e2] <;> exact .sub_refl
    · by_cases hltV : i < depth + vars.length
      · let k := i - depth
        have hk : k < vars.length := by omega
        have hik : depth + k = i := by omega
        have hd := hvars k hk
        have hc := hchk k hk
        rw [hik] at hd hc
        simp only [checkVariance, beq_self_eq_true, ↓reduceIte] at hc
        cases hvk : vars[k] <;> rw [hvk] at hd hc
        · cases hd with
          | cov hs =>
            cases pol
            · simp at hc
            · simp [substTy, substAll]; exact hs
        · cases hd with
          | contra hs =>
            cases pol
            · simp [substTy, substAll]; exact hs
            · simp at hc
        · cases hd with
          | inv hsa hsb =>
            cases pol <;> simp [substTy, substAll]
            · exact hsb
            · exact hsa
        · simp at hc
      · have heq := hhi i (by omega)
        cases pol <;> simp [substTy, substAll, heq] <;> exact .sub_refl
  | .arrow ps r, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hps := variance_subst_list ps (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hr := variance_subst r pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at hps hr ⊢ <;> exact .sub_arrow (subCovList_to_contra hps) hr
  | .meth s fn, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hs := variance_subst s (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hfn := variance_subst fn pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at hs hfn ⊢ <;> exact .sub_meth hs hfn
  | .forall_ b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hb := variance_subst b pol (depth + 1) vars (liftTySubst 1 σ1) (liftTySubst 1 σ2)
      (varEnvRel_lift_100 hrel)
      (fun k hk => by
        have h := hchk k hk
        simp [checkVariance] at h
        have hadd : depth + 1 + k = depth + k + 1 := by omega
        rwa [hadd])
    have heq1 : substAll (liftTySubstAll 1 0 0 σ1) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
        substTy (liftTySubst 1 σ1) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b
    have heq2 : substAll (liftTySubstAll 1 0 0 σ2) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
        substTy (liftTySubst 1 σ2) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b
    cases pol <;> simp only [substTy, substAll, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sub_forall hb
  | .forallKey av b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hb := variance_subst b pol depth vars (liftTySubstAll 0 1 0 σ1) (liftTySubstAll 0 1 0 σ2)
      (varEnvRel_shift_010 hrel)
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    have heq1 : substAll (liftTySubstAll 0 1 0 σ1) (liftKeySubstAll 1 ColKey.kvar) (liftRowSubstAll 0 1 0 idRowSubst) b =
        substTy (liftTySubstAll 0 1 0 σ1) b :=
      substAll_ext (fun _ => rfl) (liftKeySubstAll_id 1) (liftRowSubstAll_id 0 1 0) b
    have heq2 : substAll (liftTySubstAll 0 1 0 σ2) (liftKeySubstAll 1 ColKey.kvar) (liftRowSubstAll 0 1 0 idRowSubst) b =
        substTy (liftTySubstAll 0 1 0 σ2) b :=
      substAll_ext (fun _ => rfl) (liftKeySubstAll_id 1) (liftRowSubstAll_id 0 1 0) b
    cases pol <;> simp only [substTy, substAll, substColKeyList_id, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sub_forallKey hb
  | .forallRow av b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hb := variance_subst b pol depth vars (liftTySubstAll 0 0 1 σ1) (liftTySubstAll 0 0 1 σ2)
      (varEnvRel_shift_001 hrel)
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    have heq1 : substAll (liftTySubstAll 0 0 1 σ1) ColKey.kvar (liftRowSubstAll 0 0 1 idRowSubst) b =
        substTy (liftTySubstAll 0 0 1 σ1) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 0 0 1) b
    have heq2 : substAll (liftTySubstAll 0 0 1 σ2) ColKey.kvar (liftRowSubstAll 0 0 1 idRowSubst) b =
        substTy (liftTySubstAll 0 0 1 σ2) b :=
      substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 0 0 1) b
    cases pol <;> simp only [substTy, substAll, substColKeyList_id, heq1, heq2, ↓reduceIte, Bool.false_eq_true] at hb ⊢ <;> exact .sub_forallRow hb
  | .mu b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    cases hvarsEmpty : vars with
    | nil =>
      obtain ⟨hdep, _, hhi, _⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp [hvarsEmpty]; omega)
      have heqMu : substTy σ1 (.mu b) = substTy σ2 (.mu b) := substTy_ext heqAll (.mu b)
      cases pol <;> simp [heqMu] <;> exact .sub_refl
    | cons _ _ =>
      have hc0 := hchk 0 (by simp [hvarsEmpty])
      simp [checkVariance] at hc0
      have heqBody : substTy (liftTySubstAll 1 0 0 σ1) b = substTy (liftTySubstAll 1 0 0 σ2) b :=
        substTy_eq_of_tvarOnlyBelow hc0 (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rfl)
      have heq1 : substAll (liftTySubstAll 1 0 0 σ1) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
          substTy (liftTySubstAll 1 0 0 σ1) b :=
        substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b
      have heq2 : substAll (liftTySubstAll 1 0 0 σ2) ColKey.kvar (liftRowSubstAll 1 0 0 idRowSubst) b =
          substTy (liftTySubstAll 1 0 0 σ2) b :=
        substAll_ext (fun _ => rfl) (fun _ => rfl) (liftRowSubstAll_id 1 0 0) b
      dsimp only [substTy] at heq1 heq2 heqBody
      cases pol <;> simp [substTy, substAll, heq1, heq2, heqBody] <;> exact .sub_refl
  | .tuple ts, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hts := variance_subst_list ts pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll, substTyListMap] at hts ⊢ <;> exact .sub_tuple hts
  | .ref t, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ht1 := variance_subst t pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have ht2 := variance_subst t (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ht1 ht2 ⊢ <;> exact .sub_ref ht1 ht2
  | .rawArray t, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ht1 := variance_subst t pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have ht2 := variance_subst t (!pol) depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ht1 ht2 ⊢ <;> exact .sub_rawArray ht1 ht2
  | .record fs, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hfs := variance_subst_fields fs pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll, substTyFields] at hfs ⊢ <;> exact .sub_record_cov hfs
  | .table s, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hs := variance_subst_schema s false pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at hs ⊢ <;> exact .sub_table hs
  | .row s, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hs := variance_subst_schema s true pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll] at hs ⊢ <;> exact .sub_row hs
  | .openRec s, pol, depth, vars, σ1, σ2, hrel, hchk => by
    cases vars with
    | nil =>
      obtain ⟨hdep, _, hhi, _⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp; omega)
      have heqT : substTy σ1 (.openRec s) = substTy σ2 (.openRec s) := substTy_ext heqAll (.openRec s)
      cases pol <;> simp [heqT] <;> exact .sub_refl
    | cons v0 vrest =>
      cases s with
      | mk es tl ord =>
        have hc0 := hchk 0 (Nat.zero_lt_succ vrest.length)
        have hns : isSlushTail tl = false := by
          simp [checkVariance, Schema.tail] at hc0; exact hc0.1.1
        have hd : distinctColKeys (es.map Prod.fst) = true := by
          cases tl with
          | closed => simp [checkVariance, checkVarianceSchema] at hc0; exact hc0.1.2.1.1
          | slush _ => simp [isSlushTail] at hns
          | rvar _ => simp [checkVariance, checkVarianceSchema] at hc0; exact hc0.1.2.1.1.1
        have hnm_es : noSurfaceMethKeyFields es = true := by
          cases tl with
          | closed => simp [checkVariance, checkVarianceSchema] at hc0; exact hc0.1.2.1.2
          | slush _ => simp [isSlushTail] at hns
          | rvar _ => simp [checkVariance, checkVarianceSchema] at hc0; exact hc0.1.2.1.1.2
        have hnm1 := noSurfaceMethKeyFields_substAll ColKey.kvar idRowSubst (fun i => (hrel.2.2.2 i).1) hnm_es
        have hnm2 := noSurfaceMethKeyFields_substAll ColKey.kvar idRowSubst (fun i => (hrel.2.2.2 i).2) hnm_es
        have hk1 : (substAllKeyFields σ1 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
          rw [substAllKeyFields_fst]; simp [substColKey_id]
        have hk2 : (substAllKeyFields σ2 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
          rw [substAllKeyFields_fst]; simp [substColKey_id]
        have hcovP := variance_subst_keyFields es pol depth (v0 :: vrest) σ1 σ2 hrel
          (fun k hk => by
            have h := hchk k hk
            cases tl with
            | closed => simp [checkVariance, checkVarianceSchema] at h; exact h.1.2.2
            | slush _ => simp [isSlushTail] at hns
            | rvar _ => simp [checkVariance, checkVarianceSchema] at h; exact h.1.2.1.2)
        have hcovN := variance_subst_keyFields es (!pol) depth (v0 :: vrest) σ1 σ2 hrel
          (fun k hk => by
            have h := hchk k hk
            cases tl with
            | closed => simp [checkVariance, checkVarianceSchema] at h; exact h.2.2
            | slush _ => simp [isSlushTail] at hns
            | rvar _ => simp [checkVariance, checkVarianceSchema] at h; exact h.2.1.2)
        dsimp only [substTyListMap] at hcovP hcovN
        cases tl with
        | slush _ => simp [isSlushTail] at hns
        | closed =>
          cases pol <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, substTy, substAll, substAllSchema] at hcovP hcovN ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcovP
            rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcovN
            exact .sub_open_same hnm2 hnm1 (ordered_isSome_lookup (hk2.trans hk1.symm))
              (distinct_inv_to_subKeyLookupInv (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcovP hcovN)
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcovP
            rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcovN
            exact .sub_open_same hnm1 hnm2 (ordered_isSome_lookup (hk1.trans hk2.symm))
              (distinct_inv_to_subKeyLookupInv (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcovP hcovN)
        | rvar r =>
          cases pol <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, substTy, substAll, substAllSchema, idRowSubst, List.append_nil] at hcovP hcovN ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcovP
            rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcovN
            exact .sub_open_same hnm2 hnm1 (ordered_isSome_lookup (hk2.trans hk1.symm))
              (distinct_inv_to_subKeyLookupInv (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcovP hcovN)
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcovP
            rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcovN
            exact .sub_open_same hnm1 hnm2 (ordered_isSome_lookup (hk1.trans hk2.symm))
              (distinct_inv_to_subKeyLookupInv (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcovP hcovN)
  | .data _ as_, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have has := variance_subst_vars as_ pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h)
    cases pol <;> simp [substTy, substAll, substTyVarList] at has ⊢ <;> exact .sub_data has
  | .refine _ as_ _ u, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have has := variance_subst_vars as_ pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hu := variance_subst u pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll, substTyVarList] at has hu ⊢ <;> exact .sub_refine_same has hu
  | .union a b, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ha := variance_subst a pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.1)
    have hb := variance_subst b pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVariance] at h; exact h.2)
    cases pol <;> simp [substTy, substAll] at ha hb ⊢ <;> exact .sub_union_elim (.sub_union_l ha) (.sub_union_r hb)

theorem variance_subst_schema :
    ∀ (s : Schema) (unord : Bool) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceSchema pol vars[k] (depth + k) s = true) →
      (if pol then
         SubSchema
           (if unord then (substAllSchema σ1 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ1 ColKey.kvar idRowSubst s)
           (if unord then (substAllSchema σ2 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ2 ColKey.kvar idRowSubst s)
       else
         SubSchema
           (if unord then (substAllSchema σ2 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ2 ColKey.kvar idRowSubst s)
           (if unord then (substAllSchema σ1 ColKey.kvar idRowSubst s).withOrdered false else substAllSchema σ1 ColKey.kvar idRowSubst s))
  | .mk es tl ord, unord, pol, depth, vars, σ1, σ2, hrel, hchk => by
    cases vars with
    | nil =>
      obtain ⟨hdep, _, hhi, _⟩ := hrel
      have heqAll : ∀ i, σ1 i = σ2 i := by
        intro i
        by_cases hi : i < depth
        · obtain ⟨e1, e2⟩ := hdep i hi; rw [e1, e2]
        · exact hhi i (by simp; omega)
      have heqS : substAllSchema σ1 ColKey.kvar idRowSubst (.mk es tl ord) =
          substAllSchema σ2 ColKey.kvar idRowSubst (.mk es tl ord) :=
        substAllSchema_ext heqAll (fun _ => rfl) (fun _ => rfl) (.mk es tl ord)
      cases pol <;> simp [heqS] <;> exact .refl
    | cons v0 vrest =>
      have hc0 := hchk 0 (Nat.zero_lt_succ vrest.length)
      have hd : distinctColKeys (es.map Prod.fst) = true := by
        cases tl with
        | closed => simp [checkVarianceSchema] at hc0; exact hc0.1.1
        | slush _ => simp [checkVarianceSchema] at hc0; exact hc0.1.1.1
        | rvar _ => simp [checkVarianceSchema] at hc0; exact hc0.1.1.1
      have hk1 : (substAllKeyFields σ1 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
        rw [substAllKeyFields_fst]; simp [substColKey_id]
      have hk2 : (substAllKeyFields σ2 ColKey.kvar idRowSubst es).map Prod.fst = es.map Prod.fst := by
        rw [substAllKeyFields_fst]; simp [substColKey_id]
      have hcov := variance_subst_keyFields es pol depth (v0 :: vrest) σ1 σ2 hrel
        (fun k hk => by
          have h := hchk k hk
          cases tl with
          | closed => simp [checkVarianceSchema] at h; exact h.2
          | slush _ => simp [checkVarianceSchema] at h; exact h.1.2
          | rvar _ => simp [checkVarianceSchema] at h; exact h.1.2)
      dsimp only [substTyListMap] at hcov
      cases tl with
      | closed =>
        cases unord <;> cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, substAllSchema, Schema.withOrdered] at hcov ⊢
        · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
          exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
          exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
          exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov trivial
        · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
          exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov trivial
      | rvar r =>
        cases ord with
        | false =>
          cases unord <;> cases pol <;>
            simp only [Bool.false_eq_true, ↓reduceIte, substAllSchema, idRowSubst, List.append_nil, Schema.withOrdered] at hcov ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨rfl, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨rfl, rfl⟩
        | true =>
          simp [checkVarianceSchema] at hc0
      | slush u =>
        have hu := variance_subst u pol depth (v0 :: vrest) σ1 σ2 hrel
          (fun k hk => by have h := hchk k hk; simp [checkVarianceSchema] at h; exact h.2.2)
        cases ord with
        | false =>
          cases unord <;> cases pol <;>
            simp only [Bool.false_eq_true, ↓reduceIte, substTy, substAllSchema, Schema.withOrdered] at hcov hu ⊢
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk2]; exact hd) (hk2.trans hk1.symm) hcov ⟨hu, rfl⟩
          · rw [← substAllKeyFields_snd σ1 ColKey.kvar idRowSubst es, ← substAllKeyFields_snd σ2 ColKey.kvar idRowSubst es] at hcov
            exact subSchema_of_cov_same_keys (by rw [hk1]; exact hd) (hk1.trans hk2.symm) hcov ⟨hu, rfl⟩
        | true =>
          simp [checkVarianceSchema] at hc0

theorem variance_subst_keyFields :
    ∀ (es : List (ColKey × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceKeyFields pol vars[k] (depth + k) es = true) →
      (if pol then SubCovList (substTyListMap σ1 (es.map Prod.snd)) (substTyListMap σ2 (es.map Prod.snd))
       else SubCovList (substTyListMap σ2 (es.map Prod.snd)) (substTyListMap σ1 (es.map Prod.snd)))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (_, ft) :: rest, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ht := variance_subst ft pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceKeyFields] at h; exact h.1)
    have hrest := variance_subst_keyFields rest pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceKeyFields] at h; exact h.2)
    cases pol <;> simp [substTyListMap, substAllList, substTy] at ht hrest ⊢ <;> exact .cons ht hrest

theorem variance_subst_list :
    ∀ (l : List Ty) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceList pol vars[k] (depth + k) l = true) →
      (if pol then SubCovList (substTyListMap σ1 l) (substTyListMap σ2 l)
       else SubCovList (substTyListMap σ2 l) (substTyListMap σ1 l))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | x :: xs, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hx := variance_subst x pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.1)
    have hxs := variance_subst_list xs pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceList] at h; exact h.2)
    cases pol <;> simp [substTyListMap, substAllList, substTy] at hx hxs ⊢ <;> exact .cons hx hxs

theorem variance_subst_fields :
    ∀ (f : List (PString × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceFields pol vars[k] (depth + k) f = true) →
      (if pol then SubCovFields (substTyFields σ1 f) (substTyFields σ2 f)
       else SubCovFields (substTyFields σ2 f) (substTyFields σ1 f))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (_, ft) :: rest, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have ht := variance_subst ft pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.1)
    have hrest := variance_subst_fields rest pol depth vars σ1 σ2 hrel
      (fun k hk => by have h := hchk k hk; simp [checkVarianceFields] at h; exact h.2)
    cases pol <;> simp [substTyFields, substAllFields, substTy] at ht hrest ⊢ <;> exact .cons ht hrest

theorem variance_subst_vars :
    ∀ (v : List (Variance × Ty)) (pol : Bool) (depth : Nat) (vars : List Variance) (σ1 σ2 : Nat → Ty),
      VarEnvRel depth vars σ1 σ2 →
      (∀ k, ∀ hk : k < vars.length, checkVarianceDataArgs pol vars[k] (depth + k) v = true) →
      (if pol then SubDataArgs (substTyVarList σ1 v) (substTyVarList σ2 v)
       else SubDataArgs (substTyVarList σ2 v) (substTyVarList σ1 v))
  | [], pol, _, _, _, _, _, _ => by cases pol <;> exact .nil
  | (vr, vt) :: rest, pol, depth, vars, σ1, σ2, hrel, hchk => by
    have hrest := variance_subst_vars rest pol depth vars σ1 σ2 hrel
      (fun k hk => by
        have h := hchk k hk
        cases vr <;> simp [checkVarianceDataArgs] at h
        · exact h.2
        · exact h.2
        · exact h.2
        · exact h)
    cases vr with
    | cov =>
      have ht := variance_subst vt pol depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substTyVarList, substAllVarList, substTy] at ht hrest ⊢ <;> exact .cons_cov ht hrest
    | contra =>
      have ht := variance_subst vt (!pol) depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1)
      cases pol <;> simp [substTyVarList, substAllVarList, substTy] at ht hrest ⊢ <;> exact .cons_contra ht hrest
    | inv =>
      have ht1 := variance_subst vt true depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.1)
      have ht2 := variance_subst vt false depth vars σ1 σ2 hrel
        (fun k hk => by have h := hchk k hk; simp [checkVarianceDataArgs] at h; exact h.1.2)
      simp [substTy] at ht1 ht2
      cases pol <;> simp [substTyVarList, substAllVarList] at hrest ⊢
      · exact .cons_inv ht2 ht1 hrest
      · exact .cons_inv ht1 ht2 hrest
    | bivar =>
      cases pol <;> simp [substTyVarList, substAllVarList] at hrest ⊢ <;> exact .cons_bivar hrest
end

private theorem zip_dataArgSub_get :
    ∀ {vars : List Variance} {as1 as2 : List Ty},
      (hl1 : vars.length = as1.length) →
      (hl2 : vars.length = as2.length) →
      List.Forall₂ DataArgSub (vars.zip as1) (vars.zip as2) →
      ∀ k (hk : k < vars.length),
        DataArgSub (vars[k], as1[k]'(by omega))
                   (vars[k], as2[k]'(by omega))
  | [], [], [], _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _ :: _, _ :: _, _, _, .cons hd _, 0, _ => hd
  | _ :: vs, _ :: _, _ :: _, hl1, hl2, .cons _ hds, k + 1, hk =>
    zip_dataArgSub_get (vars := vs) (Nat.succ.inj hl1) (Nat.succ.inj hl2) hds k (Nat.lt_of_succ_lt_succ hk)

private theorem noSurfaceMeth_get_of_list :
    ∀ {ts : List Ty} {i : Nat} {u : Ty},
      noSurfaceMethList ts = true → ts[i]? = some u → noSurfaceMeth u = true
  | [], _, _, _, hg => by simp at hg
  | _ :: rest, 0, _, hnm, hg => by
    simp [noSurfaceMethList] at hnm
    cases hg; exact hnm.1
  | _ :: rest, i + 1, _, hnm, hg => by
    simp [noSurfaceMethList] at hnm
    exact noSurfaceMeth_get_of_list hnm.2 hg

theorem variance_substTyList_sub {vars : List Variance} {as1 as2 : List Ty} {ft : Ty}
    (hl1 : vars.length = as1.length)
    (hl2 : vars.length = as2.length)
    (hnm1 : noSurfaceMethList as1 = true)
    (hnm2 : noSurfaceMethList as2 = true)
    (hargs : List.Forall₂ DataArgSub (vars.zip as1) (vars.zip as2))
    (hchk : ∀ k (hk : k < vars.length), checkVariance true vars[k] k ft = true) :
    Sub (substTyList as1 ft) (substTyList as2 ft) := by
  unfold substTyList
  have hrel : VarEnvRel 0 vars
      (fun i => match as1[i]? with | some u => u | none => .tvar (i - as1.length))
      (fun i => match as2[i]? with | some u => u | none => .tvar (i - as2.length)) := by
    refine ⟨fun _ h => absurd h (Nat.not_lt_zero _), ?_, ?_, ?_⟩
    · intro k hk
      have hk1 : k < as1.length := hl1 ▸ hk
      have hk2 : k < as2.length := hl2 ▸ hk
      simp only [Nat.zero_add, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]
      exact zip_dataArgSub_get hl1 hl2 hargs k hk
    · intro i hi
      have hge1 : ¬ (i < as1.length) := by omega
      have hge2 : ¬ (i < as2.length) := by omega
      have hn1 : as1[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge1)
      have hn2 : as2[i]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge2)
      dsimp only
      rw [hn1, hn2, ← hl1, ← hl2]
    · intro i
      refine ⟨?_, ?_⟩
      · dsimp only
        cases hg1 : as1[i]? with
        | none => rfl
        | some u1 => exact noSurfaceMeth_get_of_list hnm1 hg1
      · dsimp only
        cases hg2 : as2[i]? with
        | none => rfl
        | some u2 => exact noSurfaceMeth_get_of_list hnm2 hg2
  have hchk' : ∀ k (hk : k < vars.length), checkVariance true vars[k] (0 + k) ft = true := by
    intro k hk; simpa using hchk k hk
  exact variance_subst ft true 0 vars _ _ hrel hchk'

def extractMethCandidates : Ty → List (Ty × Ty)
  | .meth s fn => [(s, fn)]
  | .refine _ _ _ u => extractMethCandidates u
  | .union a b => extractMethCandidates a ++ extractMethCandidates b
  | _ => []

def extractMuBodies : Ty → List Ty
  | .mu b => [b]
  | .refine _ _ _ u => extractMuBodies u
  | .union a b => extractMuBodies a ++ extractMuBodies b
  | _ => []

theorem sepTy_extractMethCandidates {ΓK ΓR : List (List ColKey)} :
    ∀ {t selfTy fnTy : Ty},
      SepTy ΓK ΓR t = true → (selfTy, fnTy) ∈ extractMethCandidates t →
      SepTy ΓK ΓR selfTy = true ∧ SepTy ΓK ΓR fnTy = true ∧ isCallableMethFnTy fnTy = true
  | .meth _ _, _, _, hsep, hm => by
    simp [extractMethCandidates] at hm
    rcases hm with ⟨rfl, rfl⟩
    simp [SepTy] at hsep
    exact ⟨hsep.1.1, hsep.1.2, hsep.2⟩
  | .refine _ _ _ u, _, _, hsep, hm => by
    simp [SepTy] at hsep
    simp [extractMethCandidates] at hm
    exact sepTy_extractMethCandidates hsep.2 hm
  | .union a b, _, _, hsep, hm => by
    simp [SepTy] at hsep
    simp [extractMethCandidates] at hm
    rcases hm with hma | hmb
    · exact sepTy_extractMethCandidates hsep.1 hma
    · exact sepTy_extractMethCandidates hsep.2 hmb
  | .num, _, _, _, hm | .str, _, _, _, hm | .singStr _, _, _, _, hm
  | .bool, _, _, _, hm | .nothing, _, _, _, hm | .top, _, _, _, hm
  | .bot, _, _, _, hm | .tvar _, _, _, _, hm | .arrow _ _, _, _, _, hm
  | .forall_ _, _, _, _, hm | .forallKey _ _, _, _, _, hm | .forallRow _ _, _, _, _, hm
  | .mu _, _, _, _, hm | .tuple _, _, _, _, hm | .record _, _, _, _, hm
  | .openRec _, _, _, _, hm | .table _, _, _, _, hm | .row _, _, _, _, hm
  | .ref _, _, _, _, hm | .rawArray _, _, _, _, hm
  | .data _ _, _, _, _, hm => by simp [extractMethCandidates] at hm

theorem sepTy_extractMuBodies {ΓK ΓR : List (List ColKey)} :
    ∀ {t muBody : Ty},
      SepTy ΓK ΓR t = true → muBody ∈ extractMuBodies t → SepTy ΓK ΓR (.mu muBody) = true
  | .mu _, _, hsep, hm => by
    simp [extractMuBodies] at hm
    subst hm
    exact hsep
  | .refine _ _ _ u, _, hsep, hm => by
    simp [SepTy] at hsep
    simp [extractMuBodies] at hm
    exact sepTy_extractMuBodies hsep.2 hm
  | .union a b, _, hsep, hm => by
    simp [SepTy] at hsep
    simp [extractMuBodies] at hm
    rcases hm with hma | hmb
    · exact sepTy_extractMuBodies hsep.1 hma
    · exact sepTy_extractMuBodies hsep.2 hmb
  | .num, _, _, hm | .str, _, _, hm | .singStr _, _, _, hm
  | .bool, _, _, hm | .nothing, _, _, hm | .top, _, _, hm
  | .bot, _, _, hm | .tvar _, _, _, hm | .arrow _ _, _, _, hm
  | .meth _ _, _, _, hm | .forall_ _, _, _, hm | .forallKey _ _, _, _, hm
  | .forallRow _ _, _, _, hm | .tuple _, _, _, hm | .record _, _, _, hm
  | .openRec _, _, _, hm | .table _, _, _, hm | .row _, _, _, hm
  | .ref _, _, _, hm | .rawArray _, _, _, hm
  | .data _ _, _, _, hm => by simp [extractMuBodies] at hm

def scCov (sc : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => sc a b && scCov sc as_ bs
  | _, _ => false

def scContra (sc : Ty → Ty → Bool) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => sc b a && scContra sc as_ bs
  | _, _ => false

def scData (sc : Ty → Ty → Bool) : List (Variance × Ty) → List (Variance × Ty) → Bool
  | [], [] => true
  | (.cov, t1) :: as1, (.cov, t2) :: as2 => sc t1 t2 && scData sc as1 as2
  | (.contra, t1) :: as1, (.contra, t2) :: as2 => sc t2 t1 && scData sc as1 as2
  | (.inv, t1) :: as1, (.inv, t2) :: as2 => sc t1 t2 && sc t2 t1 && scData sc as1 as2
  | (.bivar, _) :: as1, (.bivar, _) :: as2 => scData sc as1 as2
  | _, _ => false

def scMuSelf (sc : Ty → Ty → Bool) (recTy selfTy : Ty) : List Ty → Bool
  | [] => false
  | muBody :: rest =>
    (sc (.mu muBody) selfTy && sc recTy (substTy0 (.mu muBody) muBody)) ||
    scMuSelf sc recTy selfTy rest

def scMethEraseObj (sc : Ty → Ty → Bool) (esFull : List (ColKey × Ty)) (t1 t2 : Ty) :
    List (Ty × Ty) → Bool
  | [] => false
  | (selfTy, fnTy) :: rest =>
    let objTy := Ty.openRec (.mk esFull .closed false)
    (sc t1 (.meth selfTy fnTy) &&
     sc fnTy t2 &&
     (sc objTy selfTy || scMuSelf sc objTy selfTy (extractMuBodies selfTy))) ||
    scMethEraseObj sc esFull t1 t2 rest

def scRecFields (sc : Ty → Ty → Bool) (fs1 : List (PString × Ty)) : List (PString × Ty) → Bool
  | [] => true
  | (k, t2) :: rest =>
    (match lookupField fs1 k with
     | none => false
     | some t1 => sc t1 t2) &&
    scRecFields sc fs1 rest

def scLitKeyObj (sc : Ty → Ty → Bool) (fs1 : List (PString × Ty)) (esFull : List (ColKey × Ty)) :
    List (ColKey × Ty) → Bool
  | [] => true
  | (.lit str2, t2) :: rest =>
    (match lookupField fs1 str2 with
     | none => false
     | some t1 => sc t1 t2 || scMethEraseObj sc esFull t1 t2 (extractMethCandidates t1)) &&
    scLitKeyObj sc fs1 esFull rest
  | (.kvar _, _) :: _ => false

def scOpenToRec (sc : Ty → Ty → Bool) (es1 : List (ColKey × Ty)) : List (PString × Ty) → Bool
  | [] => true
  | (k, t2) :: rest =>
    (match lookupColKey es1 (.lit k) with
     | some t1 => sc t1 t2
     | none => false) &&
    scOpenToRec sc es1 rest

def scKeyLookup (sc : Ty → Ty → Bool) (es1 : List (ColKey × Ty)) : List (ColKey × Ty) → Bool
  | [] => true
  | (k2, t2) :: rest =>
    (match lookupColKey es1 k2 with
     | some t1 => sc t1 t2
     | none => false) &&
    scKeyLookup sc es1 rest

def scKeyLookupInv (sc : Ty → Ty → Bool) (es1 : List (ColKey × Ty)) : List (ColKey × Ty) → Bool
  | [] => true
  | (k2, t2) :: rest =>
    (match lookupColKey es1 k2 with
     | some t1 => sc t1 t2 && sc t2 t1
     | none => false) &&
    scKeyLookupInv sc es1 rest

def scOpenSame (sc : Ty → Ty → Bool) : Schema → Schema → Bool
  | .mk es1 .closed _, .mk es2 .closed _ =>
    scKeyLookupInv sc es1 es2 && es1.all (fun (k1, _) => (lookupColKey es2 k1).isSome)
  | .mk es1 (.rvar r1) _, .mk es2 (.rvar r2) _ =>
    scKeyLookupInv sc es1 es2 && (r1 == r2) && es1.all (fun (k1, _) => (lookupColKey es2 k1).isSome)
  | _, _ => false

def addLitIfFresh (k : PString) (t : Ty) (acc : List (ColKey × Ty)) : List (ColKey × Ty) :=
  if (lookupColKey acc (.lit k)).isNone && noSurfaceMeth t then
    (.lit k, t) :: acc
  else
    acc

def buildObjDataAndAllMeths : List (PString × Ty) → List (ColKey × Ty) → List (ColKey × Ty)
  | [], acc => acc
  | (k, .meth _ fnTy) :: rest, acc =>
    buildObjDataAndAllMeths rest (addLitIfFresh k fnTy acc)
  | (k, t1) :: rest, acc =>
    buildObjDataAndAllMeths rest (addLitIfFresh k t1 acc)

def buildObjWitnessStep (sc : Ty → Ty → Bool) (candTy : Ty) (k : PString) (t1 : Ty)
    (acc : List (ColKey × Ty)) : List (ColKey × Ty) :=
  match t1 with
  | .meth selfTy fnTy =>
    let ok := sc candTy selfTy || scMuSelf sc candTy selfTy (extractMuBodies selfTy)
    if ok then addLitIfFresh k fnTy acc else acc
  | _ => addLitIfFresh k t1 acc

def buildObjWitnessAux (sc : Ty → Ty → Bool) (candTy : Ty) :
    List (PString × Ty) → List (ColKey × Ty) → List (ColKey × Ty)
  | [], acc => acc
  | (k, t1) :: rest, acc =>
    buildObjWitnessAux sc candTy rest (buildObjWitnessStep sc candTy k t1 acc)

def buildObjWitness (sc : Ty → Ty → Bool) (fs1 : List (PString × Ty)) (es2 : List (ColKey × Ty)) :
    List (ColKey × Ty) :=
  let cand := buildObjDataAndAllMeths fs1 es2
  buildObjWitnessAux sc (.openRec (.mk cand .closed false)) fs1 es2

def scSlushDropped (sc : Ty → Ty → Bool) (es1 es2 : List (ColKey × Ty)) (u2 : Ty) :
    List (ColKey × Ty) → Bool
  | [] => true
  | (k1, _) :: rest =>
    (match lookupColKey es2 k1 with
     | some _ => true
     | none =>
       match lookupColKey es1 k1 with
       | some t1 => sc t1 u2
       | none => false) &&
    scSlushDropped sc es1 es2 u2 rest

def scTailSlush (sc : Ty → Ty → Bool) : RowTail → Ty → Bool
  | .closed, _ => true
  | .slush u1, u2 => sc u1 u2
  | .rvar _, u2 => sc .top u2

def scSchema (sc : Ty → Ty → Bool) : Schema → Schema → Bool
  | .mk es1 .closed true, .mk es2 .closed true =>
    (es1.map Prod.fst == es2.map Prod.fst) && scCov sc (es1.map Prod.snd) (es2.map Prod.snd)
  | .mk _ _ _, .mk _ _ true => false
  | .mk es1 .closed _, .mk es2 .closed false =>
    scKeyLookup sc es1 es2 && es1.all (fun (k1, _) => (lookupColKey es2 k1).isSome)
  | .mk es1 (.rvar r1) _, .mk es2 (.rvar r2) false =>
    scKeyLookup sc es1 es2 && (r1 == r2) && es1.all (fun (k1, _) => (lookupColKey es2 k1).isSome)
  | .mk es1 tl1 _, .mk es2 (.slush u2) false =>
    scKeyLookup sc es1 es2 && scSlushDropped sc es1 es2 u2 es1 && scTailSlush sc tl1 u2
  | .mk _ _ _, .mk _ _ false => false

def extractLitFields? : List (ColKey × Ty) → Option (List (PString × Ty))
  | [] => some []
  | (.lit k, t) :: rest =>
    match extractLitFields? rest with
    | some fs => some ((k, t) :: fs)
    | none => none
  | (.kvar _, _) :: _ => none

def scStruct (strict : Bool) (sc : Ty → Ty → Bool) : Ty → Ty → Bool
  | .singStr _, .str => true
  | .arrow ps1 r1, .arrow ps2 r2 => scContra sc ps1 ps2 && sc r1 r2
  | .meth s1 fn1, .meth s2 fn2 => sc s2 s1 && sc fn1 fn2
  | .forall_ b1, .forall_ b2 => sc b1 b2
  | .forallKey av1 b1, .forallKey av2 b2 => (av1 == av2) && sc b1 b2
  | .forallRow av1 b1, .forallRow av2 b2 => (av1 == av2) && sc b1 b2
  | .tuple ts1, .tuple ts2 => scCov sc ts1 ts2
  | .ref t1, .ref t2 => sc t1 t2 && sc t2 t1
  | .rawArray t1, .rawArray t2 => sc t1 t2 && sc t2 t1
  | .data id1 as1, .data id2 as2 => (id1 == id2) && scData sc as1 as2
  | .refine id1 as1 va1 u1, .refine id2 as2 va2 u2 =>
    (id1 == id2) && (!strict || (va1 == va2)) && scData sc as1 as2 && sc u1 u2
  | .record fs1, .record fs2 => scRecFields sc fs1 fs2
  | .table s1, .table s2 => scSchema sc s1 s2
  | .row s1, .row s2 => scSchema sc (s1.withOrdered false) (s2.withOrdered false)
  | .openRec s1, .openRec s2 =>
    !isSlushTail s1.tail && !isSlushTail s2.tail &&
    noSurfaceMethKeyFields s1.entries && noSurfaceMethKeyFields s2.entries &&
    (scOpenSame sc s1 s2 ||
      match s2.tail with
      | .closed =>
        scKeyLookupInv sc s1.entries s2.entries ||
        (allNonMethKeyFields s2.entries && scKeyLookup sc s1.entries s2.entries)
      | _ => false)
  | .record fs1, .openRec (.mk es2 .closed _) =>
    noSurfaceMethKeyFields es2 &&
    (extractLitFields? es2).isSome &&
    let esFull := buildObjWitness sc fs1 es2
    scLitKeyObj sc fs1 esFull esFull && scKeyLookupInv sc esFull es2
  | .openRec s1, .record fs2 =>
    noSurfaceMethKeyFields s1.entries && allNonMethFields fs2 && scOpenToRec sc s1.entries fs2
  | _, _ => false

def subCheckGen (strict : Bool) : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | fuel + 1, t, u =>
    let sc := subCheckGen strict fuel
    match t with
    | .bot => true
    | .union t1 t2 => sc t1 u && sc t2 u
    | _ =>
      if tyEq t u then true
      else
        let direct :=
          match u with
          | .top => noSurfaceMeth t
          | .union u1 u2 => sc t u1 || sc t u2
          | _ => scStruct strict sc t u
        direct ||
          match t with
          | .refine _ _ _ u1 => sc u1 u
          | _ => false

abbrev subCheck : Nat → Ty → Ty → Bool := subCheckGen false

abbrev strictSubCheck : Nat → Ty → Ty → Bool := subCheckGen true

def validSelfCheckGen (strict : Bool) (fuel : Nat) (recTy selfTy : Ty) : Bool :=
  let sc := subCheckGen strict fuel
  sc recTy selfTy || scMuSelf sc recTy selfTy (extractMuBodies selfTy)

abbrev validSelfCheck : Nat → Ty → Ty → Bool := validSelfCheckGen false

abbrev strictValidSelfCheck : Nat → Ty → Ty → Bool := validSelfCheckGen true

def subCheckFuel : Nat := 512

private theorem noSurfaceMethKeyFields_addLitIfFresh (k : PString) (t : Ty) {acc : List (ColKey × Ty)}
    (hacc : noSurfaceMethKeyFields acc = true) :
    noSurfaceMethKeyFields (addLitIfFresh k t acc) = true := by
  unfold addLitIfFresh
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp [noSurfaceMethKeyFields, hc.2, hacc]
  · exact hacc

private theorem noSurfaceMethKeyFields_buildObjWitnessStep (sc : Ty → Ty → Bool) (candTy : Ty)
    (k : PString) (t1 : Ty) {acc : List (ColKey × Ty)}
    (hacc : noSurfaceMethKeyFields acc = true) :
    noSurfaceMethKeyFields (buildObjWitnessStep sc candTy k t1 acc) = true := by
  cases t1 <;> simp only [buildObjWitnessStep]
  all_goals try exact noSurfaceMethKeyFields_addLitIfFresh k _ hacc
  split
  · exact noSurfaceMethKeyFields_addLitIfFresh k _ hacc
  · exact hacc

private theorem noSurfaceMethKeyFields_buildObjWitnessAux (sc : Ty → Ty → Bool) (candTy : Ty) :
    ∀ (fs1 : List (PString × Ty)) {acc : List (ColKey × Ty)},
      noSurfaceMethKeyFields acc = true →
      noSurfaceMethKeyFields (buildObjWitnessAux sc candTy fs1 acc) = true
  | [], _, hacc => hacc
  | (k, t1) :: rest, _, hacc =>
    noSurfaceMethKeyFields_buildObjWitnessAux sc candTy rest
      (noSurfaceMethKeyFields_buildObjWitnessStep sc candTy k t1 hacc)

private theorem keyApart_lit_of_lookupNone (ΓK : List (List ColKey)) (k : PString) :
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
      simp [KeyApart, hne, keyApart_lit_of_lookupNone ΓK k hex' hnone]

private theorem sepLitClosed_addLitIfFresh {ΓK ΓR : List (List ColKey)}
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
    have hap := keyApart_lit_of_lookupNone ΓK k hex hc.1
    refine ⟨hex', ?_⟩
    simp only [SepSchema, SepRowTail, List.map_cons, pairwiseKeyApart, noSurfaceMethKeyFields,
      SepKeyFields, Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hap, hsep.1.1.1.1⟩, ⟨hc.2, hsep.1.1.1.2⟩⟩, ⟨ht, hsep.1.1.2⟩⟩, trivial⟩, trivial⟩
  · exact ⟨hex, hsep⟩

private theorem sepLitClosed_buildObjWitnessStep {ΓK ΓR : List (List ColKey)}
    (sc : Ty → Ty → Bool) (candTy : Ty) (k : PString) {t1 : Ty} {acc : List (ColKey × Ty)}
    (ht1 : SepTy ΓK ΓR t1 = true)
    (hex : (extractLitFields? acc).isSome = true)
    (hsep : SepSchema ΓK ΓR (.mk acc .closed false) = true) :
    (extractLitFields? (buildObjWitnessStep sc candTy k t1 acc)).isSome = true ∧
    SepSchema ΓK ΓR (.mk (buildObjWitnessStep sc candTy k t1 acc) .closed false) = true := by
  cases t1 with
  | meth selfTy fnTy =>
    dsimp only [buildObjWitnessStep]
    split
    · simp only [SepTy, Bool.and_eq_true] at ht1
      exact sepLitClosed_addLitIfFresh k ht1.1.2 hex hsep
    · exact ⟨hex, hsep⟩
  | _ => exact sepLitClosed_addLitIfFresh k ht1 hex hsep

private theorem sepLitClosed_buildObjWitnessAux {ΓK ΓR : List (List ColKey)}
    (sc : Ty → Ty → Bool) (candTy : Ty) :
    ∀ (fs1 : List (PString × Ty)) {acc : List (ColKey × Ty)},
      SepTyFields ΓK ΓR fs1 = true →
      (extractLitFields? acc).isSome = true →
      SepSchema ΓK ΓR (.mk acc .closed false) = true →
      (extractLitFields? (buildObjWitnessAux sc candTy fs1 acc)).isSome = true ∧
      SepSchema ΓK ΓR (.mk (buildObjWitnessAux sc candTy fs1 acc) .closed false) = true
  | [], _, _, hex, hsep => ⟨hex, hsep⟩
  | (k, t1) :: rest, _, hfs1, hex, hsep => by
    simp only [SepTyFields, Bool.and_eq_true] at hfs1
    obtain ⟨hex1, hsep1⟩ := sepLitClosed_buildObjWitnessStep sc candTy k hfs1.1 hex hsep
    exact sepLitClosed_buildObjWitnessAux sc candTy rest hfs1.2 hex1 hsep1

private theorem scCov_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {xs ys}, SepTyList ΓK ΓR xs = true → SepTyList ΓK ΓR ys = true → scCov sc xs ys = true →
      SepCovList ΓK ΓR xs ys
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, _, h => by simp [scCov] at h
  | [], _ :: _, _, _, h => by simp [scCov] at h
  | a :: as_, b :: bs, hx, hy, h => by
    simp [SepTyList] at hx hy
    simp [scCov] at h
    exact .cons (hsc a b hx.1 hy.1 h.1) (scCov_sepSub hsc hx.2 hy.2 h.2)

private theorem scContra_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {xs ys}, SepTyList ΓK ΓR xs = true → SepTyList ΓK ΓR ys = true → scContra sc xs ys = true →
      SepContraList ΓK ΓR xs ys
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, _, h => by simp [scContra] at h
  | [], _ :: _, _, _, h => by simp [scContra] at h
  | a :: as_, b :: bs, hx, hy, h => by
    simp [SepTyList] at hx hy
    simp [scContra] at h
    exact .cons (hsc b a hy.1 hx.1 h.1) (scContra_sepSub hsc hx.2 hy.2 h.2)

private theorem scData_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {xs ys}, SepTyVars ΓK ΓR xs = true → SepTyVars ΓK ΓR ys = true → scData sc xs ys = true →
      SepDataArgs ΓK ΓR xs ys
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, _, h => by simp [scData] at h
  | [], _ :: _, _, _, h => by simp [scData] at h
  | (v1, t1) :: as1, (v2, t2) :: as2, hx, hy, h => by
    simp [SepTyVars] at hx hy
    cases v1 <;> cases v2 <;> simp [scData] at h
    · exact .cons_cov (hsc t1 t2 hx.1 hy.1 h.1) (scData_sepSub hsc hx.2 hy.2 h.2)
    · exact .cons_contra (hsc t2 t1 hy.1 hx.1 h.1) (scData_sepSub hsc hx.2 hy.2 h.2)
    · exact .cons_inv (hsc t1 t2 hx.1 hy.1 h.1.1) (hsc t2 t1 hy.1 hx.1 h.1.2) (scData_sepSub hsc hx.2 hy.2 h.2)
    · exact .cons_bivar hx.1 hy.1 (scData_sepSub hsc hx.2 hy.2 h)

private theorem scMuSelf_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {recTy selfTy : Ty}
    (hwf : WfKeyCtx ΓK = true)
    (hrec : SepTy ΓK ΓR recTy = true)
    (hself : SepTy ΓK ΓR selfTy = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {mus}, (∀ mb ∈ mus, SepTy ΓK ΓR (.mu mb) = true) → scMuSelf sc recTy selfTy mus = true →
      ∃ muBody, SepSub ΓK ΓR (.mu muBody) selfTy ∧ SepSub ΓK ΓR recTy (substTy0 (.mu muBody) muBody)
  | [], _, h => by simp [scMuSelf] at h
  | muBody :: rest, hmb_all, h => by
    simp [scMuSelf] at h
    rcases h with ⟨h1, h2⟩ | hrest
    · have hmu_sep : SepTy ΓK ΓR (.mu muBody) = true := hmb_all muBody List.mem_cons_self
      have hunf_sep : SepTy ΓK ΓR (substTy0 (.mu muBody) muBody) = true :=
        sepTy_substTy0 hwf hmu_sep rfl hmu_sep
      exact ⟨muBody, hsc _ _ hmu_sep hself h1, hsc _ _ hrec hunf_sep h2⟩
    · exact scMuSelf_sepSub hwf hrec hself hsc (fun mb hm => hmb_all mb (List.mem_cons_of_mem _ hm)) hrest

private theorem scMethEraseObj_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)} {str2 : PString} {t1 t2 : Ty} {rest : List (ColKey × Ty)}
    (hwf : WfKeyCtx ΓK = true)
    (hesFull : SepSchema ΓK ΓR (.mk esFull .closed false) = true)
    (ht1 : SepTy ΓK ΓR t1 = true)
    (ht2 : SepTy ΓK ΓR t2 = true)
    (hlk : lookupField fs1 str2 = some t1)
    (hrest : SepLitKeyObj ΓK ΓR fs1 esFull rest)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {cands},
      (∀ c ∈ cands, SepTy ΓK ΓR c.1 = true ∧ SepTy ΓK ΓR c.2 = true ∧ isCallableMethFnTy c.2 = true) →
      scMethEraseObj sc esFull t1 t2 cands = true → SepLitKeyObj ΓK ΓR fs1 esFull ((.lit str2, t2) :: rest)
  | [], _, h => by simp [scMethEraseObj] at h
  | (selfTy, fnTy) :: cs, hcands, h => by
    simp [scMethEraseObj] at h
    rcases h with ⟨⟨hm, harr⟩, hself | hmu⟩ | hcs
    · obtain ⟨hs_sep, hfn_sep, hfn_call⟩ := hcands (selfTy, fnTy) List.mem_cons_self
      have hobj_sep : SepTy ΓK ΓR (.openRec (.mk esFull .closed false)) = true := hesFull
      have hm_sep : SepTy ΓK ΓR (.meth selfTy fnTy) = true := by simp [SepTy, hs_sep, hfn_sep, hfn_call]
      exact .cons_erase_direct hlk (hsc _ _ ht1 hm_sep hm) (hsc _ _ hobj_sep hs_sep hself) (hsc _ _ hfn_sep ht2 harr) hrest
    · obtain ⟨hs_sep, hfn_sep, hfn_call⟩ := hcands (selfTy, fnTy) List.mem_cons_self
      have hobj_sep : SepTy ΓK ΓR (.openRec (.mk esFull .closed false)) = true := hesFull
      have hm_sep : SepTy ΓK ΓR (.meth selfTy fnTy) = true := by simp [SepTy, hs_sep, hfn_sep, hfn_call]
      obtain ⟨muBody, h1, h2⟩ := scMuSelf_sepSub hwf hobj_sep hs_sep hsc
        (fun _ hmb => sepTy_extractMuBodies hs_sep hmb) hmu
      exact .cons_erase_mu hlk (hsc _ _ ht1 hm_sep hm) h1 h2 (hsc _ _ hfn_sep ht2 harr) hrest
    · exact scMethEraseObj_sepSub hwf hesFull ht1 ht2 hlk hrest hsc
        (fun c hc => hcands c (List.mem_cons_of_mem _ hc)) hcs

private theorem scRecFields_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {fs1 : List (PString × Ty)}
    (hfs1 : SepTyFields ΓK ΓR fs1 = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {fs2}, SepTyFields ΓK ΓR fs2 = true → scRecFields sc fs1 fs2 = true → SepRecFields ΓK ΓR fs1 fs2
  | [], _, _ => .nil
  | (k, t2) :: rest, hfs2, h => by
    simp [SepTyFields] at hfs2
    simp [scRecFields] at h
    have hrest := scRecFields_sepSub hfs1 hsc hfs2.2 h.2
    cases hlk : lookupField fs1 k with
    | none => simp [hlk] at h
    | some t1 =>
      have ht1 := sepTy_of_lookupField hfs1 hlk
      simp [hlk] at h
      exact .cons_keep hlk (hsc _ _ ht1 hfs2.1 h.1) hrest

private theorem scLitKeyObj_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)}
    (hwf : WfKeyCtx ΓK = true)
    (hfs1 : SepTyFields ΓK ΓR fs1 = true)
    (hesFull : SepSchema ΓK ΓR (.mk esFull .closed false) = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {rem}, SepKeyFields ΓK ΓR rem = true → scLitKeyObj sc fs1 esFull rem = true →
      SepLitKeyObj ΓK ΓR fs1 esFull rem
  | [], _, _ => .nil
  | (.kvar _, _) :: _, _, h => by simp [scLitKeyObj] at h
  | (.lit str2, t2) :: rest, hrem, h => by
    simp [SepKeyFields] at hrem
    simp [scLitKeyObj] at h
    have hrest := scLitKeyObj_sepSub hwf hfs1 hesFull hsc hrem.2 h.2
    cases hlk : lookupField fs1 str2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      have ht1 := sepTy_of_lookupField hfs1 hlk
      rcases h.1 with hkeep | herase
      · exact .cons_keep hlk (hsc _ _ ht1 hrem.1 hkeep) hrest
      · exact scMethEraseObj_sepSub hwf hesFull ht1 hrem.1 hlk hrest hsc
          (fun ⟨_, _⟩ hm => sepTy_extractMethCandidates ht1 hm) herase

private theorem scOpenToRec_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {es1 : List (ColKey × Ty)}
    (hes1 : SepKeyFields ΓK ΓR es1 = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {fs2}, SepTyFields ΓK ΓR fs2 = true → scOpenToRec sc es1 fs2 = true →
      SepOpenToRec ΓK ΓR es1 fs2
  | [], _, _ => .nil
  | (k, t2) :: rest, hfs2, h => by
    simp [SepTyFields] at hfs2
    simp [scOpenToRec] at h
    cases hlk : lookupColKey es1 (.lit k) with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      have ht1 := sepTy_of_lookupColKey hes1 hlk
      exact .cons hlk (hsc _ _ ht1 hfs2.1 h.1) (scOpenToRec_sepSub hes1 hsc hfs2.2 h.2)

private theorem scKeyLookup_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {es1 : List (ColKey × Ty)}
    (hes1 : SepKeyFields ΓK ΓR es1 = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {es2}, SepKeyFields ΓK ΓR es2 = true → scKeyLookup sc es1 es2 = true →
      SepKeyLookup ΓK ΓR es1 es2
  | [], _, _ => .nil
  | (k2, t2) :: rest, hes2, h => by
    simp [SepKeyFields] at hes2
    simp [scKeyLookup] at h
    cases hlk : lookupColKey es1 k2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      have ht1 := sepTy_of_lookupColKey hes1 hlk
      exact .cons hlk (hsc _ _ ht1 hes2.1 h.1) (scKeyLookup_sepSub hes1 hsc hes2.2 h.2)

private theorem scKeyLookupInv_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {es1 : List (ColKey × Ty)}
    (hes1 : SepKeyFields ΓK ΓR es1 = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {es2}, SepKeyFields ΓK ΓR es2 = true → scKeyLookupInv sc es1 es2 = true →
      SepKeyLookupInv ΓK ΓR es1 es2
  | [], _, _ => .nil
  | (k2, t2) :: rest, hes2, h => by
    simp [SepKeyFields] at hes2
    simp [scKeyLookupInv] at h
    cases hlk : lookupColKey es1 k2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      have ht1 := sepTy_of_lookupColKey hes1 hlk
      exact .cons hlk (hsc _ _ ht1 hes2.1 h.1.1) (hsc _ _ hes2.1 ht1 h.1.2)
        (scKeyLookupInv_sepSub hes1 hsc hes2.2 h.2)

private theorem scSlushDropped_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hes1 : SepKeyFields ΓK ΓR es1 = true)
    (hu2 : SepTy ΓK ΓR u2 = true)
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b) :
    ∀ {rem}, scSlushDropped sc es1 es2 u2 rem = true → SepSlushDropped ΓK ΓR es1 es2 u2 rem
  | [], _ => .nil
  | (k1, t0) :: rest, h => by
    simp [scSlushDropped] at h
    have hrest := scSlushDropped_sepSub hes1 hu2 hsc h.2
    cases hlk2 : lookupColKey es2 k1 with
    | some _ => exact .cons_present (by simp [hlk2]) hrest
    | none =>
      simp [hlk2] at h
      cases hlk1 : lookupColKey es1 k1 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        have ht1 := sepTy_of_lookupColKey hes1 hlk1
        exact .cons_dropped hlk2 hlk1 (hsc _ _ ht1 hu2 h.1) hrest

private theorem sepTyList_of_sepKeyFields {ΓK ΓR : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)}, SepKeyFields ΓK ΓR es = true → SepTyList ΓK ΓR (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, t) :: rest, h => by
    simp [SepKeyFields] at h
    simp [SepTyList, h.1, sepTyList_of_sepKeyFields h.2]

private theorem scSchema_sepSub {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b)
    {s1 s2 : Schema}
    (hs1 : SepSchema ΓK ΓR s1 = true)
    (hs2 : SepSchema ΓK ΓR s2 = true)
    (h : scSchema sc s1 s2 = true) :
    SepSchemaSub ΓK ΓR s1 s2 := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    cases s2 with
    | mk es2 tl2 ord2 =>
      have hkf1 : SepKeyFields ΓK ΓR es1 = true := by simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.2
      have hkf2 : SepKeyFields ΓK ΓR es2 = true := by simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.2
      cases ord2 with
      | true =>
        cases tl1 <;> cases tl2 <;> cases ord1 <;> simp [scSchema] at h
        exact .ordered hs1 hs2 h.1
          (scCov_sepSub hsc (sepTyList_of_sepKeyFields hkf1) (sepTyList_of_sepKeyFields hkf2) h.2)
      | false =>
        cases tl2 with
        | closed =>
          cases tl1 <;> simp [scSchema] at h
          exact .unordered_closed hs1 hs2 (fun p hp => h.2 p.1 p.2 hp) (scKeyLookup_sepSub hkf1 hsc hkf2 h.1)
        | rvar r2 =>
          cases tl1 <;> simp [scSchema] at h
          obtain ⟨⟨hkl, rfl⟩, hpres⟩ := h
          exact .unordered_rvar hs1 hs2 (fun p hp => hpres p.1 p.2 hp) (scKeyLookup_sepSub hkf1 hsc hkf2 hkl)
        | slush u2 =>
          simp only [scSchema, Bool.and_eq_true] at h
          obtain ⟨⟨hkl, hd⟩, htl⟩ := h
          have hu2 : SepTy ΓK ΓR u2 = true := by
            have h2 := hs2
            simp only [SepSchema, Bool.and_eq_true] at h2
            simp only [SepRowTail, Bool.and_eq_true] at h2
            exact h2.1.2.1
          have htl_sub : SepTailSlush ΓK ΓR tl1 u2 := by
            cases tl1 with
            | closed => exact .closed
            | slush u1 =>
              have hu1 : SepTy ΓK ΓR u1 = true := by
                have h1 := hs1
                simp only [SepSchema, Bool.and_eq_true] at h1
                simp only [SepRowTail, Bool.and_eq_true] at h1
                exact h1.1.2.1
              exact .slush (hsc _ _ hu1 hu2 htl)
            | rvar _ =>
              exact .rvar (hsc _ _ rfl hu2 htl)
          exact .unordered_slush hs1 hs2
            (scKeyLookup_sepSub hkf1 hsc hkf2 hkl)
            (scSlushDropped_sepSub hkf1 hu2 hsc hd)
            htl_sub

private theorem scStruct_sepSub {strict : Bool} {ΓK ΓR : List (List ColKey)} {sc : Ty → Ty → Bool}
    (hwf : WfKeyCtx ΓK = true)
    (hscAll : ∀ {ΓK' ΓR'} a b, WfKeyCtx ΓK' = true → SepTy ΓK' ΓR' a = true → SepTy ΓK' ΓR' b = true →
      sc a b = true → SepSub ΓK' ΓR' a b)
    {t u : Ty} (ht : SepTy ΓK ΓR t = true) (hu : SepTy ΓK ΓR u = true) (h : scStruct strict sc t u = true) :
    SepSub ΓK ΓR t u := by
  have ih0 : ∀ a b, SepTy ΓK ΓR a = true → SepTy ΓK ΓR b = true → sc a b = true → SepSub ΓK ΓR a b :=
    fun a b ha hb hs => hscAll a b hwf ha hb hs
  unfold scStruct at h
  split at h
  · exact .sep_sing_str
  · simp [SepTy] at ht hu; simp at h
    exact .sep_arrow (scContra_sepSub ih0 ht.1 hu.1 h.1) (ih0 _ _ ht.2 hu.2 h.2)
  · simp [SepTy] at ht hu; simp at h
    exact .sep_meth ht.2 hu.2 (ih0 _ _ hu.1.1 ht.1.1 h.1) (ih0 _ _ ht.1.2 hu.1.2 h.2)
  · simp [SepTy] at ht hu
    exact .sep_forall (hscAll _ _ hwf ht hu h)
  · simp at h; obtain ⟨rfl, hb⟩ := h; simp [SepTy] at ht hu
    exact .sep_forallKey (hscAll _ _ (wfKeyCtx_enterKey _ hwf) ht hu hb)
  · simp at h; obtain ⟨rfl, hb⟩ := h; simp [SepTy] at ht hu
    exact .sep_forallRow (hscAll _ _ hwf ht hu hb)
  · simp [SepTy] at ht hu
    exact .sep_tuple (scCov_sepSub ih0 ht hu h)
  · simp [SepTy] at ht hu; simp at h
    exact .sep_ref (ih0 _ _ ht hu h.1) (ih0 _ _ hu ht h.2)
  · simp [SepTy] at ht hu; simp at h
    exact .sep_rawArray (ih0 _ _ ht hu h.1) (ih0 _ _ hu ht h.2)
  · simp [SepTy] at ht hu; simp at h; obtain ⟨rfl, has⟩ := h
    exact .sep_data (scData_sepSub ih0 ht hu has)
  · simp [SepTy] at ht hu; simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hid, _⟩, has⟩, hu12⟩ := h
    have hid' : _ = _ := LawfulBEq.eq_of_beq hid
    subst hid'
    exact .sep_refine_same (scData_sepSub ih0 ht.1 hu.1 has) (ih0 _ _ ht.2 hu.2 hu12)
  · simp [SepTy] at ht hu
    exact .sep_record ht (scRecFields_sepSub ht ih0 hu h)
  · simp [SepTy] at ht hu
    exact .sep_table (scSchema_sepSub ih0 ht hu h)
  · simp [SepTy] at ht hu
    exact .sep_row ht hu (scSchema_sepSub ih0 (sepSchema_withOrdered ht) (sepSchema_withOrdered hu) h)
  · rename_i s1 s2
    simp [SepTy] at ht hu; simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    have hkf1 : SepKeyFields ΓK ΓR s1.entries = true := by
      cases s1; simp only [SepSchema, Bool.and_eq_true] at ht; exact ht.1.1.2
    have hkf2 : SepKeyFields ΓK ΓR s2.entries = true := by
      cases s2; simp only [SepSchema, Bool.and_eq_true] at hu; exact hu.1.1.2
    rcases h.2 with hsame | hclosed
    · cases s1 with
      | mk es1 tl1 ord1 =>
        cases s2 with
        | mk es2 tl2 ord2 =>
          cases tl1 <;> cases tl2 <;> simp [scOpenSame] at hsame
          · exact .sep_open_same ht hu (fun p hp => hsame.2 p.1 p.2 hp)
              (scKeyLookupInv_sepSub hkf1 ih0 hkf2 hsame.1)
          · obtain ⟨⟨hkl, rfl⟩, hpres⟩ := hsame
            exact .sep_open_same ht hu (fun p hp => hpres p.1 p.2 hp)
              (scKeyLookupInv_sepSub hkf1 ih0 hkf2 hkl)
    · cases s2 with
      | mk es2 tl2 ord2 =>
        cases tl2 with
        | closed =>
          simp only [Schema.tail, Schema.entries, Bool.or_eq_true, Bool.and_eq_true] at hclosed
          rcases hclosed with hinv | ⟨hanm2, hcov⟩
          · exact .sep_open_closed_inv ht hu (scKeyLookupInv_sepSub hkf1 ih0 hkf2 hinv)
          · exact .sep_open_closed_cov ht hu hanm2 (scKeyLookup_sepSub hkf1 ih0 hkf2 hcov)
        | slush _ => cases hclosed
        | rvar _ => cases hclosed
  · rename_i fs1 es2 ord2
    simp [SepTy] at ht hu
    simp only [Bool.and_eq_true] at h
    have hex : (extractLitFields? es2).isSome = true := h.1.2
    have hlko : scLitKeyObj sc fs1 (buildObjWitness sc fs1 es2) (buildObjWitness sc fs1 es2) = true := h.2.1
    have hkl2 : scKeyLookupInv sc (buildObjWitness sc fs1 es2) es2 = true := h.2.2
    have hu_unord : SepSchema ΓK ΓR (.mk es2 .closed false) = true := sepSchema_withOrdered hu
    have hesFull : SepSchema ΓK ΓR (.mk (buildObjWitness sc fs1 es2) .closed false) = true :=
      (sepLitClosed_buildObjWitnessAux sc _ fs1 ht hex hu_unord).2
    have hkfFull : SepKeyFields ΓK ΓR (buildObjWitness sc fs1 es2) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hesFull; exact hesFull.1.1.2
    have hkf2 : SepKeyFields ΓK ΓR es2 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hu; exact hu.1.1.2
    have hstep1 : SepSub ΓK ΓR (.record fs1) (.openRec (.mk (buildObjWitness sc fs1 es2) .closed false)) :=
      .sep_rec_to_open ht hesFull (scLitKeyObj_sepSub hwf ht hesFull ih0 hkfFull hlko)
    have hstep2 : SepSub ΓK ΓR (.openRec (.mk (buildObjWitness sc fs1 es2) .closed false)) (.openRec (.mk es2 .closed ord2)) :=
      .sep_open_closed_inv hesFull hu (scKeyLookupInv_sepSub hkfFull ih0 hkf2 hkl2)
    exact .sep_trans hstep1 hstep2
  · rename_i s1 fs2
    simp [SepTy] at ht hu; simp only [Bool.and_eq_true] at h
    have hkf1 : SepKeyFields ΓK ΓR s1.entries = true := by
      cases s1; simp only [SepSchema, Bool.and_eq_true] at ht; exact ht.1.1.2
    exact .sep_open_to_rec ht h.1.2 (scOpenToRec_sepSub hkf1 ih0 hu h.2)
  · cases h

theorem subCheckGen_sepSub :
    ∀ {strict : Bool} {fuel : Nat} {ΓK ΓR : List (List ColKey)} {t u : Ty},
      WfKeyCtx ΓK = true →
      SepTy ΓK ΓR t = true →
      SepTy ΓK ΓR u = true →
      subCheckGen strict fuel t u = true →
      SepSub ΓK ΓR t u
  | _, 0, _, _, _, _, _, _, _, h => by simp [subCheckGen] at h
  | strict, fuel + 1, ΓK, ΓR, t, u, hwf, ht, hu, h => by
    have ih : ∀ {ΓK' ΓR'} a b, WfKeyCtx ΓK' = true → SepTy ΓK' ΓR' a = true → SepTy ΓK' ΓR' b = true →
        subCheckGen strict fuel a b = true → SepSub ΓK' ΓR' a b :=
      fun _ _ hw ha hb hs => subCheckGen_sepSub hw ha hb hs
    cases t with
    | bot => exact .sep_bot hu
    | union t1 t2 =>
      simp [SepTy] at ht
      simp [subCheckGen] at h
      exact .sep_union_elim (ih t1 u hwf ht.1 hu h.1) (ih t2 u hwf ht.2 hu h.2)
    | _ =>
      unfold subCheckGen at h
      simp only at h
      split at h
      · rename_i heq
        rw [tyEq_sound heq] at ht ⊢
        exact .sep_refl ht
      · simp only [Bool.or_eq_true] at h
        rcases h with hdir | hfb
        · cases u with
          | top => exact .sep_top ht hdir
          | union u1 u2 =>
            simp [SepTy] at hu
            simp at hdir
            rcases hdir with h1 | h2
            · exact .sep_union_l hu.2 (ih _ u1 hwf ht hu.1 h1)
            · exact .sep_union_r hu.1 (ih _ u2 hwf ht hu.2 h2)
          | _ => exact scStruct_sepSub hwf ih ht hu hdir
        · first | exact Bool.noConfusion hfb | (simp [SepTy] at ht; exact .sep_refine_unfold ht.1 (ih _ u hwf ht.2 hu hfb))

theorem subCheck_sepSub {fuel : Nat} {ΓK ΓR : List (List ColKey)} {t u : Ty}
    (hwf : WfKeyCtx ΓK = true) (ht : SepTy ΓK ΓR t = true) (hu : SepTy ΓK ΓR u = true)
    (h : subCheck fuel t u = true) : SepSub ΓK ΓR t u :=
  subCheckGen_sepSub hwf ht hu h

theorem strictSubCheck_sepSub {fuel : Nat} {ΓK ΓR : List (List ColKey)} {t u : Ty}
    (hwf : WfKeyCtx ΓK = true) (ht : SepTy ΓK ΓR t = true) (hu : SepTy ΓK ΓR u = true)
    (h : strictSubCheck fuel t u = true) : SepSub ΓK ΓR t u :=
  subCheckGen_sepSub hwf ht hu h

private theorem scCov_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scCov sc xs ys = true → SubCovList xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scCov] at h
  | [], _ :: _, h => by simp [scCov] at h
  | a :: as_, b :: bs, h => by
    simp [scCov] at h
    exact .cons (hsc a b h.1) (scCov_sound hsc h.2)

private theorem scContra_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scContra sc xs ys = true → SubContraList xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scContra] at h
  | [], _ :: _, h => by simp [scContra] at h
  | a :: as_, b :: bs, h => by
    simp [scContra] at h
    exact .cons (hsc b a h.1) (scContra_sound hsc h.2)

private theorem scData_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {xs ys}, scData sc xs ys = true → SubDataArgs xs ys
  | [], [], _ => .nil
  | _ :: _, [], h => by simp [scData] at h
  | [], _ :: _, h => by simp [scData] at h
  | (v1, t1) :: as1, (v2, t2) :: as2, h => by
    cases v1 <;> cases v2 <;> simp [scData] at h
    · exact .cons_cov (hsc t1 t2 h.1) (scData_sound hsc h.2)
    · exact .cons_contra (hsc t2 t1 h.1) (scData_sound hsc h.2)
    · exact .cons_inv (hsc t1 t2 h.1.1) (hsc t2 t1 h.1.2) (scData_sound hsc h.2)
    · exact .cons_bivar (scData_sound hsc h)

private theorem scMuSelf_sound {sc : Ty → Ty → Bool} {recTy selfTy : Ty}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {mus}, scMuSelf sc recTy selfTy mus = true →
      ∃ muBody, Sub (.mu muBody) selfTy ∧ Sub recTy (substTy0 (.mu muBody) muBody)
  | [], h => by simp [scMuSelf] at h
  | muBody :: rest, h => by
    simp [scMuSelf] at h
    rcases h with ⟨h1, h2⟩ | hrest
    · exact ⟨muBody, hsc _ _ h1, hsc _ _ h2⟩
    · exact scMuSelf_sound hsc hrest

private theorem scMethEraseObj_sound {sc : Ty → Ty → Bool}
    {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)} {str2 : PString}
    {t1 t2 : Ty} {rest : List (ColKey × Ty)}
    (hlk : lookupField fs1 str2 = some t1)
    (hrest : SubLitKeyObj fs1 esFull rest)
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {cands}, scMethEraseObj sc esFull t1 t2 cands = true → SubLitKeyObj fs1 esFull ((.lit str2, t2) :: rest)
  | [], h => by simp [scMethEraseObj] at h
  | (selfTy, fnTy) :: cs, h => by
    simp [scMethEraseObj] at h
    rcases h with ⟨⟨hm, harr⟩, hself | hmu⟩ | hcs
    · exact .cons_erase_direct hlk (hsc _ _ hm) (hsc _ _ hself) (hsc _ _ harr) hrest
    · obtain ⟨muBody, h1, h2⟩ := scMuSelf_sound hsc hmu
      exact .cons_erase_mu hlk (hsc _ _ hm) h1 h2 (hsc _ _ harr) hrest
    · exact scMethEraseObj_sound hlk hrest hsc hcs

private theorem scRecFields_sound {sc : Ty → Ty → Bool} {fs1 : List (PString × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {fs2}, scRecFields sc fs1 fs2 = true → SubRecFields fs1 fs2
  | [], _ => .nil
  | (k, t2) :: rest, h => by
    simp [scRecFields] at h
    have hrest := scRecFields_sound hsc h.2
    cases hlk : lookupField fs1 k with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      exact .cons_keep hlk (hsc _ _ h.1) hrest

private theorem scLitKeyObj_sound {sc : Ty → Ty → Bool}
    {fs1 : List (PString × Ty)} {esFull : List (ColKey × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {rem}, scLitKeyObj sc fs1 esFull rem = true → SubLitKeyObj fs1 esFull rem
  | [], _ => .nil
  | (.kvar _, _) :: _, h => by simp [scLitKeyObj] at h
  | (.lit str2, t2) :: rest, h => by
    simp [scLitKeyObj] at h
    have hrest := scLitKeyObj_sound hsc h.2
    cases hlk : lookupField fs1 str2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      rcases h.1 with hkeep | herase
      · exact .cons_keep hlk (hsc _ _ hkeep) hrest
      · exact scMethEraseObj_sound hlk hrest hsc herase

private theorem scOpenToRec_sound {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {fs2}, scOpenToRec sc es1 fs2 = true → SubOpenToRec es1 fs2
  | [], _ => .nil
  | (k, t2) :: rest, h => by
    simp [scOpenToRec] at h
    cases hlk : lookupColKey es1 (.lit k) with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      exact .cons hlk (hsc _ _ h.1) (scOpenToRec_sound hsc h.2)

private theorem scKeyLookup_sound {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {es2}, scKeyLookup sc es1 es2 = true → SubKeyLookup es1 es2
  | [], _ => .nil
  | (k2, t2) :: rest, h => by
    simp [scKeyLookup] at h
    cases hlk : lookupColKey es1 k2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      exact .cons hlk (hsc _ _ h.1) (scKeyLookup_sound hsc h.2)

private theorem scKeyLookupInv_sound {sc : Ty → Ty → Bool} {es1 : List (ColKey × Ty)}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {es2}, scKeyLookupInv sc es1 es2 = true → SubKeyLookupInv es1 es2
  | [], _ => .nil
  | (k2, t2) :: rest, h => by
    simp [scKeyLookupInv] at h
    cases hlk : lookupColKey es1 k2 with
    | none => simp [hlk] at h
    | some t1 =>
      simp [hlk] at h
      exact .cons hlk (hsc _ _ h.1.1) (hsc _ _ h.1.2) (scKeyLookupInv_sound hsc h.2)

private theorem scSlushDropped_sound {sc : Ty → Ty → Bool} {es1 es2 : List (ColKey × Ty)} {u2 : Ty}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {rem}, scSlushDropped sc es1 es2 u2 rem = true → SubSlushDropped es1 es2 u2 rem
  | [], _ => .nil
  | (k1, _) :: rest, h => by
    simp [scSlushDropped] at h
    have hrest := scSlushDropped_sound hsc h.2
    cases hlk2 : lookupColKey es2 k1 with
    | some _ => exact .cons_present (by simp [hlk2]) hrest
    | none =>
      simp [hlk2] at h
      cases hlk1 : lookupColKey es1 k1 with
      | none => simp [hlk1] at h
      | some t1 =>
        simp [hlk1] at h
        exact .cons_dropped hlk2 hlk1 (hsc _ _ h.1) hrest

private theorem scSchema_sound {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) :
    ∀ {s1 s2}, scSchema sc s1 s2 = true → SubSchema s1 s2
  | .mk es1 tl1 ord1, .mk es2 tl2 ord2, h => by
    cases ord2 with
    | true =>
      cases tl1 <;> cases tl2 <;> cases ord1 <;> simp [scSchema] at h
      exact .ordered h.1 (scCov_sound hsc h.2)
    | false =>
      cases tl2 with
      | closed =>
        cases tl1 <;> simp [scSchema] at h
        exact .unordered_closed (fun p hp => h.2 p.1 p.2 hp) (scKeyLookup_sound hsc h.1)
      | rvar r2 =>
        cases tl1 <;> simp [scSchema] at h
        obtain ⟨⟨hkl, rfl⟩, hpres⟩ := h
        exact .unordered_rvar (fun p hp => hpres p.1 p.2 hp) (scKeyLookup_sound hsc hkl)
      | slush u2 =>
        simp only [scSchema, Bool.and_eq_true] at h
        obtain ⟨⟨hkl, hd⟩, htl⟩ := h
        have htl_sub : SubTailSlush tl1 u2 := by
          cases tl1 with
          | closed => exact .closed
          | slush u1 => exact .slush (hsc _ _ htl)
          | rvar _ => exact .rvar (hsc _ _ htl)
        exact .unordered_slush (scKeyLookup_sound hsc hkl) (scSlushDropped_sound hsc hd) htl_sub

private theorem scStruct_sound {strict : Bool} {sc : Ty → Ty → Bool}
    (hsc : ∀ a b, sc a b = true → Sub a b) {t u : Ty} (h : scStruct strict sc t u = true) : Sub t u := by
  unfold scStruct at h
  split at h
  · exact .sub_sing_str
  · simp at h; exact .sub_arrow (scContra_sound hsc h.1) (hsc _ _ h.2)
  · simp at h; exact .sub_meth (hsc _ _ h.1) (hsc _ _ h.2)
  · exact .sub_forall (hsc _ _ h)
  · simp at h; obtain ⟨rfl, hb⟩ := h; exact .sub_forallKey (hsc _ _ hb)
  · simp at h; obtain ⟨rfl, hb⟩ := h; exact .sub_forallRow (hsc _ _ hb)
  · exact .sub_tuple (scCov_sound hsc h)
  · simp at h; exact .sub_ref (hsc _ _ h.1) (hsc _ _ h.2)
  · simp at h; exact .sub_rawArray (hsc _ _ h.1) (hsc _ _ h.2)
  · simp at h; obtain ⟨rfl, has⟩ := h; exact .sub_data (scData_sound hsc has)
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hid, _⟩, has⟩, hu12⟩ := h
    have hid' : _ = _ := LawfulBEq.eq_of_beq hid
    subst hid'
    exact .sub_refine_same (scData_sound hsc has) (hsc _ _ hu12)
  · exact .sub_record (scRecFields_sound hsc h)
  · exact .sub_table (scSchema_sound hsc h)
  · exact .sub_row (scSchema_sound hsc h)
  · rename_i s1 s2
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with hsame | hclosed
    · cases s1 with
      | mk es1 tl1 ord1 =>
        cases s2 with
        | mk es2 tl2 ord2 =>
          cases tl1 <;> cases tl2 <;> simp [scOpenSame] at hsame
          · exact .sub_open_same h.1.1.2 h.1.2 (fun p hp => hsame.2 p.1 p.2 hp)
              (scKeyLookupInv_sound hsc hsame.1)
          · obtain ⟨⟨hkl, rfl⟩, hpres⟩ := hsame
            exact .sub_open_same h.1.1.2 h.1.2 (fun p hp => hpres p.1 p.2 hp)
              (scKeyLookupInv_sound hsc hkl)
    · cases s2 with
      | mk es2 tl2 ord2 =>
        cases tl2 with
        | closed =>
          simp only [Schema.tail, Schema.entries, Bool.or_eq_true, Bool.and_eq_true] at hclosed
          rcases hclosed with hinv | ⟨hanm2, hcov⟩
          · exact .sub_open_closed_inv h.1.1.2 h.1.2 (scKeyLookupInv_sound hsc hinv)
          · exact .sub_open_closed_cov h.1.1.2 hanm2 (scKeyLookup_sound hsc hcov)
        | slush _ => cases hclosed
        | rvar _ => cases hclosed
  · rename_i fs1 es2 ord2
    simp only [Bool.and_eq_true] at h
    have hnm2 : noSurfaceMethKeyFields es2 = true := h.1.1
    have hlko : scLitKeyObj sc fs1 (buildObjWitness sc fs1 es2) (buildObjWitness sc fs1 es2) = true := h.2.1
    have hkl2 : scKeyLookupInv sc (buildObjWitness sc fs1 es2) es2 = true := h.2.2
    have hnmFull : noSurfaceMethKeyFields (buildObjWitness sc fs1 es2) = true :=
      noSurfaceMethKeyFields_buildObjWitnessAux sc _ fs1 hnm2
    exact .sub_trans
      (.sub_rec_to_open (ord := false) hnmFull (scLitKeyObj_sound hsc hlko))
      (.sub_open_closed_inv hnmFull hnm2 (scKeyLookupInv_sound hsc hkl2))
  · simp only [Bool.and_eq_true] at h
    exact .sub_open_to_rec h.1.1 h.1.2 (scOpenToRec_sound hsc h.2)
  · cases h

theorem subCheckGen_sound : ∀ {strict : Bool} {fuel : Nat} {t u : Ty}, subCheckGen strict fuel t u = true → Sub t u
  | _, 0, _, _, h => by simp [subCheckGen] at h
  | strict, fuel + 1, t, u, h => by
    have ih : ∀ a b, subCheckGen strict fuel a b = true → Sub a b := fun _ _ hab => subCheckGen_sound hab
    cases t with
    | bot => exact .sub_bot
    | union t1 t2 =>
      simp [subCheckGen] at h
      exact .sub_union_elim (ih t1 u h.1) (ih t2 u h.2)
    | _ =>
      unfold subCheckGen at h
      simp only at h
      split at h
      · rename_i heq
        rw [tyEq_sound heq]
        exact .sub_refl
      · simp only [Bool.or_eq_true] at h
        rcases h with hdir | hfb
        · cases u with
          | top => exact .sub_top hdir
          | union u1 u2 =>
            simp at hdir
            rcases hdir with h1 | h2
            · exact .sub_union_l (ih _ u1 h1)
            · exact .sub_union_r (ih _ u2 h2)
          | _ => exact scStruct_sound ih hdir
        · first | exact Bool.noConfusion hfb | exact .sub_refine_unfold (ih _ u hfb)

theorem subCheck_sound {fuel : Nat} {t u : Ty} (h : subCheck fuel t u = true) : Sub t u :=
  subCheckGen_sound h

theorem strictSubCheck_sound {fuel : Nat} {t u : Ty} (h : strictSubCheck fuel t u = true) : Sub t u :=
  subCheckGen_sound h

theorem validSelfCheckGen_sound {strict : Bool} {fuel : Nat} {recTy selfTy : Ty}
    (h : validSelfCheckGen strict fuel recTy selfTy = true) : ValidSelf recTy selfTy := by
  simp [validSelfCheckGen] at h
  rcases h with hdir | hmu
  · exact Or.inl (subCheckGen_sound hdir)
  · exact Or.inr (scMuSelf_sound (fun _ _ hab => subCheckGen_sound hab) hmu)

theorem validSelfCheck_sound {fuel : Nat} {recTy selfTy : Ty}
    (h : validSelfCheck fuel recTy selfTy = true) : ValidSelf recTy selfTy :=
  validSelfCheckGen_sound h

theorem strictValidSelfCheck_sound {fuel : Nat} {recTy selfTy : Ty}
    (h : strictValidSelfCheck fuel recTy selfTy = true) : ValidSelf recTy selfTy :=
  validSelfCheckGen_sound h

def joinTyList : List Ty → Ty
  | [] => .bot
  | [t] => t
  | t :: ts =>
    let r := joinTyList ts
    if strictSubCheck subCheckFuel t r then r
    else if strictSubCheck subCheckFuel r t then t
    else .union t r

def schemaSlushRetTy (s : Schema) (u : Ty) : Ty :=
  joinTyList (u :: s.entries.map Prod.snd)

def schemaAllColsTy (s : Schema) : Ty :=
  match s.tail with
  | .closed => joinTyList (s.entries.map Prod.snd)
  | .slush u => schemaSlushRetTy s u
  | .rvar _ => .top

def schemaTailColsTy (s : Schema) : Ty :=
  match s.tail with
  | .closed => .bot
  | .slush u => u
  | .rvar _ => .top

def slushApartTy (ΓK ΓR : List (List ColKey)) (colTy : Ty) (s : Schema) : Option Ty :=
  match colTy with
  | .singStr k =>
    match s.tail with
    | .slush u => if KeyApartFromSchema ΓK ΓR k (.mk s.entries .closed false) then some u else none
    | _ => none
  | _ => none

theorem slushApartTy_some {ΓK ΓR : List (List ColKey)} {colTy : Ty} {s : Schema} {u : Ty}
    (h : slushApartTy ΓK ΓR colTy s = some u) :
    ∃ k, colTy = .singStr k ∧ s.tail = .slush u ∧
      KeyApartFromSchema ΓK ΓR k (.mk s.entries .closed false) = true := by
  cases colTy with
  | singStr k =>
    cases htl : s.tail with
    | slush u' =>
      simp only [slushApartTy, htl] at h
      split at h
      · rename_i hk
        cases h
        exact ⟨k, rfl, rfl, hk⟩
      · cases h
    | closed => simp [slushApartTy, htl] at h
    | rvar _ => simp [slushApartTy, htl] at h
  | _ => simp [slushApartTy] at h

theorem sepTy_joinTyList {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty}, SepTyList ΓK ΓR ts = true → SepTy ΓK ΓR (joinTyList ts) = true
  | [], _ => rfl
  | [t], h => by simp [SepTyList] at h; exact h
  | t :: b :: rest, h => by
    simp [SepTyList] at h
    have hbr : SepTyList ΓK ΓR (b :: rest) = true := by simp [SepTyList, h.2.1, h.2.2]
    have hr := sepTy_joinTyList hbr
    simp only [joinTyList]
    split
    · exact hr
    · split
      · exact h.1
      · simp [SepTy, h.1, hr]

theorem freeFrom_joinTyList {nt nk nr : Nat} :
    ∀ {ts : List Ty}, freeFromList nt nk nr ts = true → freeFrom nt nk nr (joinTyList ts) = true
  | [], _ => rfl
  | [t], h => by simp [freeFromList] at h; exact h
  | t :: b :: rest, h => by
    simp [freeFromList] at h
    have hbr : freeFromList nt nk nr (b :: rest) = true := by simp [freeFromList, h.2.1, h.2.2]
    have hr := freeFrom_joinTyList hbr
    simp only [joinTyList]
    split
    · exact hr
    · split
      · exact h.1
      · simp [freeFrom, h.1, hr]

theorem noSurfaceMeth_joinTyList :
    ∀ {ts : List Ty}, noSurfaceMethList ts = true → noSurfaceMeth (joinTyList ts) = true
  | [], _ => rfl
  | [t], h => by simp [noSurfaceMethList] at h; exact h
  | t :: b :: rest, h => by
    simp [noSurfaceMethList] at h
    have hr := noSurfaceMeth_joinTyList (ts := b :: rest) (by simp [noSurfaceMethList, h.2.1, h.2.2])
    simp only [joinTyList]
    split
    · exact hr
    · split
      · exact h.1
      · simp [noSurfaceMeth, h.1, hr]

theorem mem_sub_joinTyList :
    ∀ {ts : List Ty} {x : Ty}, x ∈ ts → Sub x (joinTyList ts)
  | [], _, hm => by cases hm
  | [t], _, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact .sub_refl
    | inr h => cases h
  | t :: b :: rest, x, hm => by
    simp only [joinTyList]
    split
    · rename_i hsc1
      cases List.mem_cons.mp hm with
      | inl h => subst h; exact strictSubCheck_sound hsc1
      | inr h => exact mem_sub_joinTyList h
    · split
      · rename_i _ hsc2
        cases List.mem_cons.mp hm with
        | inl h => subst h; exact .sub_refl
        | inr h => exact .sub_trans (mem_sub_joinTyList h) (strictSubCheck_sound hsc2)
      · cases List.mem_cons.mp hm with
        | inl h => subst h; exact .sub_union_l .sub_refl
        | inr h => exact .sub_union_r (mem_sub_joinTyList h)

theorem joinTyList_lub :
    ∀ {ts : List Ty} {u : Ty}, (∀ x ∈ ts, Sub x u) → Sub (joinTyList ts) u
  | [], _, _ => .sub_bot
  | [t], _, hall => hall t List.mem_cons_self
  | t :: b :: rest, _, hall => by
    simp only [joinTyList]
    split
    · exact joinTyList_lub (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    · split
      · exact hall t List.mem_cons_self
      · exact .sub_union_elim (hall t List.mem_cons_self)
          (joinTyList_lub (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

theorem mem_sepSub_joinTyList {ΓK ΓR : List (List ColKey)} (hwf : WfKeyCtx ΓK = true) :
    ∀ {ts : List Ty} {x : Ty}, SepTyList ΓK ΓR ts = true → x ∈ ts → SepSub ΓK ΓR x (joinTyList ts)
  | [], _, _, hm => by cases hm
  | [t], _, hsep, hm => by
    simp [SepTyList] at hsep
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact .sep_refl hsep
    | inr h => cases h
  | t :: b :: rest, x, hsep, hm => by
    simp [SepTyList] at hsep
    have hsep_rest : SepTyList ΓK ΓR (b :: rest) = true := by simp [SepTyList, hsep.2.1, hsep.2.2]
    have hr_sep : SepTy ΓK ΓR (joinTyList (b :: rest)) = true := sepTy_joinTyList hsep_rest
    simp only [joinTyList]
    split
    · rename_i hsc1
      cases List.mem_cons.mp hm with
      | inl h => subst h; exact strictSubCheck_sepSub hwf hsep.1 hr_sep hsc1
      | inr h => exact mem_sepSub_joinTyList hwf hsep_rest h
    · split
      · rename_i _ hsc2
        cases List.mem_cons.mp hm with
        | inl h => subst h; exact .sep_refl hsep.1
        | inr h =>
          exact .sep_trans (mem_sepSub_joinTyList hwf hsep_rest h)
            (strictSubCheck_sepSub hwf hr_sep hsep.1 hsc2)
      · cases List.mem_cons.mp hm with
        | inl h => subst h; exact .sep_union_l hr_sep (.sep_refl hsep.1)
        | inr h => exact .sep_union_r hsep.1 (mem_sepSub_joinTyList hwf hsep_rest h)

theorem joinTyList_sepSub_lub {ΓK ΓR : List (List ColKey)} :
    ∀ {ts : List Ty} {u : Ty},
      SepTy ΓK ΓR u = true →
      (∀ x ∈ ts, SepSub ΓK ΓR x u) →
      SepSub ΓK ΓR (joinTyList ts) u
  | [], _, hu, _ => .sep_bot hu
  | [t], _, _, hall => hall t List.mem_cons_self
  | t :: b :: rest, _, hu, hall => by
    simp only [joinTyList]
    split
    · exact joinTyList_sepSub_lub hu (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    · split
      · exact hall t List.mem_cons_self
      · exact .sep_union_elim (hall t List.mem_cons_self)
          (joinTyList_sepSub_lub hu (fun x hx => hall x (List.mem_cons_of_mem _ hx)))

def unfoldRefineHead : Ty → Ty
  | .refine _ _ _ u => unfoldRefineHead u
  | t => t

theorem sepTy_unfoldRefineHead {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepTy ΓK ΓR (unfoldRefineHead t) = true
  | .refine _ _ _ u, h => by simp [SepTy] at h; exact sepTy_unfoldRefineHead (t := u) h.2
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .tuple _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .ref _, h | .rawArray _, h | .data _ _, h | .union _ _, h => h

theorem freeFrom_unfoldRefineHead {nt nk nr : Nat} :
    ∀ {t : Ty}, freeFrom nt nk nr t = true → freeFrom nt nk nr (unfoldRefineHead t) = true
  | .refine _ _ _ u, h => by simp [freeFrom] at h; exact freeFrom_unfoldRefineHead (t := u) h.2
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .tuple _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .ref _, h | .rawArray _, h | .data _ _, h | .union _ _, h => h

theorem sepSub_unfoldRefineHead {ΓK ΓR : List (List ColKey)} :
    ∀ {t : Ty}, SepTy ΓK ΓR t = true → SepSub ΓK ΓR t (unfoldRefineHead t)
  | .refine _ _ _ u, h => by
    simp [SepTy] at h
    exact .sep_refine_unfold h.1 (sepSub_unfoldRefineHead (t := u) h.2)
  | .num, h | .str, h | .singStr _, h | .bool, h | .nothing, h | .top, h | .bot, h
  | .tvar _, h | .arrow _ _, h | .meth _ _, h | .forall_ _, h | .forallKey _ _, h
  | .forallRow _ _, h | .mu _, h | .tuple _, h | .record _, h | .openRec _, h
  | .table _, h | .row _, h | .ref _, h | .rawArray _, h | .data _ _, h | .union _ _, h => .sep_refl h

end StaticPyret

