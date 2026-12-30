import StaticPyretVerify.EraseSim

namespace StaticPyretVerify

open StaticPyret

theorem noMuOrTvarOnUnionSpine_isNonTvarTy :
    ∀ {t : Ty}, noMuOrTvarOnUnionSpine t = true → isNonTvarTy t = true
  | .tvar _, h => by simp [noMuOrTvarOnUnionSpine] at h
  | .num, _ | .str, _ | .singStr _, _ | .bool, _ | .nothing, _ | .top, _ | .bot, _
  | .arrow _ _, _ | .meth _ _, _ | .forall_ _, _ | .forallKey _ _, _ | .forallRow _ _, _
  | .mu _, _ | .tuple _, _ | .record _, _ | .openRec _, _ | .table _, _ | .row _, _
  | .ref _, _ | .rawArray _, _ | .data _ _, _ | .refine _ _ _ _, _ | .union _ _, _ => rfl

theorem validMethSelfTy_isNonTvarTy {t : Ty} (h : validMethSelfTy t = true) :
    isNonTvarTy t = true := by
  unfold validMethSelfTy at h
  split at h
  · rfl
  · exact noMuOrTvarOnUnionSpine_isNonTvarTy h

mutual
def noFreeBvars (Δ : Adts) (nv : Nat) : Expr → Bool
  | .bvar i => decide (i < nv)
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => true
  | .lam ps body => noFreeBvars Δ (nv + ps.length) body
  | .recLam sig bodies _ _ => noFreeBvarsBodies Δ nv sig sig.length bodies
  | .letrec sig bodies body =>
    noFreeBvarsBodies Δ nv sig sig.length bodies && noFreeBvars Δ (nv + sig.length) body
  | .methVal _ fnBody => noFreeBvars Δ (nv + 1) fnBody
  | .tyLam x | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => noFreeBvars Δ nv x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    noFreeBvarsList Δ nv es
  | .record _ fs | .rowLit _ fs => noFreeBvarsFields Δ nv fs
  | .recExtend base updates => noFreeBvars Δ nv base && noFreeBvarsFields Δ nv updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b =>
    noFreeBvars Δ nv a && noFreeBvars Δ nv b
  | .let_ _ val body | .refineCast _ _ val body =>
    noFreeBvars Δ nv val && noFreeBvars Δ (nv + 1) body
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    noFreeBvars Δ nv a && noFreeBvars Δ nv b && noFreeBvars Δ nv c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    noFreeBvars Δ nv tbl && noFreeBvarsList Δ nv args
  | .tableLit _ _ _ rows => noFreeBvarsRows Δ nv rows
  | .cases_ adtId _ _ scrut branches elseBr =>
    decide (adtId < Δ.length) &&
    noFreeBvars Δ nv scrut &&
    noFreeBvarsBranches Δ nv adtId branches &&
    noFreeBvarsOpt Δ nv elseBr

def noFreeBvarsList (Δ : Adts) (nv : Nat) : List Expr → Bool
  | [] => true
  | e :: es => noFreeBvars Δ nv e && noFreeBvarsList Δ nv es

def noFreeBvarsFields (Δ : Adts) (nv : Nat) : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => noFreeBvars Δ nv e && noFreeBvarsFields Δ nv fs

def noFreeBvarsRows (Δ : Adts) (nv : Nat) : List (List Expr) → Bool
  | [] => true
  | r :: rs => noFreeBvarsList Δ nv r && noFreeBvarsRows Δ nv rs

def noFreeBvarsBranches (Δ : Adts) (nv adtId : Nat) : List (Nat × Expr) → Bool
  | [] => true
  | (vi, b) :: bs =>
    noFreeBvars Δ (nv + branchArity Δ adtId vi) b && noFreeBvarsBranches Δ nv adtId bs

def noFreeBvarsOpt (Δ : Adts) (nv : Nat) : Option Expr → Bool
  | none => true
  | some e => noFreeBvars Δ nv e

def noFreeBvarsBodies (Δ : Adts) (nv : Nat) (sig : List RecSig) (nRec : Nat) : List Expr → Bool
  | [] => true
  | b :: bs =>
    match sig with
    | [] => noFreeBvars Δ (nv + nRec) b && noFreeBvarsBodies Δ nv [] nRec bs
    | (_, ps, _) :: ss =>
      noFreeBvars Δ (nv + (ps.length + nRec)) b && noFreeBvarsBodies Δ nv ss nRec bs
end

def DefsNoFreeBvarsOn (Δ : Adts) (D : Defs) (defPure : Nat → Bool) : Prop :=
  ∀ idx, defPure idx = true → ∃ d, D[idx]? = some d ∧ noFreeBvars Δ 0 d.body = true

theorem noFreeBvarsList_forall {Δ : Adts} {nv : Nat} {es : List Expr} :
    noFreeBvarsList Δ nv es = true ↔ ∀ e ∈ es, noFreeBvars Δ nv e = true := by
  induction es with
  | nil => simp [noFreeBvarsList]
  | cons e es ih => simp [noFreeBvarsList, ih]

theorem noFreeBvarsFields_forall {Δ : Adts} {nv : Nat} {fs : List (PString × Expr)} :
    noFreeBvarsFields Δ nv fs = true ↔ ∀ p ∈ fs, noFreeBvars Δ nv p.2 = true := by
  induction fs with
  | nil => simp [noFreeBvarsFields]
  | cons p fs ih => rcases p with ⟨_, _⟩; simp [noFreeBvarsFields, ih]

theorem noFreeBvarsRows_forall {Δ : Adts} {nv : Nat} {rs : List (List Expr)} :
    noFreeBvarsRows Δ nv rs = true ↔ ∀ r ∈ rs, noFreeBvarsList Δ nv r = true := by
  induction rs with
  | nil => simp [noFreeBvarsRows]
  | cons r rs ih => simp [noFreeBvarsRows, ih]

theorem noFreeBvarsList_append {Δ : Adts} {nv : Nat} {xs ys : List Expr}
    (hx : noFreeBvarsList Δ nv xs = true) (hy : noFreeBvarsList Δ nv ys = true) :
    noFreeBvarsList Δ nv (xs ++ ys) = true := by
  rw [noFreeBvarsList_forall] at hx hy ⊢
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact hx v h
  · exact hy v h

theorem noFreeBvarsFields_append {Δ : Adts} {nv : Nat} {xs ys : List (PString × Expr)}
    (hx : noFreeBvarsFields Δ nv xs = true) (hy : noFreeBvarsFields Δ nv ys = true) :
    noFreeBvarsFields Δ nv (xs ++ ys) = true := by
  rw [noFreeBvarsFields_forall] at hx hy ⊢
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem noFreeBvarsRows_append {Δ : Adts} {nv : Nat} {xs ys : List (List Expr)}
    (hx : noFreeBvarsRows Δ nv xs = true) (hy : noFreeBvarsRows Δ nv ys = true) :
    noFreeBvarsRows Δ nv (xs ++ ys) = true := by
  rw [noFreeBvarsRows_forall] at hx hy ⊢
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hy r h

private theorem branchArity_adtsExt {Δ Δ' : Adts} {adtId varIdx : Nat}
    (hlt : adtId < Δ.length) :
    branchArity (Δ ++ Δ') adtId varIdx = branchArity Δ adtId varIdx := by
  unfold branchArity
  rw [List.getElem?_append_left hlt]

mutual
theorem noFreeBvars_adtsExt {Δ Δ' : Adts} :
    ∀ (e : Expr) {nv : Nat}, noFreeBvars Δ nv e = true → noFreeBvars (Δ ++ Δ') nv e = true
  | .bvar _, _, h => h
  | .gvar _, _, _ | .lit _, _, _ | .refVal _, _, _ | .arrVal _, _, _ | .allocUninit _, _, _ => rfl
  | .lam ps b, _, h => noFreeBvars_adtsExt b h
  | .recLam sig bs _ _, _, h => noFreeBvarsBodies_adtsExt bs sig sig.length h
  | .letrec sig bs b, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvarsBodies_adtsExt bs sig sig.length h.1, noFreeBvars_adtsExt b h.2⟩
  | .methVal _ b, _, h => noFreeBvars_adtsExt b h
  | .tyLam x, _, h | .keyLam _ x, _, h | .rowLam _ x, _, h | .fold _ x, _, h | .unfold x, _, h
  | .tyApp x _, _, h | .keyApp x _, _, h | .rowApp x _, _, h | .tupleGet x _, _, h | .instFields x _, _, h
  | .getField x _, _, h | .getFieldDirect x _, _, h | .rowColCount x, _, h | .tableEmpty1 x _, _, h
  | .tableEmptyFromRow x, _, h | .tableLen x, _, h | .tableColCount x, _, h | .tableEmpty x, _, h
  | .allocRef _ x, _, h | .deref x, _, h | .rawArrayLen x, _, h | .isAdt _ x, _, h | .isVariant _ _ x, _, h
  | .sub x _, _, h | .raise x, _, h => noFreeBvars_adtsExt x h
  | .tuple _ es, _, h | .rawArrayLit _ es, _, h | .adtCtor _ _ _ _ es, _, h
  | .primApp _ es, _, h | .eqStep _ _ _ es, _, h => noFreeBvarsList_adtsExt es h
  | .record _ fs, _, h | .rowLit _ fs, _, h => noFreeBvarsFields_adtsExt fs h
  | .recExtend base upd, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt base h.1, noFreeBvarsFields_adtsExt upd h.2⟩
  | .rowLit1 a b, _, h | .rowGet a b, _, h | .rowHas a b, _, h | .rowColNameN a b, _, h
  | .tableColNameN a b, _, h | .tableRowN a b, _, h | .tableAddRow a b, _, h | .tableStack a b, _, h
  | .tableHConcat a b, _, h | .tableDrop a b, _, h | .setRef a b, _, h | .rawArrayOf _ a b, _, h
  | .rawArrayGet a b, _, h | .asTag _ a b, _, h | .seq a b, _, h | .tryCatch a b, _, h
  | .refineCheck _ _ a b, _, h | .let_ _ a b, _, h | .refineCast _ _ a b, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt a h.1, noFreeBvars_adtsExt b h.2⟩
  | .tableCell a b c, _, h | .tableCellIndex a b c, _, h | .tableReplaceCol a b c, _, h
  | .tableRename a b c, _, h | .rawArraySet a b c, _, h | .if_ a b c, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h ⊢
    exact ⟨⟨noFreeBvars_adtsExt a h.1.1, noFreeBvars_adtsExt b h.1.2⟩, noFreeBvars_adtsExt c h.2⟩
  | .tableRow tbl args, _, h | .tableSelect tbl args, _, h | .app tbl args, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt tbl h.1, noFreeBvarsList_adtsExt args h.2⟩
  | .tableLit _ _ _ rs, _, h => noFreeBvarsRows_adtsExt rs h
  | .cases_ adtId _ _ s brs eb, _, h => by
    simp only [noFreeBvars, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    have hlt : adtId < (Δ ++ Δ').length := by rw [List.length_append]; have := h.1.1.1; omega
    exact ⟨⟨⟨hlt, noFreeBvars_adtsExt s h.1.1.2⟩, noFreeBvarsBranches_adtsExt brs h.1.1.1 h.1.2⟩,
      noFreeBvarsOpt_adtsExt eb h.2⟩

theorem noFreeBvarsList_adtsExt {Δ Δ' : Adts} :
    ∀ (es : List Expr) {nv : Nat}, noFreeBvarsList Δ nv es = true → noFreeBvarsList (Δ ++ Δ') nv es = true
  | [], _, _ => rfl
  | e :: es, _, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt e h.1, noFreeBvarsList_adtsExt es h.2⟩

theorem noFreeBvarsFields_adtsExt {Δ Δ' : Adts} :
    ∀ (fs : List (PString × Expr)) {nv : Nat},
      noFreeBvarsFields Δ nv fs = true → noFreeBvarsFields (Δ ++ Δ') nv fs = true
  | [], _, _ => rfl
  | (_, e) :: fs, _, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt e h.1, noFreeBvarsFields_adtsExt fs h.2⟩

theorem noFreeBvarsRows_adtsExt {Δ Δ' : Adts} :
    ∀ (rs : List (List Expr)) {nv : Nat},
      noFreeBvarsRows Δ nv rs = true → noFreeBvarsRows (Δ ++ Δ') nv rs = true
  | [], _, _ => rfl
  | r :: rs, _, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvarsList_adtsExt r h.1, noFreeBvarsRows_adtsExt rs h.2⟩

theorem noFreeBvarsBranches_adtsExt {Δ Δ' : Adts} :
    ∀ (bs : List (Nat × Expr)) {nv adtId : Nat},
      adtId < Δ.length →
      noFreeBvarsBranches Δ nv adtId bs = true →
      noFreeBvarsBranches (Δ ++ Δ') nv adtId bs = true
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, _, _, hlt, h => by
    simp only [noFreeBvarsBranches, Bool.and_eq_true] at h ⊢
    rw [branchArity_adtsExt hlt]
    exact ⟨noFreeBvars_adtsExt b h.1, noFreeBvarsBranches_adtsExt bs hlt h.2⟩

theorem noFreeBvarsOpt_adtsExt {Δ Δ' : Adts} :
    ∀ (o : Option Expr) {nv : Nat}, noFreeBvarsOpt Δ nv o = true → noFreeBvarsOpt (Δ ++ Δ') nv o = true
  | none, _, _ => rfl
  | some e, _, h => noFreeBvars_adtsExt e h

theorem noFreeBvarsBodies_adtsExt {Δ Δ' : Adts} :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {nv : Nat},
      noFreeBvarsBodies Δ nv sig nRec bs = true → noFreeBvarsBodies (Δ ++ Δ') nv sig nRec bs = true
  | [], _, _, _, _ => rfl
  | b :: bs, [], nRec, _, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt b h.1, noFreeBvarsBodies_adtsExt bs [] nRec h.2⟩
  | b :: bs, (_, ps, _) :: ss, nRec, _, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h ⊢
    exact ⟨noFreeBvars_adtsExt b h.1, noFreeBvarsBodies_adtsExt bs ss nRec h.2⟩
end

private theorem liftRen_id_below {nv : Nat} (k : Nat) {ρ : Nat → Nat}
    (h : ∀ i < nv, ρ i = i) : ∀ i < nv + k, liftRen k ρ i = i := by
  intro i hi
  unfold liftRen
  split
  · rfl
  · rename_i hnk
    have hsub : i - k < nv := by omega
    rw [h (i - k) hsub]
    omega

mutual
theorem rename_id_of_noFreeBvars (Δ : Adts) :
    ∀ (e : Expr) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvars Δ nv e = true → rename Δ ρ e = e
  | .bvar i, _, _, hρ, h => by
    simp only [noFreeBvars, decide_eq_true_eq] at h
    simp [rename, hρ i h]
  | .gvar _, _, _, _, _ | .lit _, _, _, _, _ | .refVal _, _, _, _, _
  | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .lam ps b, _, _, hρ, h => by
    simp [rename, rename_id_of_noFreeBvars Δ b (liftRen_id_below ps.length hρ) h]
  | .recLam sig bs _ _, _, _, hρ, h => by
    simp [rename, renameBodies_id_of_noFreeBvars Δ bs sig sig.length hρ h]
  | .letrec sig bs b, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, renameBodies_id_of_noFreeBvars Δ bs sig sig.length hρ h.1,
      rename_id_of_noFreeBvars Δ b (liftRen_id_below sig.length hρ) h.2]
  | .methVal _ b, _, _, hρ, h => by
    simp [rename, rename_id_of_noFreeBvars Δ b (liftRen_id_below 1 hρ) h]
  | .tyLam x, _, _, hρ, h | .keyLam _ x, _, _, hρ, h | .rowLam _ x, _, _, hρ, h
  | .fold _ x, _, _, hρ, h | .unfold x, _, _, hρ, h | .tyApp x _, _, _, hρ, h
  | .keyApp x _, _, _, hρ, h | .rowApp x _, _, _, hρ, h | .tupleGet x _, _, _, hρ, h
  | .instFields x _, _, _, hρ, h | .getField x _, _, _, hρ, h | .getFieldDirect x _, _, _, hρ, h
  | .rowColCount x, _, _, hρ, h | .tableEmpty1 x _, _, _, hρ, h | .tableEmptyFromRow x, _, _, hρ, h
  | .tableLen x, _, _, hρ, h | .tableColCount x, _, _, hρ, h | .tableEmpty x, _, _, hρ, h
  | .allocRef _ x, _, _, hρ, h | .deref x, _, _, hρ, h | .rawArrayLen x, _, _, hρ, h
  | .isAdt _ x, _, _, hρ, h | .isVariant _ _ x, _, _, hρ, h | .sub x _, _, _, hρ, h
  | .raise x, _, _, hρ, h => by
    simp [rename, rename_id_of_noFreeBvars Δ x hρ h]
  | .tuple _ es, _, _, hρ, h | .rawArrayLit _ es, _, _, hρ, h | .adtCtor _ _ _ _ es, _, _, hρ, h
  | .primApp _ es, _, _, hρ, h | .eqStep _ _ _ es, _, _, hρ, h => by
    simp [rename, renameExprs_id_of_noFreeBvars Δ es hρ h]
  | .record _ fs, _, _, hρ, h | .rowLit _ fs, _, _, hρ, h => by
    simp [rename, renameFields_id_of_noFreeBvars Δ fs hρ h]
  | .recExtend base upd, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ base hρ h.1, renameFields_id_of_noFreeBvars Δ upd hρ h.2]
  | .rowLit1 a b, _, _, hρ, h | .rowGet a b, _, _, hρ, h | .rowHas a b, _, _, hρ, h
  | .rowColNameN a b, _, _, hρ, h | .tableColNameN a b, _, _, hρ, h | .tableRowN a b, _, _, hρ, h
  | .tableAddRow a b, _, _, hρ, h | .tableStack a b, _, _, hρ, h | .tableHConcat a b, _, _, hρ, h
  | .tableDrop a b, _, _, hρ, h | .setRef a b, _, _, hρ, h | .rawArrayOf _ a b, _, _, hρ, h
  | .rawArrayGet a b, _, _, hρ, h | .asTag _ a b, _, _, hρ, h | .seq a b, _, _, hρ, h
  | .tryCatch a b, _, _, hρ, h | .refineCheck _ _ a b, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ a hρ h.1, rename_id_of_noFreeBvars Δ b hρ h.2]
  | .let_ _ a b, _, _, hρ, h | .refineCast _ _ a b, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ a hρ h.1,
      rename_id_of_noFreeBvars Δ b (liftRen_id_below 1 hρ) h.2]
  | .tableCell a b c, _, _, hρ, h | .tableCellIndex a b c, _, _, hρ, h
  | .tableReplaceCol a b c, _, _, hρ, h | .tableRename a b c, _, _, hρ, h
  | .rawArraySet a b c, _, _, hρ, h | .if_ a b c, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ a hρ h.1.1,
      rename_id_of_noFreeBvars Δ b hρ h.1.2, rename_id_of_noFreeBvars Δ c hρ h.2]
  | .tableRow tbl args, _, _, hρ, h | .tableSelect tbl args, _, _, hρ, h | .app tbl args, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ tbl hρ h.1, renameExprs_id_of_noFreeBvars Δ args hρ h.2]
  | .tableLit _ _ _ rs, _, _, hρ, h => by
    simp [rename, renameRows_id_of_noFreeBvars Δ rs hρ h]
  | .cases_ adtId _ _ s brs eb, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, rename_id_of_noFreeBvars Δ s hρ h.1.1.2,
      renameBranches_id_of_noFreeBvars Δ adtId brs hρ h.1.2,
      renameOpt_id_of_noFreeBvars Δ eb hρ h.2]

theorem renameExprs_id_of_noFreeBvars (Δ : Adts) :
    ∀ (es : List Expr) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsList Δ nv es = true → renameExprs Δ ρ es = es
  | [], _, _, _, _ => rfl
  | e :: es, _, _, hρ, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h
    simp [renameExprs, rename_id_of_noFreeBvars Δ e hρ h.1, renameExprs_id_of_noFreeBvars Δ es hρ h.2]

theorem renameFields_id_of_noFreeBvars (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsFields Δ nv fs = true → renameFields Δ ρ fs = fs
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, _, _, hρ, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    simp [renameFields, rename_id_of_noFreeBvars Δ e hρ h.1, renameFields_id_of_noFreeBvars Δ fs hρ h.2]

theorem renameRows_id_of_noFreeBvars (Δ : Adts) :
    ∀ (rs : List (List Expr)) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsRows Δ nv rs = true → renameRows Δ ρ rs = rs
  | [], _, _, _, _ => rfl
  | r :: rs, _, _, hρ, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h
    simp [renameRows, renameExprs_id_of_noFreeBvars Δ r hρ h.1, renameRows_id_of_noFreeBvars Δ rs hρ h.2]

theorem renameBranches_id_of_noFreeBvars (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsBranches Δ nv adtId bs = true → renameBranches Δ adtId ρ bs = bs
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, _, _, hρ, h => by
    simp only [noFreeBvarsBranches, Bool.and_eq_true] at h
    simp [renameBranches, rename_id_of_noFreeBvars Δ b (liftRen_id_below (branchArity Δ adtId vi) hρ) h.1,
      renameBranches_id_of_noFreeBvars Δ adtId bs hρ h.2]

theorem renameOpt_id_of_noFreeBvars (Δ : Adts) :
    ∀ (o : Option Expr) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsOpt Δ nv o = true → renameOpt Δ ρ o = o
  | none, _, _, _, _ => rfl
  | some e, _, _, hρ, h => by simp [renameOpt, rename_id_of_noFreeBvars Δ e hρ h]

theorem renameBodies_id_of_noFreeBvars (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {nv : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i = i) → noFreeBvarsBodies Δ nv sig nRec bs = true → renameBodies Δ sig nRec ρ bs = bs
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, _, _, hρ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [renameBodies, rename_id_of_noFreeBvars Δ b (liftRen_id_below nRec hρ) h.1,
      renameBodies_id_of_noFreeBvars Δ bs [] nRec hρ h.2]
  | b :: bs, (_, ps, _) :: ss, nRec, _, _, hρ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [renameBodies, rename_id_of_noFreeBvars Δ b (liftRen_id_below (ps.length + nRec) hρ) h.1,
      renameBodies_id_of_noFreeBvars Δ bs ss nRec hρ h.2]
end

private theorem liftN_id_below (Δ : Adts) {nv : Nat} (k : Nat) {σ : Nat → Expr}
    (h : ∀ i < nv, σ i = .bvar i) : ∀ i < nv + k, liftN Δ k σ i = .bvar i := by
  intro i hi
  unfold liftN
  split
  · rfl
  · rename_i hnk
    have hsub : i - k < nv := by omega
    rw [h (i - k) hsub]
    dsimp only [rename]
    congr 1
    omega

private theorem shiftAllSubstEnv_id_below {nv : Nat} (dt dk dr : Nat) {σ : Nat → Expr}
    (h : ∀ i < nv, σ i = .bvar i) : ∀ i < nv, shiftAllSubstEnv dt dk dr σ i = .bvar i := by
  intro i hi
  unfold shiftAllSubstEnv shiftAllExpr
  rw [h i hi]
  rfl

private theorem shiftEnvByBinders_id_below {nv : Nat} :
    ∀ (pbs : List PolyBinder) {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → ∀ i < nv, shiftEnvByBinders pbs σ i = .bvar i
  | [], _, h => h
  | .ty :: bs, _, h => shiftEnvByBinders_id_below bs (shiftAllSubstEnv_id_below 1 0 0 h)
  | .key _ :: bs, _, h => shiftEnvByBinders_id_below bs (shiftAllSubstEnv_id_below 0 1 0 h)
  | .row _ :: bs, _, h => shiftEnvByBinders_id_below bs (shiftAllSubstEnv_id_below 0 0 1 h)

mutual
theorem subst_id_of_noFreeBvars (Δ : Adts) :
    ∀ (e : Expr) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvars Δ nv e = true → subst Δ σ e = e
  | .bvar i, _, _, hσ, h => by
    simp only [noFreeBvars, decide_eq_true_eq] at h
    exact hσ i h
  | .gvar _, _, _, _, _ | .lit _, _, _, _, _ | .refVal _, _, _, _, _
  | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .lam ps b, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ b (liftN_id_below Δ ps.length hσ) h]
  | .recLam sig bs _ _, _, _, hσ, h => by
    simp [subst, substBodies_id_of_noFreeBvars Δ bs sig sig.length hσ h]
  | .letrec sig bs b, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, substBodies_id_of_noFreeBvars Δ bs sig sig.length hσ h.1,
      subst_id_of_noFreeBvars Δ b (liftN_id_below Δ sig.length hσ) h.2]
  | .methVal _ b, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ b (liftN_id_below Δ 1 hσ) h]
  | .tyLam b, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ b (shiftAllSubstEnv_id_below 1 0 0 hσ) h]
  | .keyLam _ b, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ b (shiftAllSubstEnv_id_below 0 1 0 hσ) h]
  | .rowLam _ b, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ b (shiftAllSubstEnv_id_below 0 0 1 hσ) h]
  | .fold _ x, _, _, hσ, h | .unfold x, _, _, hσ, h | .tyApp x _, _, _, hσ, h
  | .keyApp x _, _, _, hσ, h | .rowApp x _, _, _, hσ, h | .tupleGet x _, _, _, hσ, h
  | .instFields x _, _, _, hσ, h | .getField x _, _, _, hσ, h | .getFieldDirect x _, _, _, hσ, h
  | .rowColCount x, _, _, hσ, h | .tableEmpty1 x _, _, _, hσ, h | .tableEmptyFromRow x, _, _, hσ, h
  | .tableLen x, _, _, hσ, h | .tableColCount x, _, _, hσ, h | .tableEmpty x, _, _, hσ, h
  | .allocRef _ x, _, _, hσ, h | .deref x, _, _, hσ, h | .rawArrayLen x, _, _, hσ, h
  | .isAdt _ x, _, _, hσ, h | .isVariant _ _ x, _, _, hσ, h | .sub x _, _, _, hσ, h
  | .raise x, _, _, hσ, h => by
    simp [subst, subst_id_of_noFreeBvars Δ x hσ h]
  | .tuple _ es, _, _, hσ, h | .rawArrayLit _ es, _, _, hσ, h | .adtCtor _ _ _ _ es, _, _, hσ, h
  | .primApp _ es, _, _, hσ, h | .eqStep _ _ _ es, _, _, hσ, h => by
    simp [subst, substExprs_id_of_noFreeBvars Δ es hσ h]
  | .record _ fs, _, _, hσ, h | .rowLit _ fs, _, _, hσ, h => by
    simp [subst, substFields_id_of_noFreeBvars Δ fs hσ h]
  | .recExtend base upd, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ base hσ h.1, substFields_id_of_noFreeBvars Δ upd hσ h.2]
  | .rowLit1 a b, _, _, hσ, h | .rowGet a b, _, _, hσ, h | .rowHas a b, _, _, hσ, h
  | .rowColNameN a b, _, _, hσ, h | .tableColNameN a b, _, _, hσ, h | .tableRowN a b, _, _, hσ, h
  | .tableAddRow a b, _, _, hσ, h | .tableStack a b, _, _, hσ, h | .tableHConcat a b, _, _, hσ, h
  | .tableDrop a b, _, _, hσ, h | .setRef a b, _, _, hσ, h | .rawArrayOf _ a b, _, _, hσ, h
  | .rawArrayGet a b, _, _, hσ, h | .asTag _ a b, _, _, hσ, h | .seq a b, _, _, hσ, h
  | .tryCatch a b, _, _, hσ, h | .refineCheck _ _ a b, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ a hσ h.1, subst_id_of_noFreeBvars Δ b hσ h.2]
  | .let_ _ a b, _, _, hσ, h | .refineCast _ _ a b, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ a hσ h.1,
      subst_id_of_noFreeBvars Δ b (liftN_id_below Δ 1 hσ) h.2]
  | .tableCell a b c, _, _, hσ, h | .tableCellIndex a b c, _, _, hσ, h
  | .tableReplaceCol a b c, _, _, hσ, h | .tableRename a b c, _, _, hσ, h
  | .rawArraySet a b c, _, _, hσ, h | .if_ a b c, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ a hσ h.1.1,
      subst_id_of_noFreeBvars Δ b hσ h.1.2, subst_id_of_noFreeBvars Δ c hσ h.2]
  | .tableRow tbl args, _, _, hσ, h | .tableSelect tbl args, _, _, hσ, h | .app tbl args, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ tbl hσ h.1, substExprs_id_of_noFreeBvars Δ args hσ h.2]
  | .tableLit _ _ _ rs, _, _, hσ, h => by
    simp [subst, substRows_id_of_noFreeBvars Δ rs hσ h]
  | .cases_ adtId _ _ s brs eb, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, subst_id_of_noFreeBvars Δ s hσ h.1.1.2,
      substBranches_id_of_noFreeBvars Δ adtId brs hσ h.1.2,
      substOpt_id_of_noFreeBvars Δ eb hσ h.2]

theorem substExprs_id_of_noFreeBvars (Δ : Adts) :
    ∀ (es : List Expr) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsList Δ nv es = true → substExprs Δ σ es = es
  | [], _, _, _, _ => rfl
  | e :: es, _, _, hσ, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h
    simp [substExprs, subst_id_of_noFreeBvars Δ e hσ h.1, substExprs_id_of_noFreeBvars Δ es hσ h.2]

theorem substFields_id_of_noFreeBvars (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsFields Δ nv fs = true → substFields Δ σ fs = fs
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, _, _, hσ, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    simp [substFields, subst_id_of_noFreeBvars Δ e hσ h.1, substFields_id_of_noFreeBvars Δ fs hσ h.2]

theorem substRows_id_of_noFreeBvars (Δ : Adts) :
    ∀ (rs : List (List Expr)) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsRows Δ nv rs = true → substRows Δ σ rs = rs
  | [], _, _, _, _ => rfl
  | r :: rs, _, _, hσ, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h
    simp [substRows, substExprs_id_of_noFreeBvars Δ r hσ h.1, substRows_id_of_noFreeBvars Δ rs hσ h.2]

theorem substBranches_id_of_noFreeBvars (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsBranches Δ nv adtId bs = true → substBranches Δ adtId σ bs = bs
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, _, _, hσ, h => by
    simp only [noFreeBvarsBranches, Bool.and_eq_true] at h
    simp [substBranches, subst_id_of_noFreeBvars Δ b (liftN_id_below Δ (branchArity Δ adtId vi) hσ) h.1,
      substBranches_id_of_noFreeBvars Δ adtId bs hσ h.2]

theorem substOpt_id_of_noFreeBvars (Δ : Adts) :
    ∀ (o : Option Expr) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsOpt Δ nv o = true → substOpt Δ σ o = o
  | none, _, _, _, _ => rfl
  | some e, _, _, hσ, h => by simp [substOpt, subst_id_of_noFreeBvars Δ e hσ h]

theorem substBodies_id_of_noFreeBvars (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {nv : Nat} {σ : Nat → Expr},
      (∀ i < nv, σ i = .bvar i) → noFreeBvarsBodies Δ nv sig nRec bs = true → substBodies Δ sig nRec σ bs = bs
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, _, _, hσ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [substBodies, subst_id_of_noFreeBvars Δ b (liftN_id_below Δ nRec hσ) h.1,
      substBodies_id_of_noFreeBvars Δ bs [] nRec hσ h.2]
  | b :: bs, (pbs, ps, _) :: ss, nRec, _, _, hσ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [substBodies,
      subst_id_of_noFreeBvars Δ b (liftN_id_below Δ (ps.length + nRec) (shiftEnvByBinders_id_below pbs hσ)) h.1,
      substBodies_id_of_noFreeBvars Δ bs ss nRec hσ h.2]
end

theorem rename_closed_id (Δ : Adts) (ρ : Nat → Nat) {e : Expr}
    (h : noFreeBvars Δ 0 e = true) : rename Δ ρ e = e :=
  rename_id_of_noFreeBvars Δ e (fun _ hi => by omega) h

theorem subst_closed_id (Δ : Adts) (σ : Nat → Expr) {e : Expr}
    (h : noFreeBvars Δ 0 e = true) : subst Δ σ e = e :=
  subst_id_of_noFreeBvars Δ e (fun _ hi => by omega) h

private theorem renameAllSig_length (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig), (renameAllSig ρT ρK ρR sig).length = sig.length
  | [] => rfl
  | (pbs, _, _) :: ss => by
    dsimp only [renameAllSig]
    rcases liftAllRenBinders ρT ρK ρR pbs with ⟨_, _, _⟩
    exact congrArg (· + 1) (renameAllSig_length ρT ρK ρR ss)

private theorem substAllSig_length (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (sig : List RecSig), (substAllSig σT σK σR sig).length = sig.length
  | [] => rfl
  | (pbs, _, _) :: ss => by
    dsimp only [substAllSig]
    rcases liftAllSubstBinders σT σK σR pbs with ⟨_, _, _⟩
    exact congrArg (· + 1) (substAllSig_length σT σK σR ss)

private theorem renameAllList_length_eq (ρT ρK ρR : Nat → Nat) :
    ∀ (ts : List Ty), (renameAllList ρT ρK ρR ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (renameAllList_length_eq ρT ρK ρR ts)

private theorem substAllList_length_eq (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (ts : List Ty), (substAllList σT σK σR ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (substAllList_length_eq σT σK σR ts)

mutual
theorem noFreeBvars_renameAllExpr (Δ : Adts) :
    ∀ (e : Expr) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvars Δ nv (renameAllExpr ρT ρK ρR e) = noFreeBvars Δ nv e
  | .bvar _, _, _, _, _ | .gvar _, _, _, _, _ | .lit _, _, _, _, _
  | .refVal _, _, _, _, _ | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .lam ps b, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, renameAllList_length_eq, noFreeBvars_renameAllExpr Δ b (nv + ps.length) ρT ρK ρR]
  | .recLam sig bs _ _, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, renameAllSig_length,
      noFreeBvarsBodies_renameAllBodies Δ bs nv sig sig.length ρT ρK ρR]
  | .letrec sig bs b, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, renameAllSig_length,
      noFreeBvarsBodies_renameAllBodies Δ bs nv sig sig.length ρT ρK ρR,
      noFreeBvars_renameAllExpr Δ b (nv + sig.length) ρT ρK ρR]
  | .methVal _ b, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ b (nv + 1) ρT ρK ρR
  | .tyLam b, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ b nv (liftTyRen 1 ρT) ρK ρR
  | .keyLam _ b, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ b nv ρT (liftTyRen 1 ρK) ρR
  | .rowLam _ b, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ b nv ρT ρK (liftTyRen 1 ρR)
  | .fold _ x, nv, ρT, ρK, ρR | .unfold x, nv, ρT, ρK, ρR | .tyApp x _, nv, ρT, ρK, ρR
  | .keyApp x _, nv, ρT, ρK, ρR | .rowApp x _, nv, ρT, ρK, ρR | .tupleGet x _, nv, ρT, ρK, ρR
  | .instFields x _, nv, ρT, ρK, ρR | .getField x _, nv, ρT, ρK, ρR | .getFieldDirect x _, nv, ρT, ρK, ρR
  | .rowColCount x, nv, ρT, ρK, ρR | .tableEmpty1 x _, nv, ρT, ρK, ρR | .tableEmptyFromRow x, nv, ρT, ρK, ρR
  | .tableLen x, nv, ρT, ρK, ρR | .tableColCount x, nv, ρT, ρK, ρR | .tableEmpty x, nv, ρT, ρK, ρR
  | .allocRef _ x, nv, ρT, ρK, ρR | .deref x, nv, ρT, ρK, ρR | .rawArrayLen x, nv, ρT, ρK, ρR
  | .isAdt _ x, nv, ρT, ρK, ρR | .isVariant _ _ x, nv, ρT, ρK, ρR | .sub x _, nv, ρT, ρK, ρR
  | .raise x, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ x nv ρT ρK ρR
  | .tuple _ es, nv, ρT, ρK, ρR | .rawArrayLit _ es, nv, ρT, ρK, ρR | .adtCtor _ _ _ _ es, nv, ρT, ρK, ρR
  | .primApp _ es, nv, ρT, ρK, ρR | .eqStep _ _ _ es, nv, ρT, ρK, ρR =>
    noFreeBvarsList_renameAllExprList Δ es nv ρT ρK ρR
  | .record _ fs, nv, ρT, ρK, ρR | .rowLit _ fs, nv, ρT, ρK, ρR =>
    noFreeBvarsFields_renameAllExprFields Δ fs nv ρT ρK ρR
  | .recExtend base upd, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ base nv ρT ρK ρR,
      noFreeBvarsFields_renameAllExprFields Δ upd nv ρT ρK ρR]
  | .rowLit1 a b, nv, ρT, ρK, ρR | .rowGet a b, nv, ρT, ρK, ρR | .rowHas a b, nv, ρT, ρK, ρR
  | .rowColNameN a b, nv, ρT, ρK, ρR | .tableColNameN a b, nv, ρT, ρK, ρR | .tableRowN a b, nv, ρT, ρK, ρR
  | .tableAddRow a b, nv, ρT, ρK, ρR | .tableStack a b, nv, ρT, ρK, ρR | .tableHConcat a b, nv, ρT, ρK, ρR
  | .tableDrop a b, nv, ρT, ρK, ρR | .setRef a b, nv, ρT, ρK, ρR | .rawArrayOf _ a b, nv, ρT, ρK, ρR
  | .rawArrayGet a b, nv, ρT, ρK, ρR | .asTag _ a b, nv, ρT, ρK, ρR | .seq a b, nv, ρT, ρK, ρR
  | .tryCatch a b, nv, ρT, ρK, ρR | .refineCheck _ _ a b, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ a nv ρT ρK ρR,
      noFreeBvars_renameAllExpr Δ b nv ρT ρK ρR]
  | .let_ _ a b, nv, ρT, ρK, ρR | .refineCast _ _ a b, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ a nv ρT ρK ρR,
      noFreeBvars_renameAllExpr Δ b (nv + 1) ρT ρK ρR]
  | .tableCell a b c, nv, ρT, ρK, ρR | .tableCellIndex a b c, nv, ρT, ρK, ρR
  | .tableReplaceCol a b c, nv, ρT, ρK, ρR | .tableRename a b c, nv, ρT, ρK, ρR
  | .rawArraySet a b c, nv, ρT, ρK, ρR | .if_ a b c, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ a nv ρT ρK ρR,
      noFreeBvars_renameAllExpr Δ b nv ρT ρK ρR, noFreeBvars_renameAllExpr Δ c nv ρT ρK ρR]
  | .tableRow tbl args, nv, ρT, ρK, ρR | .tableSelect tbl args, nv, ρT, ρK, ρR | .app tbl args, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ tbl nv ρT ρK ρR,
      noFreeBvarsList_renameAllExprList Δ args nv ρT ρK ρR]
  | .tableLit _ _ _ rs, nv, ρT, ρK, ρR => noFreeBvarsRows_renameAllExprRows Δ rs nv ρT ρK ρR
  | .cases_ adtId _ _ s brs eb, nv, ρT, ρK, ρR => by
    simp [renameAllExpr, noFreeBvars, noFreeBvars_renameAllExpr Δ s nv ρT ρK ρR,
      noFreeBvarsBranches_renameAllExprBranches Δ adtId brs nv ρT ρK ρR,
      noFreeBvarsOpt_renameAllExprOpt Δ eb nv ρT ρK ρR]

theorem noFreeBvarsList_renameAllExprList (Δ : Adts) :
    ∀ (es : List Expr) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsList Δ nv (renameAllExprList ρT ρK ρR es) = noFreeBvarsList Δ nv es
  | [], _, _, _, _ => rfl
  | e :: es, nv, ρT, ρK, ρR => by
    simp [renameAllExprList, noFreeBvarsList, noFreeBvars_renameAllExpr Δ e nv ρT ρK ρR,
      noFreeBvarsList_renameAllExprList Δ es nv ρT ρK ρR]

theorem noFreeBvarsFields_renameAllExprFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsFields Δ nv (renameAllExprFields ρT ρK ρR fs) = noFreeBvarsFields Δ nv fs
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, nv, ρT, ρK, ρR => by
    simp [renameAllExprFields, noFreeBvarsFields, noFreeBvars_renameAllExpr Δ e nv ρT ρK ρR,
      noFreeBvarsFields_renameAllExprFields Δ fs nv ρT ρK ρR]

theorem noFreeBvarsRows_renameAllExprRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsRows Δ nv (renameAllExprRows ρT ρK ρR rs) = noFreeBvarsRows Δ nv rs
  | [], _, _, _, _ => rfl
  | r :: rs, nv, ρT, ρK, ρR => by
    simp [renameAllExprRows, noFreeBvarsRows, noFreeBvarsList_renameAllExprList Δ r nv ρT ρK ρR,
      noFreeBvarsRows_renameAllExprRows Δ rs nv ρT ρK ρR]

theorem noFreeBvarsBranches_renameAllExprBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsBranches Δ nv adtId (renameAllExprBranches ρT ρK ρR bs) = noFreeBvarsBranches Δ nv adtId bs
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, nv, ρT, ρK, ρR => by
    simp [renameAllExprBranches, noFreeBvarsBranches,
      noFreeBvars_renameAllExpr Δ b (nv + branchArity Δ adtId vi) ρT ρK ρR,
      noFreeBvarsBranches_renameAllExprBranches Δ adtId bs nv ρT ρK ρR]

theorem noFreeBvarsOpt_renameAllExprOpt (Δ : Adts) :
    ∀ (o : Option Expr) (nv : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsOpt Δ nv (renameAllExprOpt ρT ρK ρR o) = noFreeBvarsOpt Δ nv o
  | none, _, _, _, _ => rfl
  | some e, nv, ρT, ρK, ρR => noFreeBvars_renameAllExpr Δ e nv ρT ρK ρR

theorem noFreeBvarsBodies_renameAllBodies (Δ : Adts) :
    ∀ (bs : List Expr) (nv : Nat) (sig : List RecSig) (nRec : Nat) (ρT ρK ρR : Nat → Nat),
      noFreeBvarsBodies Δ nv (renameAllSig ρT ρK ρR sig) nRec (renameAllBodies sig ρT ρK ρR bs) =
        noFreeBvarsBodies Δ nv sig nRec bs
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, nv, [], nRec, ρT, ρK, ρR => by
    have ih := noFreeBvarsBodies_renameAllBodies Δ bs nv [] nRec ρT ρK ρR
    dsimp only [renameAllSig] at ih
    dsimp only [renameAllSig, renameAllBodies, noFreeBvarsBodies]
    rw [noFreeBvars_renameAllExpr Δ b (nv + nRec) ρT ρK ρR, ih]
  | b :: bs, nv, (pbs, ps, _) :: ss, nRec, ρT, ρK, ρR => by
    dsimp only [renameAllSig, renameAllBodies]
    rcases liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [noFreeBvarsBodies, renameAllList_length_eq,
      noFreeBvars_renameAllExpr Δ b (nv + (ps.length + nRec)) ρT' ρK' ρR',
      noFreeBvarsBodies_renameAllBodies Δ bs nv ss nRec ρT ρK ρR]
end

mutual
theorem noFreeBvars_substAllExpr (Δ : Adts) :
    ∀ (e : Expr) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvars Δ nv (substAllExpr σT σK σR e) = noFreeBvars Δ nv e
  | .bvar _, _, _, _, _ | .gvar _, _, _, _, _ | .lit _, _, _, _, _
  | .refVal _, _, _, _, _ | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .lam ps b, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, substAllList_length_eq, noFreeBvars_substAllExpr Δ b (nv + ps.length) σT σK σR]
  | .recLam sig bs _ _, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, substAllSig_length,
      noFreeBvarsBodies_substAllBodies Δ bs nv sig sig.length σT σK σR]
  | .letrec sig bs b, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, substAllSig_length,
      noFreeBvarsBodies_substAllBodies Δ bs nv sig sig.length σT σK σR,
      noFreeBvars_substAllExpr Δ b (nv + sig.length) σT σK σR]
  | .methVal _ b, nv, σT, σK, σR => noFreeBvars_substAllExpr Δ b (nv + 1) σT σK σR
  | .tyLam b, nv, σT, σK, σR =>
    noFreeBvars_substAllExpr Δ b nv (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR)
  | .keyLam _ b, nv, σT, σK, σR =>
    noFreeBvars_substAllExpr Δ b nv (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR)
  | .rowLam _ b, nv, σT, σK, σR =>
    noFreeBvars_substAllExpr Δ b nv (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR)
  | .fold _ x, nv, σT, σK, σR | .unfold x, nv, σT, σK, σR | .tyApp x _, nv, σT, σK, σR
  | .keyApp x _, nv, σT, σK, σR | .rowApp x _, nv, σT, σK, σR | .tupleGet x _, nv, σT, σK, σR
  | .instFields x _, nv, σT, σK, σR | .getField x _, nv, σT, σK, σR | .getFieldDirect x _, nv, σT, σK, σR
  | .rowColCount x, nv, σT, σK, σR | .tableEmpty1 x _, nv, σT, σK, σR | .tableEmptyFromRow x, nv, σT, σK, σR
  | .tableLen x, nv, σT, σK, σR | .tableColCount x, nv, σT, σK, σR | .tableEmpty x, nv, σT, σK, σR
  | .allocRef _ x, nv, σT, σK, σR | .deref x, nv, σT, σK, σR | .rawArrayLen x, nv, σT, σK, σR
  | .isAdt _ x, nv, σT, σK, σR | .isVariant _ _ x, nv, σT, σK, σR | .sub x _, nv, σT, σK, σR
  | .raise x, nv, σT, σK, σR => noFreeBvars_substAllExpr Δ x nv σT σK σR
  | .tuple _ es, nv, σT, σK, σR | .rawArrayLit _ es, nv, σT, σK, σR | .adtCtor _ _ _ _ es, nv, σT, σK, σR
  | .primApp _ es, nv, σT, σK, σR | .eqStep _ _ _ es, nv, σT, σK, σR =>
    noFreeBvarsList_substAllExprList Δ es nv σT σK σR
  | .record _ fs, nv, σT, σK, σR | .rowLit _ fs, nv, σT, σK, σR =>
    noFreeBvarsFields_substAllExprFields Δ fs nv σT σK σR
  | .recExtend base upd, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ base nv σT σK σR,
      noFreeBvarsFields_substAllExprFields Δ upd nv σT σK σR]
  | .rowLit1 a b, nv, σT, σK, σR | .rowGet a b, nv, σT, σK, σR | .rowHas a b, nv, σT, σK, σR
  | .rowColNameN a b, nv, σT, σK, σR | .tableColNameN a b, nv, σT, σK, σR | .tableRowN a b, nv, σT, σK, σR
  | .tableAddRow a b, nv, σT, σK, σR | .tableStack a b, nv, σT, σK, σR | .tableHConcat a b, nv, σT, σK, σR
  | .tableDrop a b, nv, σT, σK, σR | .setRef a b, nv, σT, σK, σR | .rawArrayOf _ a b, nv, σT, σK, σR
  | .rawArrayGet a b, nv, σT, σK, σR | .asTag _ a b, nv, σT, σK, σR | .seq a b, nv, σT, σK, σR
  | .tryCatch a b, nv, σT, σK, σR | .refineCheck _ _ a b, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ a nv σT σK σR,
      noFreeBvars_substAllExpr Δ b nv σT σK σR]
  | .let_ _ a b, nv, σT, σK, σR | .refineCast _ _ a b, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ a nv σT σK σR,
      noFreeBvars_substAllExpr Δ b (nv + 1) σT σK σR]
  | .tableCell a b c, nv, σT, σK, σR | .tableCellIndex a b c, nv, σT, σK, σR
  | .tableReplaceCol a b c, nv, σT, σK, σR | .tableRename a b c, nv, σT, σK, σR
  | .rawArraySet a b c, nv, σT, σK, σR | .if_ a b c, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ a nv σT σK σR,
      noFreeBvars_substAllExpr Δ b nv σT σK σR, noFreeBvars_substAllExpr Δ c nv σT σK σR]
  | .tableRow tbl args, nv, σT, σK, σR | .tableSelect tbl args, nv, σT, σK, σR | .app tbl args, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ tbl nv σT σK σR,
      noFreeBvarsList_substAllExprList Δ args nv σT σK σR]
  | .tableLit _ _ _ rs, nv, σT, σK, σR => noFreeBvarsRows_substAllExprRows Δ rs nv σT σK σR
  | .cases_ adtId _ _ s brs eb, nv, σT, σK, σR => by
    simp [substAllExpr, noFreeBvars, noFreeBvars_substAllExpr Δ s nv σT σK σR,
      noFreeBvarsBranches_substAllExprBranches Δ adtId brs nv σT σK σR,
      noFreeBvarsOpt_substAllExprOpt Δ eb nv σT σK σR]

theorem noFreeBvarsList_substAllExprList (Δ : Adts) :
    ∀ (es : List Expr) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsList Δ nv (substAllExprList σT σK σR es) = noFreeBvarsList Δ nv es
  | [], _, _, _, _ => rfl
  | e :: es, nv, σT, σK, σR => by
    simp [substAllExprList, noFreeBvarsList, noFreeBvars_substAllExpr Δ e nv σT σK σR,
      noFreeBvarsList_substAllExprList Δ es nv σT σK σR]

theorem noFreeBvarsFields_substAllExprFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsFields Δ nv (substAllExprFields σT σK σR fs) = noFreeBvarsFields Δ nv fs
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, nv, σT, σK, σR => by
    simp [substAllExprFields, noFreeBvarsFields, noFreeBvars_substAllExpr Δ e nv σT σK σR,
      noFreeBvarsFields_substAllExprFields Δ fs nv σT σK σR]

theorem noFreeBvarsRows_substAllExprRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsRows Δ nv (substAllExprRows σT σK σR rs) = noFreeBvarsRows Δ nv rs
  | [], _, _, _, _ => rfl
  | r :: rs, nv, σT, σK, σR => by
    simp [substAllExprRows, noFreeBvarsRows, noFreeBvarsList_substAllExprList Δ r nv σT σK σR,
      noFreeBvarsRows_substAllExprRows Δ rs nv σT σK σR]

theorem noFreeBvarsBranches_substAllExprBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsBranches Δ nv adtId (substAllExprBranches σT σK σR bs) = noFreeBvarsBranches Δ nv adtId bs
  | [], _, _, _, _ => rfl
  | (vi, b) :: bs, nv, σT, σK, σR => by
    simp [substAllExprBranches, noFreeBvarsBranches,
      noFreeBvars_substAllExpr Δ b (nv + branchArity Δ adtId vi) σT σK σR,
      noFreeBvarsBranches_substAllExprBranches Δ adtId bs nv σT σK σR]

theorem noFreeBvarsOpt_substAllExprOpt (Δ : Adts) :
    ∀ (o : Option Expr) (nv : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsOpt Δ nv (substAllExprOpt σT σK σR o) = noFreeBvarsOpt Δ nv o
  | none, _, _, _, _ => rfl
  | some e, nv, σT, σK, σR => noFreeBvars_substAllExpr Δ e nv σT σK σR

theorem noFreeBvarsBodies_substAllBodies (Δ : Adts) :
    ∀ (bs : List Expr) (nv : Nat) (sig : List RecSig) (nRec : Nat) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noFreeBvarsBodies Δ nv (substAllSig σT σK σR sig) nRec (substAllBodies sig σT σK σR bs) =
        noFreeBvarsBodies Δ nv sig nRec bs
  | [], _, _, _, _, _, _ => rfl
  | b :: bs, nv, [], nRec, σT, σK, σR => by
    have ih := noFreeBvarsBodies_substAllBodies Δ bs nv [] nRec σT σK σR
    dsimp only [substAllSig] at ih
    dsimp only [substAllSig, substAllBodies, noFreeBvarsBodies]
    rw [noFreeBvars_substAllExpr Δ b (nv + nRec) σT σK σR, ih]
  | b :: bs, nv, (pbs, ps, _) :: ss, nRec, σT, σK, σR => by
    dsimp only [substAllSig, substAllBodies]
    rcases liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    simp [noFreeBvarsBodies, substAllList_length_eq,
      noFreeBvars_substAllExpr Δ b (nv + (ps.length + nRec)) σT' σK' σR',
      noFreeBvarsBodies_substAllBodies Δ bs nv ss nRec σT σK σR]
end

theorem noFreeBvars_applyPolyArgsExpr (Δ : Adts) :
    ∀ (pbs : List PolyBinder) (pas : List PolyArg) (e : Expr) (nv : Nat),
      noFreeBvars Δ nv (applyPolyArgsExpr pbs pas e) = noFreeBvars Δ nv e
  | .ty :: bs, .ty a0 :: args, e, nv => by
    unfold applyPolyArgsExpr
    rcases liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT', σK', σR'⟩
    rw [noFreeBvars_applyPolyArgsExpr Δ (substPolyBinders ColKey.kvar bs) args _ nv,
      noFreeBvars_substAllExpr Δ e nv σT' σK' σR']
  | .key _ :: bs, .key k0 :: args, e, nv => by
    unfold applyPolyArgsExpr
    rcases liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT', σK', σR'⟩
    rw [noFreeBvars_applyPolyArgsExpr Δ (substPolyBinders (substKeyEnv0 k0) bs) args _ nv,
      noFreeBvars_substAllExpr Δ e nv σT' σK' σR']
  | .row _ :: bs, .row s0 :: args, e, nv => by
    unfold applyPolyArgsExpr
    rcases liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT', σK', σR'⟩
    rw [noFreeBvars_applyPolyArgsExpr Δ (substPolyBinders ColKey.kvar bs) args _ nv,
      noFreeBvars_substAllExpr Δ e nv σT' σK' σR']
  | [], _, _, _ => by simp [applyPolyArgsExpr]
  | _ :: _, [], _, _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .key _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .row _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .ty _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .row _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .ty _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .key _ :: _, _, _ => by simp [applyPolyArgsExpr]
termination_by _ pas _ _ => pas.length

private theorem liftRen_lt_bound {nv nv' : Nat} (k : Nat) {ρ : Nat → Nat}
    (h : ∀ i < nv, ρ i < nv') : ∀ i < nv + k, liftRen k ρ i < nv' + k := by
  intro i hi
  unfold liftRen
  split
  · omega
  · rename_i hnk
    have hsub : i - k < nv := by omega
    have hlt := h (i - k) hsub
    omega

mutual
theorem noFreeBvars_rename (Δ : Adts) :
    ∀ (e : Expr) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvars Δ nv e = true → noFreeBvars Δ nv' (rename Δ ρ e) = true
  | .bvar i, _, _, _, hρ, h => by
    simp only [rename, noFreeBvars, decide_eq_true_eq] at h ⊢
    exact hρ i h
  | .gvar _, _, _, _, _, _ | .lit _, _, _, _, _, _ | .refVal _, _, _, _, _, _
  | .arrVal _, _, _, _, _, _ | .allocUninit _, _, _, _, _, _ => rfl
  | .lam ps b, _, _, _, hρ, h =>
    noFreeBvars_rename Δ b (liftRen_lt_bound ps.length hρ) h
  | .recLam sig bs _ _, _, _, _, hρ, h =>
    noFreeBvarsBodies_rename Δ bs sig sig.length hρ h
  | .letrec sig bs b, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvarsBodies_rename Δ bs sig sig.length hρ h.1,
      noFreeBvars_rename Δ b (liftRen_lt_bound sig.length hρ) h.2]
  | .methVal _ b, _, _, _, hρ, h =>
    noFreeBvars_rename Δ b (liftRen_lt_bound 1 hρ) h
  | .tyLam x, _, _, _, hρ, h | .keyLam _ x, _, _, _, hρ, h | .rowLam _ x, _, _, _, hρ, h
  | .fold _ x, _, _, _, hρ, h | .unfold x, _, _, _, hρ, h | .tyApp x _, _, _, _, hρ, h
  | .keyApp x _, _, _, _, hρ, h | .rowApp x _, _, _, _, hρ, h | .tupleGet x _, _, _, _, hρ, h
  | .instFields x _, _, _, _, hρ, h | .getField x _, _, _, _, hρ, h | .getFieldDirect x _, _, _, _, hρ, h
  | .rowColCount x, _, _, _, hρ, h | .tableEmpty1 x _, _, _, _, hρ, h | .tableEmptyFromRow x, _, _, _, hρ, h
  | .tableLen x, _, _, _, hρ, h | .tableColCount x, _, _, _, hρ, h | .tableEmpty x, _, _, _, hρ, h
  | .allocRef _ x, _, _, _, hρ, h | .deref x, _, _, _, hρ, h | .rawArrayLen x, _, _, _, hρ, h
  | .isAdt _ x, _, _, _, hρ, h | .isVariant _ _ x, _, _, _, hρ, h | .sub x _, _, _, _, hρ, h
  | .raise x, _, _, _, hρ, h =>
    noFreeBvars_rename Δ x hρ h
  | .tuple _ es, _, _, _, hρ, h | .rawArrayLit _ es, _, _, _, hρ, h | .adtCtor _ _ _ _ es, _, _, _, hρ, h
  | .primApp _ es, _, _, _, hρ, h | .eqStep _ _ _ es, _, _, _, hρ, h =>
    noFreeBvarsList_rename Δ es hρ h
  | .record _ fs, _, _, _, hρ, h | .rowLit _ fs, _, _, _, hρ, h =>
    noFreeBvarsFields_rename Δ fs hρ h
  | .recExtend base upd, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvars_rename Δ base hρ h.1, noFreeBvarsFields_rename Δ upd hρ h.2]
  | .rowLit1 a b, _, _, _, hρ, h | .rowGet a b, _, _, _, hρ, h | .rowHas a b, _, _, _, hρ, h
  | .rowColNameN a b, _, _, _, hρ, h | .tableColNameN a b, _, _, _, hρ, h | .tableRowN a b, _, _, _, hρ, h
  | .tableAddRow a b, _, _, _, hρ, h | .tableStack a b, _, _, _, hρ, h | .tableHConcat a b, _, _, _, hρ, h
  | .tableDrop a b, _, _, _, hρ, h | .setRef a b, _, _, _, hρ, h | .rawArrayOf _ a b, _, _, _, hρ, h
  | .rawArrayGet a b, _, _, _, hρ, h | .asTag _ a b, _, _, _, hρ, h | .seq a b, _, _, _, hρ, h
  | .tryCatch a b, _, _, _, hρ, h | .refineCheck _ _ a b, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvars_rename Δ a hρ h.1, noFreeBvars_rename Δ b hρ h.2]
  | .let_ _ a b, _, _, _, hρ, h | .refineCast _ _ a b, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvars_rename Δ a hρ h.1,
      noFreeBvars_rename Δ b (liftRen_lt_bound 1 hρ) h.2]
  | .tableCell a b c, _, _, _, hρ, h | .tableCellIndex a b c, _, _, _, hρ, h
  | .tableReplaceCol a b c, _, _, _, hρ, h | .tableRename a b c, _, _, _, hρ, h
  | .rawArraySet a b c, _, _, _, hρ, h | .if_ a b c, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvars_rename Δ a hρ h.1.1,
      noFreeBvars_rename Δ b hρ h.1.2, noFreeBvars_rename Δ c hρ h.2]
  | .tableRow tbl args, _, _, _, hρ, h | .tableSelect tbl args, _, _, _, hρ, h | .app tbl args, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, noFreeBvars_rename Δ tbl hρ h.1, noFreeBvarsList_rename Δ args hρ h.2]
  | .tableLit _ _ _ rs, _, _, _, hρ, h => noFreeBvarsRows_rename Δ rs hρ h
  | .cases_ adtId _ _ s brs eb, _, _, _, hρ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [rename, noFreeBvars, h.1.1.1, noFreeBvars_rename Δ s hρ h.1.1.2,
      noFreeBvarsBranches_rename Δ adtId brs hρ h.1.2,
      noFreeBvarsOpt_rename Δ eb hρ h.2]

theorem noFreeBvarsList_rename (Δ : Adts) :
    ∀ (es : List Expr) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsList Δ nv es = true → noFreeBvarsList Δ nv' (renameExprs Δ ρ es) = true
  | [], _, _, _, _, _ => rfl
  | e :: es, _, _, _, hρ, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h
    simp [renameExprs, noFreeBvarsList, noFreeBvars_rename Δ e hρ h.1, noFreeBvarsList_rename Δ es hρ h.2]

theorem noFreeBvarsFields_rename (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsFields Δ nv fs = true → noFreeBvarsFields Δ nv' (renameFields Δ ρ fs) = true
  | [], _, _, _, _, _ => rfl
  | (_, e) :: fs, _, _, _, hρ, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    simp [renameFields, noFreeBvarsFields, noFreeBvars_rename Δ e hρ h.1, noFreeBvarsFields_rename Δ fs hρ h.2]

theorem noFreeBvarsRows_rename (Δ : Adts) :
    ∀ (rs : List (List Expr)) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsRows Δ nv rs = true → noFreeBvarsRows Δ nv' (renameRows Δ ρ rs) = true
  | [], _, _, _, _, _ => rfl
  | r :: rs, _, _, _, hρ, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h
    simp [renameRows, noFreeBvarsRows, noFreeBvarsList_rename Δ r hρ h.1, noFreeBvarsRows_rename Δ rs hρ h.2]

theorem noFreeBvarsBranches_rename (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsBranches Δ nv adtId bs = true →
      noFreeBvarsBranches Δ nv' adtId (renameBranches Δ adtId ρ bs) = true
  | [], _, _, _, _, _ => rfl
  | (vi, b) :: bs, _, _, _, hρ, h => by
    simp only [noFreeBvarsBranches, Bool.and_eq_true] at h
    simp [renameBranches, noFreeBvarsBranches,
      noFreeBvars_rename Δ b (liftRen_lt_bound (branchArity Δ adtId vi) hρ) h.1,
      noFreeBvarsBranches_rename Δ adtId bs hρ h.2]

theorem noFreeBvarsOpt_rename (Δ : Adts) :
    ∀ (o : Option Expr) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsOpt Δ nv o = true → noFreeBvarsOpt Δ nv' (renameOpt Δ ρ o) = true
  | none, _, _, _, _, _ => rfl
  | some e, _, _, _, hρ, h => noFreeBvars_rename Δ e hρ h

theorem noFreeBvarsBodies_rename (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {nv nv' : Nat} {ρ : Nat → Nat},
      (∀ i < nv, ρ i < nv') → noFreeBvarsBodies Δ nv sig nRec bs = true →
      noFreeBvarsBodies Δ nv' sig nRec (renameBodies Δ sig nRec ρ bs) = true
  | [], _, _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, _, _, _, hρ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [renameBodies, noFreeBvarsBodies,
      noFreeBvars_rename Δ b (liftRen_lt_bound nRec hρ) h.1,
      noFreeBvarsBodies_rename Δ bs [] nRec hρ h.2]
  | b :: bs, (_, ps, _) :: ss, nRec, _, _, _, hρ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [renameBodies, noFreeBvarsBodies,
      noFreeBvars_rename Δ b (liftRen_lt_bound (ps.length + nRec) hρ) h.1,
      noFreeBvarsBodies_rename Δ bs ss nRec hρ h.2]
end

private theorem liftN_noFreeBvars (Δ : Adts) {nv nv' : Nat} (k : Nat) {σ : Nat → Expr}
    (h : ∀ i < nv, noFreeBvars Δ nv' (σ i) = true) :
    ∀ i < nv + k, noFreeBvars Δ (nv' + k) (liftN Δ k σ i) = true := by
  intro i hi
  unfold liftN
  split
  · rename_i hik
    simp only [noFreeBvars, decide_eq_true_eq]
    omega
  · rename_i hnk
    have hsub : i - k < nv := by omega
    exact noFreeBvars_rename Δ (σ (i - k)) (fun j hj => by omega) (h (i - k) hsub)

private theorem shiftAllSubstEnv_noFreeBvars (Δ : Adts) {nv nv' : Nat} (dt dk dr : Nat) {σ : Nat → Expr}
    (h : ∀ i < nv, noFreeBvars Δ nv' (σ i) = true) :
    ∀ i < nv, noFreeBvars Δ nv' (shiftAllSubstEnv dt dk dr σ i) = true := by
  intro i hi
  unfold shiftAllSubstEnv shiftAllExpr
  rw [noFreeBvars_renameAllExpr]
  exact h i hi

private theorem shiftEnvByBinders_noFreeBvars (Δ : Adts) {nv nv' : Nat} :
    ∀ (pbs : List PolyBinder) {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      ∀ i < nv, noFreeBvars Δ nv' (shiftEnvByBinders pbs σ i) = true
  | [], _, h => h
  | .ty :: bs, _, h => shiftEnvByBinders_noFreeBvars Δ bs (shiftAllSubstEnv_noFreeBvars Δ 1 0 0 h)
  | .key _ :: bs, _, h => shiftEnvByBinders_noFreeBvars Δ bs (shiftAllSubstEnv_noFreeBvars Δ 0 1 0 h)
  | .row _ :: bs, _, h => shiftEnvByBinders_noFreeBvars Δ bs (shiftAllSubstEnv_noFreeBvars Δ 0 0 1 h)

mutual
theorem noFreeBvars_subst (Δ : Adts) :
    ∀ (e : Expr) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvars Δ nv e = true → noFreeBvars Δ nv' (subst Δ σ e) = true
  | .bvar i, _, _, _, hσ, h => by
    simp only [noFreeBvars, decide_eq_true_eq] at h
    exact hσ i h
  | .gvar _, _, _, _, _, _ | .lit _, _, _, _, _, _ | .refVal _, _, _, _, _, _
  | .arrVal _, _, _, _, _, _ | .allocUninit _, _, _, _, _, _ => rfl
  | .lam ps b, _, _, _, hσ, h =>
    noFreeBvars_subst Δ b (liftN_noFreeBvars Δ ps.length hσ) h
  | .recLam sig bs _ _, _, _, _, hσ, h =>
    noFreeBvarsBodies_subst Δ bs sig sig.length hσ h
  | .letrec sig bs b, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvarsBodies_subst Δ bs sig sig.length hσ h.1,
      noFreeBvars_subst Δ b (liftN_noFreeBvars Δ sig.length hσ) h.2]
  | .methVal _ b, _, _, _, hσ, h =>
    noFreeBvars_subst Δ b (liftN_noFreeBvars Δ 1 hσ) h
  | .tyLam b, _, _, _, hσ, h =>
    noFreeBvars_subst Δ b (shiftAllSubstEnv_noFreeBvars Δ 1 0 0 hσ) h
  | .keyLam _ b, _, _, _, hσ, h =>
    noFreeBvars_subst Δ b (shiftAllSubstEnv_noFreeBvars Δ 0 1 0 hσ) h
  | .rowLam _ b, _, _, _, hσ, h =>
    noFreeBvars_subst Δ b (shiftAllSubstEnv_noFreeBvars Δ 0 0 1 hσ) h
  | .fold _ x, _, _, _, hσ, h | .unfold x, _, _, _, hσ, h | .tyApp x _, _, _, _, hσ, h
  | .keyApp x _, _, _, _, hσ, h | .rowApp x _, _, _, _, hσ, h | .tupleGet x _, _, _, _, hσ, h
  | .instFields x _, _, _, _, hσ, h | .getField x _, _, _, _, hσ, h | .getFieldDirect x _, _, _, _, hσ, h
  | .rowColCount x, _, _, _, hσ, h | .tableEmpty1 x _, _, _, _, hσ, h | .tableEmptyFromRow x, _, _, _, hσ, h
  | .tableLen x, _, _, _, hσ, h | .tableColCount x, _, _, _, hσ, h | .tableEmpty x, _, _, _, hσ, h
  | .allocRef _ x, _, _, _, hσ, h | .deref x, _, _, _, hσ, h | .rawArrayLen x, _, _, _, hσ, h
  | .isAdt _ x, _, _, _, hσ, h | .isVariant _ _ x, _, _, _, hσ, h | .sub x _, _, _, _, hσ, h
  | .raise x, _, _, _, hσ, h =>
    noFreeBvars_subst Δ x hσ h
  | .tuple _ es, _, _, _, hσ, h | .rawArrayLit _ es, _, _, _, hσ, h | .adtCtor _ _ _ _ es, _, _, _, hσ, h
  | .primApp _ es, _, _, _, hσ, h | .eqStep _ _ _ es, _, _, _, hσ, h =>
    noFreeBvarsList_subst Δ es hσ h
  | .record _ fs, _, _, _, hσ, h | .rowLit _ fs, _, _, _, hσ, h =>
    noFreeBvarsFields_subst Δ fs hσ h
  | .recExtend base upd, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvars_subst Δ base hσ h.1, noFreeBvarsFields_subst Δ upd hσ h.2]
  | .rowLit1 a b, _, _, _, hσ, h | .rowGet a b, _, _, _, hσ, h | .rowHas a b, _, _, _, hσ, h
  | .rowColNameN a b, _, _, _, hσ, h | .tableColNameN a b, _, _, _, hσ, h | .tableRowN a b, _, _, _, hσ, h
  | .tableAddRow a b, _, _, _, hσ, h | .tableStack a b, _, _, _, hσ, h | .tableHConcat a b, _, _, _, hσ, h
  | .tableDrop a b, _, _, _, hσ, h | .setRef a b, _, _, _, hσ, h | .rawArrayOf _ a b, _, _, _, hσ, h
  | .rawArrayGet a b, _, _, _, hσ, h | .asTag _ a b, _, _, _, hσ, h | .seq a b, _, _, _, hσ, h
  | .tryCatch a b, _, _, _, hσ, h | .refineCheck _ _ a b, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvars_subst Δ a hσ h.1, noFreeBvars_subst Δ b hσ h.2]
  | .let_ _ a b, _, _, _, hσ, h | .refineCast _ _ a b, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvars_subst Δ a hσ h.1,
      noFreeBvars_subst Δ b (liftN_noFreeBvars Δ 1 hσ) h.2]
  | .tableCell a b c, _, _, _, hσ, h | .tableCellIndex a b c, _, _, _, hσ, h
  | .tableReplaceCol a b c, _, _, _, hσ, h | .tableRename a b c, _, _, _, hσ, h
  | .rawArraySet a b c, _, _, _, hσ, h | .if_ a b c, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvars_subst Δ a hσ h.1.1,
      noFreeBvars_subst Δ b hσ h.1.2, noFreeBvars_subst Δ c hσ h.2]
  | .tableRow tbl args, _, _, _, hσ, h | .tableSelect tbl args, _, _, _, hσ, h | .app tbl args, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, noFreeBvars_subst Δ tbl hσ h.1, noFreeBvarsList_subst Δ args hσ h.2]
  | .tableLit _ _ _ rs, _, _, _, hσ, h => noFreeBvarsRows_subst Δ rs hσ h
  | .cases_ adtId _ _ s brs eb, _, _, _, hσ, h => by
    simp only [noFreeBvars, Bool.and_eq_true] at h
    simp [subst, noFreeBvars, h.1.1.1, noFreeBvars_subst Δ s hσ h.1.1.2,
      noFreeBvarsBranches_subst Δ adtId brs hσ h.1.2,
      noFreeBvarsOpt_subst Δ eb hσ h.2]

theorem noFreeBvarsList_subst (Δ : Adts) :
    ∀ (es : List Expr) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsList Δ nv es = true → noFreeBvarsList Δ nv' (substExprs Δ σ es) = true
  | [], _, _, _, _, _ => rfl
  | e :: es, _, _, _, hσ, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h
    simp [substExprs, noFreeBvarsList, noFreeBvars_subst Δ e hσ h.1, noFreeBvarsList_subst Δ es hσ h.2]

theorem noFreeBvarsFields_subst (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsFields Δ nv fs = true → noFreeBvarsFields Δ nv' (substFields Δ σ fs) = true
  | [], _, _, _, _, _ => rfl
  | (_, e) :: fs, _, _, _, hσ, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    simp [substFields, noFreeBvarsFields, noFreeBvars_subst Δ e hσ h.1, noFreeBvarsFields_subst Δ fs hσ h.2]

theorem noFreeBvarsRows_subst (Δ : Adts) :
    ∀ (rs : List (List Expr)) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsRows Δ nv rs = true → noFreeBvarsRows Δ nv' (substRows Δ σ rs) = true
  | [], _, _, _, _, _ => rfl
  | r :: rs, _, _, _, hσ, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h
    simp [substRows, noFreeBvarsRows, noFreeBvarsList_subst Δ r hσ h.1, noFreeBvarsRows_subst Δ rs hσ h.2]

theorem noFreeBvarsBranches_subst (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsBranches Δ nv adtId bs = true →
      noFreeBvarsBranches Δ nv' adtId (substBranches Δ adtId σ bs) = true
  | [], _, _, _, _, _ => rfl
  | (vi, b) :: bs, _, _, _, hσ, h => by
    simp only [noFreeBvarsBranches, Bool.and_eq_true] at h
    simp [substBranches, noFreeBvarsBranches,
      noFreeBvars_subst Δ b (liftN_noFreeBvars Δ (branchArity Δ adtId vi) hσ) h.1,
      noFreeBvarsBranches_subst Δ adtId bs hσ h.2]

theorem noFreeBvarsOpt_subst (Δ : Adts) :
    ∀ (o : Option Expr) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsOpt Δ nv o = true → noFreeBvarsOpt Δ nv' (substOpt Δ σ o) = true
  | none, _, _, _, _, _ => rfl
  | some e, _, _, _, hσ, h => noFreeBvars_subst Δ e hσ h

theorem noFreeBvarsBodies_subst (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {nv nv' : Nat} {σ : Nat → Expr},
      (∀ i < nv, noFreeBvars Δ nv' (σ i) = true) →
      noFreeBvarsBodies Δ nv sig nRec bs = true →
      noFreeBvarsBodies Δ nv' sig nRec (substBodies Δ sig nRec σ bs) = true
  | [], _, _, _, _, _, _, _ => rfl
  | b :: bs, [], nRec, _, _, _, hσ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [substBodies, noFreeBvarsBodies,
      noFreeBvars_subst Δ b (liftN_noFreeBvars Δ nRec hσ) h.1,
      noFreeBvarsBodies_subst Δ bs [] nRec hσ h.2]
  | b :: bs, (pbs, ps, _) :: ss, nRec, _, _, _, hσ, h => by
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    simp [substBodies, noFreeBvarsBodies,
      noFreeBvars_subst Δ b (liftN_noFreeBvars Δ (ps.length + nRec) (shiftEnvByBinders_noFreeBvars Δ pbs hσ)) h.1,
      noFreeBvarsBodies_subst Δ bs ss nRec hσ h.2]
end

theorem noFreeBvars_substList (Δ : Adts) {vs : List Expr} {k : Nat} {e : Expr}
    (hlen : vs.length = k)
    (hvs : noFreeBvarsList Δ 0 vs = true)
    (he : noFreeBvars Δ k e = true) :
    noFreeBvars Δ 0 (substList Δ vs e) = true := by
  refine noFreeBvars_subst Δ e (fun i hi => ?_) he
  have hi' : i < vs.length := by omega
  unfold substEnv
  simp only [hi', ↓reduceDIte]
  exact noFreeBvarsList_forall.mp hvs vs[i] (List.getElem_mem hi')

theorem hasType_to_trivial {Δ : Adts} {D : Defs} {ST : StoreTy} [RI : RefineTypeInv] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ e T →
      @HasType Δ D ST trivialRefineInv tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ e T _ => @HasType Δ D ST trivialRefineInv tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => @HasTypeArgs Δ D ST trivialRefineInv tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => @HasTypeFields Δ D ST trivialRefineInv tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => @HasTypeRows Δ D ST trivialRefineInv tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => @HasTypeSelectCols Δ D ST trivialRefineInv tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => @HasTypeBodies Δ D ST trivialRefineInv tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ =>
      @HasTypeBranches Δ D ST trivialRefineInv tvars ΓK ΓR Γ adt tyArgs retTy branches)
  let _ : RefineTypeInv := trivialRefineInv
  apply hrec
  case t_bvar => intro _ _ _ _ _ _ hg; exact .t_bvar hg
  case t_gvar => intro _ _ _ _ _ _ hd hf hs; exact .t_gvar hd hf hs
  case t_lit_num => intros; exact .t_lit_num
  case t_lit_str => intros; exact .t_lit_str
  case t_lit_bool => intros; exact .t_lit_bool
  case t_lit_nothing => intros; exact .t_lit_nothing
  case t_lam => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_lam h1 h2 ih
  case t_recLam => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ ih; exact .t_recLam h1 h2 h3 h4 h5 h6 h7 ih
  case t_letrec => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_letrec h1 h2 h3 ih1 ih2
  case t_methVal => intro _ _ _ _ _ _ _ h1 hv h2 hc _ ih; exact .t_methVal h1 hv h2 hc ih
  case t_tyLam => intro _ _ _ _ _ _ hp _ ih; exact .t_tyLam hp ih
  case t_tyApp => intro _ _ _ _ _ _ _ _ h1 h2 h3 ih; exact .t_tyApp ih h1 h2 h3
  case t_keyLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_keyLam hp hw ih
  case t_keyApp => intro _ _ _ _ _ _ _ _ _ hw ha ih; exact .t_keyApp ih hw ha
  case t_rowLam => intro _ _ _ _ _ _ _ hp hw _ ih; exact .t_rowLam hp hw ih
  case t_rowApp => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 ih; exact .t_rowApp ih h1 h2 h3 h4
  case t_fold => intro _ _ _ _ _ _ h1 h2 _ ih; exact .t_fold h1 h2 ih
  case t_unfold => intro _ _ _ _ _ _ _ ih; exact .t_unfold ih
  case t_tuple => intro _ _ _ _ _ _ _ _ ih; exact .t_tuple ih
  case t_tupleGet => intro _ _ _ _ _ _ _ _ _ hg ih; exact .t_tupleGet ih hg
  case t_record => intro _ _ _ _ _ _ _ hd _ ih; exact .t_record hd ih
  case t_record_val => intro _ _ _ _ _ _ _ _ h1 hn h2 h3 h4 _ _ ihRaw ih; exact .t_record_val h1 hn h2 h3 h4 ihRaw ih
  case t_getField => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField ih h1 h2
  case t_getFieldDirect => intro _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getFieldDirect ih h1 h2
  case t_getField_meth => intro _ _ _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_getField_meth ih h1 h2
  case t_getField_open => intro _ _ _ _ _ _ _ _ h1 _ h2 h3 ih; exact .t_getField_open h1 ih h2 h3
  case t_recExtend_rec => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_recExtend_rec h1 ih1 ih2
  case t_recExtend_open => intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_recExtend_open h1 h2 h3 ih1 ih2
  case t_instFields => intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ ih; exact .t_instFields h0 h1 h2 h3 ih
  case t_rowLit => intro _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_rowLit h1 h2 ih
  case t_rowLit1_static => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_static h1 ih1 ih2
  case t_rowLit1_slush => intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowLit1_slush h1 ih1 ih2
  case t_rowGet_static => intro _ _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_rowGet_static h1 h2 ih1 ih2
  case t_rowGet_slush => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowGet_slush ih1 ih2
  case t_rowGet_slush_apart => intro _ _ _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_rowGet_slush_apart h1 ih1 ih2
  case t_rowHas => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowHas ih1 ih2
  case t_rowColCount => intro _ _ _ _ _ _ _ ih; exact .t_rowColCount ih
  case t_rowColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rowColNameN ih1 ih2
  case t_tableLit => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih; exact .t_tableLit h1 h2 h3 h4 h5 ih
  case t_tableEmpty1_static => intro _ _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_static h1 h2 h3 ih
  case t_tableEmpty1_slush => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_tableEmpty1_slush h1 h2 h3 ih
  case t_tableEmptyFromRow => intro _ _ _ _ _ _ _ ih; exact .t_tableEmptyFromRow ih
  case t_tableLen => intro _ _ _ _ _ _ _ ih; exact .t_tableLen ih
  case t_tableColCount => intro _ _ _ _ _ _ _ ih; exact .t_tableColCount ih
  case t_tableColNameN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableColNameN ih1 ih2
  case t_tableRowN => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRowN ih1 ih2
  case t_tableCell_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableCell_static h1 h2 ih1 ih2 ih3
  case t_tableCell_slush => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush ih1 ih2 ih3
  case t_tableCell_slush_apart => intro _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ ih1 ih2 ih3; exact .t_tableCell_slush_apart h1 ih1 ih2 ih3
  case t_tableCellIndex => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_tableCellIndex ih1 ih2 ih3
  case t_tableRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableRow ih1 ih2
  case t_tableEmpty => intro _ _ _ _ _ _ _ ih; exact .t_tableEmpty ih
  case t_tableAddRow => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableAddRow ih1 ih2
  case t_tableStack => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tableStack ih1 ih2
  case t_tableHConcat_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableHConcat_static h1 h2 h3 ih1 ih2
  case t_tableHConcat_slush => intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_tableHConcat_slush h1 ih1 ih2
  case t_tableReplaceCol_static => intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_static h1 h2 h3 ih1 ih2 ih3
  case t_tableReplaceCol_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableReplaceCol_slush h1 h2 ih1 ih2 ih3
  case t_tableDrop_static => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_static h1 h2 ih1 ih2
  case t_tableDrop_slush => intro _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_tableDrop_slush h1 h2 ih1 ih2
  case t_tableRename_static => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3; exact .t_tableRename_static h1 h2 h3 ih1 ih2 ih3
  case t_tableRename_slush => intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3; exact .t_tableRename_slush h1 h2 ih1 ih2 ih3
  case t_tableSelect_static => intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2; exact .t_tableSelect_static h1 h2 h3 h4 ih1 ih2
  case t_tableSelect_slush => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_tableSelect_slush h1 h2 h3 ih1 ih2
  case t_refVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_refVal hloc h1 h2 h3
  case t_allocRef => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_allocRef h1 h2 h3 ih
  case t_allocUninit => intro _ _ _ _ _ h1 h2 h3; exact .t_allocUninit h1 h2 h3
  case t_deref => intro _ _ _ _ _ _ _ ih; exact .t_deref ih
  case t_setRef => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_setRef ih1 ih2
  case t_arrVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_arrVal hloc h1 h2 h3
  case t_rawArrayLit => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_rawArrayLit h1 h2 h3 ih
  case t_rawArrayOf => intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2; exact .t_rawArrayOf h1 h2 h3 ih1 ih2
  case t_rawArrayGet => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_rawArrayGet ih1 ih2
  case t_rawArraySet => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_rawArraySet ih1 ih2 ih3
  case t_rawArrayLen => intro _ _ _ _ _ _ _ ih; exact .t_rawArrayLen ih
  case t_adtCtor => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ ih; exact .t_adtCtor h1 h2 h3 h4 h5 h6 ih
  case t_cases_exhaustive => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ hc ih1 ih2; exact .t_cases_exhaustive h1 h2 h3 h4 h5 h6 h7 ih1 ih2 hc
  case t_cases_else => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ _ ih1 ih2 ih3; exact .t_cases_else h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3
  case t_isAdt => intro _ _ _ _ _ _ hlt _ ih; exact .t_isAdt hlt ih
  case t_isVariant => intro _ _ _ _ _ _ _ _ h1 h2 _ ih; exact .t_isVariant h1 h2 ih
  case t_asTag => intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2; exact .t_asTag h1 ih1 ih2
  case t_app => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_app ih1 ih2
  case t_primApp => intro _ _ _ _ _ _ _ _ h0 h1 _ ih; exact .t_primApp h0 h1 ih
  case t_structEq2 => intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2; exact .t_structEq2 h1 h2 h3 h4 ih1 ih2
  case t_structWithin3 => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih0 ih1 ih2; exact .t_structWithin3 h1 h2 h3 h4 ih0 ih1 ih2
  case t_eqStep => intro _ _ _ _ _ _ _ _ h1 _ ih; exact .t_eqStep h1 ih
  case t_let => intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2; exact .t_let h1 h2 ih1 ih2
  case t_if => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3; exact .t_if ih1 ih2 ih3
  case t_seq => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_seq ih1 ih2
  case t_sub => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_sub ih h1 h2
  case t_tryCatch => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_tryCatch ih1 ih2
  case t_raise => intro _ _ _ _ _ _ ih; exact .t_raise ih
  case t_refineCast => intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2; exact .t_refineCast h1 h2 ih1 ih2 trivial
  case t_refineCheck => intro _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 _ _ _ ih1 ih2; exact .t_refineCheck hv h1 h2 ih1 ih2 trivial
  case t_refine_val => intro _ _ _ _ _ _ _ _ _ hv h1 h2 _ _ ih; exact .t_refine_val hv h1 h2 ih trivial
  case t_subsumption => intro _ _ _ _ _ _ _ _ h1 h2 ih; exact .t_subsumption ih h1 h2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ ih1 ih2; exact .cons ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ hp _ _ ih1 ih2; exact .cons hp ih1 ih2
  case nil => intros; exact .nil
  case cons => intro _ _ _ _ _ _ _ _ _ _ _ hv _ _ ih1 ih2; exact .cons hv ih1 ih2
  exact h

private theorem enterPolyBinders_ctx_length :
    ∀ (pbs : List PolyBinder) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty),
      (enterPolyBinders tvars ΓK ΓR Γ pbs).2.2.2.length = Γ.length
  | [], _, _, _, _ => rfl
  | .ty :: bs, tvars, ΓK, ΓR, Γ => by
    dsimp only [enterPolyBinders]
    rw [enterPolyBinders_ctx_length bs, List.length_map]
  | .key av :: bs, tvars, ΓK, ΓR, Γ => by
    dsimp only [enterPolyBinders]
    rw [enterPolyBinders_ctx_length bs, List.length_map]
  | .row av :: bs, tvars, ΓK, ΓR, Γ => by
    dsimp only [enterPolyBinders]
    rw [enterPolyBinders_ctx_length bs, List.length_map]

theorem hasType_noInputAllocs_wf {Δ : Adts} {D : Defs} {ST : StoreTy} [RI : RefineTypeInv]
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (ht : HasType Δ D ST tvars ΓK ΓR Γ e T) :
    ∀ (Δ₀ : Adts), checkInputAllocs Δ₀ e = true →
      noTvarSelf e = true ∧ noFreeBvars Δ Γ.length e = true := by
  have hrec := @HasType.rec Δ D ST RI
    (fun _ _ _ Γ e _ _ =>
      ∀ (Δ₀ : Adts), checkInputAllocs Δ₀ e = true →
        noTvarSelf e = true ∧ noFreeBvars Δ Γ.length e = true)
    (fun _ _ _ Γ es _ _ =>
      ∀ (Δ₀ : Adts), checkInputAllocsList Δ₀ es = true →
        noTvarSelfList es = true ∧ noFreeBvarsList Δ Γ.length es = true)
    (fun _ _ _ Γ fs _ _ =>
      ∀ (Δ₀ : Adts), checkInputAllocsFields Δ₀ fs = true →
        noTvarSelfFields fs = true ∧ noFreeBvarsFields Δ Γ.length fs = true)
    (fun _ _ _ Γ rows _ _ =>
      ∀ (Δ₀ : Adts), checkInputAllocsRows Δ₀ rows = true →
        noTvarSelfRows rows = true ∧ noFreeBvarsRows Δ Γ.length rows = true)
    (fun _ _ _ Γ es _ _ =>
      ∀ (Δ₀ : Adts), checkInputAllocsList Δ₀ es = true →
        noTvarSelfList es = true ∧ noFreeBvarsList Δ Γ.length es = true)
    (fun _ _ _ Γ_rec sig bodies _ =>
      ∀ (Δ₀ : Adts) (nv nRec : Nat), Γ_rec.length = nv + nRec →
        checkInputAllocsList Δ₀ bodies = true →
        noTvarSelfList bodies = true ∧ noFreeBvarsBodies Δ nv sig nRec bodies = true)
    (fun _ _ _ Γ adt _ _ branches _ =>
      ∀ (Δ₀ : Adts) (adtId : Nat), Δ[adtId]? = some adt →
        checkInputAllocsBranches Δ₀ branches = true →
        noTvarSelfBranches branches = true ∧ noFreeBvarsBranches Δ Γ.length adtId branches = true)
  apply hrec
  case t_bvar =>
    intro _ _ _ Γ0 i _ hg _ _
    have hlt : i < Γ0.length := (List.getElem?_eq_some_iff.mp hg).1
    exact ⟨rfl, decide_eq_true hlt⟩
  case t_gvar => intros; exact ⟨rfl, rfl⟩
  case t_lit_num => intros; exact ⟨rfl, rfl⟩
  case t_lit_str => intros; exact ⟨rfl, rfl⟩
  case t_lit_bool => intros; exact ⟨rfl, rfl⟩
  case t_lit_nothing => intros; exact ⟨rfl, rfl⟩
  case t_lam =>
    intro _ _ _ Γ0 ps _ _ _ _ _ ih Δ₀ hc
    obtain ⟨h1, h2⟩ := ih Δ₀ hc
    rw [List.length_append, Nat.add_comm] at h2
    exact ⟨h1, h2⟩
  case t_recLam =>
    intro _ _ _ Γ0 sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc
    exact ih Δ₀ Γ0.length sig.length (by simp [sigRecTys]; omega) hc
  case t_letrec =>
    intro _ _ _ Γ0 sig _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ Γ0.length sig.length (by simp [sigRecTys]; omega) hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    have hlen : (sigRecTys sig ++ Γ0).length = Γ0.length + sig.length := by simp [sigRecTys]; omega
    rw [hlen] at h2b
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_methVal =>
    intro _ _ _ Γ0 selfTy _ _ _ hv _ _ _ ih Δ₀ hc
    obtain ⟨h1, h2⟩ := ih Δ₀ hc
    exact ⟨by simp [noTvarSelf, validMethSelfTy_isNonTvarTy hv, h1], h2⟩
  case t_tyLam =>
    intro _ _ _ Γ0 _ _ _ _ ih Δ₀ hc
    obtain ⟨h1, h2⟩ := ih Δ₀ hc
    rw [List.length_map] at h2
    exact ⟨h1, h2⟩
  case t_tyApp => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_keyLam =>
    intro _ _ _ Γ0 _ _ _ _ _ _ ih Δ₀ hc
    obtain ⟨h1, h2⟩ := ih Δ₀ hc
    rw [List.length_map] at h2
    exact ⟨h1, h2⟩
  case t_keyApp => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_rowLam =>
    intro _ _ _ Γ0 _ _ _ _ _ _ ih Δ₀ hc
    obtain ⟨h1, h2⟩ := ih Δ₀ hc
    rw [List.length_map] at h2
    exact ⟨h1, h2⟩
  case t_rowApp => intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_fold => intro _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_unfold => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tuple =>
    intro _ _ _ _ al _ _ _ ih Δ₀ hc
    cases al with
    | some _ => cases hc
    | none => exact ih Δ₀ hc
  case t_tupleGet => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_record =>
    intro _ _ _ _ al _ _ _ _ ih Δ₀ hc
    cases al with
    | some _ => cases hc
    | none => exact ih Δ₀ hc
  case t_record_val => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc; cases hc
  case t_getField => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_getFieldDirect => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_getField_meth => intro _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_getField_open => intro _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_recExtend_rec =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_recExtend_open =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_instFields => intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_rowLit =>
    intro _ _ _ _ al _ _ _ _ _ ih Δ₀ hc
    cases al with
    | some _ => cases hc
    | none => exact ih Δ₀ hc
  case t_rowLit1_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowLit1_slush =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowGet_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowGet_slush =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowGet_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowHas =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rowColCount => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_rowColNameN =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableLit =>
    intro _ _ _ _ al _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc
    cases al with
    | some _ => cases hc
    | none => exact ih Δ₀ hc
  case t_tableEmpty1_static => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableEmpty1_slush => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableEmptyFromRow => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableLen => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableColCount => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableColNameN =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableRowN =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableCell_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableCell_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableCell_slush_apart =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableCellIndex =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableRow =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableEmpty => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tableAddRow =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableStack =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableHConcat_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableHConcat_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableReplaceCol_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableReplaceCol_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableDrop_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableDrop_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableRename_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableRename_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_tableSelect_static =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_tableSelect_slush =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_refVal => intro _ _ _ _ _ _ _ _ _ _ _ hc; cases hc
  case t_allocRef => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_allocUninit => intros; exact ⟨rfl, rfl⟩
  case t_deref => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_setRef =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_arrVal => intro _ _ _ _ _ _ _ _ _ _ _ hc; cases hc
  case t_rawArrayLit => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_rawArrayOf =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rawArrayGet =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_rawArraySet =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_rawArrayLen => intro _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_adtCtor =>
    intro _ _ _ _ _ _ _ al args _ _ _ _ _ _ _ _ _ ih Δ₀ hc
    cases al with
    | none => exact ih Δ₀ hc
    | some _ =>
      cases args with
      | nil => exact ⟨rfl, rfl⟩
      | cons _ _ => simp [checkInputAllocs] at hc
  case t_cases_exhaustive =>
    intro _ _ _ _ adtId _ _ _ _ _ hadt _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, checkInputAllocsOpt, Bool.and_true, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ adtId hadt hc.2
    have hlt : adtId < Δ.length := (List.getElem?_eq_some_iff.mp hadt).1
    exact ⟨by simp [noTvarSelf, noTvarSelfOpt, h1a, h2a],
      by simp [noFreeBvars, noFreeBvarsOpt, hlt, h1b, h2b]⟩
  case t_cases_else =>
    intro _ _ _ _ adtId _ _ _ _ _ _ hadt _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, checkInputAllocsOpt, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ adtId hadt hc.1.2
    obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    have hlt : adtId < Δ.length := (List.getElem?_eq_some_iff.mp hadt).1
    exact ⟨by simp [noTvarSelf, noTvarSelfOpt, h1a, h2a, h3a],
      by simp [noFreeBvars, noFreeBvarsOpt, hlt, h1b, h2b, h3b]⟩
  case t_isAdt => intro _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_isVariant => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_asTag =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_app =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_primApp => intro _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_structEq2 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, checkInputAllocsList, Bool.and_true, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, noTvarSelfList, h1a, h2a],
      by simp [noFreeBvars, noFreeBvarsList, h1b, h2b]⟩
  case t_structWithin3 =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, checkInputAllocsList, Bool.and_true, Bool.and_eq_true] at hc
    obtain ⟨h0a, h0b⟩ := ih0 Δ₀ hc.1; obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.2.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2.2
    exact ⟨by simp [noTvarSelf, noTvarSelfList, h0a, h1a, h2a],
      by simp [noFreeBvars, noFreeBvarsList, h0b, h1b, h2b]⟩
  case t_eqStep => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_let =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    simp only [List.length_cons] at h2b
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_if =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.1.2; obtain ⟨h3a, h3b⟩ := ih3 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a, h3a], by simp [noFreeBvars, h1b, h2b, h3b]⟩
  case t_seq =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_sub => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_tryCatch =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_raise => intro _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_refineCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocs, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    simp only [List.length_cons] at h2b
    exact ⟨by simp [noTvarSelf, h1a, h2a], by simp [noFreeBvars, h1b, h2b]⟩
  case t_refineCheck => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc; cases hc
  case t_refine_val => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case t_subsumption => intro _ _ _ _ _ _ _ _ _ _ ih Δ₀ hc; exact ih Δ₀ hc
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocsList, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelfList, h1a, h2a], by simp [noFreeBvarsList, h1b, h2b]⟩
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocsFields, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelfFields, h1a, h2a], by simp [noFreeBvarsFields, h1b, h2b]⟩
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocsRows, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelfRows, h1a, h2a], by simp [noFreeBvarsRows, h1b, h2b]⟩
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 Δ₀ hc
    simp only [checkInputAllocsList, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1; obtain ⟨h2a, h2b⟩ := ih2 Δ₀ hc.2
    exact ⟨by simp [noTvarSelfList, h1a, h2a], by simp [noFreeBvarsList, h1b, h2b]⟩
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro tv0 ΓK0 ΓR0 Γ_rec pbs ps _ _ _ _ _ _ _ ih1 ih2 Δ₀ nv nRec hlen hc
    simp only [checkInputAllocsList, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ nv nRec hlen hc.2
    have hctxLen : (ps ++ (enterPolyBinders tv0 ΓK0 ΓR0 Γ_rec pbs).2.2.2).length = nv + (ps.length + nRec) := by
      rw [List.length_append, enterPolyBinders_ctx_length, hlen]; omega
    rw [hctxLen] at h1b
    exact ⟨by simp [noTvarSelfList, h1a, h2a], by simp [noFreeBvarsBodies, h1b, h2b]⟩
  case nil => intros; exact ⟨rfl, rfl⟩
  case cons =>
    intro _ _ _ Γ0 adt tyArgs _ vIdx _ _ vdecl hvar _ _ ih1 ih2 Δ₀ adtId hadt hc
    simp only [checkInputAllocsBranches, Bool.and_eq_true] at hc
    obtain ⟨h1a, h1b⟩ := ih1 Δ₀ hc.1
    obtain ⟨h2a, h2b⟩ := ih2 Δ₀ adtId hadt hc.2
    have har : branchArity Δ adtId vIdx = vdecl.fields.length := by
      simp [branchArity, hadt, hvar]
    have hctxLen : (instantiateVariantFields vdecl tyArgs ++ Γ0).length = Γ0.length + branchArity Δ adtId vIdx := by
      rw [List.length_append, har]; simp [instantiateVariantFields]; omega
    rw [hctxLen] at h1b
    exact ⟨by simp [noTvarSelfBranches, h1a, h2a], by simp [noFreeBvarsBranches, h1b, h2b]⟩
  exact ht

def declRawDefs : TopDecl → Defs
  | .funGroup fds => fds
  | .valDecl ty init => [{ ty := ty, body := init }]

def topDeclsRawDefs (decls : List TopDecl) : Defs :=
  decls.foldl (fun acc d => acc ++ declRawDefs d) []

private theorem foldl_declRawDefs_init :
    ∀ (ds : List TopDecl) (init : Defs),
      ds.foldl (fun acc d => acc ++ declRawDefs d) init = init ++ topDeclsRawDefs ds
  | [], init => (List.append_nil init).symm
  | d :: ds, init => by
    unfold topDeclsRawDefs
    dsimp only [List.foldl]
    rw [List.nil_append, foldl_declRawDefs_init ds (init ++ declRawDefs d),
      foldl_declRawDefs_init ds (declRawDefs d), List.append_assoc]

theorem topDeclsRawDefs_append (ds1 ds2 : List TopDecl) :
    topDeclsRawDefs (ds1 ++ ds2) = topDeclsRawDefs ds1 ++ topDeclsRawDefs ds2 := by
  unfold topDeclsRawDefs
  rw [List.foldl_append, foldl_declRawDefs_init]
  rfl

private theorem foldl_eq_of_fun_eq {α β : Type} (f g : β → α → β)
    (hfg : ∀ b a, f b a = g b a) :
    ∀ (xs : List α) (b : β), xs.foldl f b = xs.foldl g b
  | [], _ => rfl
  | x :: xs, b => by
    dsimp only [List.foldl]
    rw [hfg b x]
    exact foldl_eq_of_fun_eq f g hfg xs (g b x)

private theorem appendModuleEnv_eq (u : ModuleUnit) (a : Adts) (r : Refines) (d : Defs) :
    appendModuleEnv u a r d = (a ++ u.adts, r ++ u.refines, d ++ topDeclsRawDefs u.decls) := by
  unfold appendModuleEnv
  dsimp only
  congr 2
  exact (foldl_eq_of_fun_eq _ (fun acc decl => acc ++ declRawDefs decl)
    (fun _ decl => by cases decl <;> rfl) u.decls d).trans (foldl_declRawDefs_init u.decls d)

private theorem collectDagEnv_fold_aux :
    ∀ (ms : List ModuleUnit) (a : Adts) (r : Refines) (d : Defs) (dsAcc : List TopDecl),
      d = topDeclsRawDefs dsAcc →
      ms.foldl (fun (a0, r0, d0) u => appendModuleEnv u a0 r0 d0) (a, r, d) =
        (ms.foldl (fun acc m => acc ++ m.adts) a,
         ms.foldl (fun acc m => acc ++ m.refines) r,
         topDeclsRawDefs (ms.foldl (fun acc m => acc ++ m.decls) dsAcc))
  | [], _, _, _, _, hd => by subst hd; rfl
  | u :: ms, a, r, d, dsAcc, hd => by
    dsimp only [List.foldl]
    rw [appendModuleEnv_eq]
    exact collectDagEnv_fold_aux ms (a ++ u.adts) (r ++ u.refines) (d ++ topDeclsRawDefs u.decls)
      (dsAcc ++ u.decls) (by rw [hd, topDeclsRawDefs_append])

theorem collectDagEnv_eq_folds (mods : List ModuleUnit) (leaf : ModuleUnit) :
    let allMods := mods ++ [leaf]
    collectDagEnv mods leaf =
      (allMods.foldl (fun acc m => acc ++ m.adts) [],
       allMods.foldl (fun acc m => acc ++ m.refines) [],
       topDeclsRawDefs (allMods.foldl (fun acc m => acc ++ m.decls) [])) := by
  dsimp only [collectDagEnv]
  have h1 := collectDagEnv_fold_aux (mods ++ [leaf]) [] [] [] [] rfl
  rw [List.foldl_append] at h1
  dsimp only [List.foldl] at h1
  rw [← h1]

private theorem checkDefList_wf {Δ : Adts} {R : Refines} {D : Defs} (hwfΔ : WfAdts Δ) :
    ∀ {ds : List DefEntry},
      checkDefList Δ R D ds = .ok () →
      ∀ d ∈ ds, noTvarSelf d.body = true ∧ noFreeBvars Δ 0 d.body = true
  | [], _, _, hd => by cases hd
  | d0 :: rest, h, d, hd => by
    let _ : RefineTypeInv := trivialRefineInv
    have _ : CheckerRefineInv R := trivialCheckerRefineInv R
    unfold checkDefList at h
    split at h
    · rename_i hc0
      simp only [Bool.and_eq_true] at hc0
      rcases hc0 with ⟨⟨⟨⟨_, hcia⟩, _⟩, _⟩, _⟩
      cases hb : synthExpr Δ R D 0 [] [] [] d0.body with
      | error _ => rw [hb] at h; cases h
      | ok bTy =>
        rw [hb] at h; dsimp only [Bind.bind, Except.bind] at h
        split at h
        · rcases List.mem_cons.mp hd with rfl | hmem
          · obtain ⟨ht, _⟩ := synthExpr_sound hwfΔ rfl rfl rfl hb
            exact hasType_noInputAllocs_wf ht Δ hcia
          · exact checkDefList_wf hwfΔ h d hmem
        · cases h
    · cases h

private theorem checkTopDecls_rawDefs_wf {Δ : Adts} {R : Refines} (hwfΔ : WfAdts Δ) :
    ∀ {D_sig D_out : Defs} {decls : List TopDecl},
      checkTopDecls Δ R D_sig decls = .ok D_out →
      ∀ d ∈ topDeclsRawDefs decls, noTvarSelf d.body = true ∧ noFreeBvars Δ 0 d.body = true
  | _, _, [], _, _, hd => by cases hd
  | D_sig, _, .funGroup fg :: rest, h, d, hd => by
    have hmem : d ∈ fg ++ topDeclsRawDefs rest := by
      unfold topDeclsRawDefs at hd; dsimp only [List.foldl] at hd
      rw [List.nil_append, foldl_declRawDefs_init] at hd; exact hd
    unfold checkTopDecls at h
    cases hfg : checkDefList Δ R (D_sig ++ fg) fg with
    | error _ => rw [hfg] at h; cases h
    | ok _ =>
      rw [hfg] at h; dsimp only [Bind.bind, Except.bind] at h
      rcases List.mem_append.mp hmem with h1 | h2
      · exact checkDefList_wf hwfΔ hfg d h1
      · exact checkTopDecls_rawDefs_wf hwfΔ h d h2
  | D_sig, _, .valDecl ty init :: rest, h, d, hd => by
    let _ : RefineTypeInv := trivialRefineInv
    have _ : CheckerRefineInv R := trivialCheckerRefineInv R
    have hmem : d ∈ [{ ty := ty, body := init }] ++ topDeclsRawDefs rest := by
      unfold topDeclsRawDefs at hd; dsimp only [List.foldl] at hd
      rw [List.nil_append, foldl_declRawDefs_init] at hd; exact hd
    unfold checkTopDecls at h
    split at h
    · rename_i hc0
      simp only [Bool.and_eq_true] at hc0
      rcases hc0 with ⟨⟨⟨hcia, _⟩, _⟩, _⟩
      cases hs : synthExpr Δ R D_sig 0 [] [] [] init with
      | error _ => rw [hs] at h; cases h
      | ok actual =>
        rw [hs] at h; dsimp only [Bind.bind, Except.bind] at h
        split at h
        · rcases List.mem_append.mp hmem with h1 | h2
          · simp at h1; subst h1
            obtain ⟨ht, _⟩ := synthExpr_sound hwfΔ rfl rfl rfl hs
            exact hasType_noInputAllocs_wf ht Δ hcia
          · exact checkTopDecls_rawDefs_wf hwfΔ h d h2
        · cases h
    · cases h

private theorem checkModuleInEnv_rawDefs_wf {Δ Δ' : Adts} {R R' : Refines} {D_sig D' : Defs} {m : ModuleUnit}
    (h : checkModuleInEnv Δ R D_sig m = .ok (Δ', R', D')) :
    Δ' = Δ ++ m.adts ∧
    (∀ d ∈ topDeclsRawDefs m.decls, noTvarSelf d.body = true ∧ noFreeBvars Δ' 0 d.body = true) ∧
    (∀ mainE mainTy, m.main = some (mainE, mainTy) →
      noTvarSelf mainE = true ∧ noFreeBvars Δ' 0 mainE = true) := by
  let _ : RefineTypeInv := trivialRefineInv
  unfold checkModuleInEnv at h
  by_cases hbase : (m.baseAdts == Δ.length && m.baseRefines == R.length && m.baseDefs == D_sig.length) = true
  · simp only [hbase, ↓reduceIte] at h
    by_cases hwfAR : (checkWfAdts (Δ ++ m.adts) && checkWfRefines (Δ ++ m.adts) (R ++ m.refines)) = true
    · simp only [hwfAR, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at hwfAR
      rcases hwfAR with ⟨hwfΔ', _⟩
      have _ : CheckerRefineInv (R ++ m.refines) := trivialCheckerRefineInv _
      cases htop : checkTopDecls (Δ ++ m.adts) (R ++ m.refines) D_sig m.decls with
      | error _ => rw [htop] at h; cases h
      | ok D_top =>
        rw [htop] at h; dsimp only [Bind.bind, Except.bind] at h
        by_cases hhooks : (checkWfRefinesFull (Δ ++ m.adts) (R ++ m.refines) D_top &&
            checkHooksInDefs (Δ ++ m.adts) D_top && checkRefinesInDefs (R ++ m.refines) D_top) = true
        · simp only [hhooks, ↓reduceIte] at h
          cases hm : m.main with
          | none =>
            rw [hm] at h; cases h
            exact ⟨rfl, checkTopDecls_rawDefs_wf hwfΔ' htop, fun _ _ hnone => by cases hnone⟩
          | some pair =>
            rcases pair with ⟨me, mt⟩
            rw [hm] at h; dsimp only at h
            by_cases hm0 : (checkInputAllocs (Δ ++ m.adts) me && freeFrom 0 0 0 mt &&
                WfTy (Δ ++ m.adts) 0 [] [] mt && WfRefineTy (R ++ m.refines) D_top 0 [] true mt) = true
            · simp only [hm0, ↓reduceIte] at h
              simp only [Bool.and_eq_true] at hm0
              rcases hm0 with ⟨⟨⟨hmcia, _⟩, _⟩, _⟩
              cases hms : synthExpr (Δ ++ m.adts) (R ++ m.refines) D_top 0 [] [] [] me with
              | error _ => rw [hms] at h; cases h
              | ok mTy =>
                rw [hms] at h; dsimp only [Bind.bind, Except.bind] at h
                by_cases hsub : strictSubCheck subCheckFuel mTy mt = true
                · simp only [hsub, ↓reduceIte] at h; cases h
                  obtain ⟨htM, _⟩ := synthExpr_sound hwfΔ' rfl rfl rfl hms
                  have hmwf := hasType_noInputAllocs_wf htM (Δ ++ m.adts) hmcia
                  exact ⟨rfl, checkTopDecls_rawDefs_wf hwfΔ' htop,
                    fun _ _ heq => by cases heq; exact hmwf⟩
                · simp only [hsub, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [hm0, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hhooks, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hwfAR, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · simp only [hbase, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem checkModuleList_rawDefs_wf :
    ∀ {ms : List ModuleUnit} {Δ Δ_out : Adts} {R R_out : Refines} {D_sig D_out : Defs} {accDecls : List TopDecl},
      (∀ d ∈ topDeclsRawDefs accDecls, noTvarSelf d.body = true ∧ noFreeBvars Δ 0 d.body = true) →
      checkModuleList Δ R D_sig ms = .ok (Δ_out, R_out, D_out) →
      Δ_out = ms.foldl (fun acc m => acc ++ m.adts) Δ ∧
      (∀ d ∈ topDeclsRawDefs (ms.foldl (fun acc m => acc ++ m.decls) accDecls),
        noTvarSelf d.body = true ∧ noFreeBvars Δ_out 0 d.body = true)
  | [], _, _, _, _, _, _, _, hacc, h => by cases h; exact ⟨rfl, hacc⟩
  | m :: ms, Δ, _, R, _, D_sig, _, accDecls, hacc, h => by
    unfold checkModuleList at h
    cases hm : checkModuleInEnv Δ R D_sig m with
    | error _ => rw [hm] at h; cases h
    | ok triple =>
      rcases triple with ⟨Δ', R', D'⟩
      rw [hm] at h; dsimp only [Bind.bind, Except.bind] at h
      obtain ⟨rfl, hmwf, _⟩ := checkModuleInEnv_rawDefs_wf hm
      have hacc' : ∀ d ∈ topDeclsRawDefs (accDecls ++ m.decls),
          noTvarSelf d.body = true ∧ noFreeBvars (Δ ++ m.adts) 0 d.body = true := by
        intro d hd
        rw [topDeclsRawDefs_append] at hd
        rcases List.mem_append.mp hd with h1 | h2
        · obtain ⟨ha, hb⟩ := hacc d h1
          exact ⟨ha, noFreeBvars_adtsExt d.body hb⟩
        · exact hmwf d h2
      exact checkModuleList_rawDefs_wf (accDecls := accDecls ++ m.decls) hacc' h

private theorem checkModuleList_split_append :
    ∀ (ms1 ms2 : List ModuleUnit) (Δ : Adts) (R : Refines) (D_sig : Defs),
      checkModuleList Δ R D_sig (ms1 ++ ms2) =
        (do let (Δ1, R1, D1) ← checkModuleList Δ R D_sig ms1; checkModuleList Δ1 R1 D1 ms2)
  | [], _, _, _, _ => rfl
  | m :: ms1, ms2, Δ, R, D_sig => by
    simp only [List.cons_append, checkModuleList]
    cases checkModuleInEnv Δ R D_sig m with
    | error _ => rfl
    | ok triple => exact checkModuleList_split_append ms1 ms2 triple.1 triple.2.1 triple.2.2

theorem checkDAG_allDefs_wf {mods : List ModuleUnit} {leaf : ModuleUnit}
    (h : checkDAG mods leaf = .ok ()) :
    let env := collectDagEnv mods leaf
    let allAdts := env.1
    let allDefs := env.2.2
    (∀ d ∈ allDefs, noTvarSelf d.body = true ∧ noFreeBvars allAdts 0 d.body = true) ∧
    (∀ mainE mainTy, leaf.main = some (mainE, mainTy) →
      noTvarSelf mainE = true ∧ noFreeBvars allAdts 0 mainE = true) := by
  intro env allAdts allDefs
  have hfold := collectDagEnv_eq_folds mods leaf
  have hAdts : allAdts = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [] :=
    congrArg Prod.fst hfold
  have hDefs : allDefs = topDeclsRawDefs ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) :=
    congrArg (fun p => p.2.2) hfold
  unfold checkDAG at h
  cases hlist : checkModuleList [] [] [] (mods ++ [leaf]) with
  | error _ => rw [hlist] at h; cases h
  | ok triple =>
    rcases triple with ⟨Δ_out, R_out, D_out⟩
    obtain ⟨hΔeq, hall⟩ := checkModuleList_rawDefs_wf (accDecls := []) (fun _ hd => by cases hd) hlist
    have hlist' := hlist
    rw [checkModuleList_split_append] at hlist'
    cases hpre : checkModuleList [] [] [] mods with
    | error _ => rw [hpre] at hlist'; cases hlist'
    | ok t1 =>
      rcases t1 with ⟨Δ1, R1, D1⟩
      rw [hpre] at hlist'; dsimp only [Bind.bind, Except.bind, checkModuleList] at hlist'
      cases hleaf : checkModuleInEnv Δ1 R1 D1 leaf with
      | error _ => rw [hleaf] at hlist'; cases hlist'
      | ok t2 =>
        rcases t2 with ⟨Δ2, R2, D2⟩
        rw [hleaf] at hlist'; dsimp only [Bind.bind, Except.bind, checkModuleList] at hlist'
        cases hlist'
        obtain ⟨_, _, hmainWf⟩ := checkModuleInEnv_rawDefs_wf hleaf
        rw [hAdts, hDefs, ← hΔeq]
        exact ⟨hall, hmainWf⟩

def hasDataIdBranch (id1 : Nat) : Ty → Bool
  | .data id _ => id == id1
  | .refine _ _ _ u => hasDataIdBranch id1 u
  | .union a b => hasDataIdBranch id1 a || hasDataIdBranch id1 b
  | .top => true
  | _ => false

private theorem sepSub_hasDataIdBranch {ΓK ΓR : List (List ColKey)} {t1 t2 : Ty} {id1 : Nat}
    (hsub : SepSub ΓK ΓR t1 t2) (h1 : hasDataIdBranch id1 t1 = true) :
    hasDataIdBranch id1 t2 = true := by
  suffices hmain : ∀ {ΓK ΓR a b}, SepSub ΓK ΓR a b → hasDataIdBranch id1 a = true → hasDataIdBranch id1 b = true from
    hmain hsub h1
  intro ΓK0 ΓR0 a b h
  have hrec := @SepSub.rec
    (fun _ _ a b _ => hasDataIdBranch id1 a = true → hasDataIdBranch id1 b = true)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
    (fun _ _ _ _ _ => True)
  apply hrec
  case sep_refl => intro _ _ _ _ h0; exact h0
  case sep_top => intros; rfl
  case sep_data => intro _ _ _ _ _ _ _ h0; exact h0
  case sep_refine_unfold => intro _ _ _ _ _ _ _ _ _ ih h0; exact ih h0
  case sep_refine_same => intro _ _ _ _ _ _ _ _ _ _ _ _ ih h0; exact ih h0
  case sep_union_l => intro _ _ _ _ _ _ _ ih h0; simp [hasDataIdBranch, ih h0]
  case sep_union_r => intro _ _ _ _ _ _ _ ih h0; simp [hasDataIdBranch, ih h0]
  case sep_union_elim =>
    intro _ _ _ _ _ _ _ ih1 ih2 h0
    simp only [hasDataIdBranch, Bool.or_eq_true] at h0
    rcases h0 with ha | hb
    · exact ih1 ha
    · exact ih2 hb
  case sep_trans => intro _ _ _ _ _ _ _ ih1 ih2 h0; exact ih2 (ih1 h0)
  case t => exact h
  all_goals (intros; first | trivial | (rename_i hc; cases hc))

private theorem hasTypeArgs_length_eq {Δ : Adts} {D : Defs} {ST : StoreTy} [RI : RefineTypeInv] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST tvars ΓK ΓR Γ es ts → es.length = ts.length
  | _, _, _, _, [], [], .nil => rfl
  | _, _, _, _, _ :: _, _ :: _, .cons _ hs => congrArg (· + 1) (hasTypeArgs_length_eq hs)

private theorem isValList_of_forall :
    ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) → isValList vs = true
  | [], _ => rfl
  | v :: vs, h => by
    simp [isValList, h v List.mem_cons_self,
      isValList_of_forall (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem isValFields_of_forall :
    ∀ {vfs : List (PString × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) → isValFields vfs = true
  | [], _ => rfl
  | (k, v) :: vfs, h => by
    simp [isValFields, h (k, v) List.mem_cons_self,
      isValFields_of_forall (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private def isCasesHead : Expr → Bool
  | .cases_ _ _ _ _ _ _ => true
  | _ => false

set_option maxHeartbeats 800000 in
private theorem cases_adtCtor_arity_of_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {adtId : Nat} {tyArgs : List Ty} {retTy : Ty}
    {cAdtId varIdx : Nat} {cTyArgs : List Ty} {id : Nat} {vs : List Expr}
    {branches : List (Nat × Expr)} {elseBr : Option Expr} {T : Ty}
    (hvs : ∀ v ∈ vs, isVal v = true)
    (ht : @HasType Δ D ST trivialRefineInv 0 [] [] []
      (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr) T) :
    vs.length = branchArity Δ adtId varIdx := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  have hex : ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e0 : Expr} {U : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ e0 U →
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      e0 = .cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr →
      ∃ adt, Δ[adtId]? = some adt ∧
        HasType Δ D ST 0 [] [] [] (.adtCtor cAdtId varIdx cTyArgs (some id) vs)
          (.data adtId (adt.variances.zip tyArgs)) := by
    intro tvars ΓK ΓR Γ e0 U h
    have hrec := @HasType.rec Δ D ST trivialRefineInv
      (fun tvars ΓK ΓR Γ e0 _ _ =>
        tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
        e0 = .cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr →
        ∃ adt, Δ[adtId]? = some adt ∧
          HasType Δ D ST 0 [] [] [] (.adtCtor cAdtId varIdx cTyArgs (some id) vs)
            (.data adtId (adt.variances.zip tyArgs)))
      (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ => True)
    apply hrec
    case t_cases_exhaustive =>
      intro _ _ _ _ _ _ _ _ _ _ hadt _ _ _ _ _ _ hscrut _ _ _ _ htv hgk hgr hg he0
      subst htv; subst hgk; subst hgr; subst hg
      injection he0 with h1 h2 _ h4 _ _
      subst h1; subst h2; subst h4
      exact ⟨_, hadt, hscrut⟩
    case t_cases_else =>
      intro _ _ _ _ _ _ _ _ _ _ _ hadt _ _ _ _ _ _ hscrut _ _ _ _ _ htv hgk hgr hg he0
      subst htv; subst hgk; subst hgr; subst hg
      injection he0 with h1 h2 _ h4 _ _
      subst h1; subst h2; subst h4
      exact ⟨_, hadt, hscrut⟩
    case t_refine_val =>
      intro _ _ _ _ _ _ _ _ _ hv _ _ _ _ _ _ _ _ _ he0
      subst he0; cases hv
    case t_subsumption =>
      intro _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg he0
      exact ih htv hgk hgr hg he0
    case t => exact h
    all_goals (intros; first | exact True.intro | (rename_i he0; have hc := congrArg isCasesHead he0; cases hc))
  obtain ⟨adt, hadt, hscrut⟩ := hex ht rfl rfl rfl rfl rfl
  have hcVal : isVal (.adtCtor cAdtId varIdx cTyArgs (some id) vs) = true := isValList_of_forall hvs
  have hcvi := val_typing_inv hcVal hscrut
  dsimp only [unfoldRefineSpine] at hcvi
  cases hcvi with
  | cvi_adtCtor _ hcAdt hcVar _ _ _ _ hargs hsub =>
    have hidb : hasDataIdBranch cAdtId (.data adtId (adt.variances.zip tyArgs)) = true :=
      sepSub_hasDataIdBranch hsub (by simp [hasDataIdBranch])
    simp only [hasDataIdBranch, beq_iff_eq] at hidb
    subst hidb
    rw [hadt] at hcAdt; injection hcAdt with hcAdtEq; subst hcAdtEq
    have hlen := hasTypeArgs_length_eq hargs
    simp only [instantiateVariantFields, List.length_map] at hlen
    simp [branchArity, hadt, hcVar, hlen]

def evalSubExprs : Expr → List Expr
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _
  | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ => []
  | .fold _ x | .unfold x | .tyApp x _ | .keyApp x _ | .rowApp x _
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x
  | .asTag _ x _ | .let_ _ x _ | .seq x _ | .refineCast _ _ x _ | .if_ x _ _ | .cases_ _ _ _ x _ _ => [x]
  | .refineCheck _ _ _ cond => [cond]
  | .tryCatch body _ => [body]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b => [a, b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .rawArraySet a b c =>
    [a, b, c]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es => es
  | .record none fs | .rowLit _ fs => fs.map Prod.snd
  | .record (some _) fs => (fs.map Prod.snd).filter (fun x => !isVal x)
  | .recExtend base updates => base :: updates.map Prod.snd
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => tbl :: args
  | .tableLit _ _ _ rows => rows.foldr (· ++ ·) []

section
local instance : RefineTypeInv := trivialRefineInv

private theorem hasTypeArgs_mem_typed {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ D ST 0 [] [] [] es ts →
      ∀ c ∈ es, ∃ U, HasType Δ D ST 0 [] [] [] c U
  | [], [], .nil, _, hc => by cases hc
  | _ :: _, t :: _, .cons h hs, c, hc => by
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨t, h⟩
    · exact hasTypeArgs_mem_typed hs c htl

private theorem hasTypeFields_mem_typed {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      HasTypeFields Δ D ST 0 [] [] [] fs fts →
      ∀ c ∈ fs.map Prod.snd, ∃ U, HasType Δ D ST 0 [] [] [] c U
  | [], [], .nil, _, hc => by cases hc
  | (_, _) :: _, (_, t) :: _, .cons h hs, c, hc => by
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨t, h⟩
    · exact hasTypeFields_mem_typed hs c htl

private theorem hasTypeRows_mem_typed {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {rows : List (List Expr)} {colTys : List Ty},
      HasTypeRows Δ D ST 0 [] [] [] rows colTys →
      ∀ c ∈ rows.foldr (· ++ ·) [], ∃ U, HasType Δ D ST 0 [] [] [] c U
  | [], _, .nil, _, hc => by cases hc
  | _ :: _, _, .cons hr hrs, c, hc => by
    rcases List.mem_append.mp hc with h1 | h2
    · exact hasTypeArgs_mem_typed hr c h1
    · exact hasTypeRows_mem_typed hrs c h2

private theorem hasTypeSelectCols_mem_typed {Δ : Adts} {D : Defs} {ST : StoreTy} :
    ∀ {es : List Expr} {ks : List ColKey},
      HasTypeSelectCols Δ D ST 0 [] [] [] es ks →
      ∀ c ∈ es, ∃ U, HasType Δ D ST 0 [] [] [] c U
  | [], [], .nil, _, hc => by cases hc
  | _ :: _, k :: _, .cons h hs, c, hc => by
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨.singStr k, h⟩
    · exact hasTypeSelectCols_mem_typed hs c htl

end

private theorem isVal_of_isValFields_mem :
    ∀ {vfs : List (PString × Expr)} {c : Expr},
      isValFields vfs = true → c ∈ vfs.map Prod.snd → isVal c = true
  | [], _, _, hc => by cases hc
  | (_, v) :: rest, c, h, hc => by
    simp only [isValFields, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hc with rfl | htl
    · exact h.1
    · exact isVal_of_isValFields_mem h.2 htl

private theorem hasType_evalSubExprs_typed {Δ : Adts} {D : Defs} {ST : StoreTy}
    {e : Expr} {T : Ty}
    (ht : @HasType Δ D ST trivialRefineInv 0 [] [] [] e T) :
    ∀ c ∈ evalSubExprs e, ∃ U, @HasType Δ D ST trivialRefineInv 0 [] [] [] c U := by
  let _ : RefineTypeInv := trivialRefineInv
  have hrec := @HasType.rec Δ D ST trivialRefineInv
    (fun tvars ΓK ΓR Γ e0 _ _ =>
      tvars = 0 → ΓK = [] → ΓR = [] → Γ = [] →
      ∀ c ∈ evalSubExprs e0, ∃ U, HasType Δ D ST 0 [] [] [] c U)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ => True)
  refine hrec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht rfl rfl rfl rfl
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ _ he _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ _ _ he _ _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ hargs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeArgs_mem_typed hargs c hc
  · intro _ _ _ _ _ _ _ _ he _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ al _ _ _ hfs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    cases al with
    | none => exact hasTypeFields_mem_typed hfs c hc
    | some _ => exact hasTypeFields_mem_typed hfs c (List.mem_filter.mp hc).1
  · intro _ _ _ _ _ vfs _ _ hvf _ _ _ _ _ _ _ _ _ _ _ _ c hc
    simp only [evalSubExprs, List.mem_filter, Bool.not_eq_true'] at hc
    rw [isVal_of_isValFields_mem hvf hc.1] at hc; cases hc.2
  · intro _ _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ hb hu _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, hb⟩
    · exact hasTypeFields_mem_typed hu c htl
  · intro _ _ _ _ _ _ _ _ _ _ _ hb hu _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, hb⟩
    · exact hasTypeFields_mem_typed hu c htl
  · intro _ _ _ _ _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ hfs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeFields_mem_typed hfs c hc
  · intro _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrows _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeRows_mem_typed hrows c hc
  · intro _ _ _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ht0 hargs _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, ht0⟩
    · exact hasTypeArgs_mem_typed hargs c htl
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ht0 hcs _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, ht0⟩
    · exact hasTypeSelectCols_mem_typed hcs c htl
  · intro _ _ _ _ _ _ _ _ _ _ ht0 hargs _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, ht0⟩
    · exact hasTypeArgs_mem_typed hargs c htl
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intros; rename_i hc; cases hc
  · intro _ _ _ _ _ _ _ _ _ hargs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeArgs_mem_typed hargs c hc
  · intro _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hargs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeArgs_mem_typed hargs c hc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hscrut _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, hscrut⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hscrut _ _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, hscrut⟩
  · intro _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ ha _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, ha⟩
  · intro _ _ _ _ _ _ _ _ hf hargs _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg
    rcases List.mem_cons.mp hc with rfl | htl
    · exact ⟨_, hf⟩
    · exact hasTypeArgs_mem_typed hargs c htl
  · intro _ _ _ _ _ _ _ _ _ _ hargs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeArgs_mem_typed hargs c hc
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hb hd _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; rcases hc with rfl | rfl | rfl <;> exact ⟨_, by assumption⟩
  · intro _ _ _ _ _ _ _ _ _ hargs _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; exact hasTypeArgs_mem_typed hargs c hc
  · intro _ _ _ _ _ _ _ _ _ _ ha _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, ha⟩
  · intro _ _ _ _ _ _ _ _ ha _ _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, ha⟩
  · intro _ _ _ _ _ _ _ _ ha _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, ha⟩
  · intro _ _ _ _ _ _ _ he _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ hb _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, hb⟩
  · intro _ _ _ _ _ he _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, he⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hval _ _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, hval⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcond _ _ _ htv hgk hgr hg c hc
    subst htv; subst hgk; subst hgr; subst hg; simp [evalSubExprs] at hc; subst hc; exact ⟨_, hcond⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg c hc
    exact ih htv hgk hgr hg c hc
  · intro _ _ _ _ _ _ _ _ _ _ ih htv hgk hgr hg c hc
    exact ih htv hgk hgr hg c hc
  all_goals (intros; trivial)

private theorem noFreeBvars_of_lookupFieldExpr {Δ : Adts} {nv : Nat} :
    ∀ {vfs : List (PString × Expr)} {k : PString} {fv : Expr},
      noFreeBvarsFields Δ nv vfs = true → lookupFieldExpr vfs k = some fv → noFreeBvars Δ nv fv = true
  | [], _, _, _, h => by cases h
  | (k', v) :: rest, k, fv, hfs, hlk => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at hfs
    unfold lookupFieldExpr at hlk
    by_cases hk : k' == k
    · simp [hk] at hlk; subst hlk; exact hfs.1
    · simp [hk] at hlk; exact noFreeBvars_of_lookupFieldExpr hfs.2 hlk

private theorem noFreeBvarsList_mkRecLams (Δ : Adts) (nv : Nat) (sig : List RecSig) {bodies : List Expr}
    (hb : noFreeBvarsBodies Δ nv sig sig.length bodies = true) :
    noFreeBvarsList Δ nv (mkRecLams sig bodies) = true := by
  rw [noFreeBvarsList_forall]
  intro v hv
  unfold mkRecLams at hv
  rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
  exact hb

private theorem noFreeBvars_bindMethodSelf (Δ : Adts) {recVal : Expr} (selfTy : Ty) {fnBody : Expr}
    (hr : noFreeBvars Δ 0 recVal = true) (hb : noFreeBvars Δ 1 fnBody = true) :
    noFreeBvars Δ 0 (bindMethodSelf Δ recVal selfTy fnBody) = true := by
  cases selfTy <;> exact noFreeBvars_substList Δ rfl (by simp [noFreeBvarsList, noFreeBvars, hr]) hb

private theorem noFreeBvars_wrapPolyApps (Δ : Adts) (nv : Nat) :
    ∀ (pas : List PolyArg) {e : Expr}, noFreeBvars Δ nv e = true → noFreeBvars Δ nv (wrapPolyApps e pas) = true
  | [], _, h => h
  | .ty _ :: rest, _, h | .key _ :: rest, _, h | .row _ :: rest, _, h =>
    noFreeBvars_wrapPolyApps Δ nv rest h

private theorem map_bvar_noFreeBvars (Δ : Adts) (n : Nat) :
    noFreeBvarsList Δ n ((List.range n).map Expr.bvar) = true := by
  rw [noFreeBvarsList_forall]
  intro v hv
  rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
  simp [noFreeBvars, List.mem_range.mp hi]

private theorem noFreeBvars_applyInstFieldVal (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty) {fv : Expr}
    (hfv : noFreeBvars Δ 0 fv = true) :
    noFreeBvars Δ 0 (applyInstFieldVal Δ pArgs ps fv) = true := by
  have hren : noFreeBvars Δ ps.length (wrapPolyApps (rename Δ (fun i => i + ps.length) fv) pArgs) = true :=
    noFreeBvars_wrapPolyApps Δ ps.length pArgs (noFreeBvars_rename Δ fv (fun _ hi => by omega) hfv)
  cases fv with
  | methVal st b =>
    simp only [noFreeBvars] at hfv
    simp [applyInstFieldVal, noFreeBvars, noFreeBvars_wrapPolyApps Δ 1 pArgs hfv]
  | _ =>
    simp [applyInstFieldVal, noFreeBvars, map_bvar_noFreeBvars, hren]

private theorem noFreeBvarsFields_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)},
      noFreeBvarsFields Δ 0 vfs = true → noFreeBvarsFields Δ 0 (applyInstFields Δ insts vfs) = true
  | [], _ => rfl
  | (k, _) :: rest, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    dsimp only [applyInstFields, noFreeBvarsFields]
    rw [noFreeBvarsFields_applyInstFields Δ insts h.2, Bool.and_true]
    cases lookupFieldInst insts k with
    | none => exact h.1
    | some pair => rcases pair with ⟨pas, ps⟩; exact noFreeBvars_applyInstFieldVal Δ pas ps h.1

private theorem noFreeBvarsFields_mergeRecExtend {Δ : Adts} {vfs uvs : List (PString × Expr)}
    (hv : noFreeBvarsFields Δ 0 vfs = true) (hu : noFreeBvarsFields Δ 0 uvs = true) :
    noFreeBvarsFields Δ 0 (mergeRecExtend vfs uvs) = true := by
  have hrep : ∀ {l : List (PString × Expr)},
      noFreeBvarsFields Δ 0 l = true → noFreeBvarsFields Δ 0 (replaceRecExtendFields uvs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, _⟩
      simp only [noFreeBvarsFields, Bool.and_eq_true] at hl
      dsimp only [replaceRecExtendFields, noFreeBvarsFields]
      rw [ih hl.2, Bool.and_true]
      cases hlk : lookupFieldExpr uvs k with
      | none => exact hl.1
      | some _ => exact noFreeBvars_of_lookupFieldExpr hu hlk
  have happ : ∀ {l : List (PString × Expr)},
      noFreeBvarsFields Δ 0 l = true → noFreeBvarsFields Δ 0 (appendRecExtendFields vfs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, _⟩
      simp only [noFreeBvarsFields, Bool.and_eq_true] at hl
      dsimp only [appendRecExtendFields]
      cases lookupFieldExpr vfs k with
      | some _ => exact ih hl.2
      | none => simp [noFreeBvarsFields, hl.1, ih hl.2]
  exact noFreeBvarsFields_append (hrep hv) (happ hu)

private theorem noFreeBvarsFields_zip {Δ : Adts} {nv : Nat} :
    ∀ (cols : List PString) {vs : List Expr},
      noFreeBvarsList Δ nv vs = true → noFreeBvarsFields Δ nv (cols.zip vs) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cs, _ :: vs, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at h
    simp [noFreeBvarsFields, h.1, noFreeBvarsFields_zip cs h.2]

private theorem noFreeBvars_of_getElem? {Δ : Adts} {nv : Nat} {es : List Expr} {i : Nat} {e : Expr}
    (hes : noFreeBvarsList Δ nv es = true) (hg : es[i]? = some e) :
    noFreeBvars Δ nv e = true :=
  noFreeBvarsList_forall.mp hes e (List.mem_of_getElem? hg)

private theorem noFreeBvarsList_of_rows_getElem? {Δ : Adts} {nv : Nat} {rs : List (List Expr)} {i : Nat} {r : List Expr}
    (hrs : noFreeBvarsRows Δ nv rs = true) (hg : rs[i]? = some r) :
    noFreeBvarsList Δ nv r = true :=
  noFreeBvarsRows_forall.mp hrs r (List.mem_of_getElem? hg)

private theorem evalTableRowN_noFreeBvars {Δ : Adts} {cols : List PString} {rows : List (List Expr)} {nv : NumVal} {outFs : List (PString × Expr)}
    (hrows : noFreeBvarsRows Δ 0 rows = true) (hok : evalTableRowN cols rows nv = .ok outFs) :
    noFreeBvarsFields Δ 0 outFs = true := by
  unfold evalTableRowN at hok
  cases hci : checkExactIndex nv rows.length with
  | error _ => rw [hci] at hok; cases hok
  | ok i =>
    rw [hci] at hok; dsimp only at hok
    cases hr : rows[i]? with
    | none => rw [hr] at hok; cases hok
    | some r => rw [hr] at hok; cases hok; exact noFreeBvarsFields_zip cols (noFreeBvarsList_of_rows_getElem? hrows hr)

private theorem evalTableCell_noFreeBvars {Δ : Adts} {cols : List PString} {rows : List (List Expr)} {nv : NumVal} {k : PString} {cell : Expr}
    (hrows : noFreeBvarsRows Δ 0 rows = true) (hok : evalTableCell cols rows nv k = .ok cell) :
    noFreeBvars Δ 0 cell = true := by
  unfold evalTableCell at hok
  cases hci : checkExactIndex nv rows.length with
  | error _ => rw [hci] at hok; cases hok
  | ok i =>
    rw [hci] at hok; dsimp only at hok
    cases hfc : findColIdx cols k with
    | none =>
      rw [hfc] at hok
      cases hr : rows[i]? <;> (rw [hr] at hok; cases hok)
    | some j =>
      rw [hfc] at hok
      cases hr : rows[i]? with
      | none => rw [hr] at hok; cases hok
      | some r =>
        rw [hr] at hok; dsimp only at hok
        cases hcell : r[j]? with
        | none => rw [hcell] at hok; cases hok
        | some c =>
          rw [hcell] at hok; cases hok
          exact noFreeBvars_of_getElem? (noFreeBvarsList_of_rows_getElem? hrows hr) hcell

private theorem evalTableCellIndex_noFreeBvars {Δ : Adts} {cols : List PString} {rows : List (List Expr)} {rnv cnv : NumVal} {cell : Expr}
    (hrows : noFreeBvarsRows Δ 0 rows = true) (hok : evalTableCellIndex cols rows rnv cnv = .ok cell) :
    noFreeBvars Δ 0 cell = true := by
  unfold evalTableCellIndex at hok
  cases hri : checkExactIndex rnv rows.length with
  | error _ => rw [hri] at hok; cases hok
  | ok i =>
    rw [hri] at hok
    cases hci : checkExactIndex cnv cols.length with
    | error _ => rw [hci] at hok; cases hok
    | ok j =>
      rw [hci] at hok; dsimp only at hok
      cases hr : rows[i]? with
      | none => rw [hr] at hok; cases hok
      | some r =>
        rw [hr] at hok; dsimp only at hok
        cases hcell : r[j]? with
        | none => rw [hcell] at hok; cases hok
        | some c =>
          rw [hcell] at hok; cases hok
          exact noFreeBvars_of_getElem? (noFreeBvarsList_of_rows_getElem? hrows hr) hcell

private theorem evalTableRow_noFreeBvars {Δ : Adts} {cols : List PString} {vs : List Expr} {outFs : List (PString × Expr)}
    (hvs : noFreeBvarsList Δ 0 vs = true) (hok : evalTableRow cols vs = .ok outFs) :
    noFreeBvarsFields Δ 0 outFs = true := by
  unfold evalTableRow at hok
  split at hok
  · cases hok; exact noFreeBvarsFields_zip cols hvs
  · cases hok

private theorem noFreeBvarsList_map_snd {Δ : Adts} :
    ∀ {vfs : List (PString × Expr)},
      noFreeBvarsFields Δ 0 vfs = true → noFreeBvarsList Δ 0 (vfs.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp only [noFreeBvarsFields, Bool.and_eq_true] at h
    simp [noFreeBvarsList, h.1, noFreeBvarsList_map_snd h.2]

private theorem evalTableAddRow_noFreeBvars {Δ : Adts} {cols : List PString} {rows : List (List Expr)} {vfs : List (PString × Expr)} {outRows : List (List Expr)}
    (hrows : noFreeBvarsRows Δ 0 rows = true) (hvfs : noFreeBvarsFields Δ 0 vfs = true)
    (hok : evalTableAddRow cols rows vfs = .ok outRows) :
    noFreeBvarsRows Δ 0 outRows = true := by
  unfold evalTableAddRow at hok
  split at hok
  · cases hok; exact noFreeBvarsRows_append hrows (by simp [noFreeBvarsRows, noFreeBvarsList_map_snd hvfs])
  · cases hok

private theorem projectRow_noFreeBvars {Δ : Adts} {row : List Expr} (hrow : noFreeBvarsList Δ 0 row = true) :
    ∀ {js : List Nat} {r' : List Expr}, projectRow row js = some r' → noFreeBvarsList Δ 0 r' = true
  | [], _, h => by cases h; rfl
  | j :: _, _, h => by
    unfold projectRow at h
    cases hj : row[j]? with
    | none => rw [hj] at h; cases h
    | some c =>
      rw [hj] at h
      cases hp : projectRow row _ with
      | none => rw [hp] at h; cases h
      | some cs =>
        rw [hp] at h; cases h
        simp [noFreeBvarsList, noFreeBvars_of_getElem? hrow hj, projectRow_noFreeBvars hrow hp]

private theorem projectRows_noFreeBvars {Δ : Adts} {js : List Nat} :
    ∀ {rows rs' : List (List Expr)},
      noFreeBvarsRows Δ 0 rows = true → projectRows rows js = some rs' → noFreeBvarsRows Δ 0 rs' = true
  | [], _, _, h => by cases h; rfl
  | r :: rs, _, hrows, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at hrows
    unfold projectRows at h
    cases hpr : projectRow r js with
    | none => rw [hpr] at h; cases h
    | some r' =>
      rw [hpr] at h
      cases hps : projectRows rs js with
      | none => rw [hps] at h; cases h
      | some rs' =>
        rw [hps] at h; cases h
        simp [noFreeBvarsRows, projectRow_noFreeBvars hrows.1 hpr, projectRows_noFreeBvars hrows.2 hps]

private theorem evalTableStack_noFreeBvars {Δ : Adts} {cols1 : List PString} {rows1 : List (List Expr)} {cols2 : List PString} {rows2 outRows : List (List Expr)}
    (hr1 : noFreeBvarsRows Δ 0 rows1 = true) (hr2 : noFreeBvarsRows Δ 0 rows2 = true)
    (hok : evalTableStack cols1 rows1 cols2 rows2 = .ok outRows) :
    noFreeBvarsRows Δ 0 outRows = true := by
  unfold evalTableStack at hok
  split at hok
  · cases hok
  · cases hep : evalTableColIdxs cols2 cols1 with
    | none => rw [hep] at hok; cases hok
    | some perm =>
      rw [hep] at hok; dsimp only at hok
      cases hpr : projectRows rows2 perm with
      | none => rw [hpr] at hok; cases hok
      | some rows2' =>
        rw [hpr] at hok; cases hok
        exact noFreeBvarsRows_append hr1 (projectRows_noFreeBvars hr2 hpr)

private theorem hconcatRows_noFreeBvars {Δ : Adts} :
    ∀ {rs1 rs2 outRows : List (List Expr)},
      noFreeBvarsRows Δ 0 rs1 = true → noFreeBvarsRows Δ 0 rs2 = true →
      hconcatRows rs1 rs2 = some outRows → noFreeBvarsRows Δ 0 outRows = true
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | _ :: rs1, _ :: rs2, _, hr1, hr2, h => by
    simp only [noFreeBvarsRows, Bool.and_eq_true] at hr1 hr2
    unfold hconcatRows at h
    cases hhc : hconcatRows rs1 rs2 with
    | none => rw [hhc] at h; cases h
    | some rest =>
      rw [hhc] at h; cases h
      simp [noFreeBvarsRows, noFreeBvarsList_append hr1.1 hr2.1, hconcatRows_noFreeBvars hr1.2 hr2.2 hhc]

private theorem evalTableHConcat_noFreeBvars {Δ : Adts} {cols1 : List PString} {rows1 : List (List Expr)} {cols2 : List PString} {rows2 outRows : List (List Expr)}
    (hr1 : noFreeBvarsRows Δ 0 rows1 = true) (hr2 : noFreeBvarsRows Δ 0 rows2 = true)
    (hok : evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows) :
    noFreeBvarsRows Δ 0 outRows = true := by
  unfold evalTableHConcat at hok
  split at hok
  · cases hok
  · cases hhc : hconcatRows rows1 rows2 with
    | none => rw [hhc] at hok; cases hok
    | some out => rw [hhc] at hok; cases hok; exact hconcatRows_noFreeBvars hr1 hr2 hhc

private theorem replaceColInRow_noFreeBvars {Δ : Adts} :
    ∀ {j : Nat} {v : Expr} {r r' : List Expr},
      noFreeBvars Δ 0 v = true → noFreeBvarsList Δ 0 r = true →
      replaceColInRow j v r = some r' → noFreeBvarsList Δ 0 r' = true
  | j, _, [], _, _, _, h => by cases j <;> cases h
  | 0, _, _ :: _, _, hv, hr, h => by
    cases h; simp only [noFreeBvarsList, Bool.and_eq_true] at hr ⊢; exact ⟨hv, hr.2⟩
  | j + 1, v, _ :: cs, _, hv, hr, h => by
    simp only [noFreeBvarsList, Bool.and_eq_true] at hr
    unfold replaceColInRow at h
    cases hrep : replaceColInRow j v cs with
    | none => rw [hrep] at h; cases h
    | some cs' =>
      rw [hrep] at h; cases h
      simp [noFreeBvarsList, hr.1, replaceColInRow_noFreeBvars hv hr.2 hrep]

private theorem replaceColInRows_noFreeBvars {Δ : Adts} {j : Nat} :
    ∀ {rows vRows outRows : List (List Expr)},
      noFreeBvarsRows Δ 0 rows = true → noFreeBvarsRows Δ 0 vRows = true →
      replaceColInRows j rows vRows = some outRows → noFreeBvarsRows Δ 0 outRows = true
  | [], [], _, _, _, h => by cases h; rfl
  | [], _ :: _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h => by cases h
  | _ :: _, [] :: _, _, _, _, h => by cases h
  | _ :: _, (_ :: _ :: _) :: _, _, _, _, h => by cases h
  | r :: rs, [v] :: vrs, _, hrows, hvrows, h => by
    simp only [noFreeBvarsRows, noFreeBvarsList, Bool.and_true, Bool.and_eq_true] at hrows hvrows
    unfold replaceColInRows at h
    cases hpr : replaceColInRow j v r with
    | none => rw [hpr] at h; cases h
    | some r' =>
      rw [hpr] at h
      cases hps : replaceColInRows j rs vrs with
      | none => rw [hps] at h; cases h
      | some rs' =>
        rw [hps] at h; cases h
        simp [noFreeBvarsRows, replaceColInRow_noFreeBvars hvrows.1 hrows.1 hpr,
          replaceColInRows_noFreeBvars hrows.2 hvrows.2 hps]

private theorem evalTableReplaceCol_noFreeBvars {Δ : Adts} {cols : List PString} {hintTys : List Ty}
    {rows : List (List Expr)} {k : PString} {vCols : List PString} {vHints : List Ty}
    {vRows : List (List Expr)} {outH : List Ty} {outR : List (List Expr)}
    (hrows : noFreeBvarsRows Δ 0 rows = true) (hvrows : noFreeBvarsRows Δ 0 vRows = true)
    (hok : evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outH, outR)) :
    noFreeBvarsRows Δ 0 outR = true := by
  unfold evalTableReplaceCol at hok
  cases hfc : findColIdx cols k with
  | none => rw [hfc] at hok; cases hok
  | some j =>
    rw [hfc] at hok; dsimp only at hok
    split at hok
    · cases hok
    · cases hrep : replaceColInRows j rows vRows with
      | none => rw [hrep] at hok; cases hok
      | some out => rw [hrep] at hok; cases hok; exact replaceColInRows_noFreeBvars hrows hvrows hrep

private theorem dropIdxList_noFreeBvars {Δ : Adts} :
    ∀ (j : Nat) {es : List Expr}, noFreeBvarsList Δ 0 es = true → noFreeBvarsList Δ 0 (dropIdxList j es) = true
  | j, [], _ => by cases j <;> rfl
  | 0, _ :: _, h => by simp only [noFreeBvarsList, Bool.and_eq_true] at h; exact h.2
  | j + 1, _ :: _, h => by
    dsimp only [dropIdxList]
    simp only [noFreeBvarsList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, dropIdxList_noFreeBvars j h.2⟩

private theorem map_dropIdxList_noFreeBvars {Δ : Adts} (j : Nat) :
    ∀ {rows : List (List Expr)},
      noFreeBvarsRows Δ 0 rows = true → noFreeBvarsRows Δ 0 (rows.map (dropIdxList j)) = true
  | [], _ => rfl
  | _ :: _, h => by
    dsimp only [List.map]
    simp only [noFreeBvarsRows, Bool.and_eq_true] at h ⊢
    exact ⟨dropIdxList_noFreeBvars j h.1, map_dropIdxList_noFreeBvars j h.2⟩

private theorem evalTableDrop_noFreeBvars {Δ : Adts} {cols : List PString} {hintTys : List Ty}
    {rows : List (List Expr)} {k : PString} {outC : List PString} {outH : List Ty} {outR : List (List Expr)}
    (hrows : noFreeBvarsRows Δ 0 rows = true)
    (hok : evalTableDrop cols hintTys rows k = .ok (outC, outH, outR)) :
    noFreeBvarsRows Δ 0 outR = true := by
  unfold evalTableDrop at hok
  cases hfc : findColIdx cols k with
  | none => rw [hfc] at hok; cases hok
  | some j => rw [hfc] at hok; cases hok; exact map_dropIdxList_noFreeBvars j hrows

private theorem evalTableSelect_noFreeBvars {Δ : Adts} {cols : List PString} {hintTys : List Ty}
    {rows : List (List Expr)} {vs : List Expr} {outC : List PString} {outH : List Ty} {outR : List (List Expr)}
    (hrows : noFreeBvarsRows Δ 0 rows = true)
    (hok : evalTableSelect cols hintTys rows vs = .ok (outC, outH, outR)) :
    noFreeBvarsRows Δ 0 outR = true := by
  unfold evalTableSelect at hok
  cases hex : extractStrList vs with
  | none => rw [hex] at hok; cases hok
  | some cs =>
    rw [hex] at hok; dsimp only at hok
    split at hok
    · cases hok
    · cases hec : evalTableColIdxs cols cs with
      | none => rw [hec] at hok; cases hok
      | some idxs =>
        rw [hec] at hok; dsimp only at hok
        cases hpr : projectRows rows idxs with
        | none => rw [hpr] at hok; cases hok
        | some out => rw [hpr] at hok; cases hok; exact projectRows_noFreeBvars hrows hpr

private theorem findCasesBranch_noFreeBvars {Δ : Adts} {adtId target : Nat} :
    ∀ {brs : List (Nat × Expr)} {body : Expr},
      noFreeBvarsBranches Δ 0 adtId brs = true →
      findCasesBranch brs target = some body →
      noFreeBvars Δ (branchArity Δ adtId target) body = true
  | [], _, _, h => by cases h
  | (vi, b) :: rest, body, hbrs, h => by
    simp only [noFreeBvarsBranches, Nat.zero_add, Bool.and_eq_true] at hbrs
    unfold findCasesBranch at h
    by_cases hvi : (vi == target) = true
    · simp only [hvi, ↓reduceIte, Option.some.injEq] at h
      have hvieq : vi = target := LawfulBEq.eq_of_beq hvi
      subst hvieq; subst h; exact hbrs.1
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte] at h
      exact findCasesBranch_noFreeBvars hbrs.2 h

private theorem noFreeBvars_peelFold {Δ : Adts} :
    ∀ (e : Expr), noFreeBvars Δ 0 e = true → noFreeBvars Δ 0 (peelFold e) = true
  | .fold _ x, h => noFreeBvars_peelFold x h
  | .bvar _, h | .gvar _, h | .lit _, h | .lam _ _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tyLam _, h | .tyApp _ _, h | .keyLam _ _, h | .keyApp _ _, h
  | .rowLam _ _, h | .rowApp _ _, h | .unfold _, h | .tuple _ _, h | .tupleGet _ _, h
  | .record _ _, h | .recExtend _ _, h | .instFields _ _, h | .getField _ _, h | .getFieldDirect _ _, h
  | .rowLit _ _, h | .rowLit1 _ _, h | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h | .tableHConcat _ _, h
  | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h | .tableSelect _ _, h
  | .refVal _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .arrVal _, h | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h
  | .rawArraySet _ _ _, h | .rawArrayLen _, h | .adtCtor _ _ _ _ _, h | .cases_ _ _ _ _ _ _, h
  | .isAdt _ _, h | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h
  | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h
  | .tryCatch _ _, h | .raise _, h | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => h

private theorem extractGroundVal_noFreeBvars {Δ : Adts} {tag : GroundTag} {s w : Expr}
    (hs : noFreeBvars Δ 0 s = true) (hex : extractGroundVal tag s = some w) :
    noFreeBvars Δ 0 w = true := by
  cases tag with
  | num | str | bool | nothing =>
    unfold extractGroundVal at hex
    generalize peelWrappers s = u at hex
    cases u with
    | lit l => cases l <;> (try cases hex) <;> rfl
    | _ => cases hex
  | adt0 adtId =>
    unfold extractGroundVal at hex
    have hpf := noFreeBvars_peelFold s hs
    generalize peelFold s = u at hex hpf
    cases u with
    | adtCtor a _ _ al _ =>
      cases al with
      | none => cases hex
      | some _ =>
        dsimp only at hex
        split at hex
        · cases hex; exact hpf
        · cases hex
    | _ => cases hex

private theorem noFreeBvarsBodies_getElem? {Δ : Adts} {nv nRec : Nat} :
    ∀ {sig : List RecSig} {bodies : List Expr} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty} {fbody : Expr},
      noFreeBvarsBodies Δ nv sig nRec bodies = true →
      sig[idx]? = some (pbs, ps, rt) →
      bodies[idx]? = some fbody →
      noFreeBvars Δ (nv + (ps.length + nRec)) fbody = true
  | [], _, _, _, _, _, _, _, hs, _ => by simp at hs
  | _, [], _, _, _, _, _, _, _, hb => by simp at hb
  | (_, ps0, _) :: _, b :: _, 0, _, _, _, _, h, hs, hb => by
    simp at hs hb
    rcases hs with ⟨_, rfl, _⟩; subst hb
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    exact h.1
  | (_, _, _) :: ss, _ :: bs, i + 1, _, _, _, _, h, hs, hb => by
    simp at hs hb
    simp only [noFreeBvarsBodies, Bool.and_eq_true] at h
    exact noFreeBvarsBodies_getElem? h.2 hs hb

private theorem rtStoreFree_of_list_mid {defPure : Nat → Bool} {vs rest : List Expr} {e : Expr}
    (h : exprListStoreFreeParam true defPure (vs ++ e :: rest) = true) :
    rtStoreFree defPure e = true := by
  induction vs with
  | nil => simp only [List.nil_append, exprListStoreFreeParam, Bool.and_eq_true] at h; exact h.1
  | cons _ xs ih => simp only [List.cons_append, exprListStoreFreeParam, Bool.and_eq_true] at h; exact ih h.2

private theorem rtStoreFree_of_fields_mid {defPure : Nat → Bool} {vfs rest : List (PString × Expr)} {k : PString} {e : Expr}
    (h : exprFieldsStoreFreeParam true defPure (vfs ++ (k, e) :: rest) = true) :
    rtStoreFree defPure e = true := by
  induction vfs with
  | nil => simp only [List.nil_append, exprFieldsStoreFreeParam, Bool.and_eq_true] at h; exact h.1
  | cons p xs ih =>
    rcases p with ⟨_, _⟩
    simp only [List.cons_append, exprFieldsStoreFreeParam, Bool.and_eq_true] at h; exact ih h.2

private theorem rtStoreFree_of_rows_mid {defPure : Nat → Bool} {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e : Expr}
    (h : exprRowsStoreFreeParam true defPure (vrows ++ (vs ++ e :: restCells) :: restRows) = true) :
    rtStoreFree defPure e = true := by
  induction vrows with
  | nil =>
    simp only [List.nil_append, exprRowsStoreFreeParam, Bool.and_eq_true] at h
    exact rtStoreFree_of_list_mid h.1
  | cons _ rs ih =>
    simp only [List.cons_append, exprRowsStoreFreeParam, Bool.and_eq_true] at h
    exact ih h.2

private theorem noFreeBvarsList_replace_mid {Δ : Adts} {vs rest : List Expr} {e e' : Expr}
    (h : noFreeBvarsList Δ 0 (vs ++ e :: rest) = true)
    (he' : noFreeBvars Δ 0 e' = true) :
    noFreeBvars Δ 0 e = true ∧ noFreeBvarsList Δ 0 (vs ++ e' :: rest) = true := by
  induction vs with
  | nil =>
    simp only [List.nil_append, noFreeBvarsList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, he', h.2⟩
  | cons x xs ih =>
    simp only [List.cons_append, noFreeBvarsList, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hxs⟩ := ih h.2
    exact ⟨he, h.1, hxs⟩

private theorem noFreeBvarsFields_replace_mid {Δ : Adts} {vfs rest : List (PString × Expr)} {k : PString} {e e' : Expr}
    (h : noFreeBvarsFields Δ 0 (vfs ++ (k, e) :: rest) = true)
    (he' : noFreeBvars Δ 0 e' = true) :
    noFreeBvars Δ 0 e = true ∧ noFreeBvarsFields Δ 0 (vfs ++ (k, e') :: rest) = true := by
  induction vfs with
  | nil =>
    simp only [List.nil_append, noFreeBvarsFields, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, he', h.2⟩
  | cons p xs ih =>
    rcases p with ⟨_, _⟩
    simp only [List.cons_append, noFreeBvarsFields, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hxs⟩ := ih h.2
    exact ⟨he, h.1, hxs⟩

private theorem noFreeBvars_of_list_mid {Δ : Adts} {vs rest : List Expr} {e : Expr}
    (h : noFreeBvarsList Δ 0 (vs ++ e :: rest) = true) :
    noFreeBvars Δ 0 e = true :=
  noFreeBvarsList_forall.mp h e (List.mem_append_right _ List.mem_cons_self)

private theorem noFreeBvars_of_fields_mid {Δ : Adts} {vfs rest : List (PString × Expr)} {k : PString} {e : Expr}
    (h : noFreeBvarsFields Δ 0 (vfs ++ (k, e) :: rest) = true) :
    noFreeBvars Δ 0 e = true :=
  noFreeBvarsFields_forall.mp h (k, e) (List.mem_append_right _ List.mem_cons_self)

private theorem noFreeBvars_of_rows_mid {Δ : Adts} {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e : Expr}
    (h : noFreeBvarsRows Δ 0 (vrows ++ (vs ++ e :: restCells) :: restRows) = true) :
    noFreeBvars Δ 0 e = true :=
  noFreeBvars_of_list_mid (noFreeBvarsRows_forall.mp h _ (List.mem_append_right _ List.mem_cons_self))

private theorem noFreeBvarsRows_replace_mid {Δ : Adts} {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e e' : Expr}
    (h : noFreeBvarsRows Δ 0 (vrows ++ (vs ++ e :: restCells) :: restRows) = true)
    (he' : noFreeBvars Δ 0 e' = true) :
    noFreeBvarsRows Δ 0 (vrows ++ (vs ++ e' :: restCells) :: restRows) = true := by
  induction vrows with
  | nil =>
    simp only [List.nil_append, noFreeBvarsRows, Bool.and_eq_true] at h ⊢
    exact ⟨(noFreeBvarsList_replace_mid h.1 he').2, h.2⟩
  | cons r rs ih =>
    simp only [List.cons_append, noFreeBvarsRows, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

private theorem mem_foldr_append {r : List Expr} {rs : List (List Expr)} {x : Expr}
    (hr : r ∈ rs) (hx : x ∈ r) : x ∈ rs.foldr (· ++ ·) [] := by
  induction rs with
  | nil => cases hr
  | cons hd tl ih =>
    rcases List.mem_cons.mp hr with rfl | htl
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ (ih htl)

theorem step_preserves_noFreeBvars_of_typed {Δ : Adts} {D : Defs} {ST : StoreTy} {defPure : Nat → Bool}
    (hDefs : ∀ i d, defPure i = true → D[i]? = some d → noFreeBvars Δ 0 d.body = true)
    {σ σ' : Store} {a0 a1 : Nat} {e : Expr} {out : StepOutcome}
    (hs : Step Δ D σ a0 e σ' a1 out) :
    ∀ {e' : Expr} {T : Ty},
      out = .step e' →
      rtStoreFree defPure e = true →
      noFreeBvars Δ 0 e = true →
      @HasType Δ D ST trivialRefineInv 0 [] [] [] e T →
      noFreeBvars Δ 0 e' = true := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  induction hs with
  | s_gvar hd =>
    intro _ _ hout hsf _ _
    cases hout
    exact hDefs _ _ hsf hd
  | s_letrec =>
    intro _ _ hout _ hnfb _
    cases hout
    simp only [noFreeBvars, Nat.zero_add, Bool.and_eq_true] at hnfb
    exact noFreeBvars_substList Δ (by simp [mkRecLams]) (noFreeBvarsList_mkRecLams Δ 0 _ hnfb.1) hnfb.2
  | s_fold_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_unfold_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_unfold_val _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_tyApp_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tyApp_tyLam =>
    intro _ _ hout _ hnfb _; cases hout
    unfold substTyExpr0; rw [noFreeBvars_substAllExpr]; exact hnfb
  | s_tyApp_recLam _ _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_keyApp_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_keyApp_keyLam =>
    intro _ _ hout _ hnfb _; cases hout
    unfold substKeyExpr0; rw [noFreeBvars_substAllExpr]; exact hnfb
  | s_keyApp_recLam _ _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_rowApp_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_rowApp_rowLam =>
    intro _ _ hout _ hnfb _; cases hout
    unfold substRowExpr0; rw [noFreeBvars_substAllExpr]; exact hnfb
  | s_rowApp_recLam _ _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_tuple_elem_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (List.mem_append_right _ List.mem_cons_self)
    exact (noFreeBvarsList_replace_mid hnfb (ih rfl (rtStoreFree_of_list_mid hsf) (noFreeBvars_of_list_mid hnfb) ht0)).2
  | s_tuple_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_tupleGet_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tupleGet_val _ hget =>
    intro _ _ hout _ hnfb _; cases hout; exact noFreeBvars_of_getElem? hnfb hget
  | @s_record_field_step _ _ _ optId vfs k e0 e0' rest _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    have hmem : e0 ∈ evalSubExprs (.record optId (vfs ++ (k, e0) :: rest)) := by
      have hm0 : e0 ∈ ((vfs ++ (k, e0) :: rest).map Prod.snd) :=
        List.mem_map.mpr ⟨(k, e0), List.mem_append_right _ List.mem_cons_self, rfl⟩
      cases optId with
      | none => exact hm0
      | some _ =>
        simp only [evalSubExprs, List.mem_filter, Bool.not_eq_true']
        exact ⟨hm0, step_not_val hs0⟩
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ hmem
    exact (noFreeBvarsFields_replace_mid hnfb (ih rfl (rtStoreFree_of_fields_mid hsf) (noFreeBvars_of_fields_mid hnfb) ht0)).2
  | s_record_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_recExtend_base_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | @s_recExtend_upd_step _ _ _ _ uvs k e0 _ rest _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    have hmem : e0 ∈ ((uvs ++ (k, e0) :: rest).map Prod.snd) :=
      List.mem_map.mpr ⟨(k, e0), List.mem_append_right _ List.mem_cons_self, rfl⟩
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ hmem)
    exact ⟨hnfb.1, (noFreeBvarsFields_replace_mid hnfb.2 (ih rfl (rtStoreFree_of_fields_mid hsf.2) (noFreeBvars_of_fields_mid hnfb.2) ht0)).2⟩
  | s_recExtend_val _ _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact noFreeBvarsFields_mergeRecExtend hnfb.1 hnfb.2
  | s_instFields_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_instFields_val _ =>
    intro _ _ hout _ hnfb _; cases hout; exact noFreeBvarsFields_applyInstFields Δ _ hnfb
  | s_getField_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_getField_meth _ hlk =>
    intro _ _ hout _ hnfb _; cases hout
    have hfn := noFreeBvars_of_lookupFieldExpr hnfb hlk
    exact noFreeBvars_bindMethodSelf Δ _ hnfb hfn
  | s_getField_val _ hlk _ =>
    intro _ _ hout _ hnfb _; cases hout; exact noFreeBvars_of_lookupFieldExpr hnfb hlk
  | s_getFieldDirect_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_getFieldDirect_val _ hlk _ =>
    intro _ _ hout _ hnfb _; cases hout; exact noFreeBvars_of_lookupFieldExpr hnfb hlk
  | @s_rowLit_field_step _ _ _ _ vfs k e0 _ rest _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    have hmem : e0 ∈ ((vfs ++ (k, e0) :: rest).map Prod.snd) :=
      List.mem_map.mpr ⟨(k, e0), List.mem_append_right _ List.mem_cons_self, rfl⟩
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ hmem
    exact (noFreeBvarsFields_replace_mid hnfb (ih rfl (rtStoreFree_of_fields_mid hsf) (noFreeBvars_of_fields_mid hnfb) ht0)).2
  | s_rowLit_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_rowLit1_col_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_rowLit1_val_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_rowLit1_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    simp [noFreeBvars, noFreeBvarsFields, hnfb.2]
  | s_rowGet_row_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_rowGet_col_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_rowGet_val _ hlk =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact noFreeBvars_of_lookupFieldExpr hnfb.1 hlk
  | s_rowHas_row_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_rowHas_col_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_rowHas_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_rowColCount_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_rowColCount_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_rowColNameN_row_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_rowColNameN_idx_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_rowColNameN_ok _ _ => intro _ _ hout _ _ _; cases hout; rfl
  | @s_tableLit_cell_step _ _ _ _ _ _ vrows vs e0 _ restCells restRows _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    have hmem : e0 ∈ (vrows ++ (vs ++ e0 :: restCells) :: restRows).foldr (· ++ ·) [] :=
      mem_foldr_append (List.mem_append_right _ List.mem_cons_self) (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ hmem
    exact noFreeBvarsRows_replace_mid hnfb (ih rfl (rtStoreFree_of_rows_mid hsf) (noFreeBvars_of_rows_mid hnfb) ht0)
  | s_tableLit_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_tableEmpty1_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tableEmpty1_val => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableEmptyFromRow_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tableEmptyFromRow_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableLen_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tableLen_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableColCount_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tableColCount_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableColNameN_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableColNameN_idx_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableColNameN_ok _ _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableRowN_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableRowN_idx_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableRowN_ok _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableRowN_noFreeBvars hnfb.1 hok
  | s_tableCell_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨ih rfl hsf.1.1 hnfb.1.1 ht0, hnfb.1.2⟩, hnfb.2⟩
  | s_tableCell_ridx_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨⟨hnfb.1.1, ih rfl hsf.1.2 hnfb.1.2 ht0⟩, hnfb.2⟩
  | s_tableCell_col_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.tail _ (.head _)))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableCell_ok _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableCell_noFreeBvars hnfb.1.1 hok
  | s_tableCellIndex_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨ih rfl hsf.1.1 hnfb.1.1 ht0, hnfb.1.2⟩, hnfb.2⟩
  | s_tableCellIndex_ridx_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨⟨hnfb.1.1, ih rfl hsf.1.2 hnfb.1.2 ht0⟩, hnfb.2⟩
  | s_tableCellIndex_cidx_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.tail _ (.head _)))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableCellIndex_ok _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableCellIndex_noFreeBvars hnfb.1.1 hok
  | s_tableRow_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableRow_arg_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨hnfb.1, (noFreeBvarsList_replace_mid hnfb.2 (ih rfl (rtStoreFree_of_list_mid hsf.2) (noFreeBvars_of_list_mid hnfb.2) ht0)).2⟩
  | s_tableRow_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableRow_noFreeBvars hnfb.2 hok
  | s_tableEmpty_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_tableEmpty_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_tableAddRow_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableAddRow_row_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableAddRow_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableAddRow_noFreeBvars hnfb.1 hnfb.2 hok
  | s_tableStack_t1_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableStack_t2_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableStack_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableStack_noFreeBvars hnfb.1 hnfb.2 hok
  | s_tableHConcat_t1_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableHConcat_t2_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableHConcat_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableHConcat_noFreeBvars hnfb.1 hnfb.2 hok
  | s_tableReplaceCol_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨ih rfl hsf.1.1 hnfb.1.1 ht0, hnfb.1.2⟩, hnfb.2⟩
  | s_tableReplaceCol_col_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨⟨hnfb.1.1, ih rfl hsf.1.2 hnfb.1.2 ht0⟩, hnfb.2⟩
  | s_tableReplaceCol_vals_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.tail _ (.head _)))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableReplaceCol_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableReplaceCol_noFreeBvars hnfb.1.1 hnfb.2 hok
  | s_tableDrop_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableDrop_col_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableDrop_ok _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableDrop_noFreeBvars hnfb.1 hok
  | s_tableRename_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨ih rfl hsf.1.1 hnfb.1.1 ht0, hnfb.1.2⟩, hnfb.2⟩
  | s_tableRename_old_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.head _))
    exact ⟨⟨hnfb.1.1, ih rfl hsf.1.2 hnfb.1.2 ht0⟩, hnfb.2⟩
  | s_tableRename_new_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (.tail _ (.head _)))
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_tableRename_ok _ _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact hnfb.1.1
  | s_tableSelect_tbl_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_tableSelect_col_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨hnfb.1, (noFreeBvarsList_replace_mid hnfb.2 (ih rfl (rtStoreFree_of_list_mid hsf.2) (noFreeBvars_of_list_mid hnfb.2) ht0)).2⟩
  | s_tableSelect_ok _ _ hok =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact evalTableSelect_noFreeBvars hnfb.1 hok
  | s_adtCtor_arg_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (List.mem_append_right _ List.mem_cons_self)
    exact (noFreeBvarsList_replace_mid hnfb (ih rfl (rtStoreFree_of_list_mid hsf) (noFreeBvars_of_list_mid hnfb) ht0)).2
  | s_adtCtor_alloc _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_cases_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨⟨hnfb.1.1.1, ih rfl hsf.1.1 hnfb.1.1.2 ht0⟩, hnfb.1.2⟩, hnfb.2⟩
  | s_cases_match hvs hfind =>
    intro _ _ hout _ hnfb ht; cases hout
    have har := cases_adtCtor_arity_of_typed hvs ht
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact noFreeBvars_substList Δ har hnfb.1.1.2 (findCasesBranch_noFreeBvars hnfb.1.2 hfind)
  | s_cases_else _ _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, noFreeBvarsOpt, Bool.and_eq_true] at hnfb
    exact hnfb.2
  | s_isAdt_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_isAdt_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_isVariant_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_isVariant_val _ => intro _ _ hout _ _ _; cases hout; rfl
  | s_asTag_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_asTag_hit _ hex =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact extractGroundVal_noFreeBvars hnfb.1 hex
  | s_asTag_miss _ _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    exact hnfb.2
  | s_app_fn_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_app_arg_step _ _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.tail _ (List.mem_append_right _ List.mem_cons_self))
    exact ⟨hnfb.1, (noFreeBvarsList_replace_mid hnfb.2 (ih rfl (rtStoreFree_of_list_mid hsf.2) (noFreeBvars_of_list_mid hnfb.2) ht0)).2⟩
  | s_app_lam _ hlen =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Nat.zero_add, Bool.and_eq_true] at hnfb
    exact noFreeBvars_substList Δ hlen hnfb.2 hnfb.1
  | s_app_recLam _ _ hsig hbod _ hlen =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb
    have hfb := noFreeBvarsBodies_getElem? hnfb.1 hsig hbod
    simp only [Nat.zero_add] at hfb
    rw [← noFreeBvars_applyPolyArgsExpr Δ _ _ _ _] at hfb
    exact noFreeBvars_substList Δ (by simp [mkRecLams, hlen])
      (noFreeBvarsList_append hnfb.2 (noFreeBvarsList_mkRecLams Δ 0 _ hnfb.1)) hfb
  | s_prim_arg_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (List.mem_append_right _ List.mem_cons_self)
    exact (noFreeBvarsList_replace_mid hnfb (ih rfl (rtStoreFree_of_list_mid hsf.2) (noFreeBvars_of_list_mid hnfb) ht0)).2
  | s_prim_ok _ hδ =>
    intro _ _ hout _ _ _; cases hout
    obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hδ
    rfl
  | s_let_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_let_val _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Nat.zero_add, Bool.and_eq_true] at hnfb
    exact noFreeBvars_substList Δ rfl (by simp [noFreeBvarsList, hnfb.1]) hnfb.2
  | s_if_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨⟨ih rfl hsf.1.1 hnfb.1.1 ht0, hnfb.1.2⟩, hnfb.2⟩
  | s_if_true =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb; exact hnfb.1.2
  | s_if_false =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb; exact hnfb.2
  | s_seq_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_seq_val _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb; exact hnfb.2
  | s_sub_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_sub_val _ =>
    intro _ _ hout _ hnfb _; cases hout; exact hnfb
  | s_raise_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout; dsimp only [noFreeBvars]
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ih rfl hsf hnfb ht0
  | s_refineCast_step hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨ih rfl hsf.1 hnfb.1 ht0, hnfb.2⟩
  | s_refineCast_val _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Nat.zero_add, Bool.and_eq_true] at hnfb ⊢
    exact ⟨hnfb.1, noFreeBvars_substList Δ rfl (by simp [noFreeBvarsList, hnfb.1]) hnfb.2⟩
  | s_refineCheck_step _ hs0 ih =>
    intro _ _ hout hsf hnfb ht; cases hout
    simp only [exprStoreFreeParam, noFreeBvars, Bool.and_eq_true] at hsf hnfb ⊢
    obtain ⟨_, ht0⟩ := hasType_evalSubExprs_typed ht _ (.head _)
    exact ⟨hnfb.1, ih rfl hsf.2 hnfb.2 ht0⟩
  | s_refineCheck_true _ =>
    intro _ _ hout _ hnfb _; cases hout
    simp only [noFreeBvars, Bool.and_eq_true] at hnfb; exact hnfb.1
  | _ =>
    intro _ _ hout hsf _ _
    (try cases hout) <;> cases hsf

theorem step_mapDefs_of_rtStoreFree {Δ : Adts} {D1 D2 : Defs} {defPure : Nat → Bool}
    (hMap : ∀ i d, defPure i = true → D1[i]? = some d → D2[i]? = some d)
    {σ σ' : Store} {a0 a1 : Nat} {e : Expr} {out : StepOutcome}
    (hs : Step Δ D1 σ a0 e σ' a1 out)
    (hsf : rtStoreFree defPure e = true) :
    Step Δ D2 σ a0 e σ' a1 out := by
  induction hs with
  | s_gvar hd => exact .s_gvar (hMap _ _ hsf hd)
  | s_letrec => exact .s_letrec
  | s_fold_step _ ih => exact .s_fold_step (ih hsf)
  | s_fold_err _ ih => exact .s_fold_err (ih hsf)
  | s_unfold_step _ ih => exact .s_unfold_step (ih hsf)
  | s_unfold_err _ ih => exact .s_unfold_err (ih hsf)
  | s_unfold_val hv => exact .s_unfold_val hv
  | s_tyApp_step _ ih => exact .s_tyApp_step (ih hsf)
  | s_tyApp_err _ ih => exact .s_tyApp_err (ih hsf)
  | s_tyApp_tyLam => exact .s_tyApp_tyLam
  | s_tyApp_recLam h1 h2 => exact .s_tyApp_recLam h1 h2
  | s_keyApp_step _ ih => exact .s_keyApp_step (ih hsf)
  | s_keyApp_err _ ih => exact .s_keyApp_err (ih hsf)
  | s_keyApp_keyLam => exact .s_keyApp_keyLam
  | s_keyApp_recLam h1 h2 => exact .s_keyApp_recLam h1 h2
  | s_rowApp_step _ ih => exact .s_rowApp_step (ih hsf)
  | s_rowApp_err _ ih => exact .s_rowApp_err (ih hsf)
  | s_rowApp_rowLam => exact .s_rowApp_rowLam
  | s_rowApp_recLam h1 h2 => exact .s_rowApp_recLam h1 h2
  | s_tuple_elem_step hv _ ih => exact .s_tuple_elem_step hv (ih (rtStoreFree_of_list_mid hsf))
  | s_tuple_elem_err hv _ ih => exact .s_tuple_elem_err hv (ih (rtStoreFree_of_list_mid hsf))
  | s_tuple_alloc hv => exact .s_tuple_alloc hv
  | s_tupleGet_step _ ih => exact .s_tupleGet_step (ih hsf)
  | s_tupleGet_err _ ih => exact .s_tupleGet_err (ih hsf)
  | s_tupleGet_val h1 h2 => exact .s_tupleGet_val h1 h2
  | s_record_field_step hv _ ih => exact .s_record_field_step hv (ih (rtStoreFree_of_fields_mid hsf))
  | s_record_field_err hv _ ih => exact .s_record_field_err hv (ih (rtStoreFree_of_fields_mid hsf))
  | s_record_alloc hv => exact .s_record_alloc hv
  | s_recExtend_base_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_recExtend_base_step (ih hsf.1)
  | s_recExtend_base_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_recExtend_base_err (ih hsf.1)
  | s_recExtend_upd_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_recExtend_upd_step h1 h2 (ih (rtStoreFree_of_fields_mid hsf.2))
  | s_recExtend_upd_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_recExtend_upd_err h1 h2 (ih (rtStoreFree_of_fields_mid hsf.2))
  | s_recExtend_val h1 h2 => exact .s_recExtend_val h1 h2
  | s_instFields_step _ ih => exact .s_instFields_step (ih hsf)
  | s_instFields_err _ ih => exact .s_instFields_err (ih hsf)
  | s_instFields_val h1 => exact .s_instFields_val h1
  | s_getField_step _ ih => exact .s_getField_step (ih hsf)
  | s_getField_err _ ih => exact .s_getField_err (ih hsf)
  | s_getField_meth h1 h2 => exact .s_getField_meth h1 h2
  | s_getField_val h1 h2 h3 => exact .s_getField_val h1 h2 h3
  | s_getFieldDirect_step _ ih => exact .s_getFieldDirect_step (ih hsf)
  | s_getFieldDirect_err _ ih => exact .s_getFieldDirect_err (ih hsf)
  | s_getFieldDirect_val h1 h2 h3 => exact .s_getFieldDirect_val h1 h2 h3
  | s_rowLit_field_step hv _ ih => exact .s_rowLit_field_step hv (ih (rtStoreFree_of_fields_mid hsf))
  | s_rowLit_field_err hv _ ih => exact .s_rowLit_field_err hv (ih (rtStoreFree_of_fields_mid hsf))
  | s_rowLit_alloc hv => exact .s_rowLit_alloc hv
  | s_rowLit1_col_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowLit1_col_step (ih hsf.1)
  | s_rowLit1_col_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowLit1_col_err (ih hsf.1)
  | s_rowLit1_val_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowLit1_val_step hv (ih hsf.2)
  | s_rowLit1_val_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowLit1_val_err hv (ih hsf.2)
  | s_rowLit1_alloc hv => exact .s_rowLit1_alloc hv
  | s_rowGet_row_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowGet_row_step (ih hsf.1)
  | s_rowGet_row_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowGet_row_err (ih hsf.1)
  | s_rowGet_col_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowGet_col_step hv (ih hsf.2)
  | s_rowGet_col_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowGet_col_err hv (ih hsf.2)
  | s_rowGet_val h1 h2 => exact .s_rowGet_val h1 h2
  | s_rowGet_missing h1 h2 => exact .s_rowGet_missing h1 h2
  | s_rowHas_row_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowHas_row_step (ih hsf.1)
  | s_rowHas_row_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowHas_row_err (ih hsf.1)
  | s_rowHas_col_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowHas_col_step hv (ih hsf.2)
  | s_rowHas_col_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowHas_col_err hv (ih hsf.2)
  | s_rowHas_val h1 => exact .s_rowHas_val h1
  | s_rowColCount_step _ ih => exact .s_rowColCount_step (ih hsf)
  | s_rowColCount_err _ ih => exact .s_rowColCount_err (ih hsf)
  | s_rowColCount_val h1 => exact .s_rowColCount_val h1
  | s_rowColNameN_row_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowColNameN_row_step (ih hsf.1)
  | s_rowColNameN_row_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowColNameN_row_err (ih hsf.1)
  | s_rowColNameN_idx_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowColNameN_idx_step hv (ih hsf.2)
  | s_rowColNameN_idx_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_rowColNameN_idx_err hv (ih hsf.2)
  | s_rowColNameN_ok h1 h2 => exact .s_rowColNameN_ok h1 h2
  | s_rowColNameN_err h1 h2 => exact .s_rowColNameN_err h1 h2
  | s_tableLit_cell_step h1 h2 _ ih => exact .s_tableLit_cell_step h1 h2 (ih (rtStoreFree_of_rows_mid hsf))
  | s_tableLit_cell_err h1 h2 _ ih => exact .s_tableLit_cell_err h1 h2 (ih (rtStoreFree_of_rows_mid hsf))
  | s_tableLit_alloc h1 => exact .s_tableLit_alloc h1
  | s_tableEmpty1_step _ ih => exact .s_tableEmpty1_step (ih hsf)
  | s_tableEmpty1_err _ ih => exact .s_tableEmpty1_err (ih hsf)
  | s_tableEmpty1_val => exact .s_tableEmpty1_val
  | s_tableEmptyFromRow_step _ ih => exact .s_tableEmptyFromRow_step (ih hsf)
  | s_tableEmptyFromRow_err _ ih => exact .s_tableEmptyFromRow_err (ih hsf)
  | s_tableEmptyFromRow_val h1 => exact .s_tableEmptyFromRow_val h1
  | s_tableLen_step _ ih => exact .s_tableLen_step (ih hsf)
  | s_tableLen_err _ ih => exact .s_tableLen_err (ih hsf)
  | s_tableLen_val h1 => exact .s_tableLen_val h1
  | s_tableColCount_step _ ih => exact .s_tableColCount_step (ih hsf)
  | s_tableColCount_err _ ih => exact .s_tableColCount_err (ih hsf)
  | s_tableColCount_val h1 => exact .s_tableColCount_val h1
  | s_tableColNameN_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableColNameN_tbl_step (ih hsf.1)
  | s_tableColNameN_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableColNameN_tbl_err (ih hsf.1)
  | s_tableColNameN_idx_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableColNameN_idx_step hv (ih hsf.2)
  | s_tableColNameN_idx_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableColNameN_idx_err hv (ih hsf.2)
  | s_tableColNameN_ok h1 h2 => exact .s_tableColNameN_ok h1 h2
  | s_tableColNameN_err h1 h2 => exact .s_tableColNameN_err h1 h2
  | s_tableRowN_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRowN_tbl_step (ih hsf.1)
  | s_tableRowN_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRowN_tbl_err (ih hsf.1)
  | s_tableRowN_idx_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRowN_idx_step hv (ih hsf.2)
  | s_tableRowN_idx_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRowN_idx_err hv (ih hsf.2)
  | s_tableRowN_ok h1 h2 => exact .s_tableRowN_ok h1 h2
  | s_tableRowN_err h1 h2 => exact .s_tableRowN_err h1 h2
  | s_tableCell_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_tbl_step (ih hsf.1.1)
  | s_tableCell_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_tbl_err (ih hsf.1.1)
  | s_tableCell_ridx_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_ridx_step hv (ih hsf.1.2)
  | s_tableCell_ridx_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_ridx_err hv (ih hsf.1.2)
  | s_tableCell_col_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_col_step h1 h2 (ih hsf.2)
  | s_tableCell_col_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCell_col_err h1 h2 (ih hsf.2)
  | s_tableCell_ok h1 h2 => exact .s_tableCell_ok h1 h2
  | s_tableCell_err h1 h2 => exact .s_tableCell_err h1 h2
  | s_tableCellIndex_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_tbl_step (ih hsf.1.1)
  | s_tableCellIndex_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_tbl_err (ih hsf.1.1)
  | s_tableCellIndex_ridx_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_ridx_step hv (ih hsf.1.2)
  | s_tableCellIndex_ridx_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_ridx_err hv (ih hsf.1.2)
  | s_tableCellIndex_cidx_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_cidx_step h1 h2 (ih hsf.2)
  | s_tableCellIndex_cidx_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableCellIndex_cidx_err h1 h2 (ih hsf.2)
  | s_tableCellIndex_ok h1 h2 => exact .s_tableCellIndex_ok h1 h2
  | s_tableCellIndex_err h1 h2 => exact .s_tableCellIndex_err h1 h2
  | s_tableRow_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRow_tbl_step (ih hsf.1)
  | s_tableRow_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRow_tbl_err (ih hsf.1)
  | s_tableRow_arg_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_tableRow_arg_step h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_tableRow_arg_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_tableRow_arg_err h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_tableRow_ok h1 h2 h3 => exact .s_tableRow_ok h1 h2 h3
  | s_tableRow_err h1 h2 h3 => exact .s_tableRow_err h1 h2 h3
  | s_tableEmpty_step _ ih => exact .s_tableEmpty_step (ih hsf)
  | s_tableEmpty_err _ ih => exact .s_tableEmpty_err (ih hsf)
  | s_tableEmpty_val h1 => exact .s_tableEmpty_val h1
  | s_tableAddRow_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableAddRow_tbl_step (ih hsf.1)
  | s_tableAddRow_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableAddRow_tbl_err (ih hsf.1)
  | s_tableAddRow_row_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableAddRow_row_step hv (ih hsf.2)
  | s_tableAddRow_row_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableAddRow_row_err hv (ih hsf.2)
  | s_tableAddRow_ok h1 h2 h3 => exact .s_tableAddRow_ok h1 h2 h3
  | s_tableAddRow_err h1 h2 h3 => exact .s_tableAddRow_err h1 h2 h3
  | s_tableStack_t1_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableStack_t1_step (ih hsf.1)
  | s_tableStack_t1_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableStack_t1_err (ih hsf.1)
  | s_tableStack_t2_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableStack_t2_step hv (ih hsf.2)
  | s_tableStack_t2_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableStack_t2_err hv (ih hsf.2)
  | s_tableStack_ok h1 h2 h3 => exact .s_tableStack_ok h1 h2 h3
  | s_tableStack_err h1 h2 h3 => exact .s_tableStack_err h1 h2 h3
  | s_tableHConcat_t1_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableHConcat_t1_step (ih hsf.1)
  | s_tableHConcat_t1_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableHConcat_t1_err (ih hsf.1)
  | s_tableHConcat_t2_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableHConcat_t2_step hv (ih hsf.2)
  | s_tableHConcat_t2_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableHConcat_t2_err hv (ih hsf.2)
  | s_tableHConcat_ok h1 h2 h3 => exact .s_tableHConcat_ok h1 h2 h3
  | s_tableHConcat_err h1 h2 h3 => exact .s_tableHConcat_err h1 h2 h3
  | s_tableReplaceCol_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_tbl_step (ih hsf.1.1)
  | s_tableReplaceCol_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_tbl_err (ih hsf.1.1)
  | s_tableReplaceCol_col_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_col_step hv (ih hsf.1.2)
  | s_tableReplaceCol_col_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_col_err hv (ih hsf.1.2)
  | s_tableReplaceCol_vals_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_vals_step h1 h2 (ih hsf.2)
  | s_tableReplaceCol_vals_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableReplaceCol_vals_err h1 h2 (ih hsf.2)
  | s_tableReplaceCol_ok h1 h2 h3 => exact .s_tableReplaceCol_ok h1 h2 h3
  | s_tableReplaceCol_err h1 h2 h3 => exact .s_tableReplaceCol_err h1 h2 h3
  | s_tableDrop_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableDrop_tbl_step (ih hsf.1)
  | s_tableDrop_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableDrop_tbl_err (ih hsf.1)
  | s_tableDrop_col_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableDrop_col_step hv (ih hsf.2)
  | s_tableDrop_col_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableDrop_col_err hv (ih hsf.2)
  | s_tableDrop_ok h1 h2 => exact .s_tableDrop_ok h1 h2
  | s_tableDrop_err h1 h2 => exact .s_tableDrop_err h1 h2
  | s_tableRename_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_tbl_step (ih hsf.1.1)
  | s_tableRename_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_tbl_err (ih hsf.1.1)
  | s_tableRename_old_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_old_step hv (ih hsf.1.2)
  | s_tableRename_old_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_old_err hv (ih hsf.1.2)
  | s_tableRename_new_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_new_step h1 h2 (ih hsf.2)
  | s_tableRename_new_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableRename_new_err h1 h2 (ih hsf.2)
  | s_tableRename_ok h1 h2 => exact .s_tableRename_ok h1 h2
  | s_tableRename_err h1 h2 => exact .s_tableRename_err h1 h2
  | s_tableSelect_tbl_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableSelect_tbl_step (ih hsf.1)
  | s_tableSelect_tbl_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_tableSelect_tbl_err (ih hsf.1)
  | s_tableSelect_col_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_tableSelect_col_step h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_tableSelect_col_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_tableSelect_col_err h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_tableSelect_ok h1 h2 h3 => exact .s_tableSelect_ok h1 h2 h3
  | s_tableSelect_err h1 h2 h3 => exact .s_tableSelect_err h1 h2 h3
  | s_adtCtor_arg_step hv _ ih => exact .s_adtCtor_arg_step hv (ih (rtStoreFree_of_list_mid hsf))
  | s_adtCtor_arg_err hv _ ih => exact .s_adtCtor_arg_err hv (ih (rtStoreFree_of_list_mid hsf))
  | s_adtCtor_alloc hv => exact .s_adtCtor_alloc hv
  | s_cases_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_cases_step (ih hsf.1.1)
  | s_cases_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_cases_err (ih hsf.1.1)
  | s_cases_match h1 h2 => exact .s_cases_match h1 h2
  | s_cases_else h1 h2 => exact .s_cases_else h1 h2
  | s_isAdt_step _ ih => exact .s_isAdt_step (ih hsf)
  | s_isAdt_err _ ih => exact .s_isAdt_err (ih hsf)
  | s_isAdt_val h1 => exact .s_isAdt_val h1
  | s_isVariant_step _ ih => exact .s_isVariant_step (ih hsf)
  | s_isVariant_err _ ih => exact .s_isVariant_err (ih hsf)
  | s_isVariant_val h1 => exact .s_isVariant_val h1
  | s_asTag_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_asTag_step (ih hsf.1)
  | s_asTag_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_asTag_err (ih hsf.1)
  | s_asTag_hit h1 h2 => exact .s_asTag_hit h1 h2
  | s_asTag_miss h1 h2 => exact .s_asTag_miss h1 h2
  | s_app_fn_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_app_fn_step (ih hsf.1)
  | s_app_fn_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_app_fn_err (ih hsf.1)
  | s_app_arg_step h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_app_arg_step h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_app_arg_err h1 h2 _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_app_arg_err h1 h2 (ih (rtStoreFree_of_list_mid hsf.2))
  | s_app_lam h1 h2 => exact .s_app_lam h1 h2
  | s_app_recLam h1 h2 h3 h4 h5 h6 => exact .s_app_recLam h1 h2 h3 h4 h5 h6
  | s_prim_arg_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_prim_arg_step hv (ih (rtStoreFree_of_list_mid hsf.2))
  | s_prim_arg_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact .s_prim_arg_err hv (ih (rtStoreFree_of_list_mid hsf.2))
  | s_prim_ok h1 h2 => exact .s_prim_ok h1 h2
  | s_prim_err h1 h2 => exact .s_prim_err h1 h2
  | s_let_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_let_step (ih hsf.1)
  | s_let_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_let_err (ih hsf.1)
  | s_let_val h1 => exact .s_let_val h1
  | s_if_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_if_step (ih hsf.1.1)
  | s_if_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_if_err (ih hsf.1.1)
  | s_if_true => exact .s_if_true
  | s_if_false => exact .s_if_false
  | s_seq_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_seq_step (ih hsf.1)
  | s_seq_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_seq_err (ih hsf.1)
  | s_seq_val h1 => exact .s_seq_val h1
  | s_sub_step _ ih => exact .s_sub_step (ih hsf)
  | s_sub_err _ ih => exact .s_sub_err (ih hsf)
  | s_sub_val h1 => exact .s_sub_val h1
  | s_raise_step _ ih => exact .s_raise_step (ih hsf)
  | s_raise_err _ ih => exact .s_raise_err (ih hsf)
  | s_raise_val h1 => exact .s_raise_val h1
  | s_refineCast_step _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_refineCast_step (ih hsf.1)
  | s_refineCast_err _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_refineCast_err (ih hsf.1)
  | s_refineCast_val h1 => exact .s_refineCast_val h1
  | s_refineCheck_step hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_refineCheck_step hv (ih hsf.2)
  | s_refineCheck_err hv _ ih =>
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf; exact .s_refineCheck_err hv (ih hsf.2)
  | s_refineCheck_true h1 => exact .s_refineCheck_true h1
  | s_refineCheck_false h1 => exact .s_refineCheck_false h1
  | _ => cases hsf

theorem pureRed_mapDefs_of_rtStoreFree {Δ : Adts} {D1 D2 : Defs} {defPure : Nat → Bool}
    (hDefs1 : DefsStoreFreeOn D1 defPure)
    (hMap : ∀ i d, defPure i = true → D1[i]? = some d → D2[i]? = some d)
    {a0 a1 : Nat} {e u : Expr}
    (hred : PureRed Δ D1 a0 e a1 u)
    (hsf : rtStoreFree defPure e = true) :
    PureRed Δ D2 a0 e a1 u := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  induction hred with
  | refl alloc e0 => exact .refl alloc e0
  | @head alloc alloc1 alloc2 e0 e1 e2 hnv hstep _ ih =>
    obtain ⟨_, hsf1, _⟩ := rtStoreFree_stepFn_pure hDefs1 hsf (hstep [])
    refine .head hnv (fun σ => ?_) (ih (hsf1 e1 rfl))
    exact stepFn_complete (step_mapDefs_of_rtStoreFree hMap (stepFn_sound (hstep σ)) hsf)

theorem pureRed_preserves_wf {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {a0 a1 : Nat} {e u : Expr}
    (hred : PureRed Δ D a0 e a1 u)
    (hsf : rtStoreFree defPure e = true)
    (hnt : noTvarSelf e = true) :
    rtStoreFree defPure u = true ∧ noTvarSelf u = true := by
  induction hred with
  | refl => exact ⟨hsf, hnt⟩
  | @head alloc alloc1 _ e0 e1 _ _ hstep _ ih =>
    have hs := hstep []
    obtain ⟨_, hsf1, _⟩ := rtStoreFree_stepFn_pure hDefsSF hsf hs
    have ⟨_, hnt1⟩ := stepFn_eraseToDyn_sim Δ hDefsNT [] alloc e0 hsf hnt
    exact ih (hsf1 e1 rfl) (hnt1 [] alloc1 e1 hs)

inductive PureRedN (Δ : Adts) (D : Defs) : Nat → Nat → Expr → Nat → Expr → Prop where
  | zero (alloc : Nat) (e : Expr) : PureRedN Δ D 0 alloc e alloc e
  | succ {n : Nat} {a0 a1 a2 : Nat} {e e1 e2 : Expr} :
      isVal e = false →
      (∀ σ : Store, stepFn Δ D σ a0 e = some (σ, a1, .step e1)) →
      PureRedN Δ D n a1 e1 a2 e2 →
      PureRedN Δ D (n + 1) a0 e a2 e2

theorem PureRedN.to_pureRed {Δ : Adts} {D : Defs} {n a0 a1 : Nat} {e u : Expr}
    (h : PureRedN Δ D n a0 e a1 u) : PureRed Δ D a0 e a1 u := by
  induction h with
  | zero alloc e0 => exact .refl alloc e0
  | succ hnv hstep _ ih => exact .head hnv hstep ih

theorem PureRed.to_pureRedN {Δ : Adts} {D : Defs} {a0 a1 : Nat} {e u : Expr}
    (h : PureRed Δ D a0 e a1 u) : ∃ n, PureRedN Δ D n a0 e a1 u := by
  induction h with
  | refl alloc e0 => exact ⟨0, .zero alloc e0⟩
  | head hnv hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hnv hstep hn⟩

theorem pureRedN_drop_prefix {Δ : Adts} {D : Defs} {k m a0 a_mid a1 : Nat} {x y w : Expr}
    (hm : PureRedN Δ D m a0 x a1 w) (hw : isVal w = true)
    (hk : PureRedN Δ D k a0 x a_mid y) :
    k ≤ m ∧ PureRedN Δ D (m - k) a_mid y a1 w := by
  induction hk generalizing m with
  | zero => exact ⟨Nat.zero_le m, by simpa using hm⟩
  | @succ k' _ a1_k _ x0 x1 _ hnv_k hstep_k _ ih =>
    cases hm with
    | zero => rw [hw] at hnv_k; cases hnv_k
    | @succ m' _ a1_m _ _ x1_m _ _ hstep_m hrest_m =>
      have h1 := hstep_k []
      have h2 := hstep_m []
      rw [h1] at h2
      cases h2
      obtain ⟨hle, hsub⟩ := ih hrest_m
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hsub⟩

structure PureCtx (Δ : Adts) (defPure : Nat → Bool) (K : Expr → Expr) : Prop where
  lift_step : ∀ {D : Defs} {σ : Store} {a0 a1 : Nat} {x x' : Expr},
    Step Δ D σ a0 x σ a1 (.step x') → Step Δ D σ a0 (K x) σ a1 (.step (K x'))
  erase_congr : ∀ {u1 u2 : Expr},
    eraseToDyn u1 = eraseToDyn u2 → eraseToDyn (K u1) = eraseToDyn (K u2)
  wf_pres : ∀ {u : Expr},
    rtStoreFree defPure u = true → noTvarSelf u = true →
    rtStoreFree defPure (K u) = true ∧ noTvarSelf (K u) = true

theorem PureCtx.lift_pureRedN {Δ : Adts} {D : Defs} {defPure : Nat → Bool} {K : Expr → Expr}
    (hK : PureCtx Δ defPure K)
    (hDefs : DefsStoreFreeOn D defPure)
    {k a0 a1 : Nat} {x y : Expr}
    (hred : PureRedN Δ D k a0 x a1 y)
    (hsf : rtStoreFree defPure x = true) :
    PureRedN Δ D k a0 (K x) a1 (K y) := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  induction hred with
  | zero alloc e0 => exact .zero alloc (K e0)
  | @succ k' alloc alloc1 _ x0 x1 _ _ hstep _ ih =>
    have hs0 := hK.lift_step (stepFn_sound (hstep []))
    have hnvK : isVal (K x0) = false := step_not_val hs0
    have hallK : ∀ σ : Store, stepFn Δ D σ alloc (K x0) = some (σ, alloc1, .step (K x1)) :=
      fun σ => stepFn_complete (hK.lift_step (stepFn_sound (hstep σ)))
    obtain ⟨_, hsf1, _⟩ := rtStoreFree_stepFn_pure hDefs hsf (hstep [])
    exact .succ hnvK hallK (ih (hsf1 x1 rfl))

theorem PureCtx.lift_pureRed {Δ : Adts} {D : Defs} {defPure : Nat → Bool} {K : Expr → Expr}
    (hK : PureCtx Δ defPure K)
    (hDefs : DefsStoreFreeOn D defPure)
    {a0 a1 : Nat} {x y : Expr}
    (hred : PureRed Δ D a0 x a1 y)
    (hsf : rtStoreFree defPure x = true) :
    PureRed Δ D a0 (K x) a1 (K y) := by
  obtain ⟨k, hk⟩ := hred.to_pureRedN
  exact (hK.lift_pureRedN hDefs hk hsf).to_pureRed

private theorem rtStoreFree_list_replace_mid {defPure : Nat → Bool} {vs rest : List Expr} {e e' : Expr}
    (h : exprListStoreFreeParam true defPure (vs ++ e :: rest) = true)
    (he' : rtStoreFree defPure e' = true) :
    exprListStoreFreeParam true defPure (vs ++ e' :: rest) = true := by
  induction vs with
  | nil => simp only [List.nil_append, exprListStoreFreeParam, Bool.and_eq_true] at h ⊢; exact ⟨he', h.2⟩
  | cons _ xs ih =>
    simp only [List.cons_append, exprListStoreFreeParam, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩

private theorem noTvarSelf_list_replace_mid {vs rest : List Expr} {e e' : Expr}
    (h : noTvarSelfList (vs ++ e :: rest) = true)
    (he' : noTvarSelf e' = true) :
    noTvarSelf e = true ∧ noTvarSelfList (vs ++ e' :: rest) = true := by
  induction vs with
  | nil => simp only [List.nil_append, noTvarSelfList, Bool.and_eq_true] at h ⊢; exact ⟨h.1, he', h.2⟩
  | cons _ xs ih =>
    simp only [List.cons_append, noTvarSelfList, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hxs⟩ := ih h.2
    exact ⟨he, h.1, hxs⟩

private theorem rtStoreFree_fields_replace_mid {defPure : Nat → Bool} {vfs rest : List (PString × Expr)} {k : PString} {e e' : Expr}
    (h : exprFieldsStoreFreeParam true defPure (vfs ++ (k, e) :: rest) = true)
    (he' : rtStoreFree defPure e' = true) :
    exprFieldsStoreFreeParam true defPure (vfs ++ (k, e') :: rest) = true := by
  induction vfs with
  | nil => simp only [List.nil_append, exprFieldsStoreFreeParam, Bool.and_eq_true] at h ⊢; exact ⟨he', h.2⟩
  | cons p xs ih =>
    rcases p with ⟨_, _⟩
    simp only [List.cons_append, exprFieldsStoreFreeParam, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih h.2⟩

private theorem noTvarSelf_fields_replace_mid {vfs rest : List (PString × Expr)} {k : PString} {e e' : Expr}
    (h : noTvarSelfFields (vfs ++ (k, e) :: rest) = true)
    (he' : noTvarSelf e' = true) :
    noTvarSelf e = true ∧ noTvarSelfFields (vfs ++ (k, e') :: rest) = true := by
  induction vfs with
  | nil => simp only [List.nil_append, noTvarSelfFields, Bool.and_eq_true] at h ⊢; exact ⟨h.1, he', h.2⟩
  | cons p xs ih =>
    rcases p with ⟨_, _⟩
    simp only [List.cons_append, noTvarSelfFields, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hxs⟩ := ih h.2
    exact ⟨he, h.1, hxs⟩

private theorem rtStoreFree_rows_replace_mid {defPure : Nat → Bool} {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e e' : Expr}
    (h : exprRowsStoreFreeParam true defPure (vrows ++ (vs ++ e :: restCells) :: restRows) = true)
    (he' : rtStoreFree defPure e' = true) :
    exprRowsStoreFreeParam true defPure (vrows ++ (vs ++ e' :: restCells) :: restRows) = true := by
  induction vrows with
  | nil =>
    simp only [List.nil_append, exprRowsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨rtStoreFree_list_replace_mid h.1 he', h.2⟩
  | cons _ rs ih =>
    simp only [List.cons_append, exprRowsStoreFreeParam, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

private theorem noTvarSelf_rows_replace_mid {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e e' : Expr}
    (h : noTvarSelfRows (vrows ++ (vs ++ e :: restCells) :: restRows) = true)
    (he' : noTvarSelf e' = true) :
    noTvarSelf e = true ∧ noTvarSelfRows (vrows ++ (vs ++ e' :: restCells) :: restRows) = true := by
  induction vrows with
  | nil =>
    simp only [List.nil_append, noTvarSelfRows, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hl⟩ := noTvarSelf_list_replace_mid h.1 he'
    exact ⟨he, hl, h.2⟩
  | cons _ rs ih =>
    simp only [List.cons_append, noTvarSelfRows, Bool.and_eq_true] at h ⊢
    obtain ⟨he, hrs⟩ := ih h.2
    exact ⟨he, h.1, hrs⟩

private theorem noTvarSelf_of_list_mid {vs rest : List Expr} {e : Expr}
    (h : noTvarSelfList (vs ++ e :: rest) = true) :
    noTvarSelf e = true :=
  (noTvarSelf_list_replace_mid (e' := .lit .nothing) h rfl).1

private theorem noTvarSelf_of_fields_mid {vfs rest : List (PString × Expr)} {k : PString} {e : Expr}
    (h : noTvarSelfFields (vfs ++ (k, e) :: rest) = true) :
    noTvarSelf e = true :=
  (noTvarSelf_fields_replace_mid (e' := .lit .nothing) h rfl).1

private theorem noTvarSelf_of_rows_mid {vrows restRows : List (List Expr)} {vs restCells : List Expr} {e : Expr}
    (h : noTvarSelfRows (vrows ++ (vs ++ e :: restCells) :: restRows) = true) :
    noTvarSelf e = true :=
  (noTvarSelf_rows_replace_mid (e' := .lit .nothing) h rfl).1

private theorem eraseToDynList_replace_mid {vs rest : List Expr} {u1 u2 : Expr}
    (hu : eraseToDyn u1 = eraseToDyn u2) :
    eraseToDynList (vs ++ u1 :: rest) = eraseToDynList (vs ++ u2 :: rest) := by
  induction vs with
  | nil => simp [eraseToDynList, hu]
  | cons _ xs ih => simp [eraseToDynList, ih]

private theorem eraseToDynFields_replace_mid {vfs rest : List (PString × Expr)} {k : PString} {u1 u2 : Expr}
    (hu : eraseToDyn u1 = eraseToDyn u2) :
    eraseToDynFields (vfs ++ (k, u1) :: rest) = eraseToDynFields (vfs ++ (k, u2) :: rest) := by
  induction vfs with
  | nil => simp [eraseToDynFields, hu]
  | cons p xs ih => rcases p with ⟨_, _⟩; simp [eraseToDynFields, ih]

private theorem eraseToDynRows_replace_mid {vrows restRows : List (List Expr)} {vs restCells : List Expr} {u1 u2 : Expr}
    (hu : eraseToDyn u1 = eraseToDyn u2) :
    eraseToDynRows (vrows ++ (vs ++ u1 :: restCells) :: restRows) =
      eraseToDynRows (vrows ++ (vs ++ u2 :: restCells) :: restRows) := by
  induction vrows with
  | nil => simp [eraseToDynRows, eraseToDynList_replace_mid hu]
  | cons _ rs ih => simp [eraseToDynRows, ih]

private theorem lift_pureCtx_unary {Δ : Adts} {defPure : Nat → Bool}
    (F : Expr → Expr) {K0 : Expr → Expr} (hK0 : PureCtx Δ defPure K0)
    (hlift : ∀ {D : Defs} {σ : Store} {a0 a1 : Nat} {x x' : Expr},
      Step Δ D σ a0 x σ a1 (.step x') → Step Δ D σ a0 (F x) σ a1 (.step (F x')))
    (herase : ∀ {u1 u2 : Expr}, eraseToDyn u1 = eraseToDyn u2 → eraseToDyn (F u1) = eraseToDyn (F u2))
    (hwf : ∀ {u : Expr}, rtStoreFree defPure u = true → noTvarSelf u = true →
      rtStoreFree defPure (F u) = true ∧ noTvarSelf (F u) = true) :
    PureCtx Δ defPure (fun u => F (K0 u)) :=
  { lift_step := fun hs => hlift (hK0.lift_step hs)
    erase_congr := fun hu => herase (hK0.erase_congr hu)
    wf_pres := fun hsf hnt =>
      let ⟨h1, h2⟩ := hK0.wf_pres hsf hnt
      hwf h1 h2 }

theorem step_single_def_split {Δ : Adts} {Da Db : Defs} {defPure : Nat → Bool}
    {idx : Nat} {ty0 : Ty} {ba : Expr}
    (hDa : Da[idx]? = some { ty := ty0, body := ba })
    (hOther : ∀ i, i ≠ idx → Db[i]? = Da[i]?)
    {σ σ' : Store} {a0 a1 : Nat} {e : Expr} {out : StepOutcome}
    (hs : Step Δ Da σ a0 e σ' a1 out) :
    ∀ {e' : Expr},
      σ = [] → σ' = [] → out = .step e' →
      rtStoreFree defPure e = true →
      noTvarSelf e = true →
      Step Δ Db [] a0 e [] a1 (.step e') ∨
      (a1 = a0 ∧ ∃ K : Expr → Expr, PureCtx Δ defPure K ∧ e = K (.gvar idx) ∧ e' = K ba) := by
  have split1 : ∀ {a0 a1 : Nat} {x x' : Expr} (F : Expr → Expr),
      (∀ {D : Defs} {σ : Store} {a0 a1 : Nat} {y y' : Expr},
        Step Δ D σ a0 y σ a1 (.step y') → Step Δ D σ a0 (F y) σ a1 (.step (F y'))) →
      (∀ {u1 u2 : Expr}, eraseToDyn u1 = eraseToDyn u2 → eraseToDyn (F u1) = eraseToDyn (F u2)) →
      (∀ {u : Expr}, rtStoreFree defPure u = true → noTvarSelf u = true →
        rtStoreFree defPure (F u) = true ∧ noTvarSelf (F u) = true) →
      (Step Δ Db [] a0 x [] a1 (.step x') ∨
       (a1 = a0 ∧ ∃ K0 : Expr → Expr, PureCtx Δ defPure K0 ∧ x = K0 (.gvar idx) ∧ x' = K0 ba)) →
      (Step Δ Db [] a0 (F x) [] a1 (.step (F x')) ∨
       (a1 = a0 ∧ ∃ K : Expr → Expr, PureCtx Δ defPure K ∧ F x = K (.gvar idx) ∧ F x' = K ba)) := by
    intro a0' a1' x x' F hlift herase hwf hres
    rcases hres with hstep | ⟨rfl, K0, hK0, rfl, rfl⟩
    · exact Or.inl (hlift hstep)
    · exact Or.inr ⟨rfl, fun u => F (K0 u), lift_pureCtx_unary F hK0 hlift herase hwf, rfl, rfl⟩
  induction hs with
  | s_gvar hd =>
    rename_i i d
    intro _ hσ _ hout _ _
    subst hσ; cases hout
    by_cases hi : i = idx
    · subst hi
      rw [hDa] at hd; injection hd with hdEq; subst hdEq
      exact Or.inr ⟨rfl, id, ⟨fun h => h, fun h => h, fun h1 h2 => ⟨h1, h2⟩⟩, rfl, rfl⟩
    · have hdb : Db[i]? = some d := by rw [hOther i hi]; exact hd
      exact Or.inl (.s_gvar hdb)
  | s_prim_ok h1 h2 =>
    intro _ hσ _ hout _ _; subst hσ; cases hout; exact Or.inl (.s_prim_ok h1 h2)
  | s_letrec => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_letrec
  | s_unfold_val hv => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_unfold_val hv)
  | s_tyApp_tyLam => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_tyApp_tyLam
  | s_tyApp_recLam h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tyApp_recLam h1 h2)
  | s_keyApp_keyLam => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_keyApp_keyLam
  | s_keyApp_recLam h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_keyApp_recLam h1 h2)
  | s_rowApp_rowLam => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_rowApp_rowLam
  | s_rowApp_recLam h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowApp_recLam h1 h2)
  | s_tuple_alloc hv => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tuple_alloc hv)
  | s_tupleGet_val h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tupleGet_val h1 h2)
  | s_record_alloc hv => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_record_alloc hv)
  | s_recExtend_val h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_recExtend_val h1 h2)
  | s_instFields_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_instFields_val h1)
  | s_getField_meth h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_getField_meth h1 h2)
  | s_getField_val h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_getField_val h1 h2 h3)
  | s_getFieldDirect_val h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_getFieldDirect_val h1 h2 h3)
  | s_rowLit_alloc hv => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowLit_alloc hv)
  | s_rowLit1_alloc hv => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowLit1_alloc hv)
  | s_rowGet_val h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowGet_val h1 h2)
  | s_rowHas_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowHas_val h1)
  | s_rowColCount_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowColCount_val h1)
  | s_rowColNameN_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_rowColNameN_ok h1 h2)
  | s_tableLit_alloc h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableLit_alloc h1)
  | s_tableEmpty1_val => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_tableEmpty1_val
  | s_tableEmptyFromRow_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableEmptyFromRow_val h1)
  | s_tableLen_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableLen_val h1)
  | s_tableColCount_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableColCount_val h1)
  | s_tableColNameN_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableColNameN_ok h1 h2)
  | s_tableRowN_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableRowN_ok h1 h2)
  | s_tableCell_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableCell_ok h1 h2)
  | s_tableCellIndex_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableCellIndex_ok h1 h2)
  | s_tableRow_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableRow_ok h1 h2 h3)
  | s_tableEmpty_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableEmpty_val h1)
  | s_tableAddRow_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableAddRow_ok h1 h2 h3)
  | s_tableStack_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableStack_ok h1 h2 h3)
  | s_tableHConcat_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableHConcat_ok h1 h2 h3)
  | s_tableReplaceCol_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableReplaceCol_ok h1 h2 h3)
  | s_tableDrop_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableDrop_ok h1 h2)
  | s_tableRename_ok h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableRename_ok h1 h2)
  | s_tableSelect_ok h1 h2 h3 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_tableSelect_ok h1 h2 h3)
  | s_adtCtor_alloc h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_adtCtor_alloc h1)
  | s_cases_match h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_cases_match h1 h2)
  | s_cases_else h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_cases_else h1 h2)
  | s_isAdt_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_isAdt_val h1)
  | s_isVariant_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_isVariant_val h1)
  | s_asTag_hit h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_asTag_hit h1 h2)
  | s_asTag_miss h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_asTag_miss h1 h2)
  | s_app_lam h1 h2 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_app_lam h1 h2)
  | s_app_recLam h1 h2 h3 h4 h5 h6 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_app_recLam h1 h2 h3 h4 h5 h6)
  | s_let_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_let_val h1)
  | s_if_true => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_if_true
  | s_if_false => intro _ _ _ hout _ _; cases hout; exact Or.inl .s_if_false
  | s_seq_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_seq_val h1)
  | s_sub_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_sub_val h1)
  | s_refineCast_val h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_refineCast_val h1)
  | s_refineCheck_true h1 => intro _ _ _ hout _ _; cases hout; exact Or.inl (.s_refineCheck_true h1)
  | s_fold_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_fold_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_unfold_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_unfold_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tyApp_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tyApp_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_keyApp_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_keyApp_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_rowApp_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_rowApp_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tupleGet_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tupleGet_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_instFields_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_instFields_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_getField_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_getField_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_getFieldDirect_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_getFieldDirect_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_rowColCount_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_rowColCount_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tableEmpty1_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableEmpty1_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tableEmptyFromRow_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableEmptyFromRow_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tableLen_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableLen_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tableColCount_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableColCount_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_tableEmpty_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableEmpty_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_isAdt_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_isAdt_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_isVariant_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_isVariant_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_sub_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_sub_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_raise_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_raise_step h) (fun h => by simp [eraseToDyn, h]) (fun h1 h2 => ⟨h1, h2⟩) (ih hσ hσ' rfl hsf hnt)
  | s_recExtend_base_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_recExtend_base_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_rowLit1_col_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowLit1_col_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_rowLit1_val_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowLit1_val_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_rowGet_row_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowGet_row_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_rowGet_col_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowGet_col_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_rowHas_row_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowHas_row_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_rowHas_col_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowHas_col_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_rowColNameN_row_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowColNameN_row_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_rowColNameN_idx_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_rowColNameN_idx_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableColNameN_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableColNameN_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableColNameN_idx_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableColNameN_idx_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableRowN_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRowN_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableRowN_idx_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRowN_idx_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableCell_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCell_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_tableCell_ridx_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCell_ridx_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.1, hsf.2, hnt.1.1, hnt.2]) (ih hσ hσ' rfl hsf.1.2 hnt.1.2)
  | s_tableCell_col_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCell_col_step h1 h2 h) (fun h => by simp [eraseToDyn, h])
      (fun ha hb => by simp [exprStoreFreeParam, noTvarSelf, ha, hb, hsf.1.1, hsf.1.2, hnt.1.1, hnt.1.2]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableCellIndex_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCellIndex_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_tableCellIndex_ridx_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCellIndex_ridx_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.1, hsf.2, hnt.1.1, hnt.2]) (ih hσ hσ' rfl hsf.1.2 hnt.1.2)
  | s_tableCellIndex_cidx_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableCellIndex_cidx_step h1 h2 h) (fun h => by simp [eraseToDyn, h])
      (fun ha hb => by simp [exprStoreFreeParam, noTvarSelf, ha, hb, hsf.1.1, hsf.1.2, hnt.1.1, hnt.1.2]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableRow_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRow_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableAddRow_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableAddRow_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableAddRow_row_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableAddRow_row_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableStack_t1_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableStack_t1_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableStack_t2_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableStack_t2_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableHConcat_t1_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableHConcat_t1_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableHConcat_t2_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableHConcat_t2_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableReplaceCol_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableReplaceCol_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_tableReplaceCol_col_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableReplaceCol_col_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.1, hsf.2, hnt.1.1, hnt.2]) (ih hσ hσ' rfl hsf.1.2 hnt.1.2)
  | s_tableReplaceCol_vals_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableReplaceCol_vals_step h1 h2 h) (fun h => by simp [eraseToDyn, h])
      (fun ha hb => by simp [exprStoreFreeParam, noTvarSelf, ha, hb, hsf.1.1, hsf.1.2, hnt.1.1, hnt.1.2]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableDrop_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableDrop_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_tableDrop_col_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableDrop_col_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableRename_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRename_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_tableRename_old_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRename_old_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.1, hsf.2, hnt.1.1, hnt.2]) (ih hσ hσ' rfl hsf.1.2 hnt.1.2)
  | s_tableRename_new_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRename_new_step h1 h2 h) (fun h => by simp [eraseToDyn, h])
      (fun ha hb => by simp [exprStoreFreeParam, noTvarSelf, ha, hb, hsf.1.1, hsf.1.2, hnt.1.1, hnt.1.2]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tableSelect_tbl_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableSelect_tbl_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_cases_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_cases_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_asTag_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_asTag_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_app_fn_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_app_fn_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_let_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_let_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_if_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_if_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1.2, hsf.2, hnt.1.2, hnt.2]) (ih hσ hσ' rfl hsf.1.1 hnt.1.1)
  | s_seq_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_seq_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_refineCast_step _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_refineCast_step h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.2, hnt.2]) (ih hσ hσ' rfl hsf.1 hnt.1)
  | s_refineCheck_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_refineCheck_step hv h) (fun h => by simp [eraseToDyn, h])
      (fun h1 h2 => by simp [exprStoreFreeParam, noTvarSelf, h1, h2, hsf.1, hnt.1]) (ih hσ hσ' rfl hsf.2 hnt.2)
  | s_tuple_elem_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tuple_elem_step hv h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun h1 h2 => ⟨rtStoreFree_list_replace_mid hsf h1, (noTvarSelf_list_replace_mid hnt h2).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf) (noTvarSelf_of_list_mid hnt))
  | s_record_field_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_record_field_step hv h)
      (fun h => by simp [eraseToDyn, eraseToDynFields_replace_mid h])
      (fun h1 h2 => ⟨rtStoreFree_fields_replace_mid hsf h1, (noTvarSelf_fields_replace_mid hnt h2).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_fields_mid hsf) (noTvarSelf_of_fields_mid hnt))
  | s_recExtend_upd_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_recExtend_upd_step h1 h2 h)
      (fun h => by simp [eraseToDyn, eraseToDynFields_replace_mid h])
      (fun ha hb => ⟨by simp [exprStoreFreeParam, hsf.1, rtStoreFree_fields_replace_mid hsf.2 ha],
        by simp [noTvarSelf, hnt.1, (noTvarSelf_fields_replace_mid hnt.2 hb).2]⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_fields_mid hsf.2) (noTvarSelf_of_fields_mid hnt.2))
  | s_rowLit_field_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_rowLit_field_step hv h)
      (fun h => by simp [eraseToDyn, eraseToDynFields_replace_mid h])
      (fun h1 h2 => ⟨rtStoreFree_fields_replace_mid hsf h1, (noTvarSelf_fields_replace_mid hnt h2).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_fields_mid hsf) (noTvarSelf_of_fields_mid hnt))
  | s_tableLit_cell_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_tableLit_cell_step h1 h2 h)
      (fun h => by simp [eraseToDyn, eraseToDynRows_replace_mid h])
      (fun ha hb => ⟨rtStoreFree_rows_replace_mid hsf ha, (noTvarSelf_rows_replace_mid hnt hb).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_rows_mid hsf) (noTvarSelf_of_rows_mid hnt))
  | s_tableRow_arg_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableRow_arg_step h1 h2 h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun ha hb => ⟨by simp [exprStoreFreeParam, hsf.1, rtStoreFree_list_replace_mid hsf.2 ha],
        by simp [noTvarSelf, hnt.1, (noTvarSelf_list_replace_mid hnt.2 hb).2]⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf.2) (noTvarSelf_of_list_mid hnt.2))
  | s_tableSelect_col_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_tableSelect_col_step h1 h2 h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun ha hb => ⟨by simp [exprStoreFreeParam, hsf.1, rtStoreFree_list_replace_mid hsf.2 ha],
        by simp [noTvarSelf, hnt.1, (noTvarSelf_list_replace_mid hnt.2 hb).2]⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf.2) (noTvarSelf_of_list_mid hnt.2))
  | s_adtCtor_arg_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    exact split1 _ (fun h => .s_adtCtor_arg_step hv h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun h1 h2 => ⟨rtStoreFree_list_replace_mid hsf h1, (noTvarSelf_list_replace_mid hnt h2).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf) (noTvarSelf_of_list_mid hnt))
  | s_app_arg_step h1 h2 _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
    exact split1 _ (fun h => .s_app_arg_step h1 h2 h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun ha hb => ⟨by simp [exprStoreFreeParam, hsf.1, rtStoreFree_list_replace_mid hsf.2 ha],
        by simp [noTvarSelf, hnt.1, (noTvarSelf_list_replace_mid hnt.2 hb).2]⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf.2) (noTvarSelf_of_list_mid hnt.2))
  | s_prim_arg_step hv _ ih =>
    intro _ hσ hσ' hout hsf hnt; cases hout
    simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
    exact split1 _ (fun h => .s_prim_arg_step hv h)
      (fun h => by simp [eraseToDyn, eraseToDynList_replace_mid h])
      (fun ha hb => ⟨by simp [exprStoreFreeParam, hsf.1, rtStoreFree_list_replace_mid hsf.2 ha],
        (noTvarSelf_list_replace_mid hnt hb).2⟩)
      (ih hσ hσ' rfl (rtStoreFree_of_list_mid hsf.2) (noTvarSelf_of_list_mid hnt))
  | _ =>
    intro _ _ _ hout hsf _
    (try cases hout) <;> cases hsf

theorem evalPureBool_single_def_replace_iff {Δ : Adts} {D_hyb D_hyb' : Defs} {defPure : Nat → Bool}
    {idx : Nat} {ty0 : Ty} {init v : Expr}
    (hHybIdx : D_hyb[idx]? = some { ty := ty0, body := init })
    (hHybIdx' : D_hyb'[idx]? = some { ty := ty0, body := v })
    (hOther : ∀ i, i ≠ idx → D_hyb'[i]? = D_hyb[i]?)
    (hDefsSF : DefsStoreFreeOn D_hyb defPure)
    (hDefsNT : DefsNoTvarSelfOn D_hyb defPure)
    (hDefsNFB : DefsNoFreeBvarsOn Δ D_hyb defPure)
    (hPureIdx : defPure idx = true →
      (∃ a0 a1, PureRed Δ D_hyb a0 init a1 v) ∧
      exprStoreFreeGiven defPure v = true ∧
      noTvarSelf v = true ∧
      noFreeBvars Δ 0 v = true) :
    DefsStoreFreeOn D_hyb' defPure ∧
    DefsNoTvarSelfOn D_hyb' defPure ∧
    DefsNoFreeBvarsOn Δ D_hyb' defPure ∧
    (∀ {e : Expr} {b : Bool},
      rtStoreFree defPure e = true →
      noTvarSelf e = true →
      (EvalPureBool Δ D_hyb e b ↔ EvalPureBool Δ D_hyb' e b)) := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  have hDefsSF' : DefsStoreFreeOn D_hyb' defPure := by
    intro i hi
    by_cases heq : i = idx
    · subst heq; exact ⟨_, hHybIdx', (hPureIdx hi).2.1⟩
    · rw [hOther i heq]; exact hDefsSF i hi
  have hDefsNT' : DefsNoTvarSelfOn D_hyb' defPure := by
    intro i hi
    by_cases heq : i = idx
    · subst heq; exact ⟨_, hHybIdx', (hPureIdx hi).2.2.1⟩
    · rw [hOther i heq]; exact hDefsNT i hi
  have hDefsNFB' : DefsNoFreeBvarsOn Δ D_hyb' defPure := by
    intro i hi
    by_cases heq : i = idx
    · subst heq; exact ⟨_, hHybIdx', (hPureIdx hi).2.2.2⟩
    · rw [hOther i heq]; exact hDefsNFB i hi
  refine ⟨hDefsSF', hDefsNT', hDefsNFB', fun {e0} {b} hsf0 hnt0 => ?_⟩
  cases hp : defPure idx with
  | false =>
    have hMap12 : ∀ i d, defPure i = true → D_hyb[i]? = some d → D_hyb'[i]? = some d := by
      intro i d hi hd
      have hne : i ≠ idx := by intro hc; subst hc; rw [hp] at hi; cases hi
      rw [hOther i hne]; exact hd
    have hMap21 : ∀ i d, defPure i = true → D_hyb'[i]? = some d → D_hyb[i]? = some d := by
      intro i d hi hd
      have hne : i ≠ idx := by intro hc; subst hc; rw [hp] at hi; cases hi
      rw [← hOther i hne]; exact hd
    constructor
    · intro h a0; obtain ⟨a1, hr⟩ := h a0
      exact ⟨a1, pureRed_mapDefs_of_rtStoreFree hDefsSF hMap12 hr hsf0⟩
    · intro h a0; obtain ⟨a1, hr⟩ := h a0
      exact ⟨a1, pureRed_mapDefs_of_rtStoreFree hDefsSF' hMap21 hr hsf0⟩
  | true =>
    obtain ⟨⟨ai0, ai1, hInitRed⟩, hvSF_g, hvNT, _⟩ := hPureIdx hp
    have hvSF : rtStoreFree defPure v = true := exprStoreFreeGiven_implies_param true defPure hvSF_g
    have hInitSF : rtStoreFree defPure init = true := by
      obtain ⟨d, hd, hdsf⟩ := hDefsSF idx hp
      rw [hHybIdx] at hd; injection hd with hdEq; subst hdEq
      exact exprStoreFreeGiven_implies_param true defPure hdsf
    have hInitNT : noTvarSelf init = true := by
      obtain ⟨d, hd, hdnt⟩ := hDefsNT idx hp
      rw [hHybIdx] at hd; injection hd with hdEq; subst hdEq
      exact hdnt
    have hRev : ∀ (n : Nat) {a0 a2 : Nat} {e : Expr},
        PureRedN Δ D_hyb' n a0 e a2 (.lit (.bool b)) →
        rtStoreFree defPure e = true →
        noTvarSelf e = true →
        ∃ a2', PureRed Δ D_hyb a0 e a2' (.lit (.bool b)) := by
      intro n
      induction n with
      | zero =>
        intro a0 _ e hr _ _
        cases hr
        exact ⟨a0, .refl a0 (.lit (.bool b))⟩
      | succ m ih =>
        intro a0 a2 e hr hsf hnt
        cases hr with
        | @succ _ _ a1 _ _ e1 _ hnv hstep hrest =>
          have hs' := stepFn_sound (hstep [])
          obtain ⟨_, hsf1_fn, _⟩ := rtStoreFree_stepFn_pure hDefsSF' hsf (hstep [])
          have hsf1 : rtStoreFree defPure e1 = true := hsf1_fn e1 rfl
          have hnt1 : noTvarSelf e1 = true :=
            (stepFn_eraseToDyn_sim Δ hDefsNT' [] a0 e hsf hnt).2 [] a1 e1 (hstep [])
          obtain ⟨a2_mid, hRed1⟩ := ih hrest hsf1 hnt1
          rcases step_single_def_split hHybIdx' (fun i hi => (hOther i hi).symm) hs' rfl rfl rfl hsf hnt with
            hs_hyb | ⟨ha1Eq, K, hK, rfl, rfl⟩
          · obtain ⟨_, _, hall⟩ := rtStoreFree_stepFn_pure hDefsSF hsf (stepFn_complete hs_hyb)
            exact ⟨a2_mid, .head hnv hall hRed1⟩
          · rw [ha1Eq] at *
            have hs_gvar : Step Δ D_hyb [] a0 (K (.gvar idx)) [] a0 (.step (K init)) :=
              hK.lift_step (.s_gvar hHybIdx)
            obtain ⟨_, _, hall_gvar⟩ := rtStoreFree_stepFn_pure hDefsSF hsf (stepFn_complete hs_gvar)
            obtain ⟨a_v, v_a0, hInit_a0, hvEq⟩ :=
              pureRed_congr_eraseToDyn hDefsSF hDefsNT hInitRed a0 hInitSF hInitNT hInitSF hInitNT rfl
            obtain ⟨hsf_va0, hnt_va0⟩ := pureRed_preserves_wf hDefsSF hDefsNT hInit_a0 hInitSF hInitNT
            obtain ⟨hsf_Kva0, hnt_Kva0⟩ := hK.wf_pres hsf_va0 hnt_va0
            have hK_init : PureRed Δ D_hyb a0 (K init) a_v (K v_a0) :=
              hK.lift_pureRed hDefsSF hInit_a0 hInitSF
            obtain ⟨a2', w, hRest_a0, hwEq⟩ :=
              pureRed_congr_eraseToDyn hDefsSF hDefsNT hRed1 a_v hsf1 hnt1 hsf_Kva0 hnt_Kva0
                (hK.erase_congr hvEq)
            rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hwEq; subst hwEq
            exact ⟨a2', .head hnv hall_gvar (hK_init.trans hRest_a0)⟩
    have hFwd : ∀ (n a0 a2 : Nat) (e : Expr),
        PureRedN Δ D_hyb n a0 e a2 (.lit (.bool b)) →
        rtStoreFree defPure e = true →
        noTvarSelf e = true →
        ∃ a2', PureRed Δ D_hyb' a0 e a2' (.lit (.bool b)) := by
      intro n
      refine Nat.strongRecOn n (fun n ih => ?_)
      intro a0 a2 e hr hsf hnt
      cases n with
      | zero =>
        cases hr
        exact ⟨a0, .refl a0 (.lit (.bool b))⟩
      | succ m =>
        cases hr with
        | @succ _ _ a1 _ _ e1 _ hnv hstep hrest =>
          have hs := stepFn_sound (hstep [])
          obtain ⟨_, hsf1_fn, _⟩ := rtStoreFree_stepFn_pure hDefsSF hsf (hstep [])
          have hsf1 : rtStoreFree defPure e1 = true := hsf1_fn e1 rfl
          have hnt1 : noTvarSelf e1 = true :=
            (stepFn_eraseToDyn_sim Δ hDefsNT [] a0 e hsf hnt).2 [] a1 e1 (hstep [])
          rcases step_single_def_split hHybIdx hOther hs rfl rfl rfl hsf hnt with
            hs' | ⟨ha1Eq, K, hK, rfl, rfl⟩
          · obtain ⟨_, _, hall'⟩ := rtStoreFree_stepFn_pure hDefsSF' hsf (stepFn_complete hs')
            obtain ⟨a2', hRed1'⟩ := ih m (Nat.lt_succ_self m) a1 a2 e1 hrest hsf1 hnt1
            exact ⟨a2', .head hnv hall' hRed1'⟩
          · rw [ha1Eq] at *
            obtain ⟨a_v, v_a0, hInit_a0, hvEq⟩ :=
              pureRed_congr_eraseToDyn hDefsSF hDefsNT hInitRed a0 hInitSF hInitNT hInitSF hInitNT rfl
            obtain ⟨hsf_va0, hnt_va0⟩ := pureRed_preserves_wf hDefsSF hDefsNT hInit_a0 hInitSF hInitNT
            obtain ⟨hsf_Kva0, hnt_Kva0⟩ := hK.wf_pres hsf_va0 hnt_va0
            obtain ⟨hsf_Kv, hnt_Kv⟩ := hK.wf_pres hvSF hvNT
            obtain ⟨k, hk_init⟩ := hInit_a0.to_pureRedN
            have hk_K : PureRedN Δ D_hyb k a0 (K init) a_v (K v_a0) :=
              hK.lift_pureRedN hDefsSF hk_init hInitSF
            obtain ⟨_, hrem⟩ := pureRedN_drop_prefix hrest rfl hk_K
            have hlt : m - k < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m k)
            obtain ⟨a2_mid, hRem'⟩ := ih (m - k) hlt a_v a2 (K v_a0) hrem hsf_Kva0 hnt_Kva0
            obtain ⟨a2', w, hKv', hwEq⟩ :=
              pureRed_congr_eraseToDyn hDefsSF' hDefsNT' hRem' a0 hsf_Kva0 hnt_Kva0 hsf_Kv hnt_Kv
                (hK.erase_congr hvEq.symm)
            rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hwEq; subst hwEq
            have hs_gvar' : Step Δ D_hyb' [] a0 (K (.gvar idx)) [] a0 (.step (K v)) :=
              hK.lift_step (.s_gvar hHybIdx')
            obtain ⟨_, _, hall_gvar'⟩ := rtStoreFree_stepFn_pure hDefsSF' hsf (stepFn_complete hs_gvar')
            exact ⟨a2', .head hnv hall_gvar' hKv'⟩
    constructor
    · intro h a0
      obtain ⟨a1, hr⟩ := h a0
      obtain ⟨n, hrN⟩ := hr.to_pureRedN
      exact hFwd n a0 a1 e0 hrN hsf0 hnt0
    · intro h a0
      obtain ⟨a1, hr⟩ := h a0
      obtain ⟨n, hrN⟩ := hr.to_pureRedN
      exact hRev n hrN hsf0 hnt0

theorem evalStepsRem_val_to_stepFnStar {Δ : Adts} {D : Defs} :
    ∀ {fuel a0 a1 remFuel : Nat} {σ0 σ1 : Store} {e v : Expr},
      evalStepsRem fuel Δ D σ0 a0 e = (.val σ1 v, remFuel, a1) →
      isVal v = true ∧ StepFnStar Δ D σ0 a0 e σ1 a1 v
  | 0, _, _, _, _, _, e, _, h => by
    unfold evalStepsRem at h
    cases hv : isVal e with
    | false => simp [hv] at h
    | true => simp [hv] at h; rcases h with ⟨⟨rfl, rfl⟩, _, rfl⟩; exact ⟨hv, .refl _ _ _⟩
  | f + 1, a0, _, _, σ0, _, e, _, h => by
    unfold evalStepsRem at h
    cases hv : isVal e with
    | true => simp [hv] at h; rcases h with ⟨⟨rfl, rfl⟩, _, rfl⟩; exact ⟨hv, .refl _ _ _⟩
    | false =>
      simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : stepFn Δ D σ0 a0 e with
      | none => simp [hs] at h
      | some trip =>
        rcases trip with ⟨σ_m, a_m, out⟩
        rw [hs] at h
        cases out with
        | err _ _ => simp at h
        | step e' =>
          dsimp only at h
          obtain ⟨hvv, hrest⟩ := evalStepsRem_val_to_stepFnStar h
          exact ⟨hvv, .head hv hs hrest⟩

private theorem pureRed_sub_val_inv_aux {Δ : Adts} {D : Defs} {a0 a2 : Nat} {e0 u : Expr}
    (h : PureRed Δ D a0 e0 a2 u) :
    ∀ {x : Expr} {T : Ty}, e0 = .sub x T → isVal u = true → PureRed Δ D a0 x a2 u := by
  induction h with
  | refl =>
    intro x T he hu; subst he; cases hu
  | @head alloc alloc1 alloc2 e e1 e2 _ hstep hrest ih =>
    intro x T he hu; subst he
    by_cases hvx : isVal x = true
    · have hs0 := hstep []
      simp [stepFn, hvx] at hs0
      rcases hs0 with ⟨rfl, rfl⟩
      exact hrest
    · have hnvx : isVal x = false := Bool.eq_false_iff.mpr hvx
      have hs0 := hstep []
      simp [stepFn, hnvx] at hs0
      cases hfn0 : stepFn Δ D [] alloc x with
      | none => simp [hfn0] at hs0
      | some res0 =>
        rcases res0 with ⟨σ0, aMid, out0⟩
        cases out0 with
        | err _ _ => simp [hfn0] at hs0
        | step x' =>
          simp [hfn0] at hs0
          rcases hs0 with ⟨_, haEq, rfl⟩
          subst haEq
          have hallX : ∀ σ : Store, stepFn Δ D σ alloc x = some (σ, aMid, .step x') := by
            intro σ
            have hs := hstep σ
            simp [stepFn, hnvx] at hs
            cases hfn : stepFn Δ D σ alloc x with
            | none => simp [hfn] at hs
            | some res =>
              rcases res with ⟨σ', a', out⟩
              cases out with
              | err _ _ => simp [hfn] at hs
              | step x'' =>
                simp [hfn] at hs
                rcases hs with ⟨rfl, rfl, rfl⟩
                rfl
          exact .head hnvx hallX (ih rfl hu)

theorem pureRed_sub_val_inv {Δ : Adts} {D : Defs} {a0 a2 : Nat} {x u : Expr} {T : Ty}
    (h : PureRed Δ D a0 (.sub x T) a2 u) (hu : isVal u = true) :
    PureRed Δ D a0 x a2 u :=
  pureRed_sub_val_inv_aux h rfl hu

section
local instance : RefineTypeInv := trivialRefineInv
local instance : RefineSubstInv := trivialRefineSubstInv

private theorem stepFnStar_pure_val_props {Δ : Adts} {D_rt_cur D_hyb : Defs}
    {defPure : Nat → Bool}
    (hwfAdts : WfAdts Δ)
    (hwfHooks : WfHooksAt Δ D_rt_cur)
    (hPre : ∀ (i : Nat) (d : DefEntry), D_rt_cur[i]? = some d → D_hyb[i]? = some d)
    (hDefsSF : DefsStoreFreeOn D_hyb defPure)
    (hDefsNT : DefsNoTvarSelfOn D_hyb defPure)
    (hDefsNFB : DefsNoFreeBvarsOn Δ D_hyb defPure)
    {σ0 σ1 : Store} {a0 a1 : Nat} {e v : Expr}
    (hStar : StepFnStar Δ D_rt_cur σ0 a0 e σ1 a1 v) :
    ∀ {ST0 : StoreTy} {T : Ty},
      WfDefsAt Δ D_rt_cur ST0 →
      WellTypedStore Δ D_rt_cur ST0 σ0 →
      HasType Δ D_rt_cur ST0 0 [] [] [] e T →
      exprStoreFreeGiven defPure e = true →
      noTvarSelf e = true →
      noFreeBvars Δ 0 e = true →
      PureRed Δ D_hyb a0 e a1 v ∧
      exprStoreFreeGiven defPure v = true ∧
      noTvarSelf v = true ∧
      noFreeBvars Δ 0 v = true := by
  have _ : ValidStepRefineInv Δ D_rt_cur := trivialValidStepRefineInv Δ D_rt_cur
  have hDefsRtNFB : ∀ i d, defPure i = true → D_rt_cur[i]? = some d → noFreeBvars Δ 0 d.body = true := by
    intro i d hi hd
    obtain ⟨d', hd', hnfb⟩ := hDefsNFB i hi
    rw [hPre i d hd] at hd'; injection hd' with hEq; subst hEq; exact hnfb
  induction hStar with
  | refl s alloc e0 =>
    intro _ _ _ _ _ hsfG hnt hnfb
    exact ⟨.refl alloc e0, hsfG, hnt, hnfb⟩
  | @head σ σ_m _ alloc a_m _ e0 e1 _ hnv hstep _ ih =>
    intro ST0 T hwfD hwt ht hsfG hnt hnfb
    have hsf : rtStoreFree defPure e0 = true := exprStoreFreeGiven_implies_param true defPure hsfG
    have hs_rt := stepFn_sound hstep
    have hs_hyb := step_mapDefs_of_rtStoreFree (fun i d _ hd => hPre i d hd) hs_rt hsf
    have hstep_hyb := stepFn_complete hs_hyb
    have hnt1 : noTvarSelf e1 = true :=
      (stepFn_eraseToDyn_sim Δ hDefsNT σ alloc e0 hsf hnt).2 σ_m a_m e1 hstep_hyb
    obtain ⟨hσEq, hsfG1_fn, hall_hyb⟩ := exprStoreFreeGiven_stepFn_pure hDefsSF hsfG hstep_hyb
    rw [hσEq] at *
    have hsfG1 : exprStoreFreeGiven defPure e1 = true := hsfG1_fn e1 rfl
    have hnfb1 : noFreeBvars Δ 0 e1 = true :=
      step_preserves_noFreeBvars_of_typed hDefsRtNFB hs_rt rfl hsf hnfb ht
    obtain ⟨ST1, hExt1, hwt1, ht1⟩ :=
      preservation_step_at hwfAdts hwfHooks hwfD hwt ht hs_rt
    obtain ⟨hRed1, hvSFG, hvNT, hvNFB⟩ :=
      ih (wfDefsAt_storeExt hExt1 hwfD) hwt1 ht1 hsfG1 hnt1 hnfb1
    exact ⟨.head hnv hall_hyb hRed1, hvSFG, hvNT, hvNFB⟩

private theorem evalTopDecls_pure_hybrid_loop {Δ : Adts} {defPure : Nat → Bool}
    (hwfAdts : WfAdts Δ) :
    ∀ {decls : List TopDecl} {D_sig D_sig_out D_rt_cur D_rt_out : Defs}
      {ST : StoreTy} {σ σ_out : Store} {fuel remFuel alloc alloc_out : Nat},
      WfHooksAt Δ D_sig_out →
      WfTopDecls Δ D_sig decls D_sig_out →
      D_rt_cur.map (·.ty) = D_sig.map (·.ty) →
      WfDefsAt Δ D_rt_cur ST →
      WellTypedStore Δ D_rt_cur ST σ →
      DefsStoreFreeOn (D_rt_cur ++ topDeclsRawDefs decls) defPure →
      DefsNoTvarSelfOn (D_rt_cur ++ topDeclsRawDefs decls) defPure →
      DefsNoFreeBvarsOn Δ (D_rt_cur ++ topDeclsRawDefs decls) defPure →
      evalTopDecls fuel Δ D_rt_cur σ alloc decls = .ok (D_rt_out, σ_out, remFuel, alloc_out) →
      DefsStoreFreeOn D_rt_out defPure ∧
      DefsNoTvarSelfOn D_rt_out defPure ∧
      DefsNoFreeBvarsOn Δ D_rt_out defPure ∧
      (∀ {e : Expr} {b : Bool},
        rtStoreFree defPure e = true →
        noTvarSelf e = true →
        (EvalPureBool Δ (D_rt_cur ++ topDeclsRawDefs decls) e b ↔ EvalPureBool Δ D_rt_out e b))
  | [], _, _, D_rt_cur, _, _, _, _, _, _, _, _, _, .nil, _, _, _, hSF, hNT, hNFB, hev => by
    cases hev
    have hnil : topDeclsRawDefs [] = [] := rfl
    rw [hnil, List.append_nil] at hSF hNT hNFB ⊢
    exact ⟨hSF, hNT, hNFB, fun _ _ => Iff.rfl⟩
  | .funGroup fg :: rest, D_sig, _, D_rt_cur, _, ST, σ, _, fuel, _, alloc, _,
    hwfHooksOut, .cons_funGroup hfg hrest, hsame, hwfRt, hwt, hSF, hNT, hNFB, hev => by
    unfold evalTopDecls at hev
    have hRawEq : D_rt_cur ++ topDeclsRawDefs (.funGroup fg :: rest) =
        (D_rt_cur ++ fg) ++ topDeclsRawDefs rest := by
      have hfgRaw : topDeclsRawDefs (.funGroup fg :: rest) = fg ++ topDeclsRawDefs rest := by
        unfold topDeclsRawDefs; dsimp only [List.foldl]
        rw [List.nil_append, foldl_declRawDefs_init]; rfl
      rw [hfgRaw, List.append_assoc]
    rw [hRawEq] at hSF hNT hNFB ⊢
    have hsame' : (D_rt_cur ++ fg).map (·.ty) = (D_sig ++ fg).map (·.ty) := by
      simp [List.map_append, hsame]
    have hfg' : ∀ d ∈ fg,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ (D_rt_cur ++ fg) ST 0 [] [] [] d.body d.ty := by
      intro d hd
      obtain ⟨h1, h2, h3, h4⟩ := hfg d hd
      exact ⟨h1, h2, h3, hasType_storeExt (storeTyExt_empty ST) (hasType_sameDefTys hsame'.symm h4)⟩
    exact evalTopDecls_pure_hybrid_loop hwfAdts hwfHooksOut hrest hsame'
      (wfDefsAt_defsExt hwfRt hfg') (wellTypedStore_defsExt hwt) hSF hNT hNFB hev
  | .valDecl ty init :: rest, D_sig, _, D_rt_cur, _, ST, σ, _, fuel, _, alloc, _,
    hwfHooksOut, .cons_valDecl hfTy hwfTy hinit hrest, hsame, hwfRt, hwt, hSF, hNT, hNFB, hev => by
    have _ : ValidStepRefineInv Δ D_rt_cur := trivialValidStepRefineInv Δ D_rt_cur
    unfold evalTopDecls at hev
    have hValRaw : topDeclsRawDefs (.valDecl ty init :: rest) =
        [{ ty := ty, body := init }] ++ topDeclsRawDefs rest := by
      unfold topDeclsRawDefs; dsimp only [List.foldl]
      rw [List.nil_append, foldl_declRawDefs_init]; rfl
    let D_hyb := D_rt_cur ++ [{ ty := ty, body := init }] ++ topDeclsRawDefs rest
    have hHybEq : D_rt_cur ++ topDeclsRawDefs (.valDecl ty init :: rest) = D_hyb := by
      rw [hValRaw, ← List.append_assoc]
    rw [hHybEq] at hSF hNT hNFB ⊢
    have hinitRt : HasType Δ D_rt_cur ST 0 [] [] [] init ty :=
      hasType_storeExt (storeTyExt_empty ST) (hasType_sameDefTys hsame.symm hinit)
    have hsubExpr : HasType Δ D_rt_cur ST 0 [] [] [] (.sub init ty) ty :=
      .t_sub hinitRt hfTy (.sep_refl (wfTy_to_sepTy hwfTy))
    obtain ⟨_, hpreSig⟩ := wfTopDecls_prefixTys (WfTopDecls.cons_valDecl hfTy hwfTy hinit hrest)
    have hwfHooksRt : WfHooksAt Δ D_rt_cur :=
      wfHooksAt_of_prefixTys hwfHooksOut (by rw [hsame]; exact hpreSig)
    have hstepSound := evalStepsRem_sound fuel alloc hwfAdts hwfHooksRt hwfRt hwt hsubExpr
    cases hres : evalStepsRem fuel Δ D_rt_cur σ alloc (.sub init ty) with
    | mk res pair =>
      rcases pair with ⟨rf1, al1⟩
      rw [hres] at hev hstepSound
      cases res with
      | dynErr _ => cases hev
      | outOfFuel => cases hev
      | stuck => cases hev
      | val σ1 v =>
        obtain ⟨hvv, hStar⟩ := evalStepsRem_val_to_stepFnStar hres
        obtain ⟨_, ST1, hExt1, hwt1, htv⟩ := hstepSound.2 σ1 v rfl
        let D_hyb' := (D_rt_cur ++ [{ ty := ty, body := v }]) ++ topDeclsRawDefs rest
        let idx := D_rt_cur.length
        have hHybIdx : D_hyb[idx]? = some { ty := ty, body := init } := by
          dsimp only [D_hyb, idx]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hHybIdx' : D_hyb'[idx]? = some { ty := ty, body := v } := by
          dsimp only [D_hyb', idx]
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hOther : ∀ i, i ≠ idx → D_hyb'[i]? = D_hyb[i]? := by
          intro i hi
          dsimp only [D_hyb, D_hyb', idx] at hi ⊢
          rw [List.append_assoc, List.append_assoc]
          rcases Nat.lt_or_ge i D_rt_cur.length with hlt | hge
          · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
          · have hgt : D_rt_cur.length < i := Nat.lt_of_le_of_ne hge (Ne.symm hi)
            rw [List.getElem?_append_right hge, List.getElem?_append_right hge]
            cases hk : i - D_rt_cur.length with
            | zero => omega
            | succ k => rfl
        have hPre : ∀ (i : Nat) (d : DefEntry), D_rt_cur[i]? = some d → D_hyb[i]? = some d := by
          intro i d hd
          have hlt : i < D_rt_cur.length := (List.getElem?_eq_some_iff.mp hd).1
          dsimp only [D_hyb]
          rw [List.append_assoc, List.getElem?_append_left hlt]; exact hd
        have hPureIdx : defPure idx = true →
            (∃ a0 a1, PureRed Δ D_hyb a0 init a1 v) ∧
            exprStoreFreeGiven defPure v = true ∧
            noTvarSelf v = true ∧
            noFreeBvars Δ 0 v = true := by
          intro hp
          obtain ⟨d0, hd0, hInitSFG⟩ := hSF idx hp
          rw [hHybIdx] at hd0; injection hd0 with hEq0; subst hEq0
          obtain ⟨d1, hd1, hInitNT⟩ := hNT idx hp
          rw [hHybIdx] at hd1; injection hd1 with hEq1; subst hEq1
          obtain ⟨d2, hd2, hInitNFB⟩ := hNFB idx hp
          rw [hHybIdx] at hd2; injection hd2 with hEq2; subst hEq2
          obtain ⟨hSubRed, hvSFG, hvNT, hvNFB⟩ :=
            stepFnStar_pure_val_props hwfAdts hwfHooksRt hPre hSF hNT hNFB hStar
              hwfRt hwt hsubExpr hInitSFG hInitNT hInitNFB
          exact ⟨⟨alloc, al1, pureRed_sub_val_inv hSubRed hvv⟩, hvSFG, hvNT, hvNFB⟩
        obtain ⟨hSF', hNT', hNFB', hIffStep⟩ :=
          evalPureBool_single_def_replace_iff hHybIdx hHybIdx' hOther hSF hNT hNFB hPureIdx
        have hsame' :
            (D_rt_cur ++ [({ ty := ty, body := v } : DefEntry)]).map DefEntry.ty =
              (D_sig ++ [({ ty := ty, body := .lit .nothing } : DefEntry)]).map DefEntry.ty := by
          simp [List.map_append, hsame]
        have hwfRt' : WfDefsAt Δ (D_rt_cur ++ [{ ty := ty, body := v }]) ST1 := by
          refine wfDefsAt_defsExt (wfDefsAt_storeExt hExt1 hwfRt) ?_
          intro d hd; simp at hd; subst hd
          exact ⟨hvv, hfTy, hwfTy, hasType_defsExt htv⟩
        obtain ⟨hSF_out, hNT_out, hNFB_out, hIffRest⟩ :=
          evalTopDecls_pure_hybrid_loop hwfAdts hwfHooksOut hrest hsame' hwfRt'
            (wellTypedStore_defsExt hwt1) hSF' hNT' hNFB' hev
        exact ⟨hSF_out, hNT_out, hNFB_out, fun hsfE hntE =>
          (hIffStep hsfE hntE).trans (hIffRest hsfE hntE)⟩

end

theorem evalTopDecls_pure_defs_sound
    {fuel remFuel alloc_rt : Nat}
    {mods : List ModuleUnit} {leaf : ModuleUnit}
    {D_rt : Defs} {σ_rt : Store}
    (hCheck : checkDAG mods leaf = .ok ())
    (hEval : evalTopDecls fuel
      ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [])
      [] [] 1
      ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) =
        .ok (D_rt, σ_rt, remFuel, alloc_rt)) :
    let env := collectDagEnv mods leaf
    let allAdts := env.1
    let allDefs := env.2.2
    let defPure := storeFreeDefPred allDefs
    DefsStoreFreeOn D_rt defPure ∧
    DefsNoTvarSelfOn D_rt defPure ∧
    DefsNoFreeBvarsOn allAdts D_rt defPure ∧
    (∀ {e : Expr} {b : Bool},
      rtStoreFree defPure e = true →
      noTvarSelf e = true →
      (EvalPureBool allAdts allDefs e b ↔ EvalPureBool allAdts D_rt e b)) := by
  intro env allAdts allDefs defPure
  let _ : RefineTypeInv := trivialRefineInv
  have _ : RefineSubstInv := trivialRefineSubstInv
  have _ : CheckerRefineInv ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.refines) []) :=
    trivialCheckerRefineInv _
  obtain ⟨D_sig_all, hwfΔ, _, hwfHooksAll, _, htop, _⟩ := checkDAG_sound hCheck
  obtain ⟨hallWf, _⟩ := checkDAG_allDefs_wf hCheck
  have hfold := collectDagEnv_eq_folds mods leaf
  have hAdtsEq : allAdts = (mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [] :=
    congrArg Prod.fst hfold
  have hDefsEq : allDefs = topDeclsRawDefs ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) :=
    congrArg (fun p => p.2.2) hfold
  have hSF0 : DefsStoreFreeOn allDefs defPure := storeFreeDefPred_sound allDefs
  have hNT0 : DefsNoTvarSelfOn allDefs defPure := by
    intro i hi
    obtain ⟨d, hd, _⟩ := hSF0 i hi
    exact ⟨d, hd, (hallWf d (List.mem_of_getElem? hd)).1⟩
  have hNFB0 : DefsNoFreeBvarsOn allAdts allDefs defPure := by
    intro i hi
    obtain ⟨d, hd, _⟩ := hSF0 i hi
    exact ⟨d, hd, (hallWf d (List.mem_of_getElem? hd)).2⟩
  rw [hAdtsEq] at hNFB0 ⊢
  rw [hDefsEq] at hSF0 hNT0 hNFB0 ⊢
  have hwfRt0 : WfDefsAt ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) []) [] [] :=
    fun _ hd => by cases hd
  exact evalTopDecls_pure_hybrid_loop hwfΔ hwfHooksAll htop rfl hwfRt0 wellTypedStore_empty
    (by simpa using hSF0) (by simpa using hNT0) (by simpa using hNFB0) hEval

theorem evalTopDecls_evalPureTrue_iff
    {fuel remFuel alloc_rt : Nat}
    {mods : List ModuleUnit} {leaf : ModuleUnit}
    {D_rt : Defs} {σ_rt : Store}
    (hCheck : checkDAG mods leaf = .ok ())
    (hEval : evalTopDecls fuel
      ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.adts) [])
      [] [] 1
      ((mods ++ [leaf]).foldl (fun acc m => acc ++ m.decls) []) =
        .ok (D_rt, σ_rt, remFuel, alloc_rt)) :
    let env := collectDagEnv mods leaf
    let allAdts := env.1
    let allDefs := env.2.2
    let defPure := storeFreeDefPred allDefs
    ∀ {e : Expr},
      rtStoreFree defPure e = true →
      noTvarSelf e = true →
      (EvalPureTrue allAdts allDefs e ↔ EvalPureTrue allAdts D_rt e) :=
  (evalTopDecls_pure_defs_sound hCheck hEval).2.2.2

end StaticPyretVerify

