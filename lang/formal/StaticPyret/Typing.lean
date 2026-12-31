import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.PrimSig

namespace StaticPyret

def WfColKeyList (kvars : Nat) : List ColKey → Bool
  | [] => true
  | k :: ks => WfColKey kvars k && WfColKeyList kvars ks

theorem wfColKey_eq_freeColKey (nk : Nat) : ∀ (k : ColKey), WfColKey nk k = freeColKey nk k
  | .lit _ => rfl
  | .kvar _ => rfl

theorem wfColKeyList_eq_freeColKeyList (nk : Nat) :
    ∀ (ks : List ColKey), WfColKeyList nk ks = freeColKeyList nk ks
  | [] => rfl
  | k :: ks => by
    simp [WfColKeyList, freeColKeyList, wfColKey_eq_freeColKey, wfColKeyList_eq_freeColKeyList nk ks]

theorem all_wfColKey_iff (nk : Nat) :
    ∀ (ks : List ColKey), ks.all (WfColKey nk) = WfColKeyList nk ks
  | [] => rfl
  | k :: ks => by simp [WfColKeyList, all_wfColKey_iff nk ks]

mutual
def WfTy (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : Ty → Bool
  | .num | .str | .bool | .nothing | .top | .bot => true
  | .singStr k => WfColKey ΓK.length k
  | .tvar i => i < tvars
  | .arrow ps r => WfTyList Δ tvars ΓK ΓR ps && WfTy Δ tvars ΓK ΓR r
  | .meth s fn => WfTy Δ tvars ΓK ΓR s && WfTy Δ tvars ΓK ΓR fn && isCallableMethFnTy fn
  | .forall_ b => WfTy Δ (tvars + 1) ΓK ΓR b
  | .forallKey avoid b =>
    WfColKeyList ΓK.length avoid &&
    WfTy Δ tvars ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) b
  | .forallRow avoid b =>
    WfColKeyList ΓK.length avoid &&
    WfTy Δ tvars ΓK (avoid :: ΓR) b
  | .mu b => WfTy Δ (tvars + 1) ΓK ΓR b && noSurfaceMeth b
  | .tuple ts => WfTyList Δ tvars ΓK ΓR ts
  | .ref t | .rawArray t => WfTy Δ tvars ΓK ΓR t && noSurfaceMeth t
  | .record fs => distinctStrings (fs.map Prod.fst) && WfTyFields Δ tvars ΓK ΓR fs
  | .openRec s => WfSchema Δ tvars ΓK ΓR s && !s.ordered && !isSlushTail s.tail
  | .table s => WfSchema Δ tvars ΓK ΓR s
  | .row s => WfSchema Δ tvars ΓK ΓR s && !s.ordered
  | .data id args =>
    (match Δ[id]? with
     | some adt => args.map Prod.fst == adt.variances
     | none => false) &&
    WfTyVars Δ tvars ΓK ΓR args
  | .refine _ args _ u => WfTyVars Δ tvars ΓK ΓR args && WfTy Δ tvars ΓK ΓR u
  | .union a b => WfTy Δ tvars ΓK ΓR a && WfTy Δ tvars ΓK ΓR b

def WfSchema (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : Schema → Bool
  | .mk es tl ord =>
    pairwiseKeyApart ΓK (es.map Prod.fst) &&
    noSurfaceMethKeyFields es &&
    WfKeyFields Δ tvars ΓK ΓR es &&
    match tl with
    | .closed => true
    | .slush t => !ord && WfTy Δ tvars ΓK ΓR t && noSurfaceMeth t
    | .rvar r => !ord && decide (r < ΓR.length) && es.all (fun (k, _) => RowApart ΓR r k)

def WfKeyFields (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List (ColKey × Ty) → Bool
  | [] => true
  | (k, t) :: rest => WfColKey ΓK.length k && WfTy Δ tvars ΓK ΓR t && WfKeyFields Δ tvars ΓK ΓR rest

def WfTyList (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List Ty → Bool
  | [] => true
  | t :: ts => WfTy Δ tvars ΓK ΓR t && WfTyList Δ tvars ΓK ΓR ts

def WfTyFields (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => WfTy Δ tvars ΓK ΓR t && WfTyFields Δ tvars ΓK ΓR rest

def WfTyVars (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => WfTy Δ tvars ΓK ΓR t && WfTyVars Δ tvars ΓK ΓR rest
end

mutual
theorem wfTy_to_sepTy {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → SepTy ΓK ΓR t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .singStr _, _
  | _, _, _, .bool, _ | _, _, _, .nothing, _ | _, _, _, .top, _
  | _, _, _, .bot, _ | _, _, _, .tvar _, _ => rfl
  | _, _, _, .arrow ps r, h => by
    simp [WfTy] at h
    simp [SepTy, wfTyList_to_sepTyList (l := ps) h.1, wfTy_to_sepTy (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfTy] at h
    simp [SepTy, wfTy_to_sepTy (t := s) h.1.1, wfTy_to_sepTy (t := fn) h.1.2, h.2]
  | _, _, _, .forall_ b, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := b) h
  | _, _, _, .forallKey _ b, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := b) h.2
  | _, _, _, .forallRow _ b, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := b) h.2
  | _, _, _, .mu b, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := b) h.1
  | _, _, _, .tuple ts, h => by simp [WfTy] at h; exact wfTyList_to_sepTyList (l := ts) h
  | _, _, _, .ref t, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := t) h.1
  | _, _, _, .rawArray t, h => by simp [WfTy] at h; exact wfTy_to_sepTy (t := t) h.1
  | _, _, _, .record fs, h => by simp [WfTy] at h; exact wfTyFields_to_sepTyFields (f := fs) h.2
  | _, _, _, .openRec s, h => by simp [WfTy] at h; exact wfSchema_to_sepSchema (s := s) h.1.1
  | _, _, _, .table s, h => by simp [WfTy] at h; exact wfSchema_to_sepSchema (s := s) h
  | _, _, _, .row s, h => by simp [WfTy] at h; exact wfSchema_to_sepSchema (s := s) h.1
  | _, _, _, .data _ vs, h => by simp [WfTy] at h; exact wfTyVars_to_sepTyVars (v := vs) h.2
  | _, _, _, .refine _ vs _ u, h => by
    simp [WfTy] at h
    simp [SepTy, wfTyVars_to_sepTyVars (v := vs) h.1, wfTy_to_sepTy (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfTy] at h
    simp [SepTy, wfTy_to_sepTy (t := a) h.1, wfTy_to_sepTy (t := b) h.2]

theorem wfSchema_to_sepSchema {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → SepSchema ΓK ΓR s = true
  | _, _, _, .mk es tl ord, h => by
    cases tl with
    | closed =>
      simp [WfSchema] at h
      simp [SepSchema, SepRowTail, h.1.1, h.1.2, wfKeyFields_to_sepKeyFields (es := es) h.2]
    | slush t =>
      simp [WfSchema] at h
      simp [SepSchema, SepRowTail, h.1.1.1, h.1.1.2, wfKeyFields_to_sepKeyFields (es := es) h.1.2,
        h.2.1.1, wfTy_to_sepTy (t := t) h.2.1.2, h.2.2]
    | rvar r =>
      simp only [WfSchema, Bool.and_eq_true] at h
      simp only [SepSchema, SepRowTail, Bool.and_eq_true]
      exact ⟨⟨⟨⟨h.1.1.1, h.1.1.2⟩, wfKeyFields_to_sepKeyFields (es := es) h.1.2⟩, trivial⟩, h.2.1.1, h.2.2⟩

theorem wfKeyFields_to_sepKeyFields {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → SepKeyFields ΓK ΓR es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: rest, h => by
    simp [WfKeyFields] at h
    simp [SepKeyFields, wfTy_to_sepTy (t := t) h.1.2, wfKeyFields_to_sepKeyFields (es := rest) h.2]

theorem wfTyList_to_sepTyList {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {l : List Ty},
      WfTyList Δ tvars ΓK ΓR l = true → SepTyList ΓK ΓR l = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfTyList] at h
    simp [SepTyList, wfTy_to_sepTy (t := t) h.1, wfTyList_to_sepTyList (l := ts) h.2]

theorem wfTyFields_to_sepTyFields {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {f : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR f = true → SepTyFields ΓK ΓR f = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: fs, h => by
    simp [WfTyFields] at h
    simp [SepTyFields, wfTy_to_sepTy (t := t) h.1, wfTyFields_to_sepTyFields (f := fs) h.2]

theorem wfTyVars_to_sepTyVars {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {v : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR v = true → SepTyVars ΓK ΓR v = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: vs, h => by
    simp [WfTyVars] at h
    simp [SepTyVars, wfTy_to_sepTy (t := t) h.1, wfTyVars_to_sepTyVars (v := vs) h.2]
end

mutual
theorem wfTy_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {t : Ty},
      WfTy Δ tvars ΓK ΓR t = true → freeFrom tvars ΓK.length ΓR.length t = true
  | _, _, _, .num, _ | _, _, _, .str, _ | _, _, _, .bool, _
  | _, _, _, .nothing, _ | _, _, _, .top, _ | _, _, _, .bot, _ => rfl
  | _, _, _, .singStr k, h => by simp [WfTy, freeFrom, ← wfColKey_eq_freeColKey] at h ⊢; exact h
  | _, _, _, .tvar _, h => h
  | _, _, _, .arrow ps r, h => by
    simp [WfTy] at h
    simp [freeFrom, wfTyList_to_freeFrom (l := ps) h.1, wfTy_to_freeFrom (t := r) h.2]
  | _, _, _, .meth s fn, h => by
    simp [WfTy] at h
    simp [freeFrom, wfTy_to_freeFrom (t := s) h.1.1, wfTy_to_freeFrom (t := fn) h.1.2]
  | _, _, _, .forall_ b, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := b) h
  | _, ΓK, ΓR, .forallKey av b, h => by
    simp [WfTy] at h
    have hb := wfTy_to_freeFrom (t := b) h.2
    simp only [List.length_cons, List.length_map] at hb
    simp [freeFrom, ← wfColKeyList_eq_freeColKeyList, h.1, hb]
  | _, ΓK, ΓR, .forallRow av b, h => by
    simp [WfTy] at h
    have hb := wfTy_to_freeFrom (t := b) h.2
    simp only [List.length_cons] at hb
    simp [freeFrom, ← wfColKeyList_eq_freeColKeyList, h.1, hb]
  | _, _, _, .mu b, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := b) h.1
  | _, _, _, .tuple ts, h => by simp [WfTy] at h; exact wfTyList_to_freeFrom (l := ts) h
  | _, _, _, .ref t, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := t) h.1
  | _, _, _, .rawArray t, h => by simp [WfTy] at h; exact wfTy_to_freeFrom (t := t) h.1
  | _, _, _, .record fs, h => by simp [WfTy] at h; exact wfTyFields_to_freeFrom (f := fs) h.2
  | _, _, _, .openRec s, h => by simp [WfTy] at h; exact wfSchema_to_freeFromSchema (s := s) h.1.1
  | _, _, _, .table s, h => by simp [WfTy] at h; exact wfSchema_to_freeFromSchema (s := s) h
  | _, _, _, .row s, h => by simp [WfTy] at h; exact wfSchema_to_freeFromSchema (s := s) h.1
  | _, _, _, .data _ vs, h => by simp [WfTy] at h; exact wfTyVars_to_freeFrom (v := vs) h.2
  | _, _, _, .refine _ vs _ u, h => by
    simp [WfTy] at h
    simp [freeFrom, wfTyVars_to_freeFrom (v := vs) h.1, wfTy_to_freeFrom (t := u) h.2]
  | _, _, _, .union a b, h => by
    simp [WfTy] at h
    simp [freeFrom, wfTy_to_freeFrom (t := a) h.1, wfTy_to_freeFrom (t := b) h.2]

theorem wfSchema_to_freeFromSchema {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema},
      WfSchema Δ tvars ΓK ΓR s = true → freeFromSchema tvars ΓK.length ΓR.length s = true
  | _, _, _, .mk es tl ord, h => by
    cases tl with
    | closed =>
      simp [WfSchema] at h
      simp [freeFromSchema, freeFromRowTail, wfKeyFields_to_freeFromKeyFields (es := es) h.2]
    | slush t =>
      simp [WfSchema] at h
      simp [freeFromSchema, freeFromRowTail, wfKeyFields_to_freeFromKeyFields (es := es) h.1.2,
        wfTy_to_freeFrom (t := t) h.2.1.2]
    | rvar r =>
      simp only [WfSchema, Bool.and_eq_true, decide_eq_true_eq] at h
      simp [freeFromSchema, freeFromRowTail, wfKeyFields_to_freeFromKeyFields (es := es) h.1.2, h.2.1.2]

theorem wfKeyFields_to_freeFromKeyFields {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {es : List (ColKey × Ty)},
      WfKeyFields Δ tvars ΓK ΓR es = true → freeFromKeyFields tvars ΓK.length ΓR.length es = true
  | _, _, _, [], _ => rfl
  | _, _, _, (k, t) :: rest, h => by
    simp [WfKeyFields] at h
    simp [freeFromKeyFields, ← wfColKey_eq_freeColKey, h.1.1,
      wfTy_to_freeFrom (t := t) h.1.2, wfKeyFields_to_freeFromKeyFields (es := rest) h.2]

theorem wfTyList_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {l : List Ty},
      WfTyList Δ tvars ΓK ΓR l = true → freeFromList tvars ΓK.length ΓR.length l = true
  | _, _, _, [], _ => rfl
  | _, _, _, t :: ts, h => by
    simp [WfTyList] at h
    simp [freeFromList, wfTy_to_freeFrom (t := t) h.1, wfTyList_to_freeFrom (l := ts) h.2]

theorem wfTyFields_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {f : List (PString × Ty)},
      WfTyFields Δ tvars ΓK ΓR f = true → freeFromFields tvars ΓK.length ΓR.length f = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: fs, h => by
    simp [WfTyFields] at h
    simp [freeFromFields, wfTy_to_freeFrom (t := t) h.1, wfTyFields_to_freeFrom (f := fs) h.2]

theorem wfTyVars_to_freeFrom {Δ : Adts} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {v : List (Variance × Ty)},
      WfTyVars Δ tvars ΓK ΓR v = true → freeFromVars tvars ΓK.length ΓR.length v = true
  | _, _, _, [], _ => rfl
  | _, _, _, (_, t) :: vs, h => by
    simp [WfTyVars] at h
    simp [freeFromVars, wfTy_to_freeFrom (t := t) h.1, wfTyVars_to_freeFrom (v := vs) h.2]
end

def checkFieldVariances (vars : List Variance) (ft : Ty) : Bool :=
  (List.range vars.length).all (fun i =>
    match vars[i]? with
    | some vr => checkVariance true vr i ft
    | none => true)

def checkVariantWf (Δ : Adts) (vars : List Variance) (vd : VariantDecl) : Bool :=
  distinctStrings (vd.fields.map Prod.fst) &&
  (!vd.isSingleton || vd.fields.isEmpty) &&
  vd.fields.all (fun (_, ft) =>
    WfTy Δ vars.length [] [] ft &&
    noSurfaceMeth ft &&
    checkFieldVariances vars ft)

def isEqResAdt (Δ : Adts) (rId : Nat) : Bool :=
  match Δ[rId]? with
  | some adt =>
    adt.variances.isEmpty && adt.equalsHook.isNone &&
    match adt.variants with
    | [v0, v1, v2] =>
      v0.isSingleton && v0.fields.isEmpty &&
      !v1.isSingleton && tyEqList (v1.fields.map Prod.snd) [.str, .top, .top] &&
      !v2.isSingleton && tyEqList (v2.fields.map Prod.snd) [.str, .top, .top]
    | _ => false
  | none => false

def isEqModeAdt (Δ : Adts) (mId : Nat) : Bool :=
  match Δ[mId]? with
  | some adt =>
    adt.variances.isEmpty && adt.equalsHook.isNone &&
    match adt.variants with
    | [v0, v1] =>
      v0.isSingleton && v0.fields.isEmpty &&
      v1.isSingleton && v1.fields.isEmpty
    | _ => false
  | none => false

def isEqStepAdt (Δ : Adts) (sId rId mId : Nat) : Bool :=
  isEqResAdt Δ rId && isEqModeAdt Δ mId &&
  match Δ[sId]? with
  | some adt =>
    adt.variances.isEmpty && adt.equalsHook.isNone &&
    match adt.variants with
    | [v0, v1, v2] =>
      !v0.isSingleton && tyEqList (v0.fields.map Prod.snd) [.data rId []] &&
      !v1.isSingleton && tyEqList (v1.fields.map Prod.snd) [.bool, .str, .rawArray .top, .rawArray .top] &&
      !v2.isSingleton && tyEqList (v2.fields.map Prod.snd)
        [.arrow [.arrow [.top, .top] (.data rId []), .data mId []] (.data rId [])]
    | _ => false
  | none => false

def expectedEqualsHookTy (adtId : Nat) (adt : AdtDecl) (rId mId : Nat) : Ty :=
  let k := adt.variances.length
  let selfArgs := adt.variances.zip ((List.range k).map (fun i => .tvar (2 * k - 1 - i)))
  let otherArgs := adt.variances.zip ((List.range k).map (fun i => .tvar (k - 1 - i)))
  wrapForall (2 * k)
    (.arrow
      [ .data adtId selfArgs
      , .data adtId otherArgs
      , .arrow [.top, .top] (.data rId [])
      , .data mId [] ]
      (.data rId []))

def checkHooksInDefs (Δ : Adts) (D : Defs) : Bool :=
  (List.range Δ.length).all (fun adtId =>
    match Δ[adtId]? with
    | none => true
    | some adt =>
      match adt.equalsHook with
      | none => true
      | some h =>
        match D[h.defIdx]? with
        | none => false
        | some d => tyEq d.ty (expectedEqualsHookTy adtId adt h.eqResAdtId h.eqModeAdtId))

def WfHooksAt (Δ : Adts) (D : Defs) : Prop :=
  ∀ (adtId : Nat) (adt : AdtDecl) (h : AdtEqualsHook) (d : DefEntry),
    Δ[adtId]? = some adt →
    adt.equalsHook = some h →
    D[h.defIdx]? = some d →
    d.ty = expectedEqualsHookTy adtId adt h.eqResAdtId h.eqModeAdtId

theorem checkHooksInDefs_sound {Δ : Adts} {D : Defs} (h : checkHooksInDefs Δ D = true) :
    WfHooksAt Δ D := by
  intro adtId adt hk d hadt hhook hd
  have hlt : adtId < Δ.length :=
    Nat.lt_of_not_le (fun hge => by
      have hn : Δ[adtId]? = none := List.getElem?_eq_none hge
      rw [hadt] at hn; cases hn)
  have hall := List.all_eq_true.mp h adtId (List.mem_range.mpr hlt)
  simp [hadt, hhook, hd] at hall
  exact tyEq_sound hall

def noEqualsHookFuel : Nat := 16

mutual
def noEqualsHookPoly (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .num | _ + 1, .str | _ + 1, .singStr _ | _ + 1, .bool | _ + 1, .nothing | _ + 1, .bot
  | _ + 1, .arrow _ _ | _ + 1, .meth _ _ | _ + 1, .forall_ _ | _ + 1, .forallKey _ _ | _ + 1, .forallRow _ _ => true
  | _ + 1, .tvar i => i < allowTVars
  | fuel + 1, .ref elem | fuel + 1, .rawArray elem =>
    !isNow || noEqualsHookPoly Δ isNow allowTVars seenAdts fuel elem
  | fuel + 1, .tuple ts => noEqualsHookPolyList Δ isNow allowTVars seenAdts fuel ts
  | fuel + 1, .row (.mk es .closed _) | fuel + 1, .table (.mk es .closed _) =>
    noEqualsHookPolyKeyFields Δ isNow allowTVars seenAdts fuel es
  | fuel + 1, .row (.mk es (.slush u) _) | fuel + 1, .table (.mk es (.slush u) _) =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel u &&
    noEqualsHookPolyKeyFields Δ isNow allowTVars seenAdts fuel es
  | fuel + 1, .data adtId args =>
    match Δ[adtId]? with
    | none => false
    | some adt =>
      adt.equalsHook.isNone &&
      args.map Prod.fst == adt.variances &&
      noEqualsHookPolyDataArgs Δ isNow allowTVars seenAdts fuel args &&
      (seenAdts.contains adtId ||
       noEqualsHookPolyVariants Δ isNow adt.variances.length (adtId :: seenAdts) fuel adt.variants)
  | fuel + 1, .refine _ _ _ u =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel u
  | fuel + 1, .union a b =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel a &&
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel b
  | _ + 1, .top | _ + 1, .mu _ | _ + 1, .record _ | _ + 1, .openRec _
  | _ + 1, .row (.mk _ (.rvar _) _) | _ + 1, .table (.mk _ (.rvar _) _) => false

def noEqualsHookPolyList (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) : List Ty → Bool
  | [] => true
  | t :: ts =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel t &&
    noEqualsHookPolyList Δ isNow allowTVars seenAdts fuel ts

def noEqualsHookPolyKeyFields (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel t &&
    noEqualsHookPolyKeyFields Δ isNow allowTVars seenAdts fuel rest

def noEqualsHookPolyDataArgs (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (Variance × Ty) → Bool
  | [] => true
  | (vr, t) :: rest =>
    (vr == .cov || vr == .inv) &&
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel t &&
    noEqualsHookPolyDataArgs Δ isNow allowTVars seenAdts fuel rest

def noEqualsHookPolyFields (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (PString × Ty) → Bool
  | [] => true
  | (_, ft) :: rest =>
    noEqualsHookPoly Δ isNow allowTVars seenAdts fuel ft &&
    noEqualsHookPolyFields Δ isNow allowTVars seenAdts fuel rest

def noEqualsHookPolyVariants (Δ : Adts) (isNow : Bool) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List VariantDecl → Bool
  | [] => true
  | vd :: rest =>
    noEqualsHookPolyFields Δ isNow allowTVars seenAdts fuel vd.fields &&
    noEqualsHookPolyVariants Δ isNow allowTVars seenAdts fuel rest
end

def noEqualsHook (Δ : Adts) (isNow : Bool) (t : Ty) : Bool :=
  noEqualsHookPoly Δ isNow 0 [] noEqualsHookFuel t

private theorem map_fst_renameAllVarList (ρT ρK ρR : Nat → Nat) :
    ∀ (args : List (Variance × Ty)), (renameAllVarList ρT ρK ρR args).map Prod.fst = args.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (map_fst_renameAllVarList ρT ρK ρR rest)

private theorem map_fst_substAllVarList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (args : List (Variance × Ty)), (substAllVarList σT σK σR args).map Prod.fst = args.map Prod.fst
  | [] => rfl
  | (_, _) :: rest => congrArg (_ :: ·) (map_fst_substAllVarList σT σK σR rest)

mutual
private theorem noEqualsHookPoly_renameAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat) (ρT ρK ρR : Nat → Nat) :
    ∀ (fuel : Nat) {t : Ty},
      noEqualsHookPoly Δ isNow 0 seenAdts fuel t = true →
      noEqualsHookPoly Δ isNow 0 seenAdts fuel (renameAll ρT ρK ρR t) = true
  | 0, _, h => by simp [noEqualsHookPoly] at h
  | _ + 1, .num, _ | _ + 1, .str, _ | _ + 1, .singStr _, _ | _ + 1, .bool, _
  | _ + 1, .nothing, _ | _ + 1, .bot, _ | _ + 1, .arrow _ _, _ | _ + 1, .meth _ _, _
  | _ + 1, .forall_ _, _ | _ + 1, .forallKey _ _, _ | _ + 1, .forallRow _ _, _ => by
    simp [renameAll, noEqualsHookPoly]
  | _ + 1, .tvar _, h | _ + 1, .top, h | _ + 1, .mu _, h | _ + 1, .record _, h | _ + 1, .openRec _, h
  | _ + 1, .row (.mk _ (.rvar _) _), h | _ + 1, .table (.mk _ (.rvar _) _), h => by simp [noEqualsHookPoly] at h
  | fuel + 1, .ref elem, h => by
    simp [noEqualsHookPoly, renameAll] at h ⊢
    rcases h with hn | he
    · exact Or.inl hn
    · exact Or.inr (noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel he)
  | fuel + 1, .rawArray elem, h => by
    simp [noEqualsHookPoly, renameAll] at h ⊢
    rcases h with hn | he
    · exact Or.inl hn
    · exact Or.inr (noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel he)
  | fuel + 1, .tuple ts, h => by
    simp [noEqualsHookPoly, renameAll] at h ⊢
    exact noEqualsHookPolyList_renameAll Δ isNow seenAdts ρT ρK ρR fuel h
  | fuel + 1, .row (.mk es .closed ord), h => by
    simp [noEqualsHookPoly, renameAll, renameAllSchema, renameAllRowTail] at h ⊢
    exact noEqualsHookPolyKeyFields_renameAll Δ isNow seenAdts ρT ρK ρR fuel h
  | fuel + 1, .table (.mk es .closed ord), h => by
    simp [noEqualsHookPoly, renameAll, renameAllSchema, renameAllRowTail] at h ⊢
    exact noEqualsHookPolyKeyFields_renameAll Δ isNow seenAdts ρT ρK ρR fuel h
  | fuel + 1, .row (.mk es (.slush u) ord), h => by
    simp [noEqualsHookPoly, renameAll, renameAllSchema, renameAllRowTail] at h ⊢
    exact ⟨noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1,
      noEqualsHookPolyKeyFields_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩
  | fuel + 1, .table (.mk es (.slush u) ord), h => by
    simp [noEqualsHookPoly, renameAll, renameAllSchema, renameAllRowTail] at h ⊢
    exact ⟨noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1,
      noEqualsHookPolyKeyFields_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩
  | fuel + 1, .data adtId args, h => by
    simp only [noEqualsHookPoly, renameAll] at h ⊢
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt, Bool.and_eq_true] at h ⊢
      rw [map_fst_renameAllVarList]
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, noEqualsHookPolyDataArgs_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1.2⟩, h.2⟩
  | fuel + 1, .refine _ _ _ u, h => by
    simp [noEqualsHookPoly, renameAll] at h ⊢
    exact noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h
  | fuel + 1, .union a b, h => by
    simp [noEqualsHookPoly, renameAll] at h ⊢
    exact ⟨noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1,
      noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩

private theorem noEqualsHookPolyList_renameAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat) (ρT ρK ρR : Nat → Nat) (fuel : Nat) :
    ∀ {ts : List Ty},
      noEqualsHookPolyList Δ isNow 0 seenAdts fuel ts = true →
      noEqualsHookPolyList Δ isNow 0 seenAdts fuel (renameAllList ρT ρK ρR ts) = true
  | [], _ => by simp [renameAllList, noEqualsHookPolyList]
  | _ :: _, h => by
    simp [noEqualsHookPolyList, renameAllList] at h ⊢
    exact ⟨noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1,
      noEqualsHookPolyList_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩

private theorem noEqualsHookPolyKeyFields_renameAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat) (ρT ρK ρR : Nat → Nat) (fuel : Nat) :
    ∀ {es : List (ColKey × Ty)},
      noEqualsHookPolyKeyFields Δ isNow 0 seenAdts fuel es = true →
      noEqualsHookPolyKeyFields Δ isNow 0 seenAdts fuel (renameAllKeyFields ρT ρK ρR es) = true
  | [], _ => by simp [renameAllKeyFields, noEqualsHookPolyKeyFields]
  | (_, _) :: _, h => by
    simp [noEqualsHookPolyKeyFields, renameAllKeyFields] at h ⊢
    exact ⟨noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1,
      noEqualsHookPolyKeyFields_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩

private theorem noEqualsHookPolyDataArgs_renameAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat) (ρT ρK ρR : Nat → Nat) (fuel : Nat) :
    ∀ {args : List (Variance × Ty)},
      noEqualsHookPolyDataArgs Δ isNow 0 seenAdts fuel args = true →
      noEqualsHookPolyDataArgs Δ isNow 0 seenAdts fuel (renameAllVarList ρT ρK ρR args) = true
  | [], _ => by simp [renameAllVarList, noEqualsHookPolyDataArgs]
  | (_, _) :: _, h => by
    simp only [noEqualsHookPolyDataArgs, renameAllVarList, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, noEqualsHookPoly_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.1.2⟩,
      noEqualsHookPolyDataArgs_renameAll Δ isNow seenAdts ρT ρK ρR fuel h.2⟩
end

theorem noEqualsHook_renameAll {Δ : Adts} {isNow : Bool} (ρT ρK ρR : Nat → Nat) {t : Ty}
    (h : noEqualsHook Δ isNow t = true) : noEqualsHook Δ isNow (renameAll ρT ρK ρR t) = true :=
  noEqualsHookPoly_renameAll Δ isNow [] ρT ρK ρR noEqualsHookFuel h

mutual
private theorem noEqualsHookPoly_substAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fuel : Nat) {t : Ty},
      noEqualsHookPoly Δ isNow 0 seenAdts fuel t = true →
      noEqualsHookPoly Δ isNow 0 seenAdts fuel (substAll σT σK σR t) = true
  | 0, _, h => by simp [noEqualsHookPoly] at h
  | _ + 1, .num, _ | _ + 1, .str, _ | _ + 1, .singStr _, _ | _ + 1, .bool, _
  | _ + 1, .nothing, _ | _ + 1, .bot, _ | _ + 1, .arrow _ _, _ | _ + 1, .meth _ _, _
  | _ + 1, .forall_ _, _ | _ + 1, .forallKey _ _, _ | _ + 1, .forallRow _ _, _ => by
    simp [substAll, noEqualsHookPoly]
  | _ + 1, .tvar _, h | _ + 1, .top, h | _ + 1, .mu _, h | _ + 1, .record _, h | _ + 1, .openRec _, h
  | _ + 1, .row (.mk _ (.rvar _) _), h | _ + 1, .table (.mk _ (.rvar _) _), h => by simp [noEqualsHookPoly] at h
  | fuel + 1, .ref elem, h => by
    simp [noEqualsHookPoly, substAll] at h ⊢
    rcases h with hn | he
    · exact Or.inl hn
    · exact Or.inr (noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel he)
  | fuel + 1, .rawArray elem, h => by
    simp [noEqualsHookPoly, substAll] at h ⊢
    rcases h with hn | he
    · exact Or.inl hn
    · exact Or.inr (noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel he)
  | fuel + 1, .tuple ts, h => by
    simp [noEqualsHookPoly, substAll] at h ⊢
    exact noEqualsHookPolyList_substAll Δ isNow seenAdts σT σK σR fuel h
  | fuel + 1, .row (.mk es .closed ord), h => by
    simp [noEqualsHookPoly, substAll, substAllSchema] at h ⊢
    exact noEqualsHookPolyKeyFields_substAll Δ isNow seenAdts σT σK σR fuel h
  | fuel + 1, .table (.mk es .closed ord), h => by
    simp [noEqualsHookPoly, substAll, substAllSchema] at h ⊢
    exact noEqualsHookPolyKeyFields_substAll Δ isNow seenAdts σT σK σR fuel h
  | fuel + 1, .row (.mk es (.slush u) ord), h => by
    simp [noEqualsHookPoly, substAll, substAllSchema] at h ⊢
    exact ⟨noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1,
      noEqualsHookPolyKeyFields_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩
  | fuel + 1, .table (.mk es (.slush u) ord), h => by
    simp [noEqualsHookPoly, substAll, substAllSchema] at h ⊢
    exact ⟨noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1,
      noEqualsHookPolyKeyFields_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩
  | fuel + 1, .data adtId args, h => by
    simp only [noEqualsHookPoly, substAll] at h ⊢
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt, Bool.and_eq_true] at h ⊢
      rw [map_fst_substAllVarList]
      exact ⟨⟨⟨h.1.1.1, h.1.1.2⟩, noEqualsHookPolyDataArgs_substAll Δ isNow seenAdts σT σK σR fuel h.1.2⟩, h.2⟩
  | fuel + 1, .refine _ _ _ u, h => by
    simp [noEqualsHookPoly, substAll] at h ⊢
    exact noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h
  | fuel + 1, .union a b, h => by
    simp [noEqualsHookPoly, substAll] at h ⊢
    exact ⟨noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1,
      noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩

private theorem noEqualsHookPolyList_substAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (fuel : Nat) :
    ∀ {ts : List Ty},
      noEqualsHookPolyList Δ isNow 0 seenAdts fuel ts = true →
      noEqualsHookPolyList Δ isNow 0 seenAdts fuel (substAllList σT σK σR ts) = true
  | [], _ => by simp [substAllList, noEqualsHookPolyList]
  | _ :: _, h => by
    simp [noEqualsHookPolyList, substAllList] at h ⊢
    exact ⟨noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1,
      noEqualsHookPolyList_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩

private theorem noEqualsHookPolyKeyFields_substAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (fuel : Nat) :
    ∀ {es : List (ColKey × Ty)},
      noEqualsHookPolyKeyFields Δ isNow 0 seenAdts fuel es = true →
      noEqualsHookPolyKeyFields Δ isNow 0 seenAdts fuel (substAllKeyFields σT σK σR es) = true
  | [], _ => by simp [substAllKeyFields, noEqualsHookPolyKeyFields]
  | (_, _) :: _, h => by
    simp [noEqualsHookPolyKeyFields, substAllKeyFields] at h ⊢
    exact ⟨noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1,
      noEqualsHookPolyKeyFields_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩

private theorem noEqualsHookPolyDataArgs_substAll (Δ : Adts) (isNow : Bool) (seenAdts : List Nat)
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (fuel : Nat) :
    ∀ {args : List (Variance × Ty)},
      noEqualsHookPolyDataArgs Δ isNow 0 seenAdts fuel args = true →
      noEqualsHookPolyDataArgs Δ isNow 0 seenAdts fuel (substAllVarList σT σK σR args) = true
  | [], _ => by simp [substAllVarList, noEqualsHookPolyDataArgs]
  | (_, _) :: _, h => by
    simp only [noEqualsHookPolyDataArgs, substAllVarList, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, noEqualsHookPoly_substAll Δ isNow seenAdts σT σK σR fuel h.1.2⟩,
      noEqualsHookPolyDataArgs_substAll Δ isNow seenAdts σT σK σR fuel h.2⟩
end

theorem noEqualsHook_substAll {Δ : Adts} {isNow : Bool}
    (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) {t : Ty}
    (h : noEqualsHook Δ isNow t = true) : noEqualsHook Δ isNow (substAll σT σK σR t) = true :=
  noEqualsHookPoly_substAll Δ isNow [] σT σK σR noEqualsHookFuel h

def checkAdtWf (Δ : Adts) (adt : AdtDecl) : Bool :=
  distinctStrings (adt.variants.map (·.name)) &&
  adt.variants.all (checkVariantWf Δ adt.variances) &&
  match adt.equalsHook with
  | none => true
  | some h => isEqResAdt Δ h.eqResAdtId && isEqModeAdt Δ h.eqModeAdtId

def checkWfAdts (Δ : Adts) : Bool :=
  Δ.all (checkAdtWf Δ)

def WfAdts (Δ : Adts) : Prop :=
  checkWfAdts Δ = true

def refineBaseFuel : Nat := 32

mutual
def checkRefineBasePoly (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) : Nat → Ty → Bool
  | 0, _ => false
  | _ + 1, .num | _ + 1, .str | _ + 1, .singStr _ | _ + 1, .bool | _ + 1, .nothing | _ + 1, .bot => true
  | _ + 1, .tvar i => i < allowTVars
  | fuel + 1, .tuple ts => checkRefineBasePolyList Δ allowTVars seenAdts fuel ts
  | fuel + 1, .record fs => checkRefineBasePolyFields Δ allowTVars seenAdts fuel fs
  | fuel + 1, .openRec (.mk es .closed _) =>
    checkRefineBasePolyKeyFields Δ allowTVars seenAdts fuel es
  | fuel + 1, .table (.mk es .closed _) | fuel + 1, .row (.mk es .closed _) =>
    checkRefineBasePolyKeyFields Δ allowTVars seenAdts fuel es
  | fuel + 1, .table (.mk es (.slush u) _) | fuel + 1, .row (.mk es (.slush u) _) =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel u &&
    checkRefineBasePolyKeyFields Δ allowTVars seenAdts fuel es
  | fuel + 1, .data adtId args =>
    match Δ[adtId]? with
    | none => false
    | some adt =>
      checkRefineBasePolyVarArgs Δ allowTVars seenAdts fuel args &&
      (seenAdts.contains adtId ||
       checkRefineBasePolyVariants Δ adt.variances.length (adtId :: seenAdts) fuel adt.variants)
  | fuel + 1, .refine _ args _ u =>
    checkRefineBasePolyVarArgs Δ allowTVars seenAdts fuel args &&
    checkRefineBasePoly Δ allowTVars seenAdts fuel u
  | fuel + 1, .union a b =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel a &&
    checkRefineBasePoly Δ allowTVars seenAdts fuel b
  | _ + 1, .top | _ + 1, .ref _ | _ + 1, .rawArray _ | _ + 1, .meth _ _ | _ + 1, .mu _
  | _ + 1, .arrow _ _ | _ + 1, .forall_ _ | _ + 1, .forallKey _ _ | _ + 1, .forallRow _ _
  | _ + 1, .openRec (.mk _ (.slush _) _) | _ + 1, .openRec (.mk _ (.rvar _) _)
  | _ + 1, .table (.mk _ (.rvar _) _) | _ + 1, .row (.mk _ (.rvar _) _) => false

def checkRefineBasePolyList (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) : List Ty → Bool
  | [] => true
  | t :: ts =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel t &&
    checkRefineBasePolyList Δ allowTVars seenAdts fuel ts

def checkRefineBasePolyFields (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel t &&
    checkRefineBasePolyFields Δ allowTVars seenAdts fuel rest

def checkRefineBasePolyKeyFields (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel t &&
    checkRefineBasePolyKeyFields Δ allowTVars seenAdts fuel rest

def checkRefineBasePolyVarArgs (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    checkRefineBasePoly Δ allowTVars seenAdts fuel t &&
    checkRefineBasePolyVarArgs Δ allowTVars seenAdts fuel rest

def checkRefineBasePolyVariants (Δ : Adts) (allowTVars : Nat) (seenAdts : List Nat) (fuel : Nat) :
    List VariantDecl → Bool
  | [] => true
  | vd :: rest =>
    checkRefineBasePolyFields Δ allowTVars seenAdts fuel vd.fields &&
    checkRefineBasePolyVariants Δ allowTVars seenAdts fuel rest
end

def checkRefineDeclWf (Δ : Adts) (rd : RefineDecl) : Bool :=
  let k := rd.variances.length
  WfTyList Δ k [] [] rd.valParamTys &&
  noSurfaceMethList rd.valParamTys &&
  WfTy Δ k [] [] rd.baseTy &&
  noSurfaceMeth rd.baseTy &&
  checkRefineBasePoly Δ k [] refineBaseFuel rd.baseTy &&
  checkFieldVariances rd.variances (.arrow rd.valParamTys rd.baseTy)

def checkWfRefines (Δ : Adts) (R : Refines) : Bool :=
  R.all (checkRefineDeclWf Δ)

def WfRefines (Δ : Adts) (R : Refines) : Prop :=
  checkWfRefines Δ R = true

def expectedRefinePredTy (rd : RefineDecl) : Ty :=
  let k := rd.variances.length
  let revArgs := (List.range k).map (fun i => Ty.tvar (k - 1 - i))
  wrapForall k (substTyList revArgs (.arrow (rd.valParamTys ++ [rd.baseTy]) .bool))

def checkRefinesInDefs (R : Refines) (D : Defs) : Bool :=
  (List.range R.length).all (fun rId =>
    match R[rId]? with
    | none => true
    | some rd =>
      match rd.predDefIdx with
      | none => true
      | some defIdx =>
        match D[defIdx]? with
        | none => false
        | some d => tyEq d.ty (expectedRefinePredTy rd))

def WfRefinePredsAt (R : Refines) (D : Defs) : Prop :=
  ∀ (rId : Nat) (rd : RefineDecl) (defIdx : Nat) (d : DefEntry),
    R[rId]? = some rd →
    rd.predDefIdx = some defIdx →
    D[defIdx]? = some d →
    d.ty = expectedRefinePredTy rd

theorem checkRefinesInDefs_sound {R : Refines} {D : Defs} (h : checkRefinesInDefs R D = true) :
    WfRefinePredsAt R D := by
  intro rId rd defIdx d hrd hp hd
  have hlt : rId < R.length :=
    Nat.lt_of_not_le (fun hge => by
      have hn : R[rId]? = none := List.getElem?_eq_none hge
      rw [hrd] at hn; cases hn)
  have hall := List.all_eq_true.mp h rId (List.mem_range.mpr hlt)
  simp [hrd, hp, hd] at hall
  exact tyEq_sound hall

def checkPolyBindersWf (kvars : Nat) : List PolyBinder → Bool
  | [] => true
  | .ty :: bs => checkPolyBindersWf kvars bs
  | .key avoid :: bs => WfColKeyList kvars avoid && checkPolyBindersWf (kvars + 1) bs
  | .row avoid :: bs => WfColKeyList kvars avoid && checkPolyBindersWf kvars bs

def enterPolyBinders (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List PolyBinder → Nat × List (List ColKey) × List (List ColKey) × List Ty
  | [] => (tvars, ΓK, ΓR, Γ)
  | .ty :: bs =>
    enterPolyBinders (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) bs
  | .key avoid :: bs =>
    enterPolyBinders tvars
      ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
      (ΓR.map (shiftKeyList 1))
      (Γ.map (shiftAll 0 1 0)) bs
  | .row avoid :: bs =>
    enterPolyBinders tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) bs

def sigRecTys (sig : List RecSig) : List Ty :=
  sig.map (fun (pbs, ps, rt) => wrapPolyBinders pbs (.arrow ps rt))

def applyPolyArgs (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) :
    List PolyArg → Ty → Option Ty
  | [], t => some t
  | .ty argTy :: rest, .forall_ b =>
    if WfTy Δ tvars ΓK ΓR argTy && noSurfaceMeth argTy then
      applyPolyArgs Δ tvars ΓK ΓR rest (substTy0 argTy b)
    else none
  | .key k :: rest, .forallKey avoid b =>
    if WfColKey ΓK.length k && avoid.all (KeyApart ΓK k) then
      applyPolyArgs Δ tvars ΓK ΓR rest (substKey0 k b)
    else none
  | .row sch :: rest, .forallRow avoid b =>
    if WfSchema Δ tvars ΓK ΓR sch && !sch.ordered &&
       avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) then
      applyPolyArgs Δ tvars ΓK ΓR rest (substRow0 sch b)
    else none
  | _ :: _, _ => none

def applyPolyArgsRel (tvars : Nat) (ΓK ΓR : List (List ColKey)) :
    List PolyArg → Ty → Option Ty
  | [], t => some t
  | .ty argTy :: rest, .forall_ b =>
    if SepTy ΓK ΓR argTy && freeFrom tvars ΓK.length ΓR.length argTy && noSurfaceMeth argTy then
      applyPolyArgsRel tvars ΓK ΓR rest (substTy0 argTy b)
    else none
  | .key k :: rest, .forallKey avoid b =>
    if WfColKey ΓK.length k && avoid.all (KeyApart ΓK k) then
      applyPolyArgsRel tvars ΓK ΓR rest (substKey0 k b)
    else none
  | .row sch :: rest, .forallRow avoid b =>
    if SepSchema ΓK ΓR sch && freeFromSchema tvars ΓK.length ΓR.length sch && !sch.ordered &&
       avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) then
      applyPolyArgsRel tvars ΓK ΓR rest (substRow0 sch b)
    else none
  | _ :: _, _ => none

theorem applyPolyArgs_to_rel {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {args : List PolyArg} {u res : Ty},
      applyPolyArgs Δ tvars ΓK ΓR args u = some res →
      applyPolyArgsRel tvars ΓK ΓR args u = some res
  | [], _, _, h => h
  | arg :: rest, u, _, h => by
    cases arg with
    | ty argTy =>
      cases u <;> simp only [applyPolyArgs] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [applyPolyArgsRel, wfTy_to_sepTy hc.1, wfTy_to_freeFrom hc.1, hc.2,
          Bool.and_self, ↓reduceIte]
        exact applyPolyArgs_to_rel h
      · cases h
    | key k =>
      cases u <;> simp only [applyPolyArgs] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [applyPolyArgsRel, hc, ↓reduceIte]
        exact applyPolyArgs_to_rel h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgs] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [applyPolyArgsRel, wfSchema_to_sepSchema hc.1.1,
          wfSchema_to_freeFromSchema hc.1.1, hc.1.2, hc.2, Bool.and_self, ↓reduceIte]
        exact applyPolyArgs_to_rel h
      · cases h

def branchesCoverAll (numVars : Nat) (branches : List (Nat × Expr)) : Bool :=
  (List.range numVars).all (fun vIdx => branches.any (fun b => b.1 == vIdx))

def instantiateVariantFields (vdecl : VariantDecl) (tyArgs : List Ty) : List Ty :=
  vdecl.fields.map (fun (_, ft) => substTyList tyArgs ft)

def replaceRecordFields (updTys : List (PString × Ty)) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: rest =>
    match lookupField updTys k with
    | some u => (k, u) :: replaceRecordFields updTys rest
    | none => (k, t) :: replaceRecordFields updTys rest

def appendNewRecordFields (baseFs : List (PString × Ty)) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, u) :: rest =>
    match lookupField baseFs k with
    | some _ => appendNewRecordFields baseFs rest
    | none => (k, u) :: appendNewRecordFields baseFs rest

def recExtendFields (baseFs updTys : List (PString × Ty)) : List (PString × Ty) :=
  replaceRecordFields updTys baseFs ++ appendNewRecordFields baseFs updTys

def isMethTy : Ty → Bool
  | .meth _ _ => true
  | _ => false

def checkInstTargetsInRecord (fts : List (PString × Ty)) : List FieldPolyInst → Bool
  | [] => true
  | (k, _, _) :: rest => (lookupField fts k).isSome && checkInstTargetsInRecord fts rest

def checkFieldInstsWf (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List FieldPolyInst → Bool
  | [] => true
  | (_, _, ps) :: rest => WfTyList Δ tvars ΓK ΓR ps && checkFieldInstsWf Δ tvars ΓK ΓR rest

def checkFieldInstsRel (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List FieldPolyInst → Bool
  | [] => true
  | (_, _, ps) :: rest =>
    SepTyList ΓK ΓR ps && freeFromList tvars ΓK.length ΓR.length ps && checkFieldInstsRel tvars ΓK ΓR rest

def instOneFieldTy (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (pArgs : List PolyArg) (ps : List Ty) (ft : Ty) : Option Ty :=
  match ft with
  | .meth selfTy fnTy =>
    match applyPolyArgs Δ tvars ΓK ΓR pArgs fnTy with
    | some (.arrow ps' retTy) =>
      if tyEqList ps ps' then some (.meth selfTy (.arrow ps retTy)) else none
    | _ => none
  | _ =>
    if noSurfaceMeth ft then
      match applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
      | some (.arrow ps' retTy) =>
        if tyEqList ps ps' then some (.arrow ps retTy) else none
      | _ => none
    else none

def instOneFieldTyRel (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (pArgs : List PolyArg) (ps : List Ty) (ft : Ty) : Option Ty :=
  match ft with
  | .meth selfTy fnTy =>
    match applyPolyArgsRel tvars ΓK ΓR pArgs fnTy with
    | some (.arrow ps' retTy) =>
      if tyEqList ps ps' then some (.meth selfTy (.arrow ps retTy)) else none
    | _ => none
  | _ =>
    if noSurfaceMeth ft then
      match applyPolyArgsRel tvars ΓK ΓR pArgs ft with
      | some (.arrow ps' retTy) =>
        if tyEqList ps ps' then some (.arrow ps retTy) else none
      | _ => none
    else none

def applyInstFieldTys (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (insts : List FieldPolyInst) : List (PString × Ty) → Option (List (PString × Ty))
  | [] => some []
  | (k, ft) :: rest =>
    match applyInstFieldTys Δ tvars ΓK ΓR insts rest with
    | none => none
    | some rest' =>
      match lookupFieldInst insts k with
      | none => some ((k, ft) :: rest')
      | some (pArgs, ps) =>
        match instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft with
        | some ft' => some ((k, ft') :: rest')
        | none => none

def applyInstFieldTysRel (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (insts : List FieldPolyInst) : List (PString × Ty) → Option (List (PString × Ty))
  | [] => some []
  | (k, ft) :: rest =>
    match applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => none
    | some rest' =>
      match lookupFieldInst insts k with
      | none => some ((k, ft) :: rest')
      | some (pArgs, ps) =>
        match instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | some ft' => some ((k, ft') :: rest')
        | none => none

theorem instOneFieldTy_of_noSurfaceMeth (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (pArgs : List PolyArg) (ps : List Ty) {ft : Ty} (hnm : noSurfaceMeth ft = true) :
    instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft =
      match applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
      | some (.arrow ps' retTy) =>
        if tyEqList ps ps' then some (.arrow ps retTy) else none
      | _ => none := by
  cases ft <;> simp [instOneFieldTy, hnm]
  simp [noSurfaceMeth] at hnm

theorem instOneFieldTyRel_of_noSurfaceMeth (tvars : Nat) (ΓK ΓR : List (List ColKey))
    (pArgs : List PolyArg) (ps : List Ty) {ft : Ty} (hnm : noSurfaceMeth ft = true) :
    instOneFieldTyRel tvars ΓK ΓR pArgs ps ft =
      match applyPolyArgsRel tvars ΓK ΓR pArgs ft with
      | some (.arrow ps' retTy) =>
        if tyEqList ps ps' then some (.arrow ps retTy) else none
      | _ => none := by
  cases ft <;> simp [instOneFieldTyRel, hnm]
  simp [noSurfaceMeth] at hnm

theorem instOneFieldTy_to_rel {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (h : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft = some ft') :
    instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft' := by
  by_cases hmeth : ∃ selfTy fnTy, ft = .meth selfTy fnTy
  · rcases hmeth with ⟨selfTy, fnTy, rfl⟩
    simp only [instOneFieldTy, instOneFieldTyRel] at h ⊢
    cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs fnTy with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      rw [applyPolyArgs_to_rel happ]
      exact h
  · have hnm : noSurfaceMeth ft = true := by
      cases hnm0 : noSurfaceMeth ft with
      | true => rfl
      | false =>
        cases ft <;> try exact False.elim (hmeth ⟨_, _, rfl⟩)
        all_goals (simp [instOneFieldTy, hnm0] at h)
    rw [instOneFieldTy_of_noSurfaceMeth _ _ _ _ _ _ hnm] at h
    rw [instOneFieldTyRel_of_noSurfaceMeth _ _ _ _ _ hnm]
    cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs ft with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      rw [applyPolyArgs_to_rel happ]
      exact h

theorem applyInstFieldTys_to_rel {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      applyInstFieldTys Δ tvars ΓK ΓR insts fts = some outFts →
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts
  | [], _, h => h
  | (k, ft) :: rest, _, h => by
    simp only [applyInstFieldTys, applyInstFieldTysRel] at h ⊢
    cases hr : applyInstFieldTys Δ tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      rw [applyInstFieldTys_to_rel hr]
      dsimp only at h ⊢
      cases hlk : lookupFieldInst insts k with
      | none => rw [hlk] at h; exact h
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h ⊢
        cases hi : instOneFieldTy Δ tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          rw [instOneFieldTy_to_rel hi]
          exact h

def ValidSelfSep (ΓK ΓR : List (List ColKey)) (recTy selfTy : Ty) : Prop :=
  SepSub ΓK ΓR recTy selfTy ∨
  ∃ muBody, SepSub ΓK ΓR (.mu muBody) selfTy ∧
    SepSub ΓK ΓR recTy (substTy0 (.mu muBody) muBody)

inductive OpenOverrideFields (ΓK ΓR : List (List ColKey)) (sObj : Schema) :
    List (PString × Ty) → Prop where
  | nil : OpenOverrideFields ΓK ΓR sObj []
  | cons_val {k uTy tDecl rest} :
      lookupColKey sObj.entries (.lit k) = some tDecl →
      noSurfaceMeth uTy = true →
      SepSub ΓK ΓR uTy tDecl →
      OpenOverrideFields ΓK ΓR sObj rest →
      OpenOverrideFields ΓK ΓR sObj ((k, uTy) :: rest)
  | cons_meth {k selfU fnTy tDecl rest} :
      lookupColKey sObj.entries (.lit k) = some tDecl →
      ValidSelfSep ΓK ΓR (.openRec sObj) selfU →
      SepSub ΓK ΓR fnTy tDecl →
      OpenOverrideFields ΓK ΓR sObj rest →
      OpenOverrideFields ΓK ΓR sObj ((k, .meth selfU fnTy) :: rest)

def replaceColEntries (target : ColKey) (vTy : Ty) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ek, et) :: rest =>
    if ek == target then (ek, vTy) :: replaceColEntries target vTy rest
    else (ek, et) :: replaceColEntries target vTy rest

def dropColEntries (target : ColKey) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ek, et) :: rest =>
    if ek == target then dropColEntries target rest
    else (ek, et) :: dropColEntries target rest

def renameColEntries (kOld kNew : ColKey) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ek, et) :: rest =>
    if ek == kOld then (kNew, et) :: renameColEntries kOld kNew rest
    else (ek, et) :: renameColEntries kOld kNew rest

def selectLookupCols (es : List (ColKey × Ty)) : List ColKey → Option (List (ColKey × Ty))
  | [] => some []
  | k :: ks =>
    match lookupColKey es k, selectLookupCols es ks with
    | some t, some rest => some ((k, t) :: rest)
    | _, _ => none

inductive CellTy where
  | refTy : Ty → CellTy
  | arrTy : Ty → CellTy
  deriving Repr, BEq, Inhabited

abbrev StoreTy := List CellTy

def StoreTyExt (ST ST' : StoreTy) : Prop :=
  ∀ (loc : Nat) (ct : CellTy), ST[loc]? = some ct → ST'[loc]? = some ct

theorem storeTyExt_refl (ST : StoreTy) : StoreTyExt ST ST :=
  fun _ _ h => h

theorem storeTyExt_trans {ST1 ST2 ST3 : StoreTy}
    (h1 : StoreTyExt ST1 ST2) (h2 : StoreTyExt ST2 ST3) : StoreTyExt ST1 ST3 :=
  fun loc ct h => h2 loc ct (h1 loc ct h)

theorem storeTyExt_append (ST extra : StoreTy) : StoreTyExt ST (ST ++ extra) := by
  intro loc ct h
  induction ST generalizing loc with
  | nil => simp at h
  | cons _ rest ih =>
    cases loc with
    | zero => exact h
    | succ j => exact ih j h

theorem storeTyExt_empty (ST : StoreTy) : StoreTyExt [] ST := by
  intro _ _ h
  simp at h

def WfRefineValIndex (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : ValIndex → Bool
  | .global defIdx false => (D[defIdx]?).isSome
  | .global _ true => false
  | .local idx => idx < valDepth
  | .param ad p =>
    match arrowArities[ad]? with
    | some m => p < m
    | none => false
  | .unres => allowUnres

mutual
def WfRefineTy (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r =>
    let ar' := ps.length :: arrowArities
    WfRefineTyList R D valDepth ar' allowUnres ps &&
    WfRefineTy R D valDepth ar' allowUnres r
  | .meth s fn =>
    WfRefineTy R D valDepth arrowArities allowUnres s &&
    WfRefineTy R D valDepth arrowArities allowUnres fn
  | .forall_ b | .forallKey _ b | .forallRow _ b =>
    WfRefineTy R D valDepth arrowArities allowUnres b
  | .ref b | .rawArray b =>
    WfRefineTy R D valDepth arrowArities false b
  | .mu b => WfRefineTy R D 0 [] false b
  | .tuple ts => WfRefineTyList R D valDepth arrowArities allowUnres ts
  | .record fs => WfRefineTyFields R D valDepth arrowArities allowUnres fs
  | .openRec s => WfRefineSchema R D valDepth arrowArities false s
  | .table s | .row s => WfRefineSchema R D valDepth arrowArities allowUnres s
  | .data _ args => WfRefineTyVars R D valDepth arrowArities allowUnres args
  | .refine rId args valArgs u =>
    (match R[rId]? with
     | none => false
     | some rd =>
       args.map Prod.fst == rd.variances &&
       valArgs.length == rd.valParamTys.length &&
       valArgs.all (WfRefineValIndex D valDepth arrowArities allowUnres) &&
       tyEq u (substRefineDeclValParams valArgs (substTyList (args.map Prod.snd) rd.baseTy))) &&
    WfRefineTyVars R D valDepth arrowArities allowUnres args &&
    WfRefineTy R D valDepth arrowArities allowUnres u
  | .union a b =>
    WfRefineTy R D valDepth arrowArities allowUnres a &&
    WfRefineTy R D valDepth arrowArities allowUnres b

def WfRefineRowTail (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => WfRefineTy R D valDepth arrowArities allowUnres t

def WfRefineSchema (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : Schema → Bool
  | .mk es tl _ =>
    WfRefineKeyFields R D valDepth arrowArities allowUnres es &&
    WfRefineRowTail R D valDepth arrowArities allowUnres tl

def WfRefineKeyFields (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) :
    List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    WfRefineTy R D valDepth arrowArities allowUnres t &&
    WfRefineKeyFields R D valDepth arrowArities allowUnres rest

def WfRefineTyList (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : List Ty → Bool
  | [] => true
  | t :: ts =>
    WfRefineTy R D valDepth arrowArities allowUnres t &&
    WfRefineTyList R D valDepth arrowArities allowUnres ts

def WfRefineTyFields (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) :
    List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest =>
    WfRefineTy R D valDepth arrowArities allowUnres t &&
    WfRefineTyFields R D valDepth arrowArities allowUnres rest

def WfRefineTyVars (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) :
    List (Variance × Ty) → Bool
  | [] => true
  | (v, t) :: rest =>
    WfRefineTy R D valDepth arrowArities (allowUnres && v != .inv) t &&
    WfRefineTyVars R D valDepth arrowArities allowUnres rest
end

def WfRefinePolyArgs (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) :
    List PolyArg → Bool
  | [] => true
  | .ty t :: rest =>
    WfRefineTy R D valDepth arrowArities allowUnres t &&
    WfRefinePolyArgs R D valDepth arrowArities allowUnres rest
  | .key _ :: rest => WfRefinePolyArgs R D valDepth arrowArities allowUnres rest
  | .row s :: rest =>
    WfRefineSchema R D valDepth arrowArities allowUnres s &&
    WfRefinePolyArgs R D valDepth arrowArities allowUnres rest

def WfRefineFieldInsts (R : Refines) (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) :
    List FieldPolyInst → Bool
  | [] => true
  | (_, pas, ps) :: rest =>
    WfRefinePolyArgs R D valDepth arrowArities allowUnres pas &&
    WfRefineTyList R D valDepth arrowArities allowUnres ps &&
    WfRefineFieldInsts R D valDepth arrowArities allowUnres rest

def WfRefineSig (R : Refines) (D : Defs) (valDepth : Nat) : List RecSig → Bool
  | [] => true
  | (_, ps, rt) :: rest =>
    WfRefineTyList R D valDepth [ps.length] true ps &&
    WfRefineTy R D valDepth [ps.length] true rt &&
    WfRefineSig R D valDepth rest

def checkWfRefinesFull (Δ : Adts) (R : Refines) (D : Defs) : Bool :=
  checkWfRefines Δ R &&
  (R.all (fun rd =>
    WfRefineTyList R D 0 [rd.valParamTys.length] false rd.valParamTys &&
    WfRefineTy R D 0 [rd.valParamTys.length] false rd.baseTy) &&
   Δ.all (fun adt => adt.variants.all (fun vd => vd.fields.all (fun (_, ft) => WfRefineTy R D 0 [] false ft))))

def peelSubOnly : Expr → Expr
  | .sub e _ => peelSubOnly e
  | e => e

def peelValArgExpr : Expr → Expr
  | .sub e _ => peelValArgExpr e
  | .tyApp e _ => peelValArgExpr e
  | .keyApp e _ => peelValArgExpr e
  | .rowApp e _ => peelValArgExpr e
  | e => e

def extractArgValIdx (e : Expr) : Option ValIndex :=
  match peelValArgExpr e with
  | .bvar idx => some (.local idx)
  | .gvar defIdx => some (.global defIdx false)
  | _ => none

def extractPredFnGvar : Expr → Option (Nat × List Ty)
  | .sub e _ => extractPredFnGvar e
  | .gvar idx => some (idx, [])
  | .tyApp e argTy =>
    match extractPredFnGvar e with
    | some (idx, acc) => some (idx, acc ++ [argTy])
    | none => none
  | _ => none

def matchCastValArg : ValIndex → Expr → Bool
  | .local idx, e => extractArgValIdx e == some (.local (idx + 1))
  | .global defIdx false, e => extractArgValIdx e == some (.global defIdx false)
  | _, _ => false

def matchCastValArgs : List ValIndex → List Expr → Bool
  | [], [lastArg] =>
    match peelSubOnly lastArg with
    | .bvar 0 => true
    | _ => false
  | va :: vas, arg :: args =>
    matchCastValArg va arg && matchCastValArgs vas args
  | _, _ => false

def checkRefineCastCond (rd : RefineDecl) (tyArgs : List Ty) (valArgs : List ValIndex) (cond : Expr) : Bool :=
  match rd.predDefIdx with
  | none =>
    match cond with
    | .lit (.bool true) => true
    | _ => false
  | some predIdx =>
    match peelSubOnly cond with
    | .app fn callArgs =>
      match extractPredFnGvar fn with
      | some (fnIdx, fnTyArgs) =>
        fnIdx == predIdx && tyEqList fnTyArgs (tyArgs.map (shiftValTy 1)) && matchCastValArgs valArgs callArgs
      | none => false
    | _ => false

mutual
def checkInputAllocsWith (allowVerified : Bool) (Δ : Adts) : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ => true
  | .lam _ body => checkInputAllocsWith allowVerified Δ body
  | .recLam _ bodies _ _ => checkInputAllocsListWith allowVerified Δ bodies
  | .letrec _ bodies body =>
    checkInputAllocsListWith allowVerified Δ bodies && checkInputAllocsWith allowVerified Δ body
  | .methVal _ body => checkInputAllocsWith allowVerified Δ body
  | .tyLam body => checkInputAllocsWith allowVerified Δ body
  | .tyApp e _ => checkInputAllocsWith allowVerified Δ e
  | .keyLam _ body => checkInputAllocsWith allowVerified Δ body
  | .keyApp e _ => checkInputAllocsWith allowVerified Δ e
  | .rowLam _ body => checkInputAllocsWith allowVerified Δ body
  | .rowApp e _ => checkInputAllocsWith allowVerified Δ e
  | .fold _ e => checkInputAllocsWith allowVerified Δ e
  | .unfold e => checkInputAllocsWith allowVerified Δ e
  | .tuple (some _) _ => false
  | .tuple none es => checkInputAllocsListWith allowVerified Δ es
  | .tupleGet e _ => checkInputAllocsWith allowVerified Δ e
  | .record (some _) _ => false
  | .record none fs => checkInputAllocsFieldsWith allowVerified Δ fs
  | .recExtend base updates =>
    checkInputAllocsWith allowVerified Δ base && checkInputAllocsFieldsWith allowVerified Δ updates
  | .instFields e _ => checkInputAllocsWith allowVerified Δ e
  | .getField e _ => checkInputAllocsWith allowVerified Δ e
  | .getFieldDirect e _ => checkInputAllocsWith allowVerified Δ e
  | .rowLit (some _) _ => false
  | .rowLit none fs => checkInputAllocsFieldsWith allowVerified Δ fs
  | .rowLit1 col val =>
    checkInputAllocsWith allowVerified Δ col && checkInputAllocsWith allowVerified Δ val
  | .rowGet row col =>
    checkInputAllocsWith allowVerified Δ row && checkInputAllocsWith allowVerified Δ col
  | .rowHas row col =>
    checkInputAllocsWith allowVerified Δ row && checkInputAllocsWith allowVerified Δ col
  | .rowColCount row => checkInputAllocsWith allowVerified Δ row
  | .rowColNameN row idx =>
    checkInputAllocsWith allowVerified Δ row && checkInputAllocsWith allowVerified Δ idx
  | .tableLit (some _) _ _ _ => false
  | .tableLit none _ _ rows => checkInputAllocsRowsWith allowVerified Δ rows
  | .tableEmpty1 col _ => checkInputAllocsWith allowVerified Δ col
  | .tableEmptyFromRow row => checkInputAllocsWith allowVerified Δ row
  | .tableLen tbl => checkInputAllocsWith allowVerified Δ tbl
  | .tableColCount tbl => checkInputAllocsWith allowVerified Δ tbl
  | .tableColNameN tbl idx =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsWith allowVerified Δ idx
  | .tableRowN tbl idx =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsWith allowVerified Δ idx
  | .tableCell tbl rowIdx col =>
    checkInputAllocsWith allowVerified Δ tbl &&
    checkInputAllocsWith allowVerified Δ rowIdx &&
    checkInputAllocsWith allowVerified Δ col
  | .tableCellIndex tbl rowIdx colIdx =>
    checkInputAllocsWith allowVerified Δ tbl &&
    checkInputAllocsWith allowVerified Δ rowIdx &&
    checkInputAllocsWith allowVerified Δ colIdx
  | .tableRow tbl args =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsListWith allowVerified Δ args
  | .tableEmpty tbl => checkInputAllocsWith allowVerified Δ tbl
  | .tableAddRow tbl row =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsWith allowVerified Δ row
  | .tableStack t1 t2 =>
    checkInputAllocsWith allowVerified Δ t1 && checkInputAllocsWith allowVerified Δ t2
  | .tableHConcat t1 t2 =>
    checkInputAllocsWith allowVerified Δ t1 && checkInputAllocsWith allowVerified Δ t2
  | .tableReplaceCol tbl col valsTbl =>
    checkInputAllocsWith allowVerified Δ tbl &&
    checkInputAllocsWith allowVerified Δ col &&
    checkInputAllocsWith allowVerified Δ valsTbl
  | .tableDrop tbl col =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsWith allowVerified Δ col
  | .tableRename tbl oldCol newCol =>
    checkInputAllocsWith allowVerified Δ tbl &&
    checkInputAllocsWith allowVerified Δ oldCol &&
    checkInputAllocsWith allowVerified Δ newCol
  | .tableSelect tbl colsExprs =>
    checkInputAllocsWith allowVerified Δ tbl && checkInputAllocsListWith allowVerified Δ colsExprs
  | .refVal _ => false
  | .allocRef _ init => checkInputAllocsWith allowVerified Δ init
  | .allocUninit _ => true
  | .deref e => checkInputAllocsWith allowVerified Δ e
  | .setRef r v =>
    checkInputAllocsWith allowVerified Δ r && checkInputAllocsWith allowVerified Δ v
  | .arrVal _ => false
  | .rawArrayLit _ elems => checkInputAllocsListWith allowVerified Δ elems
  | .rawArrayOf _ init count =>
    checkInputAllocsWith allowVerified Δ init && checkInputAllocsWith allowVerified Δ count
  | .rawArrayGet arr idx =>
    checkInputAllocsWith allowVerified Δ arr && checkInputAllocsWith allowVerified Δ idx
  | .rawArraySet arr idx val =>
    checkInputAllocsWith allowVerified Δ arr &&
    checkInputAllocsWith allowVerified Δ idx &&
    checkInputAllocsWith allowVerified Δ val
  | .rawArrayLen arr => checkInputAllocsWith allowVerified Δ arr
  | .adtCtor adtId varIdx _ (some id) args =>
    id == 0 && args.isEmpty &&
    (((Δ[adtId]?.bind (fun d => d.variants[varIdx]?)).map (·.isSingleton)) == some true)
  | .adtCtor _ _ _ none args => checkInputAllocsListWith allowVerified Δ args
  | .cases_ _ _ _ scrut branches elseBr =>
    checkInputAllocsWith allowVerified Δ scrut &&
    checkInputAllocsBranchesWith allowVerified Δ branches &&
    checkInputAllocsOptWith allowVerified Δ elseBr
  | .isAdt _ e => checkInputAllocsWith allowVerified Δ e
  | .isVariant _ _ e => checkInputAllocsWith allowVerified Δ e
  | .asTag _ s e =>
    checkInputAllocsWith allowVerified Δ s && checkInputAllocsWith allowVerified Δ e
  | .app fn args =>
    checkInputAllocsWith allowVerified Δ fn && checkInputAllocsListWith allowVerified Δ args
  | .primApp _ args => checkInputAllocsListWith allowVerified Δ args
  | .eqStep _ _ _ args => checkInputAllocsListWith allowVerified Δ args
  | .let_ _ val body =>
    checkInputAllocsWith allowVerified Δ val && checkInputAllocsWith allowVerified Δ body
  | .if_ c t e =>
    checkInputAllocsWith allowVerified Δ c &&
    checkInputAllocsWith allowVerified Δ t &&
    checkInputAllocsWith allowVerified Δ e
  | .seq e1 e2 =>
    checkInputAllocsWith allowVerified Δ e1 && checkInputAllocsWith allowVerified Δ e2
  | .sub e _ => checkInputAllocsWith allowVerified Δ e
  | .tryCatch b h =>
    checkInputAllocsWith allowVerified Δ b && checkInputAllocsWith allowVerified Δ h
  | .raise e => checkInputAllocsWith allowVerified Δ e
  | .unverifiedCast _ _ val cond =>
    checkInputAllocsWith allowVerified Δ val && checkInputAllocsWith allowVerified Δ cond
  | .verifiedCast _ _ val cond =>
    allowVerified &&
    checkInputAllocsWith allowVerified Δ val &&
    checkInputAllocsWith allowVerified Δ cond

def checkInputAllocsListWith (allowVerified : Bool) (Δ : Adts) : List Expr → Bool
  | [] => true
  | e :: es => checkInputAllocsWith allowVerified Δ e && checkInputAllocsListWith allowVerified Δ es

def checkInputAllocsFieldsWith (allowVerified : Bool) (Δ : Adts) : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => checkInputAllocsWith allowVerified Δ e && checkInputAllocsFieldsWith allowVerified Δ fs

def checkInputAllocsRowsWith (allowVerified : Bool) (Δ : Adts) : List (List Expr) → Bool
  | [] => true
  | r :: rs => checkInputAllocsListWith allowVerified Δ r && checkInputAllocsRowsWith allowVerified Δ rs

def checkInputAllocsBranchesWith (allowVerified : Bool) (Δ : Adts) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => checkInputAllocsWith allowVerified Δ b && checkInputAllocsBranchesWith allowVerified Δ bs

def checkInputAllocsOptWith (allowVerified : Bool) (Δ : Adts) : Option Expr → Bool
  | none => true
  | some e => checkInputAllocsWith allowVerified Δ e
end

abbrev checkInputAllocs := checkInputAllocsWith false
abbrev checkInputAllocsList := checkInputAllocsListWith false
abbrev checkInputAllocsFields := checkInputAllocsFieldsWith false
abbrev checkInputAllocsRows := checkInputAllocsRowsWith false
abbrev checkInputAllocsBranches := checkInputAllocsBranchesWith false
abbrev checkInputAllocsOpt := checkInputAllocsOptWith false

mutual
inductive HasType (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → Expr → Ty → Prop where
  | t_bvar {tvars ΓK ΓR Γ i t} :
      Γ[i]? = some t →
      HasType Δ R D ST tvars ΓK ΓR Γ (.bvar i) t
  | t_gvar {tvars ΓK ΓR Γ i d} :
      D[i]? = some d →
      freeFrom 0 0 0 d.ty = true →
      SepTy [] [] d.ty = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.gvar i) d.ty
  | t_lit_num {tvars ΓK ΓR Γ nv} :
      HasType Δ R D ST tvars ΓK ΓR Γ (.lit (.num nv)) .num
  | t_lit_str {tvars ΓK ΓR Γ s} :
      HasType Δ R D ST tvars ΓK ΓR Γ (.lit (.str s)) (.singStr (.lit s))
  | t_lit_bool {tvars ΓK ΓR Γ b} :
      HasType Δ R D ST tvars ΓK ΓR Γ (.lit (.bool b)) .bool
  | t_lit_nothing {tvars ΓK ΓR Γ} :
      HasType Δ R D ST tvars ΓK ΓR Γ (.lit .nothing) .nothing
  | t_lam {tvars ΓK ΓR Γ paramTys body retTy} :
      SepTyList ΓK ΓR paramTys = true →
      freeFromList tvars ΓK.length ΓR.length paramTys = true →
      HasType Δ R D ST tvars ΓK ΓR (paramTys ++ Γ) body retTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.lam paramTys body) (.arrow paramTys retTy)
  | t_recLam {tvars ΓK ΓR Γ sig bodies idx pArgs pbs ps rt resTy} :
      sig.length = bodies.length →
      sig[idx]? = some (pbs, ps, rt) →
      SepTyList ΓK ΓR (sigRecTys sig) = true →
      freeFromList tvars ΓK.length ΓR.length (sigRecTys sig) = true →
      SepTy ΓK ΓR resTy = true →
      freeFrom tvars ΓK.length ΓR.length resTy = true →
      applyPolyArgsRel tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) = some resTy →
      HasTypeBodies Δ R D ST tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies →
      HasType Δ R D ST tvars ΓK ΓR Γ (.recLam sig bodies idx pArgs) resTy
  | t_letrec {tvars ΓK ΓR Γ sig bodies body T} :
      sig.length = bodies.length →
      SepTyList ΓK ΓR (sigRecTys sig) = true →
      freeFromList tvars ΓK.length ΓR.length (sigRecTys sig) = true →
      HasTypeBodies Δ R D ST tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies →
      HasType Δ R D ST tvars ΓK ΓR (sigRecTys sig ++ Γ) body T →
      HasType Δ R D ST tvars ΓK ΓR Γ (.letrec sig bodies body) T
  | t_methVal {tvars ΓK ΓR Γ selfTy fnBody fnTy} :
      SepTy ΓK ΓR selfTy = true →
      validMethSelfTy selfTy = true →
      freeFrom tvars ΓK.length ΓR.length selfTy = true →
      isCallableMethFnTy fnTy = true →
      HasType Δ R D ST tvars ΓK ΓR (selfTy :: Γ) fnBody fnTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.methVal selfTy fnBody) (.meth selfTy fnTy)
  | t_tyLam {tvars ΓK ΓR Γ body bodyTy} :
      isPolySafe body = true →
      HasType Δ R D ST (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) body bodyTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tyLam body) (.forall_ bodyTy)
  | t_tyApp {tvars ΓK ΓR Γ e bodyTy argTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.forall_ bodyTy) →
      SepTy ΓK ΓR argTy = true →
      freeFrom tvars ΓK.length ΓR.length argTy = true →
      noSurfaceMeth argTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tyApp e argTy) (substTy0 argTy bodyTy)
  | t_keyLam {tvars ΓK ΓR Γ avoid body bodyTy} :
      isPolySafe body = true →
      WfColKeyList ΓK.length avoid = true →
      HasType Δ R D ST tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0)) body bodyTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.keyLam avoid body) (.forallKey avoid bodyTy)
  | t_keyApp {tvars ΓK ΓR Γ e avoid bodyTy k} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.forallKey avoid bodyTy) →
      WfColKey ΓK.length k = true →
      avoid.all (KeyApart ΓK k) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.keyApp e k) (substKey0 k bodyTy)
  | t_rowLam {tvars ΓK ΓR Γ avoid body bodyTy} :
      isPolySafe body = true →
      WfColKeyList ΓK.length avoid = true →
      HasType Δ R D ST tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) body bodyTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowLam avoid body) (.forallRow avoid bodyTy)
  | t_rowApp {tvars ΓK ΓR Γ e avoid bodyTy sch} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.forallRow avoid bodyTy) →
      SepSchema ΓK ΓR sch = true →
      freeFromSchema tvars ΓK.length ΓR.length sch = true →
      sch.ordered = false →
      avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowApp e sch) (substRow0 sch bodyTy)
  | t_fold {tvars ΓK ΓR Γ body e} :
      SepTy ΓK ΓR (.mu body) = true →
      freeFrom tvars ΓK.length ΓR.length (.mu body) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ e (substTy0 (.mu body) body) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.fold (.mu body) e) (.mu body)
  | t_unfold {tvars ΓK ΓR Γ body e} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.mu body) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.unfold e) (substTy0 (.mu body) body)
  | t_tuple {tvars ΓK ΓR Γ alloc es ts} :
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ es ts →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tuple alloc es) (.tuple ts)
  | t_tupleGet {tvars ΓK ΓR Γ e idx ts t} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.tuple ts) →
      ts[idx]? = some t →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tupleGet e idx) t
  | t_record {tvars ΓK ΓR Γ alloc fs fts} :
      distinctStrings (fs.map Prod.fst) = true →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ fs fts →
      HasType Δ R D ST tvars ΓK ΓR Γ (.record alloc fs) (.record fts)
  | t_record_val {tvars ΓK ΓR Γ id vfs vfsActive fts} :
      isValFields vfs = true →
      noWrapperBVarFields vfs = true →
      distinctStrings (vfs.map Prod.fst) = true →
      distinctStrings (fts.map Prod.fst) = true →
      pickRecordFields vfs (fts.map Prod.fst) = some vfsActive →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ (filterTypedRecordVals vfs)
        (List.replicate (filterTypedRecordVals vfs).length .top) →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ vfsActive fts →
      HasType Δ R D ST tvars ΓK ΓR Γ (.record (some id) vfs) (.record fts)
  | t_getField {tvars ΓK ΓR Γ e k fts t} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.record fts) →
      lookupField fts k = some t →
      noSurfaceMeth t = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.getField e k) t
  | t_getFieldDirect {tvars ΓK ΓR Γ e k fts t} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.record fts) →
      lookupField fts k = some t →
      nonMethFieldTy t = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.getFieldDirect e k) t
  | t_getField_meth {tvars ΓK ΓR Γ e k fts selfTy fnTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.record fts) →
      lookupField fts k = some (.meth selfTy fnTy) →
      ValidSelfSep ΓK ΓR (.record fts) selfTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.getField e k) fnTy
  | t_getField_open {tvars ΓK ΓR Γ e k s t} :
      SepSchema ΓK ΓR s = true →
      HasType Δ R D ST tvars ΓK ΓR Γ e (.openRec s) →
      lookupColKey s.entries (.lit k) = some t →
      noSurfaceMeth t = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.getField e k) t
  | t_recExtend_rec {tvars ΓK ΓR Γ base updates baseFs updTys} :
      distinctStrings (updates.map Prod.fst) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ base (.record baseFs) →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ updates updTys →
      HasType Δ R D ST tvars ΓK ΓR Γ (.recExtend base updates) (.record (recExtendFields baseFs updTys))
  | t_recExtend_open {tvars ΓK ΓR Γ base updates s updTys} :
      distinctStrings (updates.map Prod.fst) = true →
      SepSchema ΓK ΓR s = true →
      OpenOverrideFields ΓK ΓR (s.withOrdered false) updTys →
      HasType Δ R D ST tvars ΓK ΓR Γ base (.openRec s) →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ updates updTys →
      HasType Δ R D ST tvars ΓK ΓR Γ (.recExtend base updates) (.openRec (s.withOrdered false))
  | t_instFields {tvars ΓK ΓR Γ e insts fts outFts} :
      distinctStrings (fts.map Prod.fst) = true →
      distinctStrings (insts.map Prod.fst) = true →
      checkInstTargetsInRecord fts insts = true →
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      HasType Δ R D ST tvars ΓK ΓR Γ e (.record fts) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.instFields e insts) (.record outFts)
  | t_rowLit {tvars ΓK ΓR Γ alloc fs fts} :
      distinctStrings (fs.map Prod.fst) = true →
      noSurfaceMethFields fts = true →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ fs fts →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowLit alloc fs)
        (.row (.mk (fts.map (fun (k, t) => (.lit k, t))) .closed false))
  | t_rowLit1_static {tvars ΓK ΓR Γ col val k valTy} :
      noSurfaceMeth valTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ val valTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowLit1 col val) (.row (.mk [(k, valTy)] .closed false))
  | t_rowLit1_slush {tvars ΓK ΓR Γ col val valTy} :
      noSurfaceMeth valTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ val valTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowLit1 col val) (.row (.mk [] (.slush valTy) false))
  | t_rowGet_static {tvars ΓK ΓR Γ row col s k t} :
      SepSchema ΓK ΓR s = true →
      lookupColKey s.entries k = some t →
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row s) →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowGet row col) t
  | t_rowGet_slush {tvars ΓK ΓR Γ row col u} :
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowGet row col) u
  | t_rowGet_slush_apart {tvars ΓK ΓR Γ row col es u ord k} :
      KeyApartFromSchema ΓK ΓR k (.mk es .closed false) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row (.mk es (.slush u) ord)) →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowGet row col) u
  | t_rowHas {tvars ΓK ΓR Γ row col s} :
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row s) →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowHas row col) .bool
  | t_rowColCount {tvars ΓK ΓR Γ row s} :
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowColCount row) .num
  | t_rowColNameN {tvars ΓK ΓR Γ row idx s} :
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row s) →
      HasType Δ R D ST tvars ΓK ΓR Γ idx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rowColNameN row idx) .str
  | t_tableLit {tvars ΓK ΓR Γ alloc cols hintTys rows colTys} :
      distinctStrings cols = true →
      cols.length = colTys.length →
      SepTyList ΓK ΓR colTys = true →
      freeFromList tvars ΓK.length ΓR.length colTys = true →
      noSurfaceMethList colTys = true →
      HasTypeRows Δ R D ST tvars ΓK ΓR Γ rows colTys →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableLit alloc cols hintTys rows)
        (.table (.mk ((cols.zip colTys).map (fun (c, t) => (.lit c, t))) .closed true))
  | t_tableEmpty1_static {tvars ΓK ΓR Γ col k valTy} :
      SepTy ΓK ΓR valTy = true →
      freeFrom tvars ΓK.length ΓR.length valTy = true →
      noSurfaceMeth valTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableEmpty1 col valTy) (.table (.mk [(k, valTy)] .closed true))
  | t_tableEmpty1_slush {tvars ΓK ΓR Γ col valTy} :
      SepTy ΓK ΓR valTy = true →
      freeFrom tvars ΓK.length ΓR.length valTy = true →
      noSurfaceMeth valTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableEmpty1 col valTy) (.table (.mk [] (.slush valTy) false))
  | t_tableEmptyFromRow {tvars ΓK ΓR Γ row s} :
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableEmptyFromRow row) (.table (s.withOrdered false))
  | t_tableLen {tvars ΓK ΓR Γ tbl s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableLen tbl) .num
  | t_tableColCount {tvars ΓK ΓR Γ tbl s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableColCount tbl) .num
  | t_tableColNameN {tvars ΓK ΓR Γ tbl idx s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ idx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableColNameN tbl idx) .str
  | t_tableRowN {tvars ΓK ΓR Γ tbl idx s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ idx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableRowN tbl idx) (.row (s.withOrdered false))
  | t_tableCell_static {tvars ΓK ΓR Γ tbl rowIdx col s k t} :
      SepSchema ΓK ΓR s = true →
      lookupColKey s.entries k = some t →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ rowIdx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableCell tbl rowIdx col) t
  | t_tableCell_slush {tvars ΓK ΓR Γ tbl rowIdx col u} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ rowIdx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableCell tbl rowIdx col) u
  | t_tableCell_slush_apart {tvars ΓK ΓR Γ tbl rowIdx col es u ord k} :
      KeyApartFromSchema ΓK ΓR k (.mk es .closed false) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk es (.slush u) ord)) →
      HasType Δ R D ST tvars ΓK ΓR Γ rowIdx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableCell tbl rowIdx col) u
  | t_tableCellIndex {tvars ΓK ΓR Γ tbl rowIdx colIdx u} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ rowIdx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ colIdx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableCellIndex tbl rowIdx colIdx) u
  | t_tableRow {tvars ΓK ΓR Γ tbl args es} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk es .closed true)) →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ args (es.map Prod.snd) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableRow tbl args) (.row (.mk es .closed false))
  | t_tableEmpty {tvars ΓK ΓR Γ tbl s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableEmpty tbl) (.table s)
  | t_tableAddRow {tvars ΓK ΓR Γ tbl row s} :
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ row (.row (s.withOrdered false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableAddRow tbl row) (.table s)
  | t_tableStack {tvars ΓK ΓR Γ e1 e2 s} :
      HasType Δ R D ST tvars ΓK ΓR Γ e1 (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableStack e1 e2) (.table s)
  | t_tableHConcat_static {tvars ΓK ΓR Γ e1 e2 s1 es2 ord2} :
      SepSchema ΓK ΓR s1 = true →
      SepSchema ΓK ΓR (.mk es2 .closed ord2) = true →
      es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ e1 (.table s1) →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 (.table (.mk es2 .closed ord2)) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableHConcat e1 e2)
        (.table (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)))
  | t_tableHConcat_slush {tvars ΓK ΓR Γ e1 e2 es1 u} :
      SepSchema ΓK ΓR (.mk es1 (.slush u) false) = true →
      HasType Δ R D ST tvars ΓK ΓR Γ e1 (.table (.mk es1 (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableHConcat e1 e2) (.table (.mk es1 (.slush u) false))
  | t_tableReplaceCol_static {tvars ΓK ΓR Γ tbl col valsTbl s k kv vTy ordv} :
      SepSchema ΓK ΓR s = true →
      (lookupColKey s.entries k).isSome = true →
      noSurfaceMeth vTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ valsTbl (.table (.mk [(kv, vTy)] .closed ordv)) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableReplaceCol tbl col valsTbl)
        (.table (.mk (replaceColEntries k vTy s.entries) s.tail s.ordered))
  | t_tableReplaceCol_slush {tvars ΓK ΓR Γ tbl col valsTbl u} :
      SepTy ΓK ΓR u = true →
      noSurfaceMeth u = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ valsTbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableReplaceCol tbl col valsTbl) (.table (.mk [] (.slush u) false))
  | t_tableDrop_static {tvars ΓK ΓR Γ tbl col s k} :
      SepSchema ΓK ΓR s = true →
      (lookupColKey s.entries k).isSome = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ col (.singStr k) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableDrop tbl col)
        (.table (.mk (dropColEntries k s.entries) s.tail s.ordered))
  | t_tableDrop_slush {tvars ΓK ΓR Γ tbl col u} :
      SepTy ΓK ΓR u = true →
      noSurfaceMeth u = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ col .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableDrop tbl col) (.table (.mk [] (.slush u) false))
  | t_tableRename_static {tvars ΓK ΓR Γ tbl oldCol newCol s kOld kNew} :
      SepSchema ΓK ΓR s = true →
      (lookupColKey s.entries kOld).isSome = true →
      KeyApartFromSchema ΓK ΓR kNew s = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasType Δ R D ST tvars ΓK ΓR Γ oldCol (.singStr kOld) →
      HasType Δ R D ST tvars ΓK ΓR Γ newCol (.singStr kNew) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableRename tbl oldCol newCol)
        (.table (.mk (renameColEntries kOld kNew s.entries) s.tail s.ordered))
  | t_tableRename_slush {tvars ΓK ΓR Γ tbl oldCol newCol u} :
      SepTy ΓK ΓR u = true →
      noSurfaceMeth u = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasType Δ R D ST tvars ΓK ΓR Γ oldCol .str →
      HasType Δ R D ST tvars ΓK ΓR Γ newCol .str →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableRename tbl oldCol newCol) (.table (.mk [] (.slush u) false))
  | t_tableSelect_static {tvars ΓK ΓR Γ tbl colsExprs s ks outEs} :
      SepSchema ΓK ΓR s = true →
      colsExprs ≠ [] →
      pairwiseKeyApart ΓK ks = true →
      selectLookupCols s.entries ks = some outEs →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table s) →
      HasTypeSelectCols Δ R D ST tvars ΓK ΓR Γ colsExprs ks →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableSelect tbl colsExprs) (.table (.mk outEs .closed true))
  | t_tableSelect_slush {tvars ΓK ΓR Γ tbl colsExprs u} :
      colsExprs ≠ [] →
      SepTy ΓK ΓR u = true →
      noSurfaceMeth u = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tbl (.table (.mk [] (.slush u) false)) →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ colsExprs (List.replicate colsExprs.length .str) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tableSelect tbl colsExprs) (.table (.mk [] (.slush u) false))
  | t_refVal {tvars ΓK ΓR Γ loc t} :
      ST[loc]? = some (.refTy t) →
      SepTy [] [] t = true →
      freeFrom 0 0 0 t = true →
      noSurfaceMeth t = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.refVal loc) (.ref t)
  | t_allocRef {tvars ΓK ΓR Γ ty init} :
      SepTy ΓK ΓR ty = true →
      freeFrom tvars ΓK.length ΓR.length ty = true →
      noSurfaceMeth ty = true →
      HasType Δ R D ST tvars ΓK ΓR Γ init ty →
      HasType Δ R D ST tvars ΓK ΓR Γ (.allocRef ty init) (.ref ty)
  | t_allocUninit {tvars ΓK ΓR Γ ty} :
      SepTy ΓK ΓR ty = true →
      freeFrom tvars ΓK.length ΓR.length ty = true →
      noSurfaceMeth ty = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.allocUninit ty) (.ref ty)
  | t_deref {tvars ΓK ΓR Γ e ty} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.ref ty) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.deref e) ty
  | t_setRef {tvars ΓK ΓR Γ r v ty} :
      HasType Δ R D ST tvars ΓK ΓR Γ r (.ref ty) →
      HasType Δ R D ST tvars ΓK ΓR Γ v ty →
      HasType Δ R D ST tvars ΓK ΓR Γ (.setRef r v) .nothing
  | t_arrVal {tvars ΓK ΓR Γ loc t} :
      ST[loc]? = some (.arrTy t) →
      SepTy [] [] t = true →
      freeFrom 0 0 0 t = true →
      noSurfaceMeth t = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.arrVal loc) (.rawArray t)
  | t_rawArrayLit {tvars ΓK ΓR Γ elemTy elems} :
      SepTy ΓK ΓR elemTy = true →
      freeFrom tvars ΓK.length ΓR.length elemTy = true →
      noSurfaceMeth elemTy = true →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rawArrayLit elemTy elems) (.rawArray elemTy)
  | t_rawArrayOf {tvars ΓK ΓR Γ elemTy init count} :
      SepTy ΓK ΓR elemTy = true →
      freeFrom tvars ΓK.length ΓR.length elemTy = true →
      noSurfaceMeth elemTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ init elemTy →
      HasType Δ R D ST tvars ΓK ΓR Γ count .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rawArrayOf elemTy init count) (.rawArray elemTy)
  | t_rawArrayGet {tvars ΓK ΓR Γ arr idx elemTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ arr (.rawArray elemTy) →
      HasType Δ R D ST tvars ΓK ΓR Γ idx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rawArrayGet arr idx) elemTy
  | t_rawArraySet {tvars ΓK ΓR Γ arr idx val elemTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ arr (.rawArray elemTy) →
      HasType Δ R D ST tvars ΓK ΓR Γ idx .num →
      HasType Δ R D ST tvars ΓK ΓR Γ val elemTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rawArraySet arr idx val) (.rawArray elemTy)
  | t_rawArrayLen {tvars ΓK ΓR Γ arr elemTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ arr (.rawArray elemTy) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.rawArrayLen arr) .num
  | t_adtCtor {tvars ΓK ΓR Γ adtId varIdx tyArgs alloc args adt vdecl} :
      Δ[adtId]? = some adt →
      adt.variants[varIdx]? = some vdecl →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ args (instantiateVariantFields vdecl tyArgs) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.adtCtor adtId varIdx tyArgs alloc args)
        (.data adtId (adt.variances.zip tyArgs))
  | t_cases_exhaustive {tvars ΓK ΓR Γ adtId tyArgs retTy scrut branches adt} :
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      SepTy ΓK ΓR retTy = true →
      freeFrom tvars ΓK.length ΓR.length retTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ R D ST tvars ΓK ΓR Γ adt tyArgs retTy branches →
      branchesCoverAll adt.variants.length branches = true →
      HasType Δ R D ST tvars ΓK ΓR Γ (.cases_ adtId tyArgs retTy scrut branches none) retTy
  | t_cases_else {tvars ΓK ΓR Γ adtId tyArgs retTy scrut branches elseE adt} :
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      SepTy ΓK ΓR retTy = true →
      freeFrom tvars ΓK.length ΓR.length retTy = true →
      HasType Δ R D ST tvars ΓK ΓR Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ R D ST tvars ΓK ΓR Γ adt tyArgs retTy branches →
      HasType Δ R D ST tvars ΓK ΓR Γ elseE retTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.cases_ adtId tyArgs retTy scrut branches (some elseE)) retTy
  | t_isAdt {tvars ΓK ΓR Γ adtId e} :
      adtId < Δ.length →
      HasType Δ R D ST tvars ΓK ΓR Γ e .top →
      HasType Δ R D ST tvars ΓK ΓR Γ (.isAdt adtId e) .bool
  | t_isVariant {tvars ΓK ΓR Γ adtId varIdx e adt} :
      Δ[adtId]? = some adt →
      varIdx < adt.variants.length →
      HasType Δ R D ST tvars ΓK ΓR Γ e .top →
      HasType Δ R D ST tvars ΓK ΓR Γ (.isVariant adtId varIdx e) .bool
  | t_asTag {tvars ΓK ΓR Γ tag scrut elseE} :
      validGroundTag Δ tag = true →
      HasType Δ R D ST tvars ΓK ΓR Γ scrut .top →
      HasType Δ R D ST tvars ΓK ΓR Γ elseE tag.toTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.asTag tag scrut elseE) tag.toTy
  | t_app {tvars ΓK ΓR Γ fn args paramTys retTy} :
      HasType Δ R D ST tvars ΓK ΓR Γ fn (.arrow paramTys retTy) →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ args paramTys →
      HasType Δ R D ST tvars ΓK ΓR Γ (.app fn args) retTy
  | t_primApp {tvars ΓK ΓR Γ p args paramTys retTy} :
      isStructEqPrim p = false →
      δ_ty p = (paramTys, retTy) →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ args paramTys →
      HasType Δ R D ST tvars ΓK ΓR Γ (.primApp p args) retTy
  | t_structEq2 {tvars ΓK ΓR Γ p isNow e1 e2 t1 t2} :
      isStructEq2Prim p = some isNow →
      (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) = true →
      noSurfaceMeth t1 = true →
      noSurfaceMeth t2 = true →
      HasType Δ R D ST tvars ΓK ΓR Γ e1 t1 →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 t2 →
      HasType Δ R D ST tvars ΓK ΓR Γ (.primApp p [e1, e2]) .bool
  | t_structWithin3 {tvars ΓK ΓR Γ p isNow tol e1 e2 t1 t2} :
      isStructWithin3Prim p = some isNow →
      (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) = true →
      noSurfaceMeth t1 = true →
      noSurfaceMeth t2 = true →
      HasType Δ R D ST tvars ΓK ΓR Γ tol .num →
      HasType Δ R D ST tvars ΓK ΓR Γ e1 t1 →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 t2 →
      HasType Δ R D ST tvars ΓK ΓR Γ (.primApp p [tol, e1, e2]) .bool
  | t_eqStep {tvars ΓK ΓR Γ sId rId mId args} :
      isEqStepAdt Δ sId rId mId = true →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num] →
      HasType Δ R D ST tvars ΓK ΓR Γ (.eqStep sId rId mId args) (.data sId [])
  | t_let {tvars ΓK ΓR Γ ty val body resTy} :
      SepTy ΓK ΓR ty = true →
      freeFrom tvars ΓK.length ΓR.length ty = true →
      HasType Δ R D ST tvars ΓK ΓR Γ val ty →
      HasType Δ R D ST tvars ΓK ΓR (ty :: Γ) body resTy →
      HasType Δ R D ST tvars ΓK ΓR Γ (.let_ ty val body) resTy
  | t_if {tvars ΓK ΓR Γ cond tBr eBr T} :
      HasType Δ R D ST tvars ΓK ΓR Γ cond .bool →
      HasType Δ R D ST tvars ΓK ΓR Γ tBr T →
      HasType Δ R D ST tvars ΓK ΓR Γ eBr T →
      HasType Δ R D ST tvars ΓK ΓR Γ (.if_ cond tBr eBr) T
  | t_seq {tvars ΓK ΓR Γ e1 e2 T1 T2} :
      HasType Δ R D ST tvars ΓK ΓR Γ e1 T1 →
      HasType Δ R D ST tvars ΓK ΓR Γ e2 T2 →
      HasType Δ R D ST tvars ΓK ΓR Γ (.seq e1 e2) T2
  | t_sub {tvars ΓK ΓR Γ e S T} :
      HasType Δ R D ST tvars ΓK ΓR Γ e S →
      freeFrom tvars ΓK.length ΓR.length T = true →
      ContextualSub ΓK ΓR S T →
      HasType Δ R D ST tvars ΓK ΓR Γ (.sub e T) T
  | t_tryCatch {tvars ΓK ΓR Γ body handler T} :
      HasType Δ R D ST tvars ΓK ΓR Γ body T →
      HasType Δ R D ST tvars ΓK ΓR Γ handler (.arrow [.str, .top] T) →
      HasType Δ R D ST tvars ΓK ΓR Γ (.tryCatch body handler) T
  | t_raise {tvars ΓK ΓR Γ e} :
      HasType Δ R D ST tvars ΓK ΓR Γ e .top →
      HasType Δ R D ST tvars ΓK ΓR Γ (.raise e) .bot
  | t_unverifiedCast {tvars ΓK ΓR Γ rId args valArgs unfolded lbl val cond rd} :
      SepTy ΓK ΓR (.refine rId args valArgs unfolded) = true →
      freeFrom tvars ΓK.length ΓR.length (.refine rId args valArgs unfolded) = true →
      R[rId]? = some rd →
      args.map Prod.fst = rd.variances →
      valArgs.length = rd.valParamTys.length →
      unfolded = substRefineDeclValParams valArgs (substTyList (args.map Prod.snd) rd.baseTy) →
      checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true →
      HasType Δ R D ST tvars ΓK ΓR Γ val unfolded →
      HasType Δ R D ST tvars ΓK ΓR (unfolded :: Γ) cond .bool →
      HasType Δ R D ST tvars ΓK ΓR Γ (.unverifiedCast (.refine rId args valArgs unfolded) lbl val cond)
        (.refine rId args valArgs unfolded)
  | t_verifiedCast {tvars ΓK ΓR Γ rId args valArgs unfolded lbl val cond rd} :
      SepTy ΓK ΓR (.refine rId args valArgs unfolded) = true →
      freeFrom tvars ΓK.length ΓR.length (.refine rId args valArgs unfolded) = true →
      R[rId]? = some rd →
      args.map Prod.fst = rd.variances →
      valArgs.length = rd.valParamTys.length →
      unfolded = substRefineDeclValParams valArgs (substTyList (args.map Prod.snd) rd.baseTy) →
      checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true →
      HasType Δ R D ST tvars ΓK ΓR Γ val unfolded →
      HasType Δ R D ST tvars ΓK ΓR (unfolded :: Γ) cond .bool →
      HasType Δ R D ST tvars ΓK ΓR Γ (.verifiedCast (.refine rId args valArgs unfolded) lbl val cond)
        (.refine rId args valArgs unfolded)
  | t_subsumption {tvars ΓK ΓR Γ e S T} :
      HasType Δ R D ST tvars ΓK ΓR Γ e S →
      freeFrom tvars ΓK.length ΓR.length T = true →
      ContextualSub ΓK ΓR S T →
      HasType Δ R D ST tvars ΓK ΓR Γ e T

inductive HasTypeArgs (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty → List Expr → List Ty → Prop where
  | nil {tvars ΓK ΓR Γ} : HasTypeArgs Δ R D ST tvars ΓK ΓR Γ [] []
  | cons {tvars ΓK ΓR Γ e es t ts} :
      HasType Δ R D ST tvars ΓK ΓR Γ e t →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ es ts →
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ (e :: es) (t :: ts)

inductive HasTypeFields (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List (PString × Expr) → List (PString × Ty) → Prop where
  | nil {tvars ΓK ΓR Γ} : HasTypeFields Δ R D ST tvars ΓK ΓR Γ [] []
  | cons {tvars ΓK ΓR Γ k e fs t fts} :
      HasType Δ R D ST tvars ΓK ΓR Γ e t →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ fs fts →
      HasTypeFields Δ R D ST tvars ΓK ΓR Γ ((k, e) :: fs) ((k, t) :: fts)

inductive HasTypeRows (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List (List Expr) → List Ty → Prop where
  | nil {tvars ΓK ΓR Γ colTys} : HasTypeRows Δ R D ST tvars ΓK ΓR Γ [] colTys
  | cons {tvars ΓK ΓR Γ r rs colTys} :
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ r colTys →
      HasTypeRows Δ R D ST tvars ΓK ΓR Γ rs colTys →
      HasTypeRows Δ R D ST tvars ΓK ΓR Γ (r :: rs) colTys

inductive HasTypeSelectCols (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List Expr → List ColKey → Prop where
  | nil {tvars ΓK ΓR Γ} : HasTypeSelectCols Δ R D ST tvars ΓK ΓR Γ [] []
  | cons {tvars ΓK ΓR Γ e es k ks} :
      HasType Δ R D ST tvars ΓK ΓR Γ e (.singStr k) →
      HasTypeSelectCols Δ R D ST tvars ΓK ΓR Γ es ks →
      HasTypeSelectCols Δ R D ST tvars ΓK ΓR Γ (e :: es) (k :: ks)

inductive HasTypeBodies (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    List RecSig → List Expr → Prop where
  | nil {tvars ΓK ΓR Γ_rec} : HasTypeBodies Δ R D ST tvars ΓK ΓR Γ_rec [] []
  | cons {tvars ΓK ΓR Γ_rec pbs ps rt ss b bs} :
      checkPolyBindersWf ΓK.length pbs = true →
      HasType Δ R D ST
        (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).1
        (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.1
        (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.1
        (ps ++ (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.2) b rt →
      HasTypeBodies Δ R D ST tvars ΓK ΓR Γ_rec ss bs →
      HasTypeBodies Δ R D ST tvars ΓK ΓR Γ_rec ((pbs, ps, rt) :: ss) (b :: bs)

inductive HasTypeBranches (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) :
    Nat → List (List ColKey) → List (List ColKey) → List Ty →
    AdtDecl → List Ty → Ty → List (Nat × Expr) → Prop where
  | nil {tvars ΓK ΓR Γ adt tyArgs retTy} :
      HasTypeBranches Δ R D ST tvars ΓK ΓR Γ adt tyArgs retTy []
  | cons {tvars ΓK ΓR Γ adt tyArgs retTy vIdx body rest vdecl} :
      adt.variants[vIdx]? = some vdecl →
      HasType Δ R D ST tvars ΓK ΓR (instantiateVariantFields vdecl tyArgs ++ Γ) body retTy →
      HasTypeBranches Δ R D ST tvars ΓK ΓR Γ adt tyArgs retTy rest →
      HasTypeBranches Δ R D ST tvars ΓK ΓR Γ adt tyArgs retTy ((vIdx, body) :: rest)
end

theorem validSelfCheckGen_sepSub {strict : Bool} {fuel : Nat} {ΓK ΓR : List (List ColKey)} {recTy selfTy : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hrec : SepTy ΓK ΓR recTy = true)
    (hself : SepTy ΓK ΓR selfTy = true)
    (hvself : validSelfCheckGen strict fuel recTy selfTy = true) :
    ValidSelfSep ΓK ΓR recTy selfTy := by
  simp [validSelfCheckGen] at hvself
  rcases hvself with hdir | hmu
  · exact Or.inl (subCheckGen_sepSub hwfK hrec hself hdir)
  · have hmu_loop : ∀ {mus : List Ty},
        (∀ mb ∈ mus, SepTy ΓK ΓR (.mu mb) = true) →
        scMuSelf (subCheckGen strict fuel) recTy selfTy mus = true →
        ∃ muBody, SepSub ΓK ΓR (.mu muBody) selfTy ∧
          SepSub ΓK ΓR recTy (substTy0 (.mu muBody) muBody) := by
      intro mus
      induction mus with
      | nil => intro _ hm; simp [scMuSelf] at hm
      | cons mb rest ihm =>
        intro hall hm
        simp [scMuSelf] at hm
        rcases hm with ⟨h1, h2⟩ | hrest
        · have hmb_sep : SepTy ΓK ΓR (.mu mb) = true := hall mb List.mem_cons_self
          have hunf_sep : SepTy ΓK ΓR (substTy0 (.mu mb) mb) = true :=
            sepTy_substTy0 hwfK hmb_sep rfl hmb_sep
          exact ⟨mb, subCheckGen_sepSub hwfK hmb_sep hself h1,
            subCheckGen_sepSub hwfK hrec hunf_sep h2⟩
        · exact ihm (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hrest
    exact Or.inr (hmu_loop (fun _ hmb => sepTy_extractMuBodies hself hmb) hmu)

theorem validSelfCheck_sepSub {fuel : Nat} {ΓK ΓR : List (List ColKey)} {recTy selfTy : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hrec : SepTy ΓK ΓR recTy = true)
    (hself : SepTy ΓK ΓR selfTy = true)
    (hvself : validSelfCheck fuel recTy selfTy = true) :
    ValidSelfSep ΓK ΓR recTy selfTy :=
  validSelfCheckGen_sepSub hwfK hrec hself hvself

theorem strictValidSelfCheck_sepSub {fuel : Nat} {ΓK ΓR : List (List ColKey)} {recTy selfTy : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hrec : SepTy ΓK ΓR recTy = true)
    (hself : SepTy ΓK ΓR selfTy = true)
    (hvself : strictValidSelfCheck fuel recTy selfTy = true) :
    ValidSelfSep ΓK ΓR recTy selfTy :=
  validSelfCheckGen_sepSub hwfK hrec hself hvself

theorem t_getFieldDirect_open {Δ : Adts} {R : Refines} {D : Defs} {ST : StoreTy}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    {e : Expr} {k : PString} {s : Schema} {t : Ty}
    (hsepS : SepSchema ΓK ΓR s = true)
    (hfreeT : freeFrom tvars ΓK.length ΓR.length t = true)
    (he : HasType Δ R D ST tvars ΓK ΓR Γ e (.openRec s))
    (hlk : lookupColKey s.entries (.lit k) = some t)
    (hnm : nonMethFieldTy t = true) :
    HasType Δ R D ST tvars ΓK ΓR Γ (.getFieldDirect e k) t := by
  have hkf : SepKeyFields ΓK ΓR s.entries = true := by
    cases s; simp only [SepSchema, Bool.and_eq_true] at hsepS; exact hsepS.1.1.2
  have ht_sep : SepTy ΓK ΓR t = true := sepTy_of_lookupColKey hkf hlk
  have hfreeRec : freeFrom tvars ΓK.length ΓR.length (.record [(k, t)]) = true := by
    simp [freeFrom, freeFromFields, hfreeT]
  have hanm : allNonMethFields [(k, t)] = true := by
    simp [allNonMethFields, hnm]
  have he' : HasType Δ R D ST tvars ΓK ΓR Γ e (.record [(k, t)]) :=
    .t_subsumption he hfreeRec (.sep_open_to_rec hsepS hanm (.cons hlk (.sep_refl ht_sep) .nil))
  have hlk' : lookupField [(k, t)] k = some t := by simp [lookupField]
  exact .t_getFieldDirect he' hlk' hnm

private theorem mem_snd_of_lookupColKey :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      lookupColKey es k = some t → t ∈ es.map Prod.snd
  | [], _, _, h => by simp [lookupColKey] at h
  | (_, t0) :: rest, k, t, h => by
    simp only [lookupColKey] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_snd_of_lookupColKey h)

private theorem sepSlushDropped_empty_es2_sub {ΓK ΓR : List (List ColKey)}
    {es1 : List (ColKey × Ty)} {u2 : Ty}
    (hsub : ∀ t ∈ es1.map Prod.snd, SepSub ΓK ΓR t u2) :
    ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es1) → SepSlushDropped ΓK ΓR es1 [] u2 rem
  | [], _ => .nil
  | (k1, t0) :: rest, hmem => by
    have hp : (k1, t0) ∈ es1 := hmem (k1, t0) List.mem_cons_self
    have his : (lookupColKey es1 k1).isSome = true := isSome_lookupColKey_of_mem hp
    cases hlk : lookupColKey es1 k1 with
    | none => simp [hlk] at his
    | some t1 =>
      exact .cons_dropped rfl hlk (hsub t1 (mem_snd_of_lookupColKey hlk))
        (sepSlushDropped_empty_es2_sub hsub (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))

theorem sepSchemaSub_to_empty_slush {ΓK ΓR : List (List ColKey)}
    {s : Schema} {u : Ty}
    (hs : SepSchema ΓK ΓR s = true)
    (hu : SepTy ΓK ΓR u = true)
    (hnm : noSurfaceMeth u = true)
    (hcols : ∀ t ∈ s.entries.map Prod.snd, SepSub ΓK ΓR t u)
    (htl : SepTailSlush ΓK ΓR s.tail u) :
    SepSchemaSub ΓK ΓR s (.mk [] (.slush u) false) := by
  cases s with
  | mk es tl ord =>
    have hs2 : SepSchema ΓK ΓR (.mk [] (.slush u) false) = true := by
      simp [SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hu, hnm]
    exact .unordered_slush hs hs2 .nil
      (sepSlushDropped_empty_es2_sub hcols (fun _ hp => hp)) htl

theorem sepSchemaSub_withOrdered_false {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) {s : Schema} (hs : SepSchema ΓK ΓR s = true) :
    SepSchemaSub ΓK ΓR s (s.withOrdered false) := by
  cases s with
  | mk es tl ord =>
    cases ord with
    | false => exact .refl hs
    | true =>
      have hs' : SepSchema ΓK ΓR (.mk es tl false) = true := sepSchema_withOrdered hs
      cases tl with
      | slush _ =>
        simp only [SepSchema, Bool.and_eq_true] at hs
        cases hs.2
      | rvar _ =>
        simp only [SepSchema, Bool.and_eq_true] at hs
        cases hs.2.1
      | closed =>
        have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
          simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
        have hkf : SepKeyFields ΓK ΓR es = true := by
          simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
        have hkl : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) → SepKeyLookup ΓK ΓR es rem := by
          intro rem
          induction rem with
          | nil => intro _; exact .nil
          | cons p rest ih =>
            intro hmem
            rcases p with ⟨k, t⟩
            have hp := hmem (k, t) List.mem_cons_self
            have hlk := lookupColKey_of_mem_pairwise hwfK hpw hp
            have ht := sepTy_of_lookupColKey hkf hlk
            exact .cons hlk (.sep_refl ht) (ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
        exact .unordered_closed hs hs' (fun _ hp => isSome_lookupColKey_of_mem hp) (hkl (fun _ hp => hp))

theorem sepSchemaSub_keep_entries_slush {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) {s : Schema} {u : Ty}
    (hs : SepSchema ΓK ΓR s = true)
    (hu : SepTy ΓK ΓR u = true)
    (hnm : noSurfaceMeth u = true)
    (htl : SepTailSlush ΓK ΓR s.tail u) :
    SepSchemaSub ΓK ΓR s (.mk s.entries (.slush u) false) := by
  cases s with
  | mk es tl ord =>
    have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
    have hnmk : noSurfaceMethKeyFields es = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.2
    have hkf : SepKeyFields ΓK ΓR es = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
    have hs2 : SepSchema ΓK ΓR (.mk es (.slush u) false) = true := by
      simp [SepSchema, SepRowTail, hpw, hnmk, hkf, hu, hnm]
    have hkl : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) → SepKeyLookup ΓK ΓR es rem := by
      intro rem
      induction rem with
      | nil => intro _; exact .nil
      | cons p rest ih =>
        intro hmem
        rcases p with ⟨k, t⟩
        have hp := hmem (k, t) List.mem_cons_self
        have hlk := lookupColKey_of_mem_pairwise hwfK hpw hp
        have ht := sepTy_of_lookupColKey hkf hlk
        exact .cons hlk (.sep_refl ht) (ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
    have hd : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) → SepSlushDropped ΓK ΓR es es u rem := by
      intro rem
      induction rem with
      | nil => intro _; exact .nil
      | cons p rest ih =>
        intro hmem
        rcases p with ⟨k, t⟩
        exact .cons_present (isSome_lookupColKey_of_mem (hmem (k, t) List.mem_cons_self))
          (ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
    exact .unordered_slush hs hs2 (hkl (fun _ hp => hp)) (hd (fun _ hp => hp)) htl

theorem freeColKey_rename {nk nk' : Nat} {ρK : Nat → Nat}
    (hρ : ∀ i < nk, ρK i < nk') :
    ∀ {k : ColKey}, freeColKey nk k = true → freeColKey nk' (renameColKey ρK k) = true
  | .lit _, _ => rfl
  | .kvar i, h => by
    simp [freeColKey, renameColKey, decide_eq_true_eq] at h ⊢
    exact hρ i h

theorem freeColKeyList_rename {nk nk' : Nat} {ρK : Nat → Nat}
    (hρ : ∀ i < nk, ρK i < nk') :
    ∀ {ks : List ColKey}, freeColKeyList nk ks = true → freeColKeyList nk' (renameColKeyList ρK ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp [freeColKeyList, renameColKeyList] at h ⊢
    exact ⟨freeColKey_rename hρ h.1, freeColKeyList_rename hρ h.2⟩

private theorem liftTyRen_bound {n n' : Nat} {ρ : Nat → Nat}
    (hρ : ∀ i < n, ρ i < n') : ∀ i < n + 1, liftTyRen 1 ρ i < n' + 1 := by
  intro i hi
  cases i with
  | zero => simp [liftTyRen]
  | succ j =>
    have hj : j < n := Nat.lt_of_succ_lt_succ hi
    have hnl : ¬ (j + 1 < 1) := by omega
    have hlt := hρ j hj
    simp only [liftTyRen, hnl, ↓reduceIte, Nat.add_sub_cancel]
    omega

mutual
theorem freeFrom_renameAll :
    ∀ {t : Ty} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFrom nt nk nr t = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFrom nt' nk' nr' (renameAll ρT ρK ρR t) = true
  | .num, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .str, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bool, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .top, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .singStr k, _, _, _, _, _, _, _, _, _, h, _, hK, _ => freeColKey_rename hK h
  | .tvar i, _, _, _, _, _, _, _, _, _, h, hT, _, _ => by
    simp [freeFrom, renameAll, decide_eq_true_eq] at h ⊢
    exact hT i h
  | .arrow ps r, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeFromList_renameAll h.1 hT hK hR, freeFrom_renameAll h.2 hT hK hR⟩
  | .meth s fn, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeFrom_renameAll h.1 hT hK hR, freeFrom_renameAll h.2 hT hK hR⟩
  | .forall_ b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_renameAll (t := b) h (liftTyRen_bound hT) hK hR
  | .forallKey av b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeColKeyList_rename hK h.1, freeFrom_renameAll h.2 hT (liftTyRen_bound hK) hR⟩
  | .forallRow av b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeColKeyList_rename hK h.1, freeFrom_renameAll h.2 hT hK (liftTyRen_bound hR)⟩
  | .mu b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_renameAll (t := b) h (liftTyRen_bound hT) hK hR
  | .tuple ts, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromList_renameAll (l := ts) h hT hK hR
  | .ref t, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_renameAll (t := t) h hT hK hR
  | .rawArray t, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_renameAll (t := t) h hT hK hR
  | .record fs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromFields_renameAll (f := fs) h hT hK hR
  | .openRec s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_renameAll (s := s) h hT hK hR
  | .table s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_renameAll (s := s) h hT hK hR
  | .row s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_renameAll (s := s) h hT hK hR
  | .data _ vs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromVars_renameAll (v := vs) h hT hK hR
  | .refine _ vs _ u, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeFromVars_renameAll (v := vs) h.1 hT hK hR, freeFrom_renameAll (t := u) h.2 hT hK hR⟩
  | .union a b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, renameAll] at h ⊢
    exact ⟨freeFrom_renameAll h.1 hT hK hR, freeFrom_renameAll h.2 hT hK hR⟩

theorem freeFromRowTail_renameAll :
    ∀ {tl : RowTail} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromRowTail nt nk nr tl = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromRowTail nt' nk' nr' (renameAllRowTail ρT ρK ρR tl) = true
  | .closed, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .slush t, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => freeFrom_renameAll (t := t) h hT hK hR
  | .rvar r, _, _, _, _, _, _, _, _, _, h, _, _, hR => by
    simp [freeFromRowTail, renameAllRowTail, decide_eq_true_eq] at h ⊢
    exact hR r h

theorem freeFromSchema_renameAll :
    ∀ {s : Schema} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromSchema nt nk nr s = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromSchema nt' nk' nr' (renameAllSchema ρT ρK ρR s) = true
  | .mk es tl _, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromSchema, renameAllSchema] at h ⊢
    exact ⟨freeFromKeyFields_renameAll h.1 hT hK hR, freeFromRowTail_renameAll h.2 hT hK hR⟩

theorem freeFromKeyFields_renameAll :
    ∀ {es : List (ColKey × Ty)} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromKeyFields nt nk nr es = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromKeyFields nt' nk' nr' (renameAllKeyFields ρT ρK ρR es) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (k, t) :: rest, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromKeyFields, renameAllKeyFields] at h ⊢
    exact ⟨⟨freeColKey_rename hK h.1.1, freeFrom_renameAll h.1.2 hT hK hR⟩,
      freeFromKeyFields_renameAll h.2 hT hK hR⟩

theorem freeFromList_renameAll :
    ∀ {l : List Ty} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromList nt nk nr l = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromList nt' nk' nr' (renameAllList ρT ρK ρR l) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | t :: ts, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromList, renameAllList] at h ⊢
    exact ⟨freeFrom_renameAll h.1 hT hK hR, freeFromList_renameAll h.2 hT hK hR⟩

theorem freeFromFields_renameAll :
    ∀ {f : List (PString × Ty)} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromFields nt nk nr f = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromFields nt' nk' nr' (renameAllFields ρT ρK ρR f) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: fs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromFields, renameAllFields] at h ⊢
    exact ⟨freeFrom_renameAll h.1 hT hK hR, freeFromFields_renameAll h.2 hT hK hR⟩

theorem freeFromVars_renameAll :
    ∀ {v : List (Variance × Ty)} {nt nk nr nt' nk' nr' : Nat} {ρT ρK ρR : Nat → Nat},
      freeFromVars nt nk nr v = true →
      (∀ i < nt, ρT i < nt') → (∀ i < nk, ρK i < nk') → (∀ i < nr, ρR i < nr') →
      freeFromVars nt' nk' nr' (renameAllVarList ρT ρK ρR v) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: vs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromVars, renameAllVarList] at h ⊢
    exact ⟨freeFrom_renameAll h.1 hT hK hR, freeFromVars_renameAll h.2 hT hK hR⟩
end

theorem freeFrom_mono {nt nk nr nt' nk' nr' : Nat} {t : Ty}
    (h : freeFrom nt nk nr t = true) (ht : nt ≤ nt') (hk : nk ≤ nk') (hr : nr ≤ nr') :
    freeFrom nt' nk' nr' t = true := by
  have h1 := freeFrom_renameAll (nt' := nt') (nk' := nk') (nr' := nr')
    (ρT := fun i => i) (ρK := fun i => i) (ρR := fun i => i)
    h (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)
  rwa [renameAll_id] at h1

theorem freeFrom_of_closed {nt nk nr : Nat} {t : Ty}
    (h : freeFrom 0 0 0 t = true) : freeFrom nt nk nr t = true :=
  freeFrom_mono h (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)

theorem freeFrom_shiftAll {nt nk nr dt dk dr : Nat} {t : Ty}
    (h : freeFrom nt nk nr t = true) :
    freeFrom (nt + dt) (nk + dk) (nr + dr) (shiftAll dt dk dr t) = true :=
  freeFrom_renameAll h (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)

theorem freeFromSchema_shiftSchemaAll {nt nk nr dt dk dr : Nat} {s : Schema}
    (h : freeFromSchema nt nk nr s = true) :
    freeFromSchema (nt + dt) (nk + dk) (nr + dr) (shiftSchemaAll dt dk dr s) = true :=
  freeFromSchema_renameAll h (fun i hi => by omega) (fun i hi => by omega) (fun i hi => by omega)

theorem freeFromList_map_shiftAll {nt nk nr dt dk dr : Nat} :
    ∀ {l : List Ty}, freeFromList nt nk nr l = true →
      freeFromList (nt + dt) (nk + dk) (nr + dr) (l.map (shiftAll dt dk dr)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp [freeFromList] at h ⊢
    exact ⟨freeFrom_shiftAll h.1, freeFromList_map_shiftAll h.2⟩

theorem freeColKey_subst {nk nk' : Nat} {σK : Nat → ColKey}
    (hσ : ∀ i < nk, freeColKey nk' (σK i) = true) :
    ∀ {k : ColKey}, freeColKey nk k = true → freeColKey nk' (substColKey σK k) = true
  | .lit _, _ => rfl
  | .kvar i, h => by simp [freeColKey] at h; exact hσ i h

theorem freeColKeyList_subst {nk nk' : Nat} {σK : Nat → ColKey}
    (hσ : ∀ i < nk, freeColKey nk' (σK i) = true) :
    ∀ {ks : List ColKey}, freeColKeyList nk ks = true → freeColKeyList nk' (substColKeyList σK ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp [freeColKeyList, substColKeyList] at h ⊢
    exact ⟨freeColKey_subst hσ h.1, freeColKeyList_subst hσ h.2⟩

theorem freeFromKeyFields_append {nt nk nr : Nat} :
    ∀ {es1 es2 : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es1 = true →
      freeFromKeyFields nt nk nr es2 = true →
      freeFromKeyFields nt nk nr (es1 ++ es2) = true
  | [], _, _, h2 => h2
  | (_, _) :: _, _, h1, h2 => by
    simp [freeFromKeyFields] at h1 ⊢
    exact ⟨h1.1, freeFromKeyFields_append h1.2 h2⟩

mutual
theorem freeFrom_substAll :
    ∀ {t : Ty} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFrom nt nk nr t = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFrom nt' nk' nr' (substAll σT σK σR t) = true
  | .num, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .str, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bool, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .nothing, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .top, _, _, _, _, _, _, _, _, _, _, _, _, _
  | .bot, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | .singStr k, _, _, _, _, _, _, _, _, _, h, _, hK, _ => freeColKey_subst hK h
  | .tvar i, _, _, _, _, _, _, _, _, _, h, hT, _, _ => by simp [freeFrom] at h; exact hT i h
  | .arrow ps r, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    exact ⟨freeFromList_substAll h.1 hT hK hR, freeFrom_substAll h.2 hT hK hR⟩
  | .meth s fn, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    exact ⟨freeFrom_substAll h.1 hT hK hR, freeFrom_substAll h.2 hT hK hR⟩
  | .forall_ b, _, _, _, nt', nk', nr', σT, σK, σR, h, hT, hK, hR => by
    refine freeFrom_substAll (t := b) h ?_ hK ?_
    · intro i hi
      cases i with
      | zero => simp [liftTySubstAll, freeFrom]
      | succ j =>
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel]
        simpa using freeFrom_shiftAll (dt := 1) (dk := 0) (dr := 0) (hT j (Nat.lt_of_succ_lt_succ hi))
    · intro i hi
      have hs := freeFromSchema_shiftSchemaAll (dt := 1) (dk := 0) (dr := 0) (hR i hi)
      simpa [liftRowSubstAll] using hs
  | .forallKey av b, _, _, _, nt', nk', nr', σT, σK, σR, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    refine ⟨freeColKeyList_subst hK h.1, freeFrom_substAll (t := b) h.2 ?_ ?_ ?_⟩
    · intro i hi
      simpa [liftTySubstAll] using freeFrom_shiftAll (dt := 0) (dk := 1) (dr := 0) (hT i hi)
    · intro i hi
      cases i with
      | zero => simp [liftKeySubstAll, freeColKey]
      | succ j =>
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [liftKeySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel, shiftKey]
        exact freeColKey_rename (fun m hm => by omega) (hK j (Nat.lt_of_succ_lt_succ hi))
    · intro i hi
      simpa [liftRowSubstAll] using freeFromSchema_shiftSchemaAll (dt := 0) (dk := 1) (dr := 0) (hR i hi)
  | .forallRow av b, _, _, _, nt', nk', nr', σT, σK, σR, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    refine ⟨freeColKeyList_subst hK h.1, freeFrom_substAll (t := b) h.2 ?_ hK ?_⟩
    · intro i hi
      simpa [liftTySubstAll] using freeFrom_shiftAll (dt := 0) (dk := 0) (dr := 1) (hT i hi)
    · intro i hi
      cases i with
      | zero => simp [liftRowSubstAll, freeFromSchema, freeFromKeyFields, freeFromRowTail]
      | succ j =>
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [liftRowSubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel]
        simpa using freeFromSchema_shiftSchemaAll (dt := 0) (dk := 0) (dr := 1) (hR j (Nat.lt_of_succ_lt_succ hi))
  | .mu b, _, _, _, nt', nk', nr', σT, σK, σR, h, hT, hK, hR => by
    refine freeFrom_substAll (t := b) h ?_ hK ?_
    · intro i hi
      cases i with
      | zero => simp [liftTySubstAll, freeFrom]
      | succ j =>
        have hnl : ¬ (j + 1 < 1) := by omega
        simp only [liftTySubstAll, hnl, ↓reduceIte, Nat.add_sub_cancel]
        simpa using freeFrom_shiftAll (dt := 1) (dk := 0) (dr := 0) (hT j (Nat.lt_of_succ_lt_succ hi))
    · intro i hi
      simpa [liftRowSubstAll] using freeFromSchema_shiftSchemaAll (dt := 1) (dk := 0) (dr := 0) (hR i hi)
  | .tuple ts, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromList_substAll (l := ts) h hT hK hR
  | .ref t, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_substAll (t := t) h hT hK hR
  | .rawArray t, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFrom_substAll (t := t) h hT hK hR
  | .record fs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromFields_substAll (f := fs) h hT hK hR
  | .openRec s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_substAll (s := s) h hT hK hR
  | .table s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_substAll (s := s) h hT hK hR
  | .row s, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromSchema_substAll (s := s) h hT hK hR
  | .data _ vs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR =>
    freeFromVars_substAll (v := vs) h hT hK hR
  | .refine _ vs _ u, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    exact ⟨freeFromVars_substAll (v := vs) h.1 hT hK hR, freeFrom_substAll (t := u) h.2 hT hK hR⟩
  | .union a b, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFrom, substAll] at h ⊢
    exact ⟨freeFrom_substAll h.1 hT hK hR, freeFrom_substAll h.2 hT hK hR⟩

theorem freeFromSchema_substAll :
    ∀ {s : Schema} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFromSchema nt nk nr s = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFromSchema nt' nk' nr' (substAllSchema σT σK σR s) = true
  | .mk es tl ord, _, _, _, _, _, _, σT, σK, σR, h, hT, hK, hR => by
    simp [freeFromSchema] at h
    have hes := freeFromKeyFields_substAll h.1 hT hK hR
    cases tl with
    | closed => simp [substAllSchema, freeFromSchema, freeFromRowTail, hes]
    | slush t =>
      simp [substAllSchema, freeFromSchema, freeFromRowTail, hes,
        freeFrom_substAll (t := t) h.2 hT hK hR]
    | rvar r =>
      simp [freeFromRowTail] at h
      have hsr := hR r h.2
      cases hσ : σR r with
      | mk res rtl _ =>
        rw [hσ] at hsr
        simp [freeFromSchema] at hsr
        simp [substAllSchema, hσ, freeFromSchema, freeFromKeyFields_append hes hsr.1, hsr.2]

theorem freeFromKeyFields_substAll :
    ∀ {es : List (ColKey × Ty)} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFromKeyFields nt nk nr es = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFromKeyFields nt' nk' nr' (substAllKeyFields σT σK σR es) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (k, t) :: rest, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromKeyFields, substAllKeyFields] at h ⊢
    exact ⟨⟨freeColKey_subst hK h.1.1, freeFrom_substAll h.1.2 hT hK hR⟩,
      freeFromKeyFields_substAll h.2 hT hK hR⟩

theorem freeFromList_substAll :
    ∀ {l : List Ty} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFromList nt nk nr l = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFromList nt' nk' nr' (substAllList σT σK σR l) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | t :: ts, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromList, substAllList] at h ⊢
    exact ⟨freeFrom_substAll h.1 hT hK hR, freeFromList_substAll h.2 hT hK hR⟩

theorem freeFromFields_substAll :
    ∀ {f : List (PString × Ty)} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFromFields nt nk nr f = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFromFields nt' nk' nr' (substAllFields σT σK σR f) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: fs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromFields, substAllFields] at h ⊢
    exact ⟨freeFrom_substAll h.1 hT hK hR, freeFromFields_substAll h.2 hT hK hR⟩

theorem freeFromVars_substAll :
    ∀ {v : List (Variance × Ty)} {nt nk nr nt' nk' nr' : Nat}
      {σT : Nat → Ty} {σK : Nat → ColKey} {σR : Nat → Schema},
      freeFromVars nt nk nr v = true →
      (∀ i < nt, freeFrom nt' nk' nr' (σT i) = true) →
      (∀ i < nk, freeColKey nk' (σK i) = true) →
      (∀ i < nr, freeFromSchema nt' nk' nr' (σR i) = true) →
      freeFromVars nt' nk' nr' (substAllVarList σT σK σR v) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | (_, t) :: vs, _, _, _, _, _, _, _, _, _, h, hT, hK, hR => by
    simp [freeFromVars, substAllVarList] at h ⊢
    exact ⟨freeFrom_substAll h.1 hT hK hR, freeFromVars_substAll h.2 hT hK hR⟩
end

theorem freeFrom_substTy0 {nt nk nr : Nat} {u b : Ty}
    (hu : freeFrom nt nk nr u = true)
    (hb : freeFrom (nt + 1) nk nr b = true) :
    freeFrom nt nk nr (substTy0 u b) = true := by
  refine freeFrom_substAll hb ?_ ?_ ?_
  · intro i hi
    cases i with
    | zero => exact hu
    | succ j => simp [freeFrom]; omega
  · intro i hi; simp [freeColKey, hi]
  · intro i hi; simp [idRowSubst, freeFromSchema, freeFromKeyFields, freeFromRowTail, hi]

theorem freeFrom_substKey0 {nt nk nr : Nat} {k : ColKey} {b : Ty}
    (hk : freeColKey nk k = true)
    (hb : freeFrom nt (nk + 1) nr b = true) :
    freeFrom nt nk nr (substKey0 k b) = true := by
  refine freeFrom_substAll hb ?_ ?_ ?_
  · intro i hi; simp [freeFrom, hi]
  · intro i hi
    cases i with
    | zero => exact hk
    | succ j => simp [substKeyEnv0, freeColKey]; omega
  · intro i hi; simp [idRowSubst, freeFromSchema, freeFromKeyFields, freeFromRowTail, hi]

theorem freeFrom_substRow0 {nt nk nr : Nat} {s : Schema} {b : Ty}
    (hs : freeFromSchema nt nk nr s = true)
    (hb : freeFrom nt nk (nr + 1) b = true) :
    freeFrom nt nk nr (substRow0 s b) = true := by
  refine freeFrom_substAll hb ?_ ?_ ?_
  · intro i hi; simp [freeFrom, hi]
  · intro i hi; simp [freeColKey, hi]
  · intro i hi
    cases i with
    | zero => cases s; exact hs
    | succ j => simp [substRowEnv0, freeFromSchema, freeFromKeyFields, freeFromRowTail]; omega

theorem freeFrom_applyPolyArgsRel {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {args : List PolyArg} {u res : Ty},
      freeFrom tvars ΓK.length ΓR.length u = true →
      applyPolyArgsRel tvars ΓK ΓR args u = some res →
      freeFrom tvars ΓK.length ΓR.length res = true
  | [], _, _, hu, h => by cases h; exact hu
  | arg :: rest, u, _, hu, h => by
    cases arg with
    | ty argTy =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact freeFrom_applyPolyArgsRel (freeFrom_substTy0 hc.1.2 hu) h
      · cases h
    | key k =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp [freeFrom] at hu
        rw [wfColKey_eq_freeColKey] at hc
        exact freeFrom_applyPolyArgsRel (freeFrom_substKey0 hc.1 hu.2) h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp [freeFrom] at hu
        exact freeFrom_applyPolyArgsRel (freeFrom_substRow0 hc.1.1.2 hu.2) h
      · cases h

theorem freeFrom_of_getElem {nt nk nr : Nat} :
    ∀ {l : List Ty} {i : Nat} {t : Ty},
      freeFromList nt nk nr l = true → l[i]? = some t → freeFrom nt nk nr t = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, hf, h => by simp [freeFromList] at hf; cases h; exact hf.1
  | _ :: rest, i + 1, _, hf, h => by
    simp [freeFromList] at hf
    exact freeFrom_of_getElem (l := rest) hf.2 h

theorem freeFromList_append {nt nk nr : Nat} :
    ∀ {l1 l2 : List Ty},
      freeFromList nt nk nr l1 = true →
      freeFromList nt nk nr l2 = true →
      freeFromList nt nk nr (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => by
    simp [freeFromList] at h1 ⊢
    exact ⟨h1.1, freeFromList_append h1.2 h2⟩

theorem freeFrom_of_lookupField {nt nk nr : Nat} :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      freeFromFields nt nk nr fs = true → lookupField fs k = some t → freeFrom nt nk nr t = true
  | [], _, _, _, h => by simp [lookupField] at h
  | (_, _) :: rest, _, _, hf, h => by
    simp [freeFromFields] at hf
    simp [lookupField] at h
    split at h
    · cases h; exact hf.1
    · exact freeFrom_of_lookupField hf.2 h

theorem freeFrom_of_lookupColKey {nt nk nr : Nat} :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      freeFromKeyFields nt nk nr es = true → lookupColKey es k = some t → freeFrom nt nk nr t = true
  | [], _, _, _, h => by simp [lookupColKey] at h
  | (_, _) :: rest, _, _, hf, h => by
    simp [freeFromKeyFields] at hf
    simp [lookupColKey] at h
    split at h
    · cases h; exact hf.1.2
    · exact freeFrom_of_lookupColKey hf.2 h

theorem freeFromFields_recExtend {nt nk nr : Nat} {baseFs updTys : List (PString × Ty)}
    (hb : freeFromFields nt nk nr baseFs = true)
    (hu : freeFromFields nt nk nr updTys = true) :
    freeFromFields nt nk nr (recExtendFields baseFs updTys) = true := by
  have hrep : ∀ {l : List (PString × Ty)}, freeFromFields nt nk nr l = true →
      freeFromFields nt nk nr (replaceRecordFields updTys l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, t⟩
      simp [freeFromFields] at hl
      simp only [replaceRecordFields]
      cases hlk : lookupField updTys k with
      | some u => simp [freeFromFields, freeFrom_of_lookupField hu hlk, ih hl.2]
      | none => simp [freeFromFields, hl.1, ih hl.2]
  have happ : ∀ {l : List (PString × Ty)}, freeFromFields nt nk nr l = true →
      freeFromFields nt nk nr (appendNewRecordFields baseFs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, u⟩
      simp [freeFromFields] at hl
      simp only [appendNewRecordFields]
      cases lookupField baseFs k with
      | some _ => exact ih hl.2
      | none => simp [freeFromFields, hl.1, ih hl.2]
  have hmrg : ∀ {l1 l2 : List (PString × Ty)},
      freeFromFields nt nk nr l1 = true → freeFromFields nt nk nr l2 = true →
      freeFromFields nt nk nr (l1 ++ l2) = true := by
    intro l1 l2 h1 h2
    induction l1 with
    | nil => exact h2
    | cons p rest ih =>
      simp [freeFromFields] at h1 ⊢
      exact ⟨h1.1, ih h1.2⟩
  exact hmrg (hrep hb) (happ hu)

theorem freeFromKeyFields_of_fields {nt nk nr : Nat} :
    ∀ {fts : List (PString × Ty)},
      freeFromFields nt nk nr fts = true →
      freeFromKeyFields nt nk nr (fts.map (fun (k, t) => (.lit k, t))) = true
  | [], _ => rfl
  | (_, _) :: _, h => by
    simp [freeFromFields] at h
    simp [freeFromKeyFields, freeColKey, h.1, freeFromKeyFields_of_fields h.2]

theorem freeFromKeyFields_zip_lit {nt nk nr : Nat} :
    ∀ {cols : List PString} {ts : List Ty},
      freeFromList nt nk nr ts = true →
      freeFromKeyFields nt nk nr ((cols.zip ts).map (fun (c, t) => (.lit c, t))) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp [freeFromList] at h
    simp [freeFromKeyFields, freeColKey, h.1, freeFromKeyFields_zip_lit h.2]

theorem freeFromKeyFields_replaceCol {nt nk nr : Nat} {k : ColKey} {vTy : Ty}
    (hv : freeFrom nt nk nr vTy = true) :
    ∀ {es : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es = true →
      freeFromKeyFields nt nk nr (replaceColEntries k vTy es) = true
  | [], _ => rfl
  | (ek, _) :: rest, h => by
    simp [freeFromKeyFields] at h
    simp only [replaceColEntries]
    split
    · simp [freeFromKeyFields, h.1.1, hv, freeFromKeyFields_replaceCol hv h.2]
    · simp [freeFromKeyFields, h.1.1, h.1.2, freeFromKeyFields_replaceCol hv h.2]

theorem freeFromKeyFields_dropCol {nt nk nr : Nat} {k : ColKey} :
    ∀ {es : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es = true →
      freeFromKeyFields nt nk nr (dropColEntries k es) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp [freeFromKeyFields] at h
    simp only [dropColEntries]
    split
    · exact freeFromKeyFields_dropCol h.2
    · simp [freeFromKeyFields, h.1.1, h.1.2, freeFromKeyFields_dropCol h.2]

theorem freeFromKeyFields_renameCol {nt nk nr : Nat} {kOld kNew : ColKey}
    (hk : freeColKey nk kNew = true) :
    ∀ {es : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es = true →
      freeFromKeyFields nt nk nr (renameColEntries kOld kNew es) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp [freeFromKeyFields] at h
    simp only [renameColEntries]
    split
    · simp [freeFromKeyFields, hk, h.1.2, freeFromKeyFields_renameCol hk h.2]
    · simp [freeFromKeyFields, h.1.1, h.1.2, freeFromKeyFields_renameCol hk h.2]

theorem freeFromKeyFields_selectLookup {nt nk nr : Nat} {es : List (ColKey × Ty)}
    (hes : freeFromKeyFields nt nk nr es = true) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      freeColKeyList nk ks = true →
      selectLookupCols es ks = some outEs →
      freeFromKeyFields nt nk nr outEs = true
  | [], _, _, h => by simp [selectLookupCols] at h; subst h; rfl
  | k :: ks, _, hks, h => by
    simp [freeColKeyList] at hks
    simp only [selectLookupCols] at h
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at h
    | some t =>
      cases hrest : selectLookupCols es ks with
      | none => simp [hlk, hrest] at h
      | some rest =>
        simp [hlk, hrest] at h
        subst h
        simp [freeFromKeyFields, hks.1, freeFrom_of_lookupColKey hes hlk,
          freeFromKeyFields_selectLookup hes hks.2 hrest]

theorem freeFromVars_zip {nt nk nr : Nat} :
    ∀ {vs : List Variance} {ts : List Ty},
      freeFromList nt nk nr ts = true →
      freeFromVars nt nk nr (vs.zip ts) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp [freeFromList] at h
    simp [freeFromVars, h.1, freeFromVars_zip h.2]

theorem tyEqList_eq : ∀ {l1 l2 : List Ty}, tyEqList l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp [tyEqList] at h
  | _ :: _, _ :: _, h => by
    simp [tyEqList] at h
    rw [tyEq_sound h.1, tyEqList_eq h.2]

theorem sepTy_applyPolyArgsRel {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) :
    ∀ {args : List PolyArg} {u res : Ty},
      SepTy ΓK ΓR u = true →
      applyPolyArgsRel tvars ΓK ΓR args u = some res →
      SepTy ΓK ΓR res = true
  | [], _, _, hu, h => by cases h; exact hu
  | arg :: rest, u, _, hu, h => by
    cases arg with
    | ty argTy =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      simp only [SepTy] at hu
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact sepTy_applyPolyArgsRel hwfK (sepTy_substTy0 hwfK hc.1.1 hc.2 hu) h
      · cases h
    | key k =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      simp only [SepTy] at hu
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact sepTy_applyPolyArgsRel hwfK (sepTy_substAll (allSubstValid_substKey0 hwfK hc.2) hu) h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgsRel] at h <;> try cases h
      simp only [SepTy] at hu
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        exact sepTy_applyPolyArgsRel hwfK (sepTy_substAll (allSubstValid_substRow0 hwfK hc.1.1.1 hc.2) hu) h
      · cases h

theorem instOneFieldTyRel_inv {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (h : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft') :
    (∃ selfTy fnTy retTy,
      ft = .meth selfTy fnTy ∧
      ft' = .meth selfTy (.arrow ps retTy) ∧
      applyPolyArgsRel tvars ΓK ΓR pArgs fnTy = some (.arrow ps retTy)) ∨
    (∃ retTy,
      noSurfaceMeth ft = true ∧
      ft' = .arrow ps retTy ∧
      applyPolyArgsRel tvars ΓK ΓR pArgs ft = some (.arrow ps retTy)) := by
  by_cases hmeth : ∃ selfTy fnTy, ft = .meth selfTy fnTy
  · rcases hmeth with ⟨selfTy, fnTy, rfl⟩
    simp only [instOneFieldTyRel] at h
    cases happ : applyPolyArgsRel tvars ΓK ΓR pArgs fnTy with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      cases res <;> try cases h
      case arrow ps' retTy =>
        dsimp only at h
        cases heq : tyEqList ps ps' with
        | false => rw [heq] at h; simp at h
        | true =>
          rw [heq] at h; simp only [↓reduceIte, Option.some.injEq] at h
          have hps := tyEqList_eq heq
          subst hps
          exact Or.inl ⟨selfTy, fnTy, retTy, rfl, h.symm, happ⟩
  · have hnm : noSurfaceMeth ft = true := by
      cases hnm0 : noSurfaceMeth ft with
      | true => rfl
      | false =>
        cases ft <;> try exact False.elim (hmeth ⟨_, _, rfl⟩)
        all_goals (simp [instOneFieldTyRel, hnm0] at h)
    rw [instOneFieldTyRel_of_noSurfaceMeth _ _ _ _ _ hnm] at h
    cases happ : applyPolyArgsRel tvars ΓK ΓR pArgs ft with
    | none => rw [happ] at h; cases h
    | some res =>
      rw [happ] at h
      cases res <;> try cases h
      case arrow ps' retTy =>
        dsimp only at h
        cases heq : tyEqList ps ps' with
        | false => rw [heq] at h; simp at h
        | true =>
          rw [heq] at h; simp only [↓reduceIte, Option.some.injEq] at h
          have hps := tyEqList_eq heq
          subst hps
          exact Or.inr ⟨retTy, hnm, h.symm, rfl⟩

theorem freeFrom_instOneFieldTyRel {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (hft : freeFrom tvars ΓK.length ΓR.length ft = true)
    (h : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft') :
    freeFrom tvars ΓK.length ΓR.length ft' = true := by
  rcases instOneFieldTyRel_inv h with ⟨selfTy, fnTy, retTy, rfl, rfl, happ⟩ | ⟨retTy, _, rfl, happ⟩
  · simp [freeFrom] at hft
    have harr := freeFrom_applyPolyArgsRel hft.2 happ
    simp [freeFrom] at harr ⊢
    exact ⟨hft.1, harr⟩
  · exact freeFrom_applyPolyArgsRel hft happ

theorem freeFromFields_applyInstFieldTysRel {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      freeFromFields tvars ΓK.length ΓR.length fts = true →
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      freeFromFields tvars ΓK.length ΓR.length outFts = true
  | [], _, _, h => by simp [applyInstFieldTysRel] at h; subst h; rfl
  | (k, ft) :: rest, _, hf, h => by
    simp [freeFromFields] at hf
    simp only [applyInstFieldTysRel] at h
    cases hr : applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      dsimp only at h
      have ihr := freeFromFields_applyInstFieldTysRel hf.2 hr
      cases hlk : lookupFieldInst insts k with
      | none =>
        rw [hlk] at h
        cases h
        simp [freeFromFields, hf.1, ihr]
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h
        cases hi : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          cases h
          simp [freeFromFields, freeFrom_instOneFieldTyRel hf.1 hi, ihr]

theorem sepTy_instOneFieldTyRel {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {pArgs : List PolyArg} {ps : List Ty} {ft ft' : Ty}
    (hft : SepTy ΓK ΓR ft = true)
    (h : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft = some ft') :
    SepTy ΓK ΓR ft' = true := by
  rcases instOneFieldTyRel_inv h with ⟨selfTy, fnTy, retTy, rfl, rfl, happ⟩ | ⟨retTy, _, rfl, happ⟩
  · simp [SepTy] at hft
    have harr := sepTy_applyPolyArgsRel hwfK hft.1.2 happ
    simp [SepTy, isCallableMethFnTy] at harr ⊢
    exact ⟨hft.1.1, harr⟩
  · exact sepTy_applyPolyArgsRel hwfK hft happ

theorem sepTyFields_applyInstFieldTysRel {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {insts : List FieldPolyInst} :
    ∀ {fts outFts : List (PString × Ty)},
      SepTyFields ΓK ΓR fts = true →
      applyInstFieldTysRel tvars ΓK ΓR insts fts = some outFts →
      SepTyFields ΓK ΓR outFts = true
  | [], _, _, h => by simp [applyInstFieldTysRel] at h; subst h; rfl
  | (k, ft) :: rest, _, hs, h => by
    simp [SepTyFields] at hs
    simp only [applyInstFieldTysRel] at h
    cases hr : applyInstFieldTysRel tvars ΓK ΓR insts rest with
    | none => rw [hr] at h; cases h
    | some rest' =>
      rw [hr] at h
      dsimp only at h
      have ihr := sepTyFields_applyInstFieldTysRel hwfK hs.2 hr
      cases hlk : lookupFieldInst insts k with
      | none =>
        rw [hlk] at h
        cases h
        simp [SepTyFields, hs.1, ihr]
      | some pair =>
        rw [hlk] at h
        rcases pair with ⟨pArgs, ps⟩
        dsimp only at h
        cases hi : instOneFieldTyRel tvars ΓK ΓR pArgs ps ft with
        | none => rw [hi] at h; cases h
        | some ft' =>
          rw [hi] at h
          cases h
          simp [SepTyFields, sepTy_instOneFieldTyRel hwfK hs.1 hi, ihr]

theorem hasType_freeFrom {Δ : Adts} {R : Refines} {D : Defs} {ST : StoreTy} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ R D ST tvars ΓK ΓR Γ e T →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeFrom tvars ΓK.length ΓR.length T = true := by
  intro tvars ΓK ΓR Γ e T h
  exact HasType.rec
    (motive_1 := fun tvars ΓK ΓR Γ _ T _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeFrom tvars ΓK.length ΓR.length T = true)
    (motive_2 := fun tvars ΓK ΓR Γ _ ts _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeFromList tvars ΓK.length ΓR.length ts = true)
    (motive_3 := fun tvars ΓK ΓR Γ _ fts _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeFromFields tvars ΓK.length ΓR.length fts = true)
    (motive_4 := fun _ _ _ _ _ _ _ => True)
    (motive_5 := fun tvars ΓK ΓR Γ _ ks _ =>
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      freeColKeyList ΓK.length ks = true)
    (motive_6 := fun _ _ _ _ _ _ _ => True)
    (motive_7 := fun _ _ _ _ _ _ _ _ _ => True)
    (fun hget hfΓ => freeFrom_of_getElem hfΓ hget)
    (fun _ hfd _ _ => freeFrom_of_closed hfd)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ hfp _ ih hfΓ => by
      simp [freeFrom, hfp, ih (freeFromList_append hfp hfΓ)])
    (fun _ _ _ _ _ hfr _ _ _ _ => hfr)
    (fun _ _ hfs _ _ _ ihb hfΓ => ihb (freeFromList_append hfs hfΓ))
    (fun {tvars0 ΓK0 ΓR0 Γ0 selfTy _ _} _ _ hfs _ _ ih hfΓ => by
      have hfΓ' : freeFromList tvars0 ΓK0.length ΓR0.length (selfTy :: Γ0) = true := by
        simp [freeFromList, hfs, hfΓ]
      simp [freeFrom, hfs, ih hfΓ'])
    (fun _ _ ih hfΓ => by
      have hsh := freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfΓ
      simpa [freeFrom] using ih hsh)
    (fun _ _ hfa _ ih hfΓ => freeFrom_substTy0 hfa (ih hfΓ))
    (fun {tvars0 ΓK0 ΓR0 Γ0 avoid _ bodyTy} _ hwav _ ih hfΓ => by
      have hsh := freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfΓ
      simp only [Nat.add_zero] at hsh
      have hlenK : (shiftKeyList 1 avoid :: ΓK0.map (shiftKeyList 1)).length = ΓK0.length + 1 := by simp
      have hlenR : (ΓR0.map (shiftKeyList 1)).length = ΓR0.length := by simp
      rw [hlenK, hlenR] at ih
      have ih' : freeFrom tvars0 (ΓK0.length + 1) ΓR0.length bodyTy = true := ih hsh
      rw [wfColKeyList_eq_freeColKeyList] at hwav
      simp [freeFrom, hwav, ih'])
    (fun _ hwk _ ih hfΓ => by
      have hb := ih hfΓ
      simp [freeFrom] at hb
      rw [wfColKey_eq_freeColKey] at hwk
      exact freeFrom_substKey0 hwk hb.2)
    (fun {tvars0 ΓK0 ΓR0 Γ0 avoid _ bodyTy} _ hwav _ ih hfΓ => by
      have hsh := freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfΓ
      simp only [Nat.add_zero] at hsh
      have hlenR : (avoid :: ΓR0).length = ΓR0.length + 1 := by simp
      rw [hlenR] at ih
      have ih' : freeFrom tvars0 ΓK0.length (ΓR0.length + 1) bodyTy = true := ih hsh
      rw [wfColKeyList_eq_freeColKeyList] at hwav
      simp [freeFrom, hwav, ih'])
    (fun _ _ hfsch _ _ ih hfΓ => by
      have hb := ih hfΓ
      simp [freeFrom] at hb
      exact freeFrom_substRow0 hfsch hb.2)
    (fun _ hfm _ _ _ => hfm)
    (fun _ ih hfΓ => by
      have hm := ih hfΓ
      exact freeFrom_substTy0 hm hm)
    (fun _ ih hfΓ => ih hfΓ)
    (fun _ hget ih hfΓ => freeFrom_of_getElem (ih hfΓ) hget)
    (fun _ _ ih hfΓ => ih hfΓ)
    (fun _ _ _ _ _ _ _ _ ih hfΓ => ih hfΓ)
    (fun _ hlk _ ih hfΓ => freeFrom_of_lookupField (ih hfΓ) hlk)
    (fun _ hlk _ ih hfΓ => freeFrom_of_lookupField (ih hfΓ) hlk)
    (fun _ hlk _ ih hfΓ => by
      have hm := freeFrom_of_lookupField (ih hfΓ) hlk
      simp [freeFrom] at hm
      exact hm.2)
    (fun {_ _ _ _ _ _ s _} _ _ hlk _ ih hfΓ => by
      have hs := ih hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema] at hs
        exact freeFrom_of_lookupColKey hs.1 hlk)
    (fun _ _ _ ihb ihu hfΓ => freeFromFields_recExtend (ihb hfΓ) (ihu hfΓ))
    (fun {_ _ _ _ _ _ s _} _ _ _ _ _ ihb _ hfΓ => by
      have hb := ihb hfΓ
      cases s
      exact hb)
    (fun _ _ _ happ _ ihe hfΓ => freeFromFields_applyInstFieldTysRel (ihe hfΓ) happ)
    (fun _ _ _ ih hfΓ => by
      simp [freeFrom, freeFromSchema, freeFromRowTail, freeFromKeyFields_of_fields (ih hfΓ)])
    (fun _ _ _ ihc ihv hfΓ => by
      have hc := ihc hfΓ
      simp [freeFrom] at hc
      simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hc, ihv hfΓ])
    (fun _ _ _ _ ihv hfΓ => by
      simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, ihv hfΓ])
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ s _ _} _ hlk _ _ ihr _ hfΓ => by
      have hr := ihr hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema] at hr
        exact freeFrom_of_lookupColKey hr.1 hlk)
    (fun _ _ ihr _ hfΓ => by
      have hr := ihr hfΓ
      simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using hr)
    (fun _ _ _ ihr _ hfΓ => by
      have hr := ihr hfΓ
      simp [freeFrom, freeFromSchema, freeFromRowTail] at hr
      exact hr.2)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ _ hfc _ _ _ _ => by
      simp [freeFrom, freeFromSchema, freeFromRowTail, freeFromKeyFields_zip_lit hfc])
    (fun _ hfv _ _ ihc hfΓ => by
      have hc := ihc hfΓ
      simp [freeFrom] at hc
      simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hc, hfv])
    (fun _ hfv _ _ _ _ => by
      simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hfv])
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ s} _ ihr hfΓ => by
      have hr := ihr hfΓ
      cases s
      exact hr)
    (fun _ _ _ => rfl)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ s} _ _ iht _ hfΓ => by
      have ht := iht hfΓ
      cases s
      exact ht)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ _ s _ _} _ hlk _ _ _ iht _ _ hfΓ => by
      have ht := iht hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema] at ht
        exact freeFrom_of_lookupColKey ht.1 hlk)
    (fun _ _ _ iht _ _ hfΓ => by
      have ht := iht hfΓ
      simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using ht)
    (fun _ _ _ _ iht _ _ hfΓ => by
      have ht := iht hfΓ
      simp [freeFrom, freeFromSchema, freeFromRowTail] at ht
      exact ht.2)
    (fun _ _ _ iht _ _ hfΓ => by
      have ht := iht hfΓ
      simpa [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] using ht)
    (fun _ _ iht _ hfΓ => by
      have ht := iht hfΓ
      simpa [freeFrom, freeFromSchema] using ht)
    (fun _ iht hfΓ => iht hfΓ)
    (fun _ _ iht _ hfΓ => iht hfΓ)
    (fun _ _ iht _ hfΓ => iht hfΓ)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ s1 es2 ord2} _ _ _ _ _ ih1 ih2 hfΓ => by
      have h1 := ih1 hfΓ
      have h2 := ih2 hfΓ
      cases s1 with
      | mk es1 tl1 ord1 =>
        simp [freeFrom, freeFromSchema, freeFromRowTail] at h1 h2 ⊢
        exact ⟨freeFromKeyFields_append h1.1 h2, h1.2⟩)
    (fun _ _ _ ih1 _ hfΓ => ih1 hfΓ)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ _ s k kv vTy ordv} _ _ _ _ _ _ iht _ ihv hfΓ => by
      have ht := iht hfΓ
      have hv := ihv hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail] at ht hv ⊢
        exact ⟨freeFromKeyFields_replaceCol hv.2 ht.1, ht.2⟩)
    (fun _ _ _ _ _ iht _ _ hfΓ => iht hfΓ)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ s k} _ _ _ _ iht _ hfΓ => by
      have ht := iht hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema] at ht ⊢
        exact ⟨freeFromKeyFields_dropCol ht.1, ht.2⟩)
    (fun _ _ _ _ iht _ hfΓ => iht hfΓ)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ _ s kOld kNew} _ _ _ _ _ _ iht _ ihn hfΓ => by
      have ht := iht hfΓ
      have hn := ihn hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema] at ht hn ⊢
        exact ⟨freeFromKeyFields_renameCol hn ht.1, ht.2⟩)
    (fun _ _ _ _ _ iht _ _ hfΓ => iht hfΓ)
    (fun {tvars0 ΓK0 ΓR0 Γ0 _ _ s ks outEs} _ _ _ hsel _ _ iht ihcs hfΓ => by
      have ht := iht hfΓ
      cases s with
      | mk es tl ord =>
        simp [freeFrom, freeFromSchema, freeFromRowTail] at ht ⊢
        exact freeFromKeyFields_selectLookup ht.1 (ihcs hfΓ) hsel)
    (fun _ _ _ _ _ iht _ hfΓ => iht hfΓ)
    (fun _ _ hft _ _ => freeFrom_of_closed hft)
    (fun _ hfty _ _ _ _ => hfty)
    (fun _ hfty _ _ => hfty)
    (fun _ ihe hfΓ => ihe hfΓ)
    (fun _ _ _ _ _ => rfl)
    (fun _ _ hft _ _ => freeFrom_of_closed hft)
    (fun _ hfty _ _ _ _ => hfty)
    (fun _ hfty _ _ _ _ _ _ => hfty)
    (fun _ _ iha _ hfΓ => iha hfΓ)
    (fun _ _ _ iha _ _ hfΓ => iha hfΓ)
    (fun _ _ _ => rfl)
    (fun _ _ _ _ hfa _ _ _ _ => freeFromVars_zip hfa)
    (fun _ _ _ _ _ _ hfr _ _ _ _ _ _ => hfr)
    (fun _ _ _ _ _ _ hfr _ _ _ _ _ _ _ => hfr)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
    (fun {tvars0 ΓK0 ΓR0 _ tag _ _} _ _ _ _ _ _ => by cases tag <;> rfl)
    (fun _ _ ihf _ hfΓ => by
      have hf := ihf hfΓ
      simp [freeFrom] at hf
      exact hf.2)
    (fun {tvars0 ΓK0 ΓR0 _ p _ paramTys retTy} _ hδ _ _ _ => by
      have hc : freeFrom 0 0 0 retTy = true := by
        cases p <;> cases hδ <;> rfl
      exact freeFrom_of_closed hc)
    (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ hft _ _ _ ihb hfΓ => ihb (by simp [freeFromList, hft, hfΓ]))
    (fun _ _ _ _ iht _ hfΓ => iht hfΓ)
    (fun _ _ _ ih2 hfΓ => ih2 hfΓ)
    (fun _ hft _ _ _ => hft)
    (fun _ _ ihb _ hfΓ => ihb hfΓ)
    (fun _ _ _ => rfl)
    (fun _ hft _ _ _ _ _ _ _ _ _ _ => hft)
    (fun _ hft _ _ _ _ _ _ _ _ _ _ => hft)
    (fun _ hft _ _ _ => hft)
    (fun _ => rfl)
    (fun _ _ ihe ihts hfΓ => by simp [freeFromList, ihe hfΓ, ihts hfΓ])
    (fun _ => rfl)
    (fun _ _ ihe ihfs hfΓ => by simp [freeFromFields, ihe hfΓ, ihfs hfΓ])
    trivial
    (fun _ _ _ _ => trivial)
    (fun _ => rfl)
    (fun _ _ ihe ihks hfΓ => by
      have he := ihe hfΓ
      simp [freeFrom] at he
      simp [freeColKeyList, he, ihks hfΓ])
    trivial
    (fun _ _ _ _ _ => trivial)
    trivial
    (fun _ _ _ _ _ => trivial)
    h


theorem hasType_storeExt {Δ : Adts} {R : Refines} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      HasType Δ R D ST tvars ΓK ΓR Γ e T →
      HasType Δ R D ST' tvars ΓK ΓR Γ e T := by
  intro tvars ΓK ΓR Γ e T h
  have hrec := @HasType.rec Δ R D ST
    (fun tvars ΓK ΓR Γ e T _ => HasType Δ R D ST' tvars ΓK ΓR Γ e T)
    (fun tvars ΓK ΓR Γ es ts _ => HasTypeArgs Δ R D ST' tvars ΓK ΓR Γ es ts)
    (fun tvars ΓK ΓR Γ fs fts _ => HasTypeFields Δ R D ST' tvars ΓK ΓR Γ fs fts)
    (fun tvars ΓK ΓR Γ rows colTys _ => HasTypeRows Δ R D ST' tvars ΓK ΓR Γ rows colTys)
    (fun tvars ΓK ΓR Γ es ks _ => HasTypeSelectCols Δ R D ST' tvars ΓK ΓR Γ es ks)
    (fun tvars ΓK ΓR Γ_rec sig bodies _ => HasTypeBodies Δ R D ST' tvars ΓK ΓR Γ_rec sig bodies)
    (fun tvars ΓK ΓR Γ adt tyArgs retTy branches _ => HasTypeBranches Δ R D ST' tvars ΓK ΓR Γ adt tyArgs retTy branches)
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
  case t_refVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_refVal (hext _ _ hloc) h1 h2 h3
  case t_allocRef => intro _ _ _ _ _ _ h1 h2 h3 _ ih; exact .t_allocRef h1 h2 h3 ih
  case t_allocUninit => intro _ _ _ _ _ h1 h2 h3; exact .t_allocUninit h1 h2 h3
  case t_deref => intro _ _ _ _ _ _ _ ih; exact .t_deref ih
  case t_setRef => intro _ _ _ _ _ _ _ _ _ ih1 ih2; exact .t_setRef ih1 ih2
  case t_arrVal => intro _ _ _ _ _ _ hloc h1 h2 h3; exact .t_arrVal (hext _ _ hloc) h1 h2 h3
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
  case t_unverifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_unverifiedCast h1 h2 h3 h4 h5 h6 h7 ih1 ih2
  case t_verifiedCast =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 _ _ ih1 ih2
    exact .t_verifiedCast h1 h2 h3 h4 h5 h6 h7 ih1 ih2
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

theorem hasTypeArgs_storeExt {Δ : Adts} {R : Refines} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ R D ST tvars ΓK ΓR Γ es ts →
      HasTypeArgs Δ R D ST' tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [], .nil => .nil
  | _, _, _, _, _ :: _, _ :: _, .cons h hs => .cons (hasType_storeExt hext h) (hasTypeArgs_storeExt hext hs)

def WfDefsAtWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D : Defs) (ST : StoreTy) : Prop :=
  ∀ d ∈ D,
    isVal d.body = true ∧
    checkInputAllocsWith allowVerified Δ d.body = true ∧
    freeFrom 0 0 0 d.ty = true ∧
    WfTy Δ 0 [] [] d.ty = true ∧
    HasType Δ R D ST 0 [] [] [] d.body d.ty

abbrev WfDefsAt := WfDefsAtWith false

def WfDefsWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D : Defs) : Prop :=
  WfDefsAtWith allowVerified Δ R D []

abbrev WfDefs := WfDefsWith false

theorem wfDefsAtWith_storeExt {allowVerified : Bool} {Δ : Adts} {R : Refines} {D : Defs} {ST ST' : StoreTy}
    (hext : StoreTyExt ST ST') (h : WfDefsAtWith allowVerified Δ R D ST) :
    WfDefsAtWith allowVerified Δ R D ST' :=
  fun d hd =>
    let hd' := h d hd
    ⟨hd'.1, hd'.2.1, hd'.2.2.1, hd'.2.2.2.1, hasType_storeExt hext hd'.2.2.2.2⟩

def WfProgramWith (allowVerified : Bool) (p : Program) : Prop :=
  WfAdts p.adts ∧
  WfRefines p.adts p.refines ∧
  WfHooksAt p.adts p.defs ∧
  WfRefinePredsAt p.refines p.defs ∧
  WfDefsWith allowVerified p.adts p.refines p.defs ∧
  checkInputAllocsWith allowVerified p.adts p.main = true ∧
  freeFrom 0 0 0 p.mainTy = true ∧
  WfTy p.adts 0 [] [] p.mainTy = true ∧
  HasType p.adts p.refines p.defs [] 0 [] [] [] p.main p.mainTy

abbrev WfProgram := WfProgramWith false
abbrev WfUpgradedProgram := WfProgramWith true

end StaticPyret
