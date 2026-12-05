import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing

namespace StaticPyret

def subCheckFuel : Nat := 64

def checkSigWf (Δ : Adts) (tvars : Nat) : List RecSig → Bool
  | [] => true
  | (ar, ps, rt) :: rest =>
    WfTyList Δ (tvars + ar) ps &&
    WfTy Δ (tvars + ar) rt &&
    checkSigWf Δ tvars rest

mutual
def checkInputAllocs (Δ : Adts) : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ => true
  | .lam _ body => checkInputAllocs Δ body
  | .recLam _ bodies _ _ => checkInputAllocsList Δ bodies
  | .letrec _ bodies body => checkInputAllocsList Δ bodies && checkInputAllocs Δ body
  | .methVal _ _ body => checkInputAllocs Δ body
  | .tyLam body => checkInputAllocs Δ body
  | .tyApp e _ => checkInputAllocs Δ e
  | .fold _ e => checkInputAllocs Δ e
  | .unfold e => checkInputAllocs Δ e
  | .tuple (some _) _ => false
  | .tuple none es => checkInputAllocsList Δ es
  | .tupleGet e _ => checkInputAllocs Δ e
  | .record (some _) _ => false
  | .record none fs => checkInputAllocsFields Δ fs
  | .getField e _ => checkInputAllocs Δ e
  | .adtCtor adtId varIdx _ (some id) args =>
    id == 0 && args.isEmpty &&
    (((Δ[adtId]?.bind (fun d => d.variants[varIdx]?)).map (·.isSingleton)) == some true)
  | .adtCtor _ _ _ none args => checkInputAllocsList Δ args
  | .cases_ _ _ _ scrut branches elseBr =>
    checkInputAllocs Δ scrut &&
    checkInputAllocsBranches Δ branches &&
    checkInputAllocsOpt Δ elseBr
  | .isAdt _ e => checkInputAllocs Δ e
  | .isVariant _ _ e => checkInputAllocs Δ e
  | .app fn args => checkInputAllocs Δ fn && checkInputAllocsList Δ args
  | .primApp _ args => checkInputAllocsList Δ args
  | .let_ _ val body => checkInputAllocs Δ val && checkInputAllocs Δ body
  | .if_ c t e => checkInputAllocs Δ c && checkInputAllocs Δ t && checkInputAllocs Δ e
  | .seq e1 e2 => checkInputAllocs Δ e1 && checkInputAllocs Δ e2
  | .sub e _ => checkInputAllocs Δ e
  | .raise e => checkInputAllocs Δ e

def checkInputAllocsList (Δ : Adts) : List Expr → Bool
  | [] => true
  | e :: es => checkInputAllocs Δ e && checkInputAllocsList Δ es

def checkInputAllocsFields (Δ : Adts) : List (String × Expr) → Bool
  | [] => true
  | (_, e) :: fs => checkInputAllocs Δ e && checkInputAllocsFields Δ fs

def checkInputAllocsBranches (Δ : Adts) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => checkInputAllocs Δ b && checkInputAllocsBranches Δ bs

def checkInputAllocsOpt (Δ : Adts) : Option Expr → Bool
  | none => true
  | some e => checkInputAllocs Δ e
end

mutual
def synthExpr (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty) : Expr → Except String Ty
  | .bvar i =>
    match Γ[i]? with
    | some t => .ok t
    | none => .error "unbound bvar"
  | .gvar i =>
    match D[i]? with
    | some d =>
      if tvarFreeFrom 0 d.ty then .ok d.ty
      else .error "open def type"
    | none => .error "unbound gvar"
  | .lit (.num _) => .ok .num
  | .lit (.str _) => .ok .str
  | .lit (.bool _) => .ok .bool
  | .lit .nothing => .ok .nothing
  | .lam paramTys body =>
    if WfTyList Δ tvars paramTys then do
      let retTy ← synthExpr Δ D tvars (paramTys ++ Γ) body
      .ok (.arrow paramTys retTy)
    else .error "ill-formed lam parameter types"
  | .recLam sig bodies idx tyArgs =>
    if sig.length == bodies.length && checkSigWf Δ tvars sig then
      if WfTyList Δ tvars tyArgs && noSurfaceMethList tyArgs then
        match sig[idx]? with
        | some (ar, ps, rt) =>
          match applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) with
          | some resTy => do
            checkRecBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies
            .ok resTy
          | none => .error "rec-lam type argument arity mismatch"
        | none => .error "rec-lam index out of bounds"
      else .error "ill-formed rec-lam type arguments"
    else .error "rec-lam signature/body mismatch"
  | .letrec sig bodies body =>
    if sig.length == bodies.length && checkSigWf Δ tvars sig then do
      checkRecBodies Δ D tvars (sigRecTys sig ++ Γ) sig bodies
      synthExpr Δ D tvars (sigRecTys sig ++ Γ) body
    else .error "letrec signature/body mismatch"
  | .methVal selfTy ps body =>
    if WfTy Δ tvars selfTy && WfTyList Δ tvars ps then do
      let retTy ← synthExpr Δ D tvars (ps ++ [selfTy] ++ Γ) body
      .ok (.meth selfTy ps retTy)
    else .error "ill-formed method types"
  | .tyLam body =>
    if isPolySafe body then do
      let bodyTy ← synthExpr Δ D (tvars + 1) (Γ.map (shiftTy 1)) body
      .ok (.forall_ bodyTy)
    else .error "ty-lam body is not value-safe"
  | .tyApp e argTy =>
    if WfTy Δ tvars argTy && noSurfaceMeth argTy then do
      let fnTy ← synthExpr Δ D tvars Γ e
      match fnTy with
      | .forall_ bodyTy => .ok (substTy0 argTy bodyTy)
      | _ => .error "ty-app on non-forall type"
    else .error "ill-formed ty-app argument type"
  | .fold muTy e =>
    match muTy with
    | .mu body =>
      if WfTy Δ tvars (.mu body) then do
        let eTy ← synthExpr Δ D tvars Γ e
        if subCheck subCheckFuel eTy (substTy0 (.mu body) body) then
          .ok (.mu body)
        else .error "fold body type mismatch"
      else .error "ill-formed mu type in fold"
    | _ => .error "fold target must be mu type"
  | .unfold e => do
    let eTy ← synthExpr Δ D tvars Γ e
    match eTy with
    | .mu body => .ok (substTy0 (.mu body) body)
    | _ => .error "unfold on non-mu type"
  | .tuple _ es => do
    let ts ← synthTupleList Δ D tvars Γ es
    .ok (.tuple ts)
  | .tupleGet e idx => do
    let eTy ← synthExpr Δ D tvars Γ e
    match eTy with
    | .tuple ts =>
      match ts[idx]? with
      | some t => .ok t
      | none => .error "tuple index out of bounds"
    | _ => .error "tuple-get on non-tuple type"
  | .record _ fs =>
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldList Δ D tvars Γ fs
      .ok (.record fts)
    else .error "duplicate field in record literal"
  | .getField e k => do
    let eTy ← synthExpr Δ D tvars Γ e
    match eTy with
    | .record fts =>
      match lookupField fts k with
      | some t =>
        if noSurfaceMeth t then .ok t
        else
          match t with
          | .meth selfTy ps r =>
            if validSelfCheck subCheckFuel (.record fts) selfTy then
              .ok (.arrow ps r)
            else .error "invalid self type in method projection"
          | _ => .error "cannot project method union without coercion"
      | none => .error "missing record field"
    | _ => .error "get-field on non-record type"
  | .adtCtor adtId varIdx tyArgs _ args =>
    match Δ[adtId]? with
    | some adt =>
      match adt.variants[varIdx]? with
      | some vdecl =>
        if tyArgs.length == adt.variances.length then
          if WfTyList Δ tvars tyArgs && noSurfaceMethList tyArgs then do
            checkArgList Δ D tvars Γ args (instantiateVariantFields vdecl tyArgs)
            .ok (.data adtId (adt.variances.zip tyArgs))
          else .error "ill-formed adt-ctor type arguments"
        else .error "adt-ctor type argument arity mismatch"
      | none => .error "adt-ctor variant index out of bounds"
    | none => .error "adt-ctor unknown adt id"
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    match Δ[adtId]? with
    | some adt =>
      if tyArgs.length == adt.variances.length then
        if WfTyList Δ tvars tyArgs && noSurfaceMethList tyArgs && WfTy Δ tvars retTy then do
          let sTy ← synthExpr Δ D tvars Γ scrut
          if subCheck subCheckFuel sTy (.data adtId (adt.variances.zip tyArgs)) then do
            checkCasesBranches Δ D tvars Γ adt tyArgs retTy branches
            checkCasesElse Δ D tvars Γ adt.variants.length branches retTy elseBr
            .ok retTy
          else .error "cases scrutinee type mismatch"
        else .error "ill-formed cases types"
      else .error "cases type argument arity mismatch"
    | none => .error "cases unknown adt id"
  | .isAdt adtId e =>
    if adtId < Δ.length then do
      let _ ← synthExpr Δ D tvars Γ e
      .ok .bool
    else .error "is-adt unknown adt id"
  | .isVariant adtId varIdx e =>
    match Δ[adtId]? with
    | some adt =>
      if varIdx < adt.variants.length then do
        let _ ← synthExpr Δ D tvars Γ e
        .ok .bool
      else .error "is-variant unknown variant index"
    | none => .error "is-variant unknown adt id"
  | .app fn args => do
    let fnTy ← synthExpr Δ D tvars Γ fn
    match fnTy with
    | .arrow paramTys retTy =>
      checkArgList Δ D tvars Γ args paramTys
      .ok retTy
    | _ => .error "application of non-arrow type"
  | .primApp p args => do
    let dp := δ_ty p
    checkArgList Δ D tvars Γ args dp.1
    .ok dp.2
  | .let_ ty val body =>
    if WfTy Δ tvars ty then do
      let valTy ← synthExpr Δ D tvars Γ val
      if subCheck subCheckFuel valTy ty then
        synthExpr Δ D tvars (ty :: Γ) body
      else .error "let binding type mismatch"
    else .error "ill-formed let annotation"
  | .if_ cond tBr eBr => do
    let cTy ← synthExpr Δ D tvars Γ cond
    if subCheck subCheckFuel cTy .bool then
      let tTy ← synthExpr Δ D tvars Γ tBr
      let eTy ← synthExpr Δ D tvars Γ eBr
      if subCheck subCheckFuel tTy eTy then .ok eTy
      else if subCheck subCheckFuel eTy tTy then .ok tTy
      else .ok (.union tTy eTy)
    else .error "if condition must be bool"
  | .seq e1 e2 => do
    let _ ← synthExpr Δ D tvars Γ e1
    synthExpr Δ D tvars Γ e2
  | .sub e T =>
    if WfTy Δ tvars T then do
      let S ← synthExpr Δ D tvars Γ e
      if subCheck subCheckFuel S T then .ok T
      else .error "invalid subtype coercion"
    else .error "ill-formed target type in sub"
  | .raise e => do
    let _ ← synthExpr Δ D tvars Γ e
    .ok .bot

def synthTupleList (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty) :
    List Expr → Except String (List Ty)
  | [] => .ok []
  | e :: es => do
    let t ← synthExpr Δ D tvars Γ e
    let ts ← synthTupleList Δ D tvars Γ es
    .ok (t :: ts)

def synthFieldList (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty) :
    List (String × Expr) → Except String (List (String × Ty))
  | [] => .ok []
  | (k, e) :: fs => do
    let t ← synthExpr Δ D tvars Γ e
    let fts ← synthFieldList Δ D tvars Γ fs
    .ok ((k, t) :: fts)

def checkArgList (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty) :
    List Expr → List Ty → Except String Unit
  | [], [] => .ok ()
  | e :: es, t :: ts => do
    let eTy ← synthExpr Δ D tvars Γ e
    if subCheck subCheckFuel eTy t then
      checkArgList Δ D tvars Γ es ts
    else .error "argument type mismatch"
  | _, _ => .error "argument arity mismatch"

def checkRecBodies (Δ : Adts) (D : Defs) (tvars : Nat) (Γ_rec : List Ty)
    (ss : List RecSig) : List Expr → Except String Unit
  | [] =>
    match ss with
    | [] => .ok ()
    | _ :: _ => .error "recursive signature/body arity mismatch"
  | b :: bs =>
    match ss with
    | [] => .error "recursive signature/body arity mismatch"
    | (ar, ps, rt) :: restS => do
      let bTy ← synthExpr Δ D (tvars + ar) (ps ++ Γ_rec.map (shiftTy ar)) b
      if subCheck subCheckFuel bTy rt then
        checkRecBodies Δ D tvars Γ_rec restS bs
      else .error "recursive function body type mismatch"

def checkCasesBranches (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty)
    (adt : AdtDecl) (tyArgs : List Ty) (retTy : Ty) : List (Nat × Expr) → Except String Unit
  | [] => .ok ()
  | (vIdx, body) :: rest =>
    match adt.variants[vIdx]? with
    | some vdecl => do
      let bTy ← synthExpr Δ D tvars (instantiateVariantFields vdecl tyArgs ++ Γ) body
      if subCheck subCheckFuel bTy retTy then
        checkCasesBranches Δ D tvars Γ adt tyArgs retTy rest
      else .error "cases branch return type mismatch"
    | none => .error "cases branch variant index out of bounds"

def checkCasesElse (Δ : Adts) (D : Defs) (tvars : Nat) (Γ : List Ty)
    (numVars : Nat) (branches : List (Nat × Expr)) (retTy : Ty) : Option Expr → Except String Unit
  | none =>
    if branchesCoverAll numVars branches then .ok ()
    else .error "non-exhaustive cases without else branch"
  | some elseE => do
    let eTy ← synthExpr Δ D tvars Γ elseE
    if subCheck subCheckFuel eTy retTy then .ok ()
    else .error "cases else branch type mismatch"
end

def checkDefList (Δ : Adts) (D : Defs) : List DefEntry → Except String Unit
  | [] => .ok ()
  | d :: ds =>
    if isVal d.body && checkInputAllocs Δ d.body && tvarFreeFrom 0 d.ty && WfTy Δ 0 d.ty then do
      let bTy ← synthExpr Δ D 0 [] d.body
      if subCheck subCheckFuel bTy d.ty then
        checkDefList Δ D ds
      else .error "def type mismatch"
    else .error "invalid def entry"

def checkProgram (p : Program) : Except String Unit :=
  if checkWfAdts p.adts && checkInputAllocs p.adts p.main && WfTy p.adts 0 p.mainTy then do
    checkDefList p.adts p.defs p.defs
    let mainActual ← synthExpr p.adts p.defs 0 [] p.main
    if subCheck subCheckFuel mainActual p.mainTy then
      .ok ()
    else .error "main expression type mismatch"
  else .error "ill-formed program declarations or annotations"

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

mutual
theorem synthExpr_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {e : Expr} {T : Ty},
      synthExpr Δ D tvars Γ e = .ok T → HasType Δ D tvars Γ e T
  | _, Γ, .bvar i, _, h => by
    unfold synthExpr at h
    cases hget : Γ[i]? with
    | none => simp [hget] at h
    | some t => simp [hget] at h; cases h; exact .t_bvar hget
  | _, _, .gvar i, _, h => by
    unfold synthExpr at h
    cases hget : D[i]? with
    | none => simp [hget] at h
    | some d =>
      simp only [hget] at h
      split at h
      · rename_i hfree
        cases h
        exact .t_gvar hget hfree
      · cases h
  | _, _, .lit l, _, h => by
    cases l <;> unfold synthExpr at h <;> cases h
    · exact .t_lit_num
    · exact .t_lit_str
    · exact .t_lit_bool
    · exact .t_lit_nothing
  | _, _, .lam paramTys body, _, h => by
    unfold synthExpr at h
    split at h
    · obtain ⟨retTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      exact .t_lam (synthExpr_sound hbody)
    · cases h
  | _, _, .recLam sig bodies idx tyArgs, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      split at h
      · rename_i hta
        simp only [Bool.and_eq_true] at hta
        cases hidx : sig[idx]? with
        | none => simp [hidx] at h
        | some entry =>
          rcases entry with ⟨ar, ps, rt⟩
          simp only [hidx] at h
          cases happ : applyForallArgs tyArgs (wrapForall ar (.arrow ps rt)) with
          | none => simp [happ] at h
          | some resTy =>
            simp only [happ] at h
            obtain ⟨_, hbodies, hret⟩ := bind_ok_inv h
            cases hret
            exact .t_recLam hsb.1 hidx hta.1 hta.2 happ (checkRecBodies_sound hbodies)
      · cases h
    · cases h
  | _, _, .letrec sig bodies body, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      obtain ⟨_, hbodies, hbody⟩ := bind_ok_inv h
      exact .t_letrec hsb.1 (checkRecBodies_sound hbodies) (synthExpr_sound hbody)
    · cases h
  | _, _, .methVal selfTy ps body, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨retTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      exact .t_methVal hwf.1 hwf.2 (synthExpr_sound hbody)
    · cases h
  | _, _, .tyLam body, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hps
      obtain ⟨bodyTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      exact .t_tyLam hps (synthExpr_sound hbody)
    · cases h
  | _, _, .tyApp e argTy, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨fnTy, he, hrest⟩ := bind_ok_inv h
      cases fnTy with
      | forall_ bodyTy =>
        cases hrest
        exact .t_tyApp (synthExpr_sound he) hwf.1 hwf.2
      | _ => cases hrest
    · cases h
  | _, _, .fold muTy e, _, h => by
    unfold synthExpr at h
    cases muTy with
    | mu body =>
      simp only at h
      split at h
      · rename_i hwf
        obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
        split at hrest
        · rename_i hsub
          cases hrest
          exact .t_fold hwf (.t_subsumption (synthExpr_sound he) (subCheck_sound hsub))
        · cases hrest
      · cases h
    | _ => cases h
  | _, _, .unfold e, _, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    cases eTy with
    | mu body =>
      cases hrest
      exact .t_unfold (synthExpr_sound he)
    | _ => cases hrest
  | _, _, .tuple _ es, _, h => by
    unfold synthExpr at h
    obtain ⟨ts, hes, hret⟩ := bind_ok_inv h
    cases hret
    exact .t_tuple (synthTupleList_sound hes)
  | _, _, .tupleGet e idx, _, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    cases eTy with
    | tuple ts =>
      cases hget : ts[idx]? with
      | none => simp [hget] at hrest
      | some t =>
        simp [hget] at hrest
        cases hrest
        exact .t_tupleGet (synthExpr_sound he) hget
    | _ => cases hrest
  | _, _, .record _ fs, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist
      obtain ⟨fts, hfs, hret⟩ := bind_ok_inv h
      cases hret
      exact .t_record hdist (synthFieldList_sound hfs)
    · cases h
  | _, _, .getField e k, _, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    cases eTy with
    | record fts =>
      cases hlk : lookupField fts k with
      | none => simp [hlk] at hrest
      | some t =>
        simp only [hlk] at hrest
        split at hrest
        · rename_i hnm
          cases hrest
          exact .t_getField (synthExpr_sound he) hlk hnm
        · cases t with
          | meth selfTy ps r =>
            simp only at hrest
            split at hrest
            · rename_i hvself
              cases hrest
              exact t_getField_meth (synthExpr_sound he) hlk (validSelfCheck_sound hvself)
            · cases hrest
          | _ => cases hrest
    | _ => cases hrest
  | _, _, .adtCtor adtId varIdx tyArgs _ args, _, h => by
    unfold synthExpr at h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt] at h
      cases hvar : adt.variants[varIdx]? with
      | none => simp [hvar] at h
      | some vdecl =>
        simp only [hvar] at h
        split at h
        · rename_i hlenB
          have hlen : tyArgs.length = adt.variances.length := LawfulBEq.eq_of_beq hlenB
          split at h
          · rename_i hwf
            simp only [Bool.and_eq_true] at hwf
            obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
            cases hret
            exact .t_adtCtor hadt hvar hlen hwf.1 hwf.2 (checkArgList_sound hargs)
          · cases h
        · cases h
  | tvars, Γ, .cases_ adtId tyArgs retTy scrut branches elseBr, T, h => by
    unfold synthExpr at h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt] at h
      split at h
      · rename_i hlenB
        have hlen : tyArgs.length = adt.variances.length := LawfulBEq.eq_of_beq hlenB
        split at h
        · rename_i hwf
          simp only [Bool.and_eq_true] at hwf
          obtain ⟨sTy, hscrut, hrest⟩ := bind_ok_inv h
          split at hrest
          · rename_i hsubS
            obtain ⟨_, hbrs, hrest2⟩ := bind_ok_inv hrest
            obtain ⟨_, helse, hret⟩ := bind_ok_inv hrest2
            cases hret
            have htScrut : HasType Δ D tvars Γ scrut (.data adtId (adt.variances.zip tyArgs)) :=
              .t_subsumption (synthExpr_sound hscrut) (subCheck_sound hsubS)
            have htBrs := checkCasesBranches_sound hbrs
            exact checkCasesElse_sound hadt hlen hwf.1.1 hwf.1.2 hwf.2 htScrut htBrs helse
          · cases hrest
        · cases h
      · cases h
  | _, _, .isAdt adtId e, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hlt
      obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
      cases hret
      exact .t_isAdt hlt (.t_subsumption (synthExpr_sound he) .sub_top)
    · cases h
  | _, _, .isVariant adtId varIdx e, _, h => by
    unfold synthExpr at h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt] at h
      split at h
      · rename_i hlt
        obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
        cases hret
        exact .t_isVariant hadt hlt (.t_subsumption (synthExpr_sound he) .sub_top)
      · cases h
  | _, _, .app fn args, _, h => by
    unfold synthExpr at h
    obtain ⟨fnTy, hfn, hrest⟩ := bind_ok_inv h
    cases fnTy with
    | arrow paramTys retTy =>
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv hrest
      cases hret
      exact .t_app (synthExpr_sound hfn) (checkArgList_sound hargs)
    | _ => cases hrest
  | _, _, .primApp p args, _, h => by
    unfold synthExpr at h
    obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
    cases hret
    have hdp : δ_ty p = ((δ_ty p).1, (δ_ty p).2) := by cases δ_ty p; rfl
    exact .t_primApp hdp (checkArgList_sound hargs)
  | _, _, .let_ ty val body, _, h => by
    unfold synthExpr at h
    split at h
    · obtain ⟨valTy, hval, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        exact .t_let (.t_subsumption (synthExpr_sound hval) (subCheck_sound hsub)) (synthExpr_sound hrest)
      · cases hrest
    · cases h
  | _, _, .if_ cond tBr eBr, _, h => by
    unfold synthExpr at h
    obtain ⟨cTy, hc, hrest⟩ := bind_ok_inv h
    split at hrest
    · rename_i hcSub
      obtain ⟨tTy, ht, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨eTy, he, hrest3⟩ := bind_ok_inv hrest2
      have htCond := HasType.t_subsumption (synthExpr_sound hc) (subCheck_sound hcSub)
      have htT := synthExpr_sound ht
      have htE := synthExpr_sound he
      split at hrest3
      · rename_i hte
        cases hrest3
        exact .t_if htCond (.t_subsumption htT (subCheck_sound hte)) htE
      · split at hrest3
        · rename_i het
          cases hrest3
          exact .t_if htCond htT (.t_subsumption htE (subCheck_sound het))
        · cases hrest3
          exact .t_if htCond
            (.t_subsumption htT (.sub_union_l .sub_refl))
            (.t_subsumption htE (.sub_union_r .sub_refl))
    · cases hrest
  | _, _, .seq e1 e2, _, h => by
    unfold synthExpr at h
    obtain ⟨_, he1, he2⟩ := bind_ok_inv h
    exact .t_seq (synthExpr_sound he1) (synthExpr_sound he2)
  | _, _, .sub e U, _, h => by
    unfold synthExpr at h
    split at h
    · obtain ⟨S, he, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        cases hrest
        exact .t_sub (synthExpr_sound he) (subCheck_sound hsub)
      · cases hrest
    · cases h
  | _, _, .raise e, _, h => by
    unfold synthExpr at h
    obtain ⟨_, he, hret⟩ := bind_ok_inv h
    cases hret
    exact .t_raise (.t_subsumption (synthExpr_sound he) .sub_top)

theorem synthTupleList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      synthTupleList Δ D tvars Γ es = .ok ts → HasTypeArgs Δ D tvars Γ es ts
  | _, _, [], _, h => by unfold synthTupleList at h; cases h; exact .nil
  | _, _, _ :: _, _, h => by
    unfold synthTupleList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hes, hret⟩ := bind_ok_inv hrest
    cases hret
    exact .cons (synthExpr_sound he) (synthTupleList_sound hes)

theorem synthFieldList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {fs : List (String × Expr)} {fts : List (String × Ty)},
      synthFieldList Δ D tvars Γ fs = .ok fts → HasTypeFields Δ D tvars Γ fs fts
  | _, _, [], _, h => by unfold synthFieldList at h; cases h; exact .nil
  | _, _, (_, _) :: _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hfs, hret⟩ := bind_ok_inv hrest
    cases hret
    exact .cons (synthExpr_sound he) (synthFieldList_sound hfs)

theorem checkArgList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      checkArgList Δ D tvars Γ es ts = .ok () → HasTypeArgs Δ D tvars Γ es ts
  | _, _, [], [], _ => .nil
  | _, _, [], _ :: _, h => by simp [checkArgList] at h
  | _, _, _ :: _, [], h => by simp [checkArgList] at h
  | _, _, _ :: _, _ :: _, h => by
    unfold checkArgList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    split at hrest
    · rename_i hsub
      exact .cons (.t_subsumption (synthExpr_sound he) (subCheck_sound hsub)) (checkArgList_sound hrest)
    · cases hrest

theorem checkRecBodies_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr},
      checkRecBodies Δ D tvars Γ_rec ss bs = .ok () → HasTypeBodies Δ D tvars Γ_rec ss bs
  | _, _, [], [], _ => .nil
  | _, _, _ :: _, [], h => by simp [checkRecBodies] at h
  | _, _, [], _ :: _, h => by simp [checkRecBodies] at h
  | _, _, (_, _, _) :: _, _ :: _, h => by
    unfold checkRecBodies at h
    obtain ⟨_, hb, hrest⟩ := bind_ok_inv h
    split at hrest
    · rename_i hsub
      exact .cons (.t_subsumption (synthExpr_sound hb) (subCheck_sound hsub)) (checkRecBodies_sound hrest)
    · cases hrest

theorem checkCasesBranches_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} {branches : List (Nat × Expr)},
      checkCasesBranches Δ D tvars Γ adt tyArgs retTy branches = .ok () →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy branches
  | _, _, _, _, _, [], _ => .nil
  | _, _, adt, _, _, (vIdx, _) :: _, h => by
    unfold checkCasesBranches at h
    cases hvar : adt.variants[vIdx]? with
    | none => simp [hvar] at h
    | some vdecl =>
      simp only [hvar] at h
      obtain ⟨_, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        exact .cons hvar (.t_subsumption (synthExpr_sound hb) (subCheck_sound hsub)) (checkCasesBranches_sound hrest)
      · cases hrest

theorem checkCasesElse_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {Γ : List Ty} {adtId : Nat} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty}
      {scrut : Expr} {branches : List (Nat × Expr)} {elseBr : Option Expr},
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      WfTyList Δ tvars tyArgs = true →
      noSurfaceMethList tyArgs = true →
      WfTy Δ tvars retTy = true →
      HasType Δ D tvars Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ D tvars Γ adt tyArgs retTy branches →
      checkCasesElse Δ D tvars Γ adt.variants.length branches retTy elseBr = .ok () →
      HasType Δ D tvars Γ (.cases_ adtId tyArgs retTy scrut branches elseBr) retTy
  | _, _, _, _, _, _, _, _, none, hadt, hlen, hwfA, hnmA, hwfR, hscrut, hbrs, h => by
    unfold checkCasesElse at h
    split at h
    · rename_i hcov
      exact .t_cases_exhaustive hadt hlen hwfA hnmA hwfR hscrut hbrs hcov
    · cases h
  | _, _, _, _, _, _, _, _, some _, hadt, hlen, hwfA, hnmA, hwfR, hscrut, hbrs, h => by
    unfold checkCasesElse at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    split at hrest
    · rename_i hsub
      exact .t_cases_else hadt hlen hwfA hnmA hwfR hscrut hbrs
        (.t_subsumption (synthExpr_sound he) (subCheck_sound hsub))
    · cases hrest
end

private theorem checkDefList_sound {Δ : Adts} {D : Defs} :
    ∀ {ds : List DefEntry}, checkDefList Δ D ds = .ok () →
      ∀ d ∈ ds,
        isVal d.body = true ∧
        tvarFreeFrom 0 d.ty = true ∧
        WfTy Δ 0 d.ty = true ∧
        HasType Δ D 0 [] d.body d.ty
  | [], _, _, hd => by cases hd
  | _ :: _, h, d, hd => by
    unfold checkDefList at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨bTy, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        cases List.mem_cons.mp hd with
        | inl heq =>
          subst heq
          exact ⟨hcond.1.1.1, hcond.1.2, hcond.2, .t_subsumption (synthExpr_sound hb) (subCheck_sound hsub)⟩
        | inr hmem =>
          exact checkDefList_sound hrest d hmem
      · cases hrest
    · cases h

theorem checkProgram_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p := by
  unfold checkProgram at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true] at hp
    obtain ⟨_, hdefs, hrest⟩ := bind_ok_inv h
    obtain ⟨mainActual, hmain, hsubB⟩ := bind_ok_inv hrest
    split at hsubB
    · rename_i hsub
      exact ⟨hp.1.1, checkDefList_sound hdefs, .t_subsumption (synthExpr_sound hmain) (subCheck_sound hsub)⟩
    · cases hsubB
  · cases h

theorem synthCheck_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p :=
  checkProgram_sound h

end StaticPyret
