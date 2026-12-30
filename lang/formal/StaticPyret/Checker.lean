import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.PrimSig
import StaticPyret.Typing

namespace StaticPyret

def checkSigWf (Δ : Adts) (tvars : Nat) (ΓK ΓR : List (List ColKey)) : List RecSig → Bool
  | [] => true
  | (pbs, ps, rt) :: rest =>
    checkPolyBindersWf ΓK.length pbs &&
    (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR [] pbs
     WfTyList Δ tvars' ΓK' ΓR' ps && WfTy Δ tvars' ΓK' ΓR' rt) &&
    checkSigWf Δ tvars ΓK ΓR rest

def WfRefineValIndex (D : Defs) (valDepth : Nat) (arrowArities : List Nat) (allowUnres : Bool) : ValIndex → Bool
  | .global defIdx false => (D[defIdx]?).isSome
  | .global defIdx true =>
    match D[defIdx]? with
    | some d =>
      match unfoldRefineHead d.ty with
      | .ref _ => true
      | _ => false
    | none => false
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
  | .forall_ b | .forallKey _ b | .forallRow _ b | .ref b | .rawArray b =>
    WfRefineTy R D valDepth arrowArities allowUnres b
  | .mu b => WfRefineTy R D 0 [] allowUnres b
  | .tuple ts => WfRefineTyList R D valDepth arrowArities allowUnres ts
  | .record fs => WfRefineTyFields R D valDepth arrowArities allowUnres fs
  | .openRec s | .table s | .row s => WfRefineSchema R D valDepth arrowArities allowUnres s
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
  | (_, t) :: rest =>
    WfRefineTy R D valDepth arrowArities allowUnres t &&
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
  R.all (fun rd =>
    WfRefineTyList R D 0 [rd.valParamTys.length] false rd.valParamTys &&
    WfRefineTy R D 0 [rd.valParamTys.length] false rd.baseTy)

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
  | .deref inner =>
    match peelValArgExpr inner with
    | .gvar defIdx => some (.global defIdx true)
    | _ => none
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
  | .global defIdx isRef, e => extractArgValIdx e == some (.global defIdx isRef)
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
def checkInputAllocs (Δ : Adts) : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ => true
  | .lam _ body => checkInputAllocs Δ body
  | .recLam _ bodies _ _ => checkInputAllocsList Δ bodies
  | .letrec _ bodies body => checkInputAllocsList Δ bodies && checkInputAllocs Δ body
  | .methVal _ body => checkInputAllocs Δ body
  | .tyLam body => checkInputAllocs Δ body
  | .tyApp e _ => checkInputAllocs Δ e
  | .keyLam _ body => checkInputAllocs Δ body
  | .keyApp e _ => checkInputAllocs Δ e
  | .rowLam _ body => checkInputAllocs Δ body
  | .rowApp e _ => checkInputAllocs Δ e
  | .fold _ e => checkInputAllocs Δ e
  | .unfold e => checkInputAllocs Δ e
  | .tuple (some _) _ => false
  | .tuple none es => checkInputAllocsList Δ es
  | .tupleGet e _ => checkInputAllocs Δ e
  | .record (some _) _ => false
  | .record none fs => checkInputAllocsFields Δ fs
  | .recExtend base updates => checkInputAllocs Δ base && checkInputAllocsFields Δ updates
  | .instFields e _ => checkInputAllocs Δ e
  | .getField e _ => checkInputAllocs Δ e
  | .getFieldDirect e _ => checkInputAllocs Δ e
  | .rowLit (some _) _ => false
  | .rowLit none fs => checkInputAllocsFields Δ fs
  | .rowLit1 col val => checkInputAllocs Δ col && checkInputAllocs Δ val
  | .rowGet row col => checkInputAllocs Δ row && checkInputAllocs Δ col
  | .rowHas row col => checkInputAllocs Δ row && checkInputAllocs Δ col
  | .rowColCount row => checkInputAllocs Δ row
  | .rowColNameN row idx => checkInputAllocs Δ row && checkInputAllocs Δ idx
  | .tableLit (some _) _ _ _ => false
  | .tableLit none _ _ rows => checkInputAllocsRows Δ rows
  | .tableEmpty1 col _ => checkInputAllocs Δ col
  | .tableEmptyFromRow row => checkInputAllocs Δ row
  | .tableLen tbl => checkInputAllocs Δ tbl
  | .tableColCount tbl => checkInputAllocs Δ tbl
  | .tableColNameN tbl idx => checkInputAllocs Δ tbl && checkInputAllocs Δ idx
  | .tableRowN tbl idx => checkInputAllocs Δ tbl && checkInputAllocs Δ idx
  | .tableCell tbl rowIdx col =>
    checkInputAllocs Δ tbl && checkInputAllocs Δ rowIdx && checkInputAllocs Δ col
  | .tableCellIndex tbl rowIdx colIdx =>
    checkInputAllocs Δ tbl && checkInputAllocs Δ rowIdx && checkInputAllocs Δ colIdx
  | .tableRow tbl args => checkInputAllocs Δ tbl && checkInputAllocsList Δ args
  | .tableEmpty tbl => checkInputAllocs Δ tbl
  | .tableAddRow tbl row => checkInputAllocs Δ tbl && checkInputAllocs Δ row
  | .tableStack t1 t2 => checkInputAllocs Δ t1 && checkInputAllocs Δ t2
  | .tableHConcat t1 t2 => checkInputAllocs Δ t1 && checkInputAllocs Δ t2
  | .tableReplaceCol tbl col valsTbl =>
    checkInputAllocs Δ tbl && checkInputAllocs Δ col && checkInputAllocs Δ valsTbl
  | .tableDrop tbl col => checkInputAllocs Δ tbl && checkInputAllocs Δ col
  | .tableRename tbl oldCol newCol =>
    checkInputAllocs Δ tbl && checkInputAllocs Δ oldCol && checkInputAllocs Δ newCol
  | .tableSelect tbl colsExprs => checkInputAllocs Δ tbl && checkInputAllocsList Δ colsExprs
  | .refVal _ => false
  | .allocRef _ init => checkInputAllocs Δ init
  | .allocUninit _ => true
  | .deref e => checkInputAllocs Δ e
  | .setRef r v => checkInputAllocs Δ r && checkInputAllocs Δ v
  | .arrVal _ => false
  | .rawArrayLit _ elems => checkInputAllocsList Δ elems
  | .rawArrayOf _ init count => checkInputAllocs Δ init && checkInputAllocs Δ count
  | .rawArrayGet arr idx => checkInputAllocs Δ arr && checkInputAllocs Δ idx
  | .rawArraySet arr idx val =>
    checkInputAllocs Δ arr && checkInputAllocs Δ idx && checkInputAllocs Δ val
  | .rawArrayLen arr => checkInputAllocs Δ arr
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
  | .asTag _ s e => checkInputAllocs Δ s && checkInputAllocs Δ e
  | .app fn args => checkInputAllocs Δ fn && checkInputAllocsList Δ args
  | .primApp _ args => checkInputAllocsList Δ args
  | .eqStep _ _ _ args => checkInputAllocsList Δ args
  | .let_ _ val body => checkInputAllocs Δ val && checkInputAllocs Δ body
  | .if_ c t e => checkInputAllocs Δ c && checkInputAllocs Δ t && checkInputAllocs Δ e
  | .seq e1 e2 => checkInputAllocs Δ e1 && checkInputAllocs Δ e2
  | .sub e _ => checkInputAllocs Δ e
  | .tryCatch b h => checkInputAllocs Δ b && checkInputAllocs Δ h
  | .raise e => checkInputAllocs Δ e
  | .refineCast _ _ val cond => checkInputAllocs Δ val && checkInputAllocs Δ cond
  | .refineCheck _ _ _ _ => false

def checkInputAllocsList (Δ : Adts) : List Expr → Bool
  | [] => true
  | e :: es => checkInputAllocs Δ e && checkInputAllocsList Δ es

def checkInputAllocsFields (Δ : Adts) : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => checkInputAllocs Δ e && checkInputAllocsFields Δ fs

def checkInputAllocsRows (Δ : Adts) : List (List Expr) → Bool
  | [] => true
  | r :: rs => checkInputAllocsList Δ r && checkInputAllocsRows Δ rs

def checkInputAllocsBranches (Δ : Adts) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => checkInputAllocs Δ b && checkInputAllocsBranches Δ bs

def checkInputAllocsOpt (Δ : Adts) : Option Expr → Bool
  | none => true
  | some e => checkInputAllocs Δ e
end

def extractSingKeys : List Ty → Option (List ColKey)
  | [] => some []
  | .singStr k :: ts =>
    match extractSingKeys ts with
    | some ks => some (k :: ks)
    | none => none
  | _ :: _ => none

def allSubStr : List Ty → Bool
  | [] => true
  | t :: ts => strictSubCheck subCheckFuel t .str && allSubStr ts

def checkOpenOverrides (fuel : Nat) (sObj : Schema) : List (PString × Ty) → Bool
  | [] => true
  | (k, uTy) :: rest =>
    (match lookupColKey sObj.entries (.lit k) with
     | none => false
     | some tDecl =>
       if noSurfaceMeth uTy then
         strictSubCheck fuel uTy tDecl
       else
         match uTy with
         | .meth selfU fnTy =>
           strictValidSelfCheck fuel (.openRec sObj) selfU &&
           strictSubCheck fuel fnTy tDecl
         | _ => false) &&
    checkOpenOverrides fuel sObj rest

mutual
def synthExpr (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    Expr → Except String Ty
  | .bvar i =>
    match Γ[i]? with
    | some t => .ok t
    | none => .error "unbound bvar"
  | .gvar i =>
    match D[i]? with
    | some d =>
      if freeFrom 0 0 0 d.ty && SepTy [] [] d.ty then .ok d.ty
      else .error "open def type"
    | none => .error "unbound gvar"
  | .lit (.num _) => .ok .num
  | .lit (.str s) => .ok (.singStr (.lit s))
  | .lit (.bool _) => .ok .bool
  | .lit .nothing => .ok .nothing
  | .lam paramTys body =>
    if WfTyList Δ tvars ΓK ΓR paramTys && WfRefineTyList R D Γ.length [paramTys.length] true paramTys then do
      let m := paramTys.length
      let Γ_inner := paramTys.map (openArrowTy m 0) ++ Γ.map (shiftValTy m)
      let retTyInner ← synthExpr Δ R D tvars ΓK ΓR Γ_inner body
      .ok (.arrow paramTys (closeArrowTy m 0 retTyInner))
    else .error "ill-formed lam parameter types"
  | .recLam sig bodies idx pArgs =>
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig &&
       WfRefineSig R D Γ.length sig && WfRefinePolyArgs R D Γ.length [] true pArgs then
      match sig[idx]? with
      | some (pbs, ps, rt) =>
        match applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | some resTy => do
          let k := sig.length
          let Γ_rec := (sigRecTys sig).map (shiftValTy k) ++ Γ.map (shiftValTy k)
          checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec sig bodies
          .ok resTy
        | none => .error "rec-lam poly argument mismatch"
      | none => .error "rec-lam index out of bounds"
    else .error "rec-lam signature/body mismatch"
  | .letrec sig bodies body =>
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig &&
       WfRefineSig R D Γ.length sig then do
      let k := sig.length
      let Γ_rec := (sigRecTys sig).map (shiftValTy k) ++ Γ.map (shiftValTy k)
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec sig bodies
      let bodyTyInner ← synthExpr Δ R D tvars ΓK ΓR Γ_rec body
      .ok (exitValBindersInTy k .cov bodyTyInner)
    else .error "letrec signature/body mismatch"
  | .methVal selfTy fnBody =>
    if WfTy Δ tvars ΓK ΓR selfTy && WfRefineTy R D Γ.length [] true selfTy && validMethSelfTy selfTy then do
      let Γ_inner := shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)
      let fnTyInner ← synthExpr Δ R D tvars ΓK ΓR Γ_inner fnBody
      let fnTy := exitValBindersInTy 1 .cov fnTyInner
      if isCallableMethFnTy fnTy then
        .ok (.meth selfTy fnTy)
      else .error "ill-formed method body type"
    else .error "ill-formed method types"
  | .tyLam body =>
    if isPolySafe body then do
      let bodyTy ← synthExpr Δ R D (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) body
      .ok (.forall_ bodyTy)
    else .error "ty-lam body is not value-safe"
  | .tyApp e argTy =>
    if WfTy Δ tvars ΓK ΓR argTy && WfRefineTy R D Γ.length [] true argTy && noSurfaceMeth argTy then do
      let fnTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
      match unfoldRefineHead fnTy0 with
      | .forall_ bodyTy => .ok (substTy0 argTy bodyTy)
      | _ => .error "ty-app on non-forall type"
    else .error "ill-formed ty-app argument type"
  | .keyLam avoid body =>
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExpr Δ R D tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0)) body
      .ok (.forallKey avoid bodyTy)
    else .error "invalid key-lam"
  | .keyApp e k =>
    if WfColKey ΓK.length k then do
      let fnTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
      match unfoldRefineHead fnTy0 with
      | .forallKey avoid bodyTy =>
        if avoid.all (KeyApart ΓK k) then .ok (substKey0 k bodyTy)
        else .error "key-app apartness violation"
      | _ => .error "key-app on non-forall-key type"
    else .error "ill-formed key-app argument"
  | .rowLam avoid body =>
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExpr Δ R D tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) body
      .ok (.forallRow avoid bodyTy)
    else .error "invalid row-lam"
  | .rowApp e sch =>
    if WfSchema Δ tvars ΓK ΓR sch && WfRefineSchema R D Γ.length [] true sch && !sch.ordered then do
      let fnTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
      match unfoldRefineHead fnTy0 with
      | .forallRow avoid bodyTy =>
        if avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) then
          .ok (substRow0 sch bodyTy)
        else .error "row-app apartness violation"
      | _ => .error "row-app on non-forall-row type"
    else .error "ill-formed row-app argument"
  | .fold muTy e =>
    match muTy with
    | .mu body =>
      if WfTy Δ tvars ΓK ΓR (.mu body) && WfRefineTy R D Γ.length [] true (.mu body) then do
        let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
        if strictSubCheck subCheckFuel eTy (substTy0 (.mu body) body) then
          .ok (.mu body)
        else .error "fold body type mismatch"
      else .error "ill-formed mu type in fold"
    | _ => .error "fold target must be mu type"
  | .unfold e => do
    let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
    match unfoldRefineHead eTy0 with
    | .mu body => .ok (substTy0 (.mu body) body)
    | _ => .error "unfold on non-mu type"
  | .tuple _ es => do
    let ts ← synthTupleList Δ R D tvars ΓK ΓR Γ es
    .ok (.tuple ts)
  | .tupleGet e idx => do
    let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
    match unfoldRefineHead eTy0 with
    | .tuple ts =>
      match ts[idx]? with
      | some t => .ok t
      | none => .error "tuple index out of bounds"
    | _ => .error "tuple-get on non-tuple type"
  | .record _ fs =>
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldList Δ R D tvars ΓK ΓR Γ fs
      .ok (.record fts)
    else .error "duplicate field in record literal"
  | .recExtend base updates =>
    if distinctStrings (updates.map Prod.fst) then do
      let baseTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ base
      let updTys ← synthFieldList Δ R D tvars ΓK ΓR Γ updates
      match unfoldRefineHead baseTy0 with
      | .record baseFs =>
        .ok (.record (recExtendFields baseFs updTys))
      | .openRec s =>
        if !isSlushTail s.tail && checkOpenOverrides subCheckFuel (s.withOrdered false) updTys then
          .ok (.openRec (s.withOrdered false))
        else .error "invalid rec-extend on open record"
      | _ => .error "rec-extend on non-record type"
    else .error "duplicate field in rec-extend"
  | .instFields e insts =>
    if distinctStrings (insts.map Prod.fst) &&
       checkFieldInstsWf Δ tvars ΓK ΓR insts &&
       WfRefineFieldInsts R D Γ.length [] true insts then do
      let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
      match unfoldRefineHead eTy0 with
      | .record fts =>
        if distinctStrings (fts.map Prod.fst) && checkInstTargetsInRecord fts insts then
          match applyInstFieldTys Δ tvars ΓK ΓR insts fts with
          | some outFts => .ok (.record outFts)
          | none => .error "invalid inst-fields instantiation"
        else .error "unknown inst-fields target"
      | _ => .error "inst-fields on non-record"
    else .error "duplicate or ill-formed field in inst-fields"
  | .getField e k => do
    let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
    match unfoldRefineHead eTy0 with
    | .record fts =>
      match lookupField fts k with
      | some t =>
        if noSurfaceMeth t then .ok t
        else
          match t with
          | .meth selfTy fnTy =>
            if strictValidSelfCheck subCheckFuel (.record fts) selfTy then
              .ok fnTy
            else .error "invalid self type in method projection"
          | _ => .error "cannot project method union without coercion"
      | none => .error "missing record field"
    | .openRec s =>
      match lookupColKey s.entries (.lit k) with
      | some t =>
        if noSurfaceMeth t then .ok t
        else .error "surface method in open record"
      | none => .error "missing open-record field"
    | _ => .error "get-field on non-record type"
  | .getFieldDirect e k => do
    let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
    match unfoldRefineHead eTy0 with
    | .record fts =>
      match lookupField fts k with
      | some t =>
        if nonMethFieldTy t then .ok t
        else .error "get-field-direct requires non-method field type"
      | none => .error "missing record field"
    | .openRec s =>
      match lookupColKey s.entries (.lit k) with
      | some t =>
        if nonMethFieldTy t then .ok t
        else .error "get-field-direct requires non-method field type"
      | none => .error "missing open-record field"
    | _ => .error "get-field-direct on non-record type"
  | .rowLit _ fs =>
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldList Δ R D tvars ΓK ΓR Γ fs
      if noSurfaceMethFields fts then
        .ok (.row (.mk (fts.map (fun (k, t) => (.lit k, t))) .closed false))
      else .error "method in row literal"
    else .error "duplicate column in row literal"
  | .rowLit1 col val => do
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    let valTy ← synthExpr Δ R D tvars ΓK ΓR Γ val
    if noSurfaceMeth valTy then
      match colTy with
      | .singStr k => .ok (.row (.mk [(k, valTy)] .closed false))
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          .ok (.row (.mk [] (.slush valTy) false))
        else .error "row-lit-1 column must be string"
    else .error "method in row-lit-1"
  | .rowGet row col => do
    let rowTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ row
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    match unfoldRefineHead rowTy0 with
    | .row s =>
      match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
      | some t => .ok t
      | none =>
        match slushApartTy ΓK ΓR colTy s with
        | some u => .ok u
        | none =>
          if strictSubCheck subCheckFuel colTy .str then
            match s.tail with
            | .slush u => .ok (schemaSlushRetTy s u)
            | _ => .error "row-get dynamic lookup requires slush row"
          else .error "row-get column must be string"
    | _ => .error "row-get on non-row"
  | .rowHas row col => do
    let rowTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ row
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    match unfoldRefineHead rowTy0 with
    | .row _ =>
      if strictSubCheck subCheckFuel colTy .str then .ok .bool
      else .error "row-has column must be string"
    | _ => .error "row-has on non-row"
  | .rowColCount row => do
    let rowTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ row
    match unfoldRefineHead rowTy0 with
    | .row _ => .ok .num
    | _ => .error "row-col-count on non-row"
  | .rowColNameN row idx => do
    let rowTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ row
    let idxTy ← synthExpr Δ R D tvars ΓK ΓR Γ idx
    match unfoldRefineHead rowTy0 with
    | .row _ =>
      if strictSubCheck subCheckFuel idxTy .num then .ok .str
      else .error "row-col-name-n index must be num"
    | _ => .error "row-col-name-n on non-row"
  | .tableLit _ cols hintTys rows =>
    if distinctStrings cols && cols.length == hintTys.length &&
       WfTyList Δ tvars ΓK ΓR hintTys && WfRefineTyList R D Γ.length [] true hintTys &&
       noSurfaceMethList hintTys then do
      checkTableRows Δ R D tvars ΓK ΓR Γ rows hintTys
      .ok (.table (.mk ((cols.zip hintTys).map (fun (c, t) => (.lit c, t))) .closed true))
    else .error "ill-formed table literal"
  | .tableEmpty1 col valTy =>
    if WfTy Δ tvars ΓK ΓR valTy && WfRefineTy R D Γ.length [] true valTy && noSurfaceMeth valTy then do
      let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
      match colTy with
      | .singStr k => .ok (.table (.mk [(k, valTy)] .closed true))
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          .ok (.table (.mk [] (.slush valTy) false))
        else .error "table-empty-1 column must be string"
    else .error "ill-formed table-empty-1 value type"
  | .tableEmptyFromRow row => do
    let rowTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ row
    match unfoldRefineHead rowTy0 with
    | .row s => .ok (.table (s.withOrdered false))
    | _ => .error "table-empty-from-row on non-row"
  | .tableLen tbl => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    match unfoldRefineHead tblTy0 with
    | .table _ => .ok .num
    | _ => .error "table-len on non-table"
  | .tableColCount tbl => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    match unfoldRefineHead tblTy0 with
    | .table _ => .ok .num
    | _ => .error "table-col-count on non-table"
  | .tableColNameN tbl idx => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let idxTy ← synthExpr Δ R D tvars ΓK ΓR Γ idx
    match unfoldRefineHead tblTy0 with
    | .table _ =>
      if strictSubCheck subCheckFuel idxTy .num then .ok .str
      else .error "table-col-name-n index must be num"
    | _ => .error "table-col-name-n on non-table"
  | .tableRowN tbl idx => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let idxTy ← synthExpr Δ R D tvars ΓK ΓR Γ idx
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel idxTy .num then .ok (.row (s.withOrdered false))
      else .error "table-row-n index must be num"
    | _ => .error "table-row-n on non-table"
  | .tableCell tbl rowIdx col => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let rowIdxTy ← synthExpr Δ R D tvars ΓK ΓR Γ rowIdx
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowIdxTy .num then
        match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
        | some t => .ok t
        | none =>
          match slushApartTy ΓK ΓR colTy s with
          | some u => .ok u
          | none =>
            if strictSubCheck subCheckFuel colTy .str then
              match s.tail with
              | .slush u => .ok (schemaSlushRetTy s u)
              | _ => .error "table-cell dynamic lookup requires slush table"
            else .error "table-cell column must be string"
      else .error "table-cell row index must be num"
    | _ => .error "table-cell on non-table"
  | .tableCellIndex tbl rowIdx colIdx => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let rowIdxTy ← synthExpr Δ R D tvars ΓK ΓR Γ rowIdx
    let colIdxTy ← synthExpr Δ R D tvars ΓK ΓR Γ colIdx
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowIdxTy .num && strictSubCheck subCheckFuel colIdxTy .num then
        .ok (schemaAllColsTy s)
      else .error "table-cell-index indices must be num"
    | _ => .error "table-cell-index on non-table"
  | .tableRow tbl args => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    match unfoldRefineHead tblTy0 with
    | .table (.mk es .closed true) =>
      checkArgList Δ R D tvars ΓK ΓR Γ args (es.map Prod.snd)
      .ok (.row (.mk es .closed false))
    | _ => .error "table-row requires ordered closed table"
  | .tableEmpty tbl => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    match unfoldRefineHead tblTy0 with
    | .table s => .ok (.table s)
    | _ => .error "table-empty on non-table"
  | .tableAddRow tbl row => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let rowTy ← synthExpr Δ R D tvars ΓK ΓR Γ row
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowTy (.row (s.withOrdered false)) then
        .ok (.table s)
      else .error "table-add-row schema mismatch"
    | _ => .error "table-add-row on non-table"
  | .tableStack t1 t2 => do
    let ty1_0 ← synthExpr Δ R D tvars ΓK ΓR Γ t1
    let ty2_0 ← synthExpr Δ R D tvars ΓK ΓR Γ t2
    match unfoldRefineHead ty1_0, unfoldRefineHead ty2_0 with
    | .table s1, .table s2 =>
      if strictSubCheck subCheckFuel (.table s2) (.table s1) then
        .ok (.table s1)
      else if strictSubCheck subCheckFuel (.table (s2.withOrdered false)) (.table (s1.withOrdered false)) then
        .ok (.table (s1.withOrdered false))
      else .error "table-stack schema mismatch"
    | _, _ => .error "table-stack on non-table"
  | .tableHConcat t1 t2 => do
    let ty1_0 ← synthExpr Δ R D tvars ΓK ΓR Γ t1
    let ty2_0 ← synthExpr Δ R D tvars ΓK ΓR Γ t2
    match unfoldRefineHead ty1_0, unfoldRefineHead ty2_0 with
    | .table s1, .table s2 =>
      match s2 with
      | .mk es2 .closed ord2 =>
        if !isSlushTail s1.tail && es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) then
          .ok (.table (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)))
        else if isSlushTail s1.tail then
          let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy (.mk es2 .closed ord2)]
          .ok (.table (.mk s1.entries (.slush slushTy) false))
        else .error "table-hconcat schema apartness mismatch"
      | s2' =>
        if isSlushTail s1.tail || isSlushTail s2'.tail then
          let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy s2']
          .ok (.table (.mk s1.entries (.slush slushTy) false))
        else .error "table-hconcat requires closed right table or slush"
    | _, _ => .error "table-hconcat on non-table"
  | .tableReplaceCol tbl col valsTbl => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    let valsTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ valsTbl
    match unfoldRefineHead tblTy0, unfoldRefineHead valsTy0 with
    | .table s, .table sv =>
      match colTy, sv with
      | .singStr k, .mk [(kv, vTy)] .closed _ =>
        if (lookupColKey s.entries k).isSome then
          .ok (.table (.mk (replaceColEntries k vTy s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy (.mk [(kv, vTy)] .closed false)]
            .ok (.table (.mk [] (.slush slushTy) false))
          | _ => .error "table-replace-col unknown column"
      | _, _ =>
        if strictSubCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv]
            .ok (.table (.mk [] (.slush slushTy) false))
          | _ => .error "table-replace-col dynamic requires slush table"
        else .error "table-replace-col invalid column or vals table"
    | _, _ => .error "table-replace-col on non-table"
  | .tableDrop tbl col => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let colTy ← synthExpr Δ R D tvars ΓK ΓR Γ col
    match unfoldRefineHead tblTy0 with
    | .table s =>
      match colTy with
      | .singStr k =>
        if (lookupColKey s.entries k).isSome then
          .ok (.table (.mk (dropColEntries k s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-drop unknown column"
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-drop dynamic requires slush table"
        else .error "table-drop column must be string"
    | _ => .error "table-drop on non-table"
  | .tableRename tbl oldCol newCol => do
    let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
    let oldTy ← synthExpr Δ R D tvars ΓK ΓR Γ oldCol
    let newTy ← synthExpr Δ R D tvars ΓK ΓR Γ newCol
    match unfoldRefineHead tblTy0 with
    | .table s =>
      match oldTy, newTy with
      | .singStr kOld, .singStr kNew =>
        if (lookupColKey s.entries kOld).isSome && KeyApartFromSchema ΓK ΓR kNew s then
          .ok (.table (.mk (renameColEntries kOld kNew s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-rename invalid columns"
      | _, _ =>
        if strictSubCheck subCheckFuel oldTy .str && strictSubCheck subCheckFuel newTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-rename dynamic requires slush table"
        else .error "table-rename columns must be string"
    | _ => .error "table-rename on non-table"
  | .tableSelect tbl colsExprs =>
    if !colsExprs.isEmpty then do
      let tblTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ tbl
      let colTys ← synthTupleList Δ R D tvars ΓK ΓR Γ colsExprs
      match unfoldRefineHead tblTy0 with
      | .table s =>
        match extractSingKeys colTys with
        | some ks =>
          match selectLookupCols s.entries ks with
          | some outEs =>
            if pairwiseKeyApart ΓK ks then
              .ok (.table (.mk outEs .closed true))
            else .error "table-select duplicate columns"
          | none =>
            match s.tail with
            | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => .error "table-select unknown column"
        | none =>
          if allSubStr colTys then
            match s.tail with
            | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => .error "table-select dynamic requires slush table"
          else .error "table-select columns must be string"
      | _ => .error "table-select on non-table"
    else .error "table-select requires non-empty column list"
  | .refVal _ => .error "forged ref-val in surface syntax"
  | .allocRef ty init =>
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty && noSurfaceMeth ty then do
      let initTy ← synthExpr Δ R D tvars ΓK ΓR Γ init
      if strictSubCheck subCheckFuel initTy ty then .ok (.ref ty)
      else .error "alloc-ref initial value type mismatch"
    else .error "ill-formed alloc-ref type"
  | .allocUninit ty =>
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty && noSurfaceMeth ty then .ok (.ref ty)
    else .error "ill-formed alloc-uninit type"
  | .deref e => do
    let eTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ e
    match unfoldRefineHead eTy0 with
    | .ref ty => .ok ty
    | _ => .error "deref on non-ref type"
  | .setRef r v => do
    let rTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ r
    let vTy ← synthExpr Δ R D tvars ΓK ΓR Γ v
    match unfoldRefineHead rTy0 with
    | .ref ty =>
      if strictSubCheck subCheckFuel vTy ty then .ok .nothing
      else .error "set-ref value type mismatch"
    | _ => .error "set-ref on non-ref type"
  | .arrVal _ => .error "forged arr-val in surface syntax"
  | .rawArrayLit elemTy elems =>
    if WfTy Δ tvars ΓK ΓR elemTy && WfRefineTy R D Γ.length [] true elemTy && noSurfaceMeth elemTy then do
      checkArgList Δ R D tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy)
      .ok (.rawArray elemTy)
    else .error "ill-formed raw-array-lit element type"
  | .rawArrayOf elemTy init count =>
    if WfTy Δ tvars ΓK ΓR elemTy && WfRefineTy R D Γ.length [] true elemTy && noSurfaceMeth elemTy then do
      let initTy ← synthExpr Δ R D tvars ΓK ΓR Γ init
      let countTy ← synthExpr Δ R D tvars ΓK ΓR Γ count
      if strictSubCheck subCheckFuel initTy elemTy && strictSubCheck subCheckFuel countTy .num then
        .ok (.rawArray elemTy)
      else .error "raw-array-of argument type mismatch"
    else .error "ill-formed raw-array-of element type"
  | .rawArrayGet arr idx => do
    let arrTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ arr
    let idxTy ← synthExpr Δ R D tvars ΓK ΓR Γ idx
    match unfoldRefineHead arrTy0 with
    | .rawArray elemTy =>
      if strictSubCheck subCheckFuel idxTy .num then .ok elemTy
      else .error "raw-array-get index must be num"
    | _ => .error "raw-array-get on non-raw-array"
  | .rawArraySet arr idx val => do
    let arrTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ arr
    let idxTy ← synthExpr Δ R D tvars ΓK ΓR Γ idx
    let valTy ← synthExpr Δ R D tvars ΓK ΓR Γ val
    match unfoldRefineHead arrTy0 with
    | .rawArray elemTy =>
      if strictSubCheck subCheckFuel idxTy .num && strictSubCheck subCheckFuel valTy elemTy then
        .ok (.rawArray elemTy)
      else .error "raw-array-set argument type mismatch"
    | _ => .error "raw-array-set on non-raw-array"
  | .rawArrayLen arr => do
    let arrTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ arr
    match unfoldRefineHead arrTy0 with
    | .rawArray _ => .ok .num
    | _ => .error "raw-array-len on non-raw-array"
  | .adtCtor adtId varIdx tyArgs _ args =>
    match Δ[adtId]? with
    | some adt =>
      match adt.variants[varIdx]? with
      | some vdecl =>
        if tyArgs.length == adt.variances.length then
          if WfTyList Δ tvars ΓK ΓR tyArgs && WfRefineTyList R D Γ.length [] true tyArgs &&
             noSurfaceMethList tyArgs then do
            checkArgList Δ R D tvars ΓK ΓR Γ args (instantiateVariantFields vdecl tyArgs)
            .ok (.data adtId (adt.variances.zip tyArgs))
          else .error "ill-formed adt-ctor type arguments"
        else .error "adt-ctor type argument arity mismatch"
      | none => .error "adt-ctor variant index out of bounds"
    | none => .error "adt-ctor unknown adt id"
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    match Δ[adtId]? with
    | some adt =>
      if tyArgs.length == adt.variances.length then
        if WfTyList Δ tvars ΓK ΓR tyArgs && WfRefineTyList R D Γ.length [] true tyArgs &&
           noSurfaceMethList tyArgs && WfTy Δ tvars ΓK ΓR retTy &&
           WfRefineTy R D Γ.length [] true retTy then do
          let sTy ← synthExpr Δ R D tvars ΓK ΓR Γ scrut
          if strictSubCheck subCheckFuel sTy (.data adtId (adt.variances.zip tyArgs)) then do
            checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy branches
            checkCasesElse Δ R D tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr
            .ok retTy
          else .error "cases scrutinee type mismatch"
        else .error "ill-formed cases types"
      else .error "cases type argument arity mismatch"
    | none => .error "cases unknown adt id"
  | .isAdt adtId e =>
    if adtId < Δ.length then do
      let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
      if noSurfaceMeth eTy then .ok .bool
      else .error "is-adt on bare method"
    else .error "is-adt unknown adt id"
  | .isVariant adtId varIdx e =>
    match Δ[adtId]? with
    | some adt =>
      if varIdx < adt.variants.length then do
        let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
        if noSurfaceMeth eTy then .ok .bool
        else .error "is-variant on bare method"
      else .error "is-variant unknown variant index"
    | none => .error "is-variant unknown adt id"
  | .asTag tag s e =>
    if validGroundTag Δ tag then do
      let sTy ← synthExpr Δ R D tvars ΓK ΓR Γ s
      let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
      if noSurfaceMeth sTy && strictSubCheck subCheckFuel eTy tag.toTy then
        .ok tag.toTy
      else .error "as-tag fallback type mismatch"
    else .error "as-tag invalid ground tag"
  | .app fn args => do
    let fnTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ fn
    match unfoldRefineHead fnTy0 with
    | .arrow paramTys retTy => do
      let actuals := args.map extractArgValIdx
      let instParamTys := substArrowParamsInTyList actuals 0 .contra paramTys
      checkArgList Δ R D tvars ΓK ΓR Γ args instParamTys
      .ok (substArrowParamsInTy actuals 0 .cov retTy)
    | _ => .error "application of non-arrow type"
  | .primApp p args =>
    match isStructEq2Prim p with
    | some isNow =>
      match args with
      | [e1, e2] => do
        let t1 ← synthExpr Δ R D tvars ΓK ΓR Γ e1
        let t2 ← synthExpr Δ R D tvars ΓK ΓR Γ e2
        if (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) && noSurfaceMeth t1 && noSurfaceMeth t2 then
          .ok .bool
        else .error "structural equality prim requires unhooked non-method operand"
      | _ => .error "structural equality prim arity mismatch"
    | none =>
      match isStructWithin3Prim p with
      | some isNow =>
        match args with
        | [tol, e1, e2] => do
          let tolTy ← synthExpr Δ R D tvars ΓK ΓR Γ tol
          let t1 ← synthExpr Δ R D tvars ΓK ΓR Γ e1
          let t2 ← synthExpr Δ R D tvars ΓK ΓR Γ e2
          if strictSubCheck subCheckFuel tolTy .num &&
             (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) &&
             noSurfaceMeth t1 && noSurfaceMeth t2 then
            .ok .bool
          else .error "structural within prim requires num tolerance and unhooked non-method operand"
        | _ => .error "structural within prim arity mismatch"
      | none => do
        let dp := δ_ty p
        checkArgList Δ R D tvars ΓK ΓR Γ args dp.1
        .ok dp.2
  | .eqStep sId rId mId args =>
    if isEqStepAdt Δ sId rId mId then do
      checkArgList Δ R D tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num]
      .ok (.data sId [])
    else .error "invalid eq-step protocol adts"
  | .let_ ty val body =>
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty then do
      let valTy ← synthExpr Δ R D tvars ΓK ΓR Γ val
      if strictSubCheck subCheckFuel valTy ty then do
        let Γ_inner := shiftValTy 1 ty :: Γ.map (shiftValTy 1)
        let bodyTyInner ← synthExpr Δ R D tvars ΓK ΓR Γ_inner body
        .ok (exitValBindersInTy 1 .cov bodyTyInner)
      else .error "let binding type mismatch"
    else .error "ill-formed let annotation"
  | .if_ cond tBr eBr => do
    let cTy ← synthExpr Δ R D tvars ΓK ΓR Γ cond
    if strictSubCheck subCheckFuel cTy .bool then
      let tTy ← synthExpr Δ R D tvars ΓK ΓR Γ tBr
      let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ eBr
      if strictSubCheck subCheckFuel tTy eTy then .ok eTy
      else if strictSubCheck subCheckFuel eTy tTy then .ok tTy
      else .ok (.union tTy eTy)
    else .error "if condition must be bool"
  | .seq e1 e2 => do
    let _ ← synthExpr Δ R D tvars ΓK ΓR Γ e1
    synthExpr Δ R D tvars ΓK ΓR Γ e2
  | .sub e T =>
    if WfTy Δ tvars ΓK ΓR T && WfRefineTy R D Γ.length [] true T then do
      let S ← synthExpr Δ R D tvars ΓK ΓR Γ e
      if strictSubCheck subCheckFuel S T then .ok T
      else .error "invalid subtype coercion"
    else .error "ill-formed target type in sub"
  | .tryCatch body handler => do
    let bTy ← synthExpr Δ R D tvars ΓK ΓR Γ body
    let hTy0 ← synthExpr Δ R D tvars ΓK ΓR Γ handler
    match unfoldRefineHead hTy0 with
    | .arrow [p1, p2] rTy =>
      if strictSubCheck subCheckFuel .str p1 && strictSubCheck subCheckFuel .top p2 then
        if strictSubCheck subCheckFuel bTy rTy then .ok rTy
        else if strictSubCheck subCheckFuel rTy bTy then .ok bTy
        else .ok (.union bTy rTy)
      else .error "try-catch handler parameter type mismatch"
    | _ => .error "try-catch handler must be 2-arg arrow"
  | .raise e => do
    let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
    if noSurfaceMeth eTy then .ok .bot
    else .error "raise on bare method"
  | .refineCast ty _ val cond =>
    match ty with
    | .refine rId args valArgs unfolded =>
      if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] false ty then
        match R[rId]? with
        | some rd =>
          if checkRefineCastCond rd (args.map Prod.snd) valArgs cond then do
            let valTy ← synthExpr Δ R D tvars ΓK ΓR Γ val
            if strictSubCheck subCheckFuel valTy unfolded then do
              let Γ_cond := shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)
              let condTy ← synthExpr Δ R D tvars ΓK ΓR Γ_cond cond
              if strictSubCheck subCheckFuel condTy .bool then .ok ty
              else .error "refine-cast predicate must return bool"
            else .error "refine-cast value type mismatch"
          else .error "refine-cast predicate expression mismatch"
        | none => .error "refine-cast unknown refine id"
      else .error "ill-formed refine-cast target type"
    | _ => .error "refine-cast target must be a refine type"
  | .refineCheck _ _ _ _ => .error "forged refine-check in surface syntax"

def synthTupleList (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → Except String (List Ty)
  | [] => .ok []
  | e :: es => do
    let t ← synthExpr Δ R D tvars ΓK ΓR Γ e
    let ts ← synthTupleList Δ R D tvars ΓK ΓR Γ es
    .ok (t :: ts)

def synthFieldList (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (PString × Expr) → Except String (List (PString × Ty))
  | [] => .ok []
  | (k, e) :: fs => do
    let t ← synthExpr Δ R D tvars ΓK ΓR Γ e
    let fts ← synthFieldList Δ R D tvars ΓK ΓR Γ fs
    .ok ((k, t) :: fts)

def checkArgList (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → List Ty → Except String Unit
  | [], [] => .ok ()
  | e :: es, t :: ts => do
    let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ e
    if strictSubCheck subCheckFuel eTy t then
      checkArgList Δ R D tvars ΓK ΓR Γ es ts
    else .error "argument type mismatch"
  | _, _ => .error "argument arity mismatch"

def checkTableRows (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (List Expr) → List Ty → Except String Unit
  | [], _ => .ok ()
  | r :: rs, colTys => do
    checkArgList Δ R D tvars ΓK ΓR Γ r colTys
    checkTableRows Δ R D tvars ΓK ΓR Γ rs colTys

def checkRecBodies (Δ : Adts) (R : Refines) (D : Defs) (k : Nat) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty)
    (ss : List RecSig) : List Expr → Except String Unit
  | [] =>
    match ss with
    | [] => .ok ()
    | _ :: _ => .error "recursive signature/body arity mismatch"
  | b :: bs =>
    match ss with
    | [] => .error "recursive signature/body arity mismatch"
    | (pbs, ps, rt) :: restS => do
      let (tvars', ΓK', ΓR', Γ_rec') := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
      let m := ps.length
      let ps_inner := (ps.map (shiftValTy k)).map (openArrowTy m 0)
      let rt_inner := openArrowTy m 0 (shiftValTy k rt)
      let Γ_body := ps_inner ++ Γ_rec'.map (shiftValTy m)
      let bTy ← synthExpr Δ R D tvars' ΓK' ΓR' Γ_body b
      if strictSubCheck subCheckFuel bTy rt_inner then
        checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec restS bs
      else .error "recursive function body type mismatch"

def checkCasesBranches (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (adt : AdtDecl) (tyArgs : List Ty) (retTy : Ty) : List (Nat × Expr) → Except String Unit
  | [] => .ok ()
  | (vIdx, body) :: rest =>
    match adt.variants[vIdx]? with
    | some vdecl => do
      let inst := instantiateVariantFields vdecl tyArgs
      let m := inst.length
      let Γ_br := inst.map (shiftValTy m) ++ Γ.map (shiftValTy m)
      let bTy ← synthExpr Δ R D tvars ΓK ΓR Γ_br body
      if strictSubCheck subCheckFuel bTy (shiftValTy m retTy) then
        checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy rest
      else .error "cases branch return type mismatch"
    | none => .error "cases branch variant index out of bounds"

def checkCasesElse (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (numVars : Nat) (branches : List (Nat × Expr)) (retTy : Ty) : Option Expr → Except String Unit
  | none =>
    if branchesCoverAll numVars branches then .ok ()
    else .error "non-exhaustive cases without else branch"
  | some elseE => do
    let eTy ← synthExpr Δ R D tvars ΓK ΓR Γ elseE
    if strictSubCheck subCheckFuel eTy retTy then .ok ()
    else .error "cases else branch type mismatch"
end

@[inline] private def applyLetExit (k : Nat) (t : Ty) : Ty :=
  if k == 0 then t else exitValBindersInTy k .cov t

@[inline] private def applyLetExitExcept (k : Nat) : Except String Ty → Except String Ty
  | .error err => .error err
  | .ok t => .ok (applyLetExit k t)

private theorem applyLetExitExcept_zero (x : Except String Ty) :
    applyLetExitExcept 0 x = x := by
  cases x <;> rfl

private theorem exitValBindersInFields_fst (k : Nat) (pol : EscapePol) :
    ∀ (fs : List (PString × Ty)), (exitValBindersInFields k pol fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (nm, _) :: rest => congrArg (nm :: ·) (exitValBindersInFields_fst k pol rest)

private theorem valArgs_escapes_mono {k1 k2 : Nat} :
    ∀ {vas : List ValIndex},
      vas.any (fun | ValIndex.local i => decide (i < k2) | _ => false) = true →
      vas.any (fun | ValIndex.local i => decide (i < k1 + k2) | _ => false) = true
  | [], h => by cases h
  | .local i :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    rcases h with hlt | htl
    · exact Or.inl (by omega)
    · exact Or.inr (valArgs_escapes_mono htl)
  | .global _ _ :: rest, h | .param _ _ :: rest, h | .unres :: rest, h => by
    simp only [List.any_cons, Bool.false_or] at h ⊢
    exact valArgs_escapes_mono (vas := rest) h

private theorem valArgs_escapes_after_sub (k1 k2 : Nat) :
    ∀ (vas : List ValIndex),
      vas.any (fun | ValIndex.local i => decide (i < k2) | _ => false) = false →
      (vas.map (fun | ValIndex.local i => if i < k2 then ValIndex.unres else ValIndex.local (i - k2) | vi => vi)).any
        (fun | ValIndex.local j => decide (j < k1) | _ => false) =
      vas.any (fun | ValIndex.local i => decide (i < k1 + k2) | _ => false)
  | [], _ => rfl
  | .local i :: rest, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    have hni : ¬ (i < k2) := h.1
    have hdec : decide (i - k2 < k1) = decide (i < k1 + k2) := by
      by_cases h1 : i - k2 < k1
      · rw [decide_eq_true h1, decide_eq_true (by omega)]
      · rw [decide_eq_false h1, decide_eq_false (by omega)]
    simp only [List.map_cons, hni, ↓reduceIte, List.any_cons, hdec,
      valArgs_escapes_after_sub k1 k2 rest h.2]
  | .global _ _ :: rest, h | .param _ _ :: rest, h | .unres :: rest, h => by
    simp only [List.any_cons, Bool.false_or] at h
    simp only [List.map_cons, List.any_cons, Bool.false_or]
    exact valArgs_escapes_after_sub k1 k2 rest h

private theorem valIndex_exit_comp (k1 k2 : Nat) :
    ∀ (vi : ValIndex),
      (match (match vi with | ValIndex.local i => if i < k2 then ValIndex.unres else ValIndex.local (i - k2) | v => v) with
       | ValIndex.local j => if j < k1 then ValIndex.unres else ValIndex.local (j - k1)
       | v => v) =
      (match vi with
       | ValIndex.local i => if i < k1 + k2 then ValIndex.unres else ValIndex.local (i - (k1 + k2))
       | v => v)
  | .local i => by
    by_cases h2 : i < k2
    · have h12 : i < k1 + k2 := by omega
      simp only [h2, h12, ↓reduceIte]
    · by_cases h1 : i - k2 < k1
      · have h12 : i < k1 + k2 := by omega
        simp only [h2, h1, h12, ↓reduceIte]
      · have h12 : ¬ (i < k1 + k2) := by omega
        have hsub : i - k2 - k1 = i - (k1 + k2) := by omega
        simp only [h2, h1, h12, hsub, ↓reduceIte]
  | .global _ _ | .param _ _ | .unres => rfl

private theorem valArgs_exit_map_comp (k1 k2 : Nat) :
    ∀ (vas : List ValIndex),
      (vas.map (fun | ValIndex.local i => if i < k2 then ValIndex.unres else ValIndex.local (i - k2) | v => v)).map
        (fun | ValIndex.local j => if j < k1 then ValIndex.unres else ValIndex.local (j - k1) | v => v) =
      vas.map (fun | ValIndex.local i => if i < k1 + k2 then ValIndex.unres else ValIndex.local (i - (k1 + k2)) | v => v)
  | [] => rfl
  | vi :: rest => by
    simp only [List.map_cons]
    rw [valIndex_exit_comp k1 k2 vi, valArgs_exit_map_comp k1 k2 rest]

mutual
private theorem exitValBindersInTy_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (t : Ty),
      exitValBindersInTy k1 pol (exitValBindersInTy k2 pol t) = exitValBindersInTy (k1 + k2) pol t
  | _, .num | _, .str | _, .singStr _ | _, .bool | _, .nothing | _, .top | _, .bot | _, .tvar _ | _, .mu _ => rfl
  | pol, .arrow ps r => by
    simp [exitValBindersInTy, exitValBindersInTyList_add, exitValBindersInTy_add k1 k2 pol r]
  | pol, .meth s fn => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 (flipEscapePol pol) s, exitValBindersInTy_add k1 k2 pol fn]
  | pol, .forall_ b => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 pol b]
  | pol, .forallKey av b => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 pol b]
  | pol, .forallRow av b => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 pol b]
  | pol, .tuple ts => by
    simp [exitValBindersInTy, exitValBindersInTyList_add k1 k2 pol ts]
  | pol, .record fs => by
    by_cases hd : distinctStrings (fs.map Prod.fst) = true
    · simp [exitValBindersInTy, hd, exitValBindersInFields_fst, exitValBindersInFields_add k1 k2 pol fs]
    · simp [exitValBindersInTy, hd]
  | _, .openRec (.mk es tl ord) => by
    cases ord with
    | true => rfl
    | false =>
      cases tl with
      | slush _ => rfl
      | closed =>
        exact congrArg (fun x => Ty.openRec (.mk x .closed false))
          (exitValBindersInKeyFields_add k1 k2 .inv es)
      | rvar r =>
        exact congrArg (fun x => Ty.openRec (.mk x (.rvar r) false))
          (exitValBindersInKeyFields_add k1 k2 .inv es)
  | pol, .table s => by
    simp [exitValBindersInTy, exitValBindersInSchema_add k1 k2 pol s]
  | pol, .row s => by
    simp [exitValBindersInTy, exitValBindersInSchema_add k1 k2 pol s]
  | _, .ref t => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 .inv t]
  | _, .rawArray t => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 .inv t]
  | pol, .data id args => by
    simp [exitValBindersInTy, exitValBindersInVarList_add k1 k2 pol args]
  | pol, .union a b => by
    simp [exitValBindersInTy, exitValBindersInTy_add k1 k2 pol a, exitValBindersInTy_add k1 k2 pol b]
  | pol, .refine id args vas u => by
    cases pol with
    | contra =>
      dsimp only [exitValBindersInTy]
      have hc : (EscapePol.contra == EscapePol.cov) = false := rfl
      simp only [hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, exitValBindersInTy,
        exitValBindersInVarList_add k1 k2 .contra args,
        exitValBindersInTy_add k1 k2 .contra u]
      exact congrArg (fun x => Ty.refine id (exitValBindersInVarList (k1 + k2) .contra args) x (exitValBindersInTy (k1 + k2) .contra u))
        (valArgs_exit_map_comp k1 k2 vas)
    | inv =>
      dsimp only [exitValBindersInTy]
      have hc : (EscapePol.inv == EscapePol.cov) = false := rfl
      simp only [hc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, exitValBindersInTy,
        exitValBindersInVarList_add k1 k2 .inv args,
        exitValBindersInTy_add k1 k2 .inv u]
      exact congrArg (fun x => Ty.refine id (exitValBindersInVarList (k1 + k2) .inv args) x (exitValBindersInTy (k1 + k2) .inv u))
        (valArgs_exit_map_comp k1 k2 vas)
    | cov =>
      dsimp only [exitValBindersInTy]
      have hc : (EscapePol.cov == EscapePol.cov) = true := rfl
      simp only [hc, Bool.and_true]
      split
      · next he2 =>
        have he12 : vas.any (fun | ValIndex.local i => decide (i < k1 + k2) | _ => false) = true :=
          valArgs_escapes_mono (k1 := k1) he2
        split
        · exact exitValBindersInTy_add k1 k2 .cov u
        · next hne12 => exact False.elim (hne12 he12)
      · next hne2 =>
        have he2 : vas.any (fun | ValIndex.local i => decide (i < k2) | _ => false) = false :=
          Bool.eq_false_iff.mpr hne2
        have hafter := valArgs_escapes_after_sub k1 k2 vas he2
        dsimp only [exitValBindersInTy]
        simp only [hc, Bool.and_true]
        split
        · next ha1 =>
          have he12 : vas.any (fun | ValIndex.local i => decide (i < k1 + k2) | _ => false) = true :=
            hafter ▸ ha1
          split
          · exact exitValBindersInTy_add k1 k2 .cov u
          · next hne12 => exact False.elim (hne12 he12)
        · next hna1 =>
          split
          · next he12 => exact False.elim (hna1 (hafter.symm ▸ he12))
          · rw [exitValBindersInVarList_add k1 k2 .cov args, exitValBindersInTy_add k1 k2 .cov u]
            exact congrArg (fun x => Ty.refine id (exitValBindersInVarList (k1 + k2) .cov args) x (exitValBindersInTy (k1 + k2) .cov u))
              (valArgs_exit_map_comp k1 k2 vas)

private theorem exitValBindersInRowTail_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (tl : RowTail),
      exitValBindersInRowTail k1 pol (exitValBindersInRowTail k2 pol tl) = exitValBindersInRowTail (k1 + k2) pol tl
  | _, .closed | _, .rvar _ => rfl
  | pol, .slush t => by
    simp [exitValBindersInRowTail, exitValBindersInTy_add k1 k2 pol t]

private theorem exitValBindersInSchema_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (s : Schema),
      exitValBindersInSchema k1 pol (exitValBindersInSchema k2 pol s) = exitValBindersInSchema (k1 + k2) pol s
  | pol, .mk es tl ord => by
    simp [exitValBindersInSchema, exitValBindersInKeyFields_add k1 k2 pol es, exitValBindersInRowTail_add k1 k2 pol tl]

private theorem exitValBindersInKeyFields_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (fs : List (ColKey × Ty)),
      exitValBindersInKeyFields k1 pol (exitValBindersInKeyFields k2 pol fs) = exitValBindersInKeyFields (k1 + k2) pol fs
  | _, [] => rfl
  | pol, (ck, t) :: rest => by
    simp [exitValBindersInKeyFields, exitValBindersInTy_add k1 k2 pol t, exitValBindersInKeyFields_add k1 k2 pol rest]

private theorem exitValBindersInTyList_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (ts : List Ty),
      exitValBindersInTyList k1 pol (exitValBindersInTyList k2 pol ts) = exitValBindersInTyList (k1 + k2) pol ts
  | _, [] => rfl
  | pol, t :: ts => by
    simp [exitValBindersInTyList, exitValBindersInTy_add k1 k2 pol t, exitValBindersInTyList_add k1 k2 pol ts]

private theorem exitValBindersInFields_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (fs : List (PString × Ty)),
      exitValBindersInFields k1 pol (exitValBindersInFields k2 pol fs) = exitValBindersInFields (k1 + k2) pol fs
  | _, [] => rfl
  | pol, (nm, t) :: rest => by
    simp [exitValBindersInFields, exitValBindersInTy_add k1 k2 pol t, exitValBindersInFields_add k1 k2 pol rest]

private theorem exitValBindersInVarList_add (k1 k2 : Nat) :
    ∀ (pol : EscapePol) (vs : List (Variance × Ty)),
      exitValBindersInVarList k1 pol (exitValBindersInVarList k2 pol vs) = exitValBindersInVarList (k1 + k2) pol vs
  | _, [] => rfl
  | pol, (v, t) :: rest => by
    simp [exitValBindersInVarList, exitValBindersInTy_add k1 k2 (combineEscapePol pol v) t,
      exitValBindersInVarList_add k1 k2 pol rest]
end

private theorem applyLetExit_succ (k : Nat) (t : Ty) :
    applyLetExit k (exitValBindersInTy 1 .cov t) = applyLetExit (k + 1) t := by
  cases k with
  | zero => rfl
  | succ k' =>
    simp only [applyLetExit, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
    exact exitValBindersInTy_add (k' + 1) 1 .cov t

mutual
def synthExprTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (letExit : Nat) : Expr → Except String Ty
  | .let_ ty val body =>
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty then
      match synthExprTR Δ R D tvars ΓK ΓR Γ 0 val with
      | .error err => .error err
      | .ok valTy =>
        if strictSubCheck subCheckFuel valTy ty then
          let Γ_inner := shiftValTy 1 ty :: Γ.map (shiftValTy 1)
          synthExprTR Δ R D tvars ΓK ΓR Γ_inner (letExit + 1) body
        else .error "let binding type mismatch"
    else .error "ill-formed let annotation"
  | .seq e1 e2 =>
    match synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1 with
    | .error err => .error err
    | .ok _ => synthExprTR Δ R D tvars ΓK ΓR Γ letExit e2
  | .bvar i => applyLetExitExcept letExit (
    match Γ[i]? with
    | some t => .ok t
    | none => .error "unbound bvar")
  | .gvar i => applyLetExitExcept letExit (
    match D[i]? with
    | some d =>
      if freeFrom 0 0 0 d.ty && SepTy [] [] d.ty then .ok d.ty
      else .error "open def type"
    | none => .error "unbound gvar")
  | .lit (.num _) => applyLetExitExcept letExit (.ok .num)
  | .lit (.str s) => applyLetExitExcept letExit (.ok (.singStr (.lit s)))
  | .lit (.bool _) => applyLetExitExcept letExit (.ok .bool)
  | .lit .nothing => applyLetExitExcept letExit (.ok .nothing)
  | .lam paramTys body => applyLetExitExcept letExit (
    if WfTyList Δ tvars ΓK ΓR paramTys && WfRefineTyList R D Γ.length [paramTys.length] true paramTys then do
      let m := paramTys.length
      let Γ_inner := paramTys.map (openArrowTy m 0) ++ Γ.map (shiftValTy m)
      let retTyInner ← synthExprTR Δ R D tvars ΓK ΓR Γ_inner 0 body
      .ok (.arrow paramTys (closeArrowTy m 0 retTyInner))
    else .error "ill-formed lam parameter types")
  | .recLam sig bodies idx pArgs => applyLetExitExcept letExit (
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig &&
       WfRefineSig R D Γ.length sig && WfRefinePolyArgs R D Γ.length [] true pArgs then
      match sig[idx]? with
      | some (pbs, ps, rt) =>
        match applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | some resTy => do
          let k := sig.length
          let Γ_rec := (sigRecTys sig).map (shiftValTy k) ++ Γ.map (shiftValTy k)
          checkRecBodiesTR Δ R D k tvars ΓK ΓR Γ_rec sig bodies
          .ok resTy
        | none => .error "rec-lam poly argument mismatch"
      | none => .error "rec-lam index out of bounds"
    else .error "rec-lam signature/body mismatch")
  | .letrec sig bodies body => applyLetExitExcept letExit (
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig &&
       WfRefineSig R D Γ.length sig then do
      let k := sig.length
      let Γ_rec := (sigRecTys sig).map (shiftValTy k) ++ Γ.map (shiftValTy k)
      checkRecBodiesTR Δ R D k tvars ΓK ΓR Γ_rec sig bodies
      let bodyTyInner ← synthExprTR Δ R D tvars ΓK ΓR Γ_rec 0 body
      .ok (exitValBindersInTy k .cov bodyTyInner)
    else .error "letrec signature/body mismatch")
  | .methVal selfTy fnBody => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR selfTy && WfRefineTy R D Γ.length [] true selfTy && validMethSelfTy selfTy then do
      let Γ_inner := shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)
      let fnTyInner ← synthExprTR Δ R D tvars ΓK ΓR Γ_inner 0 fnBody
      let fnTy := exitValBindersInTy 1 .cov fnTyInner
      if isCallableMethFnTy fnTy then
        .ok (.meth selfTy fnTy)
      else .error "ill-formed method body type"
    else .error "ill-formed method types")
  | .tyLam body => applyLetExitExcept letExit (
    if isPolySafe body then do
      let bodyTy ← synthExprTR Δ R D (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) 0 body
      .ok (.forall_ bodyTy)
    else .error "ty-lam body is not value-safe")
  | .tyApp e argTy => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR argTy && WfRefineTy R D Γ.length [] true argTy && noSurfaceMeth argTy then do
      let fnTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      match unfoldRefineHead fnTy0 with
      | .forall_ bodyTy => .ok (substTy0 argTy bodyTy)
      | _ => .error "ty-app on non-forall type"
    else .error "ill-formed ty-app argument type")
  | .keyLam avoid body => applyLetExitExcept letExit (
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExprTR Δ R D tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0)) 0 body
      .ok (.forallKey avoid bodyTy)
    else .error "invalid key-lam")
  | .keyApp e k => applyLetExitExcept letExit (
    if WfColKey ΓK.length k then do
      let fnTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      match unfoldRefineHead fnTy0 with
      | .forallKey avoid bodyTy =>
        if avoid.all (KeyApart ΓK k) then .ok (substKey0 k bodyTy)
        else .error "key-app apartness violation"
      | _ => .error "key-app on non-forall-key type"
    else .error "ill-formed key-app argument")
  | .rowLam avoid body => applyLetExitExcept letExit (
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExprTR Δ R D tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) 0 body
      .ok (.forallRow avoid bodyTy)
    else .error "invalid row-lam")
  | .rowApp e sch => applyLetExitExcept letExit (
    if WfSchema Δ tvars ΓK ΓR sch && WfRefineSchema R D Γ.length [] true sch && !sch.ordered then do
      let fnTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      match unfoldRefineHead fnTy0 with
      | .forallRow avoid bodyTy =>
        if avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) then
          .ok (substRow0 sch bodyTy)
        else .error "row-app apartness violation"
      | _ => .error "row-app on non-forall-row type"
    else .error "ill-formed row-app argument")
  | .fold muTy e => applyLetExitExcept letExit (
    match muTy with
    | .mu body =>
      if WfTy Δ tvars ΓK ΓR (.mu body) && WfRefineTy R D Γ.length [] true (.mu body) then do
        let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
        if strictSubCheck subCheckFuel eTy (substTy0 (.mu body) body) then
          .ok (.mu body)
        else .error "fold body type mismatch"
      else .error "ill-formed mu type in fold"
    | _ => .error "fold target must be mu type")
  | .unfold e => applyLetExitExcept letExit (do
    let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    match unfoldRefineHead eTy0 with
    | .mu body => .ok (substTy0 (.mu body) body)
    | _ => .error "unfold on non-mu type")
  | .tuple _ es => applyLetExitExcept letExit (do
    let ts ← synthTupleListTR Δ R D tvars ΓK ΓR Γ es
    .ok (.tuple ts))
  | .tupleGet e idx => applyLetExitExcept letExit (do
    let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    match unfoldRefineHead eTy0 with
    | .tuple ts =>
      match ts[idx]? with
      | some t => .ok t
      | none => .error "tuple index out of bounds"
    | _ => .error "tuple-get on non-tuple type")
  | .record _ fs => applyLetExitExcept letExit (
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldListTR Δ R D tvars ΓK ΓR Γ fs
      .ok (.record fts)
    else .error "duplicate field in record literal")
  | .recExtend base updates => applyLetExitExcept letExit (
    if distinctStrings (updates.map Prod.fst) then do
      let baseTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 base
      let updTys ← synthFieldListTR Δ R D tvars ΓK ΓR Γ updates
      match unfoldRefineHead baseTy0 with
      | .record baseFs =>
        .ok (.record (recExtendFields baseFs updTys))
      | .openRec s =>
        if !isSlushTail s.tail && checkOpenOverrides subCheckFuel (s.withOrdered false) updTys then
          .ok (.openRec (s.withOrdered false))
        else .error "invalid rec-extend on open record"
      | _ => .error "rec-extend on non-record type"
    else .error "duplicate field in rec-extend")
  | .instFields e insts => applyLetExitExcept letExit (
    if distinctStrings (insts.map Prod.fst) &&
       checkFieldInstsWf Δ tvars ΓK ΓR insts &&
       WfRefineFieldInsts R D Γ.length [] true insts then do
      let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      match unfoldRefineHead eTy0 with
      | .record fts =>
        if distinctStrings (fts.map Prod.fst) && checkInstTargetsInRecord fts insts then
          match applyInstFieldTys Δ tvars ΓK ΓR insts fts with
          | some outFts => .ok (.record outFts)
          | none => .error "invalid inst-fields instantiation"
        else .error "unknown inst-fields target"
      | _ => .error "inst-fields on non-record"
    else .error "duplicate or ill-formed field in inst-fields")
  | .getField e k => applyLetExitExcept letExit (do
    let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    match unfoldRefineHead eTy0 with
    | .record fts =>
      match lookupField fts k with
      | some t =>
        if noSurfaceMeth t then .ok t
        else
          match t with
          | .meth selfTy fnTy =>
            if strictValidSelfCheck subCheckFuel (.record fts) selfTy then
              .ok fnTy
            else .error "invalid self type in method projection"
          | _ => .error "cannot project method union without coercion"
      | none => .error "missing record field"
    | .openRec s =>
      match lookupColKey s.entries (.lit k) with
      | some t =>
        if noSurfaceMeth t then .ok t
        else .error "surface method in open record"
      | none => .error "missing open-record field"
    | _ => .error "get-field on non-record type")
  | .getFieldDirect e k => applyLetExitExcept letExit (do
    let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    match unfoldRefineHead eTy0 with
    | .record fts =>
      match lookupField fts k with
      | some t =>
        if nonMethFieldTy t then .ok t
        else .error "get-field-direct requires non-method field type"
      | none => .error "missing record field"
    | .openRec s =>
      match lookupColKey s.entries (.lit k) with
      | some t =>
        if nonMethFieldTy t then .ok t
        else .error "get-field-direct requires non-method field type"
      | none => .error "missing open-record field"
    | _ => .error "get-field-direct on non-record type")
  | .rowLit _ fs => applyLetExitExcept letExit (
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldListTR Δ R D tvars ΓK ΓR Γ fs
      if noSurfaceMethFields fts then
        .ok (.row (.mk (fts.map (fun (k, t) => (.lit k, t))) .closed false))
      else .error "method in row literal"
    else .error "duplicate column in row literal")
  | .rowLit1 col val => applyLetExitExcept letExit (do
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    let valTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 val
    if noSurfaceMeth valTy then
      match colTy with
      | .singStr k => .ok (.row (.mk [(k, valTy)] .closed false))
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          .ok (.row (.mk [] (.slush valTy) false))
        else .error "row-lit-1 column must be string"
    else .error "method in row-lit-1")
  | .rowGet row col => applyLetExitExcept letExit (do
    let rowTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    match unfoldRefineHead rowTy0 with
    | .row s =>
      match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
      | some t => .ok t
      | none =>
        match slushApartTy ΓK ΓR colTy s with
        | some u => .ok u
        | none =>
          if strictSubCheck subCheckFuel colTy .str then
            match s.tail with
            | .slush u => .ok (schemaSlushRetTy s u)
            | _ => .error "row-get dynamic lookup requires slush row"
          else .error "row-get column must be string"
    | _ => .error "row-get on non-row")
  | .rowHas row col => applyLetExitExcept letExit (do
    let rowTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    match unfoldRefineHead rowTy0 with
    | .row _ =>
      if strictSubCheck subCheckFuel colTy .str then .ok .bool
      else .error "row-has column must be string"
    | _ => .error "row-has on non-row")
  | .rowColCount row => applyLetExitExcept letExit (do
    let rowTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    match unfoldRefineHead rowTy0 with
    | .row _ => .ok .num
    | _ => .error "row-col-count on non-row")
  | .rowColNameN row idx => applyLetExitExcept letExit (do
    let rowTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    let idxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 idx
    match unfoldRefineHead rowTy0 with
    | .row _ =>
      if strictSubCheck subCheckFuel idxTy .num then .ok .str
      else .error "row-col-name-n index must be num"
    | _ => .error "row-col-name-n on non-row")
  | .tableLit _ cols hintTys rows => applyLetExitExcept letExit (
    if distinctStrings cols && cols.length == hintTys.length &&
       WfTyList Δ tvars ΓK ΓR hintTys && WfRefineTyList R D Γ.length [] true hintTys &&
       noSurfaceMethList hintTys then do
      checkTableRowsTR Δ R D tvars ΓK ΓR Γ rows hintTys
      .ok (.table (.mk ((cols.zip hintTys).map (fun (c, t) => (.lit c, t))) .closed true))
    else .error "ill-formed table literal")
  | .tableEmpty1 col valTy => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR valTy && WfRefineTy R D Γ.length [] true valTy && noSurfaceMeth valTy then do
      let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
      match colTy with
      | .singStr k => .ok (.table (.mk [(k, valTy)] .closed true))
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          .ok (.table (.mk [] (.slush valTy) false))
        else .error "table-empty-1 column must be string"
    else .error "ill-formed table-empty-1 value type")
  | .tableEmptyFromRow row => applyLetExitExcept letExit (do
    let rowTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    match unfoldRefineHead rowTy0 with
    | .row s => .ok (.table (s.withOrdered false))
    | _ => .error "table-empty-from-row on non-row")
  | .tableLen tbl => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    match unfoldRefineHead tblTy0 with
    | .table _ => .ok .num
    | _ => .error "table-len on non-table")
  | .tableColCount tbl => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    match unfoldRefineHead tblTy0 with
    | .table _ => .ok .num
    | _ => .error "table-col-count on non-table")
  | .tableColNameN tbl idx => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let idxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 idx
    match unfoldRefineHead tblTy0 with
    | .table _ =>
      if strictSubCheck subCheckFuel idxTy .num then .ok .str
      else .error "table-col-name-n index must be num"
    | _ => .error "table-col-name-n on non-table")
  | .tableRowN tbl idx => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let idxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 idx
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel idxTy .num then .ok (.row (s.withOrdered false))
      else .error "table-row-n index must be num"
    | _ => .error "table-row-n on non-table")
  | .tableCell tbl rowIdx col => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let rowIdxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 rowIdx
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowIdxTy .num then
        match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
        | some t => .ok t
        | none =>
          match slushApartTy ΓK ΓR colTy s with
          | some u => .ok u
          | none =>
            if strictSubCheck subCheckFuel colTy .str then
              match s.tail with
              | .slush u => .ok (schemaSlushRetTy s u)
              | _ => .error "table-cell dynamic lookup requires slush table"
            else .error "table-cell column must be string"
      else .error "table-cell row index must be num"
    | _ => .error "table-cell on non-table")
  | .tableCellIndex tbl rowIdx colIdx => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let rowIdxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 rowIdx
    let colIdxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 colIdx
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowIdxTy .num && strictSubCheck subCheckFuel colIdxTy .num then
        .ok (schemaAllColsTy s)
      else .error "table-cell-index indices must be num"
    | _ => .error "table-cell-index on non-table")
  | .tableRow tbl args => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    match unfoldRefineHead tblTy0 with
    | .table (.mk es .closed true) =>
      checkArgListTR Δ R D tvars ΓK ΓR Γ args (es.map Prod.snd)
      .ok (.row (.mk es .closed false))
    | _ => .error "table-row requires ordered closed table")
  | .tableEmpty tbl => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    match unfoldRefineHead tblTy0 with
    | .table s => .ok (.table s)
    | _ => .error "table-empty on non-table")
  | .tableAddRow tbl row => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let rowTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 row
    match unfoldRefineHead tblTy0 with
    | .table s =>
      if strictSubCheck subCheckFuel rowTy (.row (s.withOrdered false)) then
        .ok (.table s)
      else .error "table-add-row schema mismatch"
    | _ => .error "table-add-row on non-table")
  | .tableStack t1 t2 => applyLetExitExcept letExit (do
    let ty1_0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 t1
    let ty2_0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 t2
    match unfoldRefineHead ty1_0, unfoldRefineHead ty2_0 with
    | .table s1, .table s2 =>
      if strictSubCheck subCheckFuel (.table s2) (.table s1) then
        .ok (.table s1)
      else if strictSubCheck subCheckFuel (.table (s2.withOrdered false)) (.table (s1.withOrdered false)) then
        .ok (.table (s1.withOrdered false))
      else .error "table-stack schema mismatch"
    | _, _ => .error "table-stack on non-table")
  | .tableHConcat t1 t2 => applyLetExitExcept letExit (do
    let ty1_0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 t1
    let ty2_0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 t2
    match unfoldRefineHead ty1_0, unfoldRefineHead ty2_0 with
    | .table s1, .table s2 =>
      match s2 with
      | .mk es2 .closed ord2 =>
        if !isSlushTail s1.tail && es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) then
          .ok (.table (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)))
        else if isSlushTail s1.tail then
          let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy (.mk es2 .closed ord2)]
          .ok (.table (.mk s1.entries (.slush slushTy) false))
        else .error "table-hconcat schema apartness mismatch"
      | s2' =>
        if isSlushTail s1.tail || isSlushTail s2'.tail then
          let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy s2']
          .ok (.table (.mk s1.entries (.slush slushTy) false))
        else .error "table-hconcat requires closed right table or slush"
    | _, _ => .error "table-hconcat on non-table")
  | .tableReplaceCol tbl col valsTbl => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    let valsTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 valsTbl
    match unfoldRefineHead tblTy0, unfoldRefineHead valsTy0 with
    | .table s, .table sv =>
      match colTy, sv with
      | .singStr k, .mk [(kv, vTy)] .closed _ =>
        if (lookupColKey s.entries k).isSome then
          .ok (.table (.mk (replaceColEntries k vTy s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy (.mk [(kv, vTy)] .closed false)]
            .ok (.table (.mk [] (.slush slushTy) false))
          | _ => .error "table-replace-col unknown column"
      | _, _ =>
        if strictSubCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv]
            .ok (.table (.mk [] (.slush slushTy) false))
          | _ => .error "table-replace-col dynamic requires slush table"
        else .error "table-replace-col invalid column or vals table"
    | _, _ => .error "table-replace-col on non-table")
  | .tableDrop tbl col => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let colTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 col
    match unfoldRefineHead tblTy0 with
    | .table s =>
      match colTy with
      | .singStr k =>
        if (lookupColKey s.entries k).isSome then
          .ok (.table (.mk (dropColEntries k s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-drop unknown column"
      | _ =>
        if strictSubCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-drop dynamic requires slush table"
        else .error "table-drop column must be string"
    | _ => .error "table-drop on non-table")
  | .tableRename tbl oldCol newCol => applyLetExitExcept letExit (do
    let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
    let oldTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 oldCol
    let newTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 newCol
    match unfoldRefineHead tblTy0 with
    | .table s =>
      match oldTy, newTy with
      | .singStr kOld, .singStr kNew =>
        if (lookupColKey s.entries kOld).isSome && KeyApartFromSchema ΓK ΓR kNew s then
          .ok (.table (.mk (renameColEntries kOld kNew s.entries) s.tail s.ordered))
        else
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-rename invalid columns"
      | _, _ =>
        if strictSubCheck subCheckFuel oldTy .str && strictSubCheck subCheckFuel newTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-rename dynamic requires slush table"
        else .error "table-rename columns must be string"
    | _ => .error "table-rename on non-table")
  | .tableSelect tbl colsExprs => applyLetExitExcept letExit (
    if !colsExprs.isEmpty then do
      let tblTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tbl
      let colTys ← synthTupleListTR Δ R D tvars ΓK ΓR Γ colsExprs
      match unfoldRefineHead tblTy0 with
      | .table s =>
        match extractSingKeys colTys with
        | some ks =>
          match selectLookupCols s.entries ks with
          | some outEs =>
            if pairwiseKeyApart ΓK ks then
              .ok (.table (.mk outEs .closed true))
            else .error "table-select duplicate columns"
          | none =>
            match s.tail with
            | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => .error "table-select unknown column"
        | none =>
          if allSubStr colTys then
            match s.tail with
            | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => .error "table-select dynamic requires slush table"
          else .error "table-select columns must be string"
      | _ => .error "table-select on non-table"
    else .error "table-select requires non-empty column list")
  | .refVal _ => applyLetExitExcept letExit (.error "forged ref-val in surface syntax")
  | .allocRef ty init => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty && noSurfaceMeth ty then do
      let initTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 init
      if strictSubCheck subCheckFuel initTy ty then .ok (.ref ty)
      else .error "alloc-ref initial value type mismatch"
    else .error "ill-formed alloc-ref type")
  | .allocUninit ty => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty && noSurfaceMeth ty then .ok (.ref ty)
    else .error "ill-formed alloc-uninit type")
  | .deref e => applyLetExitExcept letExit (do
    let eTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    match unfoldRefineHead eTy0 with
    | .ref ty => .ok ty
    | _ => .error "deref on non-ref type")
  | .setRef r v => applyLetExitExcept letExit (do
    let rTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 r
    let vTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 v
    match unfoldRefineHead rTy0 with
    | .ref ty =>
      if strictSubCheck subCheckFuel vTy ty then .ok .nothing
      else .error "set-ref value type mismatch"
    | _ => .error "set-ref on non-ref type")
  | .arrVal _ => applyLetExitExcept letExit (.error "forged arr-val in surface syntax")
  | .rawArrayLit elemTy elems => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR elemTy && WfRefineTy R D Γ.length [] true elemTy && noSurfaceMeth elemTy then do
      checkArgListTR Δ R D tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy)
      .ok (.rawArray elemTy)
    else .error "ill-formed raw-array-lit element type")
  | .rawArrayOf elemTy init count => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR elemTy && WfRefineTy R D Γ.length [] true elemTy && noSurfaceMeth elemTy then do
      let initTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 init
      let countTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 count
      if strictSubCheck subCheckFuel initTy elemTy && strictSubCheck subCheckFuel countTy .num then
        .ok (.rawArray elemTy)
      else .error "raw-array-of argument type mismatch"
    else .error "ill-formed raw-array-of element type")
  | .rawArrayGet arr idx => applyLetExitExcept letExit (do
    let arrTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 arr
    let idxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 idx
    match unfoldRefineHead arrTy0 with
    | .rawArray elemTy =>
      if strictSubCheck subCheckFuel idxTy .num then .ok elemTy
      else .error "raw-array-get index must be num"
    | _ => .error "raw-array-get on non-raw-array")
  | .rawArraySet arr idx val => applyLetExitExcept letExit (do
    let arrTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 arr
    let idxTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 idx
    let valTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 val
    match unfoldRefineHead arrTy0 with
    | .rawArray elemTy =>
      if strictSubCheck subCheckFuel idxTy .num && strictSubCheck subCheckFuel valTy elemTy then
        .ok (.rawArray elemTy)
      else .error "raw-array-set argument type mismatch"
    | _ => .error "raw-array-set on non-raw-array")
  | .rawArrayLen arr => applyLetExitExcept letExit (do
    let arrTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 arr
    match unfoldRefineHead arrTy0 with
    | .rawArray _ => .ok .num
    | _ => .error "raw-array-len on non-raw-array")
  | .adtCtor adtId varIdx tyArgs _ args => applyLetExitExcept letExit (
    match Δ[adtId]? with
    | some adt =>
      match adt.variants[varIdx]? with
      | some vdecl =>
        if tyArgs.length == adt.variances.length then
          if WfTyList Δ tvars ΓK ΓR tyArgs && WfRefineTyList R D Γ.length [] true tyArgs &&
             noSurfaceMethList tyArgs then do
            checkArgListTR Δ R D tvars ΓK ΓR Γ args (instantiateVariantFields vdecl tyArgs)
            .ok (.data adtId (adt.variances.zip tyArgs))
          else .error "ill-formed adt-ctor type arguments"
        else .error "adt-ctor type argument arity mismatch"
      | none => .error "adt-ctor variant index out of bounds"
    | none => .error "adt-ctor unknown adt id")
  | .cases_ adtId tyArgs retTy scrut branches elseBr => applyLetExitExcept letExit (
    match Δ[adtId]? with
    | some adt =>
      if tyArgs.length == adt.variances.length then
        if WfTyList Δ tvars ΓK ΓR tyArgs && WfRefineTyList R D Γ.length [] true tyArgs &&
           noSurfaceMethList tyArgs && WfTy Δ tvars ΓK ΓR retTy &&
           WfRefineTy R D Γ.length [] true retTy then do
          let sTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 scrut
          if strictSubCheck subCheckFuel sTy (.data adtId (adt.variances.zip tyArgs)) then do
            checkCasesBranchesTR Δ R D tvars ΓK ΓR Γ adt tyArgs retTy branches
            checkCasesElseTR Δ R D tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr
            .ok retTy
          else .error "cases scrutinee type mismatch"
        else .error "ill-formed cases types"
      else .error "cases type argument arity mismatch"
    | none => .error "cases unknown adt id")
  | .isAdt adtId e => applyLetExitExcept letExit (
    if adtId < Δ.length then do
      let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      if noSurfaceMeth eTy then .ok .bool
      else .error "is-adt on bare method"
    else .error "is-adt unknown adt id")
  | .isVariant adtId varIdx e => applyLetExitExcept letExit (
    match Δ[adtId]? with
    | some adt =>
      if varIdx < adt.variants.length then do
        let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
        if noSurfaceMeth eTy then .ok .bool
        else .error "is-variant on bare method"
      else .error "is-variant unknown variant index"
    | none => .error "is-variant unknown adt id")
  | .asTag tag s e => applyLetExitExcept letExit (
    if validGroundTag Δ tag then do
      let sTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 s
      let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      if noSurfaceMeth sTy && strictSubCheck subCheckFuel eTy tag.toTy then
        .ok tag.toTy
      else .error "as-tag fallback type mismatch"
    else .error "as-tag invalid ground tag")
  | .app fn args => applyLetExitExcept letExit (do
    let fnTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 fn
    match unfoldRefineHead fnTy0 with
    | .arrow paramTys retTy => do
      let actuals := args.map extractArgValIdx
      let instParamTys := substArrowParamsInTyList actuals 0 .contra paramTys
      checkArgListTR Δ R D tvars ΓK ΓR Γ args instParamTys
      .ok (substArrowParamsInTy actuals 0 .cov retTy)
    | _ => .error "application of non-arrow type")
  | .primApp p args => applyLetExitExcept letExit (
    match isStructEq2Prim p with
    | some isNow =>
      match args with
      | [e1, e2] => do
        let t1 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1
        let t2 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e2
        if (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) && noSurfaceMeth t1 && noSurfaceMeth t2 then
          .ok .bool
        else .error "structural equality prim requires unhooked non-method operand"
      | _ => .error "structural equality prim arity mismatch"
    | none =>
      match isStructWithin3Prim p with
      | some isNow =>
        match args with
        | [tol, e1, e2] => do
          let tolTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tol
          let t1 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e1
          let t2 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e2
          if strictSubCheck subCheckFuel tolTy .num &&
             (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) &&
             noSurfaceMeth t1 && noSurfaceMeth t2 then
            .ok .bool
          else .error "structural within prim requires num tolerance and unhooked non-method operand"
        | _ => .error "structural within prim arity mismatch"
      | none => do
        let dp := δ_ty p
        checkArgListTR Δ R D tvars ΓK ΓR Γ args dp.1
        .ok dp.2)
  | .eqStep sId rId mId args => applyLetExitExcept letExit (
    if isEqStepAdt Δ sId rId mId then do
      checkArgListTR Δ R D tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num]
      .ok (.data sId [])
    else .error "invalid eq-step protocol adts")
  | .if_ cond tBr eBr => applyLetExitExcept letExit (do
    let cTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 cond
    if strictSubCheck subCheckFuel cTy .bool then
      let tTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 tBr
      let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 eBr
      if strictSubCheck subCheckFuel tTy eTy then .ok eTy
      else if strictSubCheck subCheckFuel eTy tTy then .ok tTy
      else .ok (.union tTy eTy)
    else .error "if condition must be bool")
  | .sub e T => applyLetExitExcept letExit (
    if WfTy Δ tvars ΓK ΓR T && WfRefineTy R D Γ.length [] true T then do
      let S ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
      if strictSubCheck subCheckFuel S T then .ok T
      else .error "invalid subtype coercion"
    else .error "ill-formed target type in sub")
  | .tryCatch body handler => applyLetExitExcept letExit (do
    let bTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 body
    let hTy0 ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 handler
    match unfoldRefineHead hTy0 with
    | .arrow [p1, p2] rTy =>
      if strictSubCheck subCheckFuel .str p1 && strictSubCheck subCheckFuel .top p2 then
        if strictSubCheck subCheckFuel bTy rTy then .ok rTy
        else if strictSubCheck subCheckFuel rTy bTy then .ok bTy
        else .ok (.union bTy rTy)
      else .error "try-catch handler parameter type mismatch"
    | _ => .error "try-catch handler must be 2-arg arrow")
  | .raise e => applyLetExitExcept letExit (do
    let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    if noSurfaceMeth eTy then .ok .bot
    else .error "raise on bare method")
  | .refineCast ty _ val cond => applyLetExitExcept letExit (
    match ty with
    | .refine rId args valArgs unfolded =>
      if WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] false ty then
        match R[rId]? with
        | some rd =>
          if checkRefineCastCond rd (args.map Prod.snd) valArgs cond then do
            let valTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 val
            if strictSubCheck subCheckFuel valTy unfolded then do
              let Γ_cond := shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)
              let condTy ← synthExprTR Δ R D tvars ΓK ΓR Γ_cond 0 cond
              if strictSubCheck subCheckFuel condTy .bool then .ok ty
              else .error "refine-cast predicate must return bool"
            else .error "refine-cast value type mismatch"
          else .error "refine-cast predicate expression mismatch"
        | none => .error "refine-cast unknown refine id"
      else .error "ill-formed refine-cast target type"
    | _ => .error "refine-cast target must be a refine type")
  | .refineCheck _ _ _ _ => applyLetExitExcept letExit (.error "forged refine-check in surface syntax")

def synthTupleListTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → Except String (List Ty)
  | [] => .ok []
  | e :: es => do
    let t ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    let ts ← synthTupleListTR Δ R D tvars ΓK ΓR Γ es
    .ok (t :: ts)

def synthFieldListTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (PString × Expr) → Except String (List (PString × Ty))
  | [] => .ok []
  | (k, e) :: fs => do
    let t ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    let fts ← synthFieldListTR Δ R D tvars ΓK ΓR Γ fs
    .ok ((k, t) :: fts)

def checkArgListTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → List Ty → Except String Unit
  | [], [] => .ok ()
  | e :: es, t :: ts => do
    let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 e
    if strictSubCheck subCheckFuel eTy t then
      checkArgListTR Δ R D tvars ΓK ΓR Γ es ts
    else .error "argument type mismatch"
  | _, _ => .error "argument arity mismatch"

def checkTableRowsTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (List Expr) → List Ty → Except String Unit
  | [], _ => .ok ()
  | r :: rs, colTys => do
    checkArgListTR Δ R D tvars ΓK ΓR Γ r colTys
    checkTableRowsTR Δ R D tvars ΓK ΓR Γ rs colTys

def checkRecBodiesTR (Δ : Adts) (R : Refines) (D : Defs) (k : Nat) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty)
    (ss : List RecSig) : List Expr → Except String Unit
  | [] =>
    match ss with
    | [] => .ok ()
    | _ :: _ => .error "recursive signature/body arity mismatch"
  | b :: bs =>
    match ss with
    | [] => .error "recursive signature/body arity mismatch"
    | (pbs, ps, rt) :: restS => do
      let (tvars', ΓK', ΓR', Γ_rec') := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
      let m := ps.length
      let ps_inner := (ps.map (shiftValTy k)).map (openArrowTy m 0)
      let rt_inner := openArrowTy m 0 (shiftValTy k rt)
      let Γ_body := ps_inner ++ Γ_rec'.map (shiftValTy m)
      let bTy ← synthExprTR Δ R D tvars' ΓK' ΓR' Γ_body 0 b
      if strictSubCheck subCheckFuel bTy rt_inner then
        checkRecBodiesTR Δ R D k tvars ΓK ΓR Γ_rec restS bs
      else .error "recursive function body type mismatch"

def checkCasesBranchesTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (adt : AdtDecl) (tyArgs : List Ty) (retTy : Ty) : List (Nat × Expr) → Except String Unit
  | [] => .ok ()
  | (vIdx, body) :: rest =>
    match adt.variants[vIdx]? with
    | some vdecl => do
      let inst := instantiateVariantFields vdecl tyArgs
      let m := inst.length
      let Γ_br := inst.map (shiftValTy m) ++ Γ.map (shiftValTy m)
      let bTy ← synthExprTR Δ R D tvars ΓK ΓR Γ_br 0 body
      if strictSubCheck subCheckFuel bTy (shiftValTy m retTy) then
        checkCasesBranchesTR Δ R D tvars ΓK ΓR Γ adt tyArgs retTy rest
      else .error "cases branch return type mismatch"
    | none => .error "cases branch variant index out of bounds"

def checkCasesElseTR (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (numVars : Nat) (branches : List (Nat × Expr)) (retTy : Ty) : Option Expr → Except String Unit
  | none =>
    if branchesCoverAll numVars branches then .ok ()
    else .error "non-exhaustive cases without else branch"
  | some elseE => do
    let eTy ← synthExprTR Δ R D tvars ΓK ΓR Γ 0 elseE
    if strictSubCheck subCheckFuel eTy retTy then .ok ()
    else .error "cases else branch type mismatch"
end

mutual
private theorem synthExprTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (letExit : Nat) (e : Expr),
      synthExprTR Δ R D tvars ΓK ΓR Γ letExit e =
        applyLetExitExcept letExit (synthExpr Δ R D tvars ΓK ΓR Γ e)
  | tvars, ΓK, ΓR, Γ, letExit, .let_ ty val body => by
    have ihVal := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 val).trans (applyLetExitExcept_zero _)
    have ihBody := synthExprTR_eq Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) (letExit + 1) body
    dsimp only [synthExprTR, synthExpr]
    rw [ihVal, ihBody]
    by_cases hwf : (WfTy Δ tvars ΓK ΓR ty && WfRefineTy R D Γ.length [] true ty) = true
    · simp only [hwf, ↓reduceIte]
      cases synthExpr Δ R D tvars ΓK ΓR Γ val with
      | error _ => rfl
      | ok valTy =>
        dsimp only [Bind.bind, Except.bind]
        by_cases hsub : strictSubCheck subCheckFuel valTy ty = true
        · simp only [hsub, ↓reduceIte]
          cases synthExpr Δ R D tvars ΓK ΓR (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) body with
          | error _ => rfl
          | ok bodyTy =>
            dsimp only [Bind.bind, Except.bind, applyLetExitExcept]
            rw [applyLetExit_succ]
        · simp only [hsub, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte]; rfl
  | tvars, ΓK, ΓR, Γ, letExit, .seq e1 e2 => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e1).trans (applyLetExitExcept_zero _)
    have ih2 := synthExprTR_eq Δ R D tvars ΓK ΓR Γ letExit e2
    dsimp only [synthExprTR, synthExpr]
    rw [ih1, ih2]
    cases synthExpr Δ R D tvars ΓK ΓR Γ e1 <;> rfl
  | _, _, _, _, _, .bvar _ | _, _, _, _, _, .gvar _ | _, _, _, _, _, .refVal _
  | _, _, _, _, _, .arrVal _ | _, _, _, _, _, .allocUninit _ | _, _, _, _, _, .refineCheck _ _ _ _ => rfl
  | _, _, _, _, _, .lit l => by cases l <;> rfl
  | tvars, ΓK, ΓR, Γ, _, .lam paramTys body => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR
      (paramTys.map (openArrowTy paramTys.length 0) ++ Γ.map (shiftValTy paramTys.length)) 0 body).trans
      (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .recLam sig bodies _ _ => by
    have ih := checkRecBodiesTR_eq Δ R D sig.length tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) sig bodies
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .letrec sig bodies body => by
    have ih1 := checkRecBodiesTR_eq Δ R D sig.length tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) sig bodies
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR
      ((sigRecTys sig).map (shiftValTy sig.length) ++ Γ.map (shiftValTy sig.length)) 0 body).trans
      (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .methVal selfTy fnBody => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) 0 fnBody).trans
      (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tyLam body => by
    have ih := (synthExprTR_eq Δ R D (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) 0 body).trans
      (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tyApp e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .keyLam avoid body => by
    have ih := (synthExprTR_eq Δ R D tvars
      ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
      (Γ.map (shiftAll 0 1 0)) 0 body).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .keyApp e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rowLam avoid body => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) 0 body).trans
      (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rowApp e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .fold _ e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .unfold e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tuple _ es => by
    have ih := synthTupleListTR_eq Δ R D tvars ΓK ΓR Γ es
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tupleGet e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .record _ fs => by
    have ih := synthFieldListTR_eq Δ R D tvars ΓK ΓR Γ fs
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .recExtend base updates => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 base).trans (applyLetExitExcept_zero _)
    have ih2 := synthFieldListTR_eq Δ R D tvars ΓK ΓR Γ updates
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .instFields e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .getField e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .getFieldDirect e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rowLit _ fs => by
    have ih := synthFieldListTR_eq Δ R D tvars ΓK ΓR Γ fs
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rowLit1 col val => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 val).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rowGet row col => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rowHas row col => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rowColCount row => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rowColNameN row idx => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 idx).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableLit _ _ hintTys rows => by
    have ih := checkTableRowsTR_eq Δ R D tvars ΓK ΓR Γ rows hintTys
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableEmpty1 col _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableEmptyFromRow row => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableLen tbl => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableColCount tbl => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableColNameN tbl idx => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 idx).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableRowN tbl idx => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 idx).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableCell tbl rowIdx col => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 rowIdx).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .tableCellIndex tbl rowIdx colIdx => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 rowIdx).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 colIdx).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .tableRow tbl args => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := fun ts => checkArgListTR_eq Δ R D tvars ΓK ΓR Γ args ts
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableEmpty tbl => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tableAddRow tbl row => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 row).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableStack t1 t2 => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 t1).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 t2).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableHConcat t1 t2 => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 t1).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 t2).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableReplaceCol tbl col valsTbl => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 valsTbl).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .tableDrop tbl col => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 col).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .tableRename tbl oldCol newCol => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 oldCol).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 newCol).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .tableSelect tbl colsExprs => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tbl).trans (applyLetExitExcept_zero _)
    have ih2 := synthTupleListTR_eq Δ R D tvars ΓK ΓR Γ colsExprs
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .allocRef _ init => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 init).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .deref e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .setRef r v => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 r).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 v).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayLit elemTy elems => by
    have ih := checkArgListTR_eq Δ R D tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayOf _ init count => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 init).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 count).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayGet arr idx => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 arr).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 idx).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .rawArraySet arr idx val => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 arr).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 idx).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 val).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .rawArrayLen arr => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 arr).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .adtCtor _ _ _ _ args => by
    have ih := fun ts => checkArgListTR_eq Δ R D tvars ΓK ΓR Γ args ts
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .cases_ _ tyArgs retTy scrut branches elseBr => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 scrut).trans (applyLetExitExcept_zero _)
    have ih2 := fun adt => checkCasesBranchesTR_eq Δ R D tvars ΓK ΓR Γ adt tyArgs retTy branches
    have ih3 := fun n => checkCasesElseTR_eq Δ R D tvars ΓK ΓR Γ n branches retTy elseBr
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .isAdt _ e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .isVariant _ _ e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .asTag _ s e => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 s).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .app fn args => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 fn).trans (applyLetExitExcept_zero _)
    have ih2 := fun ts => checkArgListTR_eq Δ R D tvars ΓK ΓR Γ args ts
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .primApp p args => by
    cases h2 : isStructEq2Prim p with
    | some isNow =>
      cases args with
      | nil => simp [synthExprTR, synthExpr, h2]
      | cons e1 rest =>
        cases rest with
        | nil => simp [synthExprTR, synthExpr, h2]
        | cons e2 rest2 =>
          cases rest2 with
          | nil =>
            have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e1).trans (applyLetExitExcept_zero _)
            have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e2).trans (applyLetExitExcept_zero _)
            simp only [synthExprTR, synthExpr, h2, ih1, ih2]
          | cons _ _ => simp [synthExprTR, synthExpr, h2]
    | none =>
      cases h3 : isStructWithin3Prim p with
      | some isNow =>
        cases args with
        | nil => simp [synthExprTR, synthExpr, h2, h3]
        | cons tol rest1 =>
          cases rest1 with
          | nil => simp [synthExprTR, synthExpr, h2, h3]
          | cons e1 rest2 =>
            cases rest2 with
            | nil => simp [synthExprTR, synthExpr, h2, h3]
            | cons e2 rest3 =>
              cases rest3 with
              | nil =>
                have ih0 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tol).trans (applyLetExitExcept_zero _)
                have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e1).trans (applyLetExitExcept_zero _)
                have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e2).trans (applyLetExitExcept_zero _)
                simp only [synthExprTR, synthExpr, h2, h3, ih0, ih1, ih2]
              | cons _ _ => simp [synthExprTR, synthExpr, h2, h3]
      | none =>
        have ih := checkArgListTR_eq Δ R D tvars ΓK ΓR Γ args (δ_ty p).1
        simp only [synthExprTR, synthExpr, h2, h3, ih]
  | tvars, ΓK, ΓR, Γ, _, .eqStep _ _ _ args => by
    have ih := checkArgListTR_eq Δ R D tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num]
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .if_ cond tBr eBr => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 cond).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 tBr).trans (applyLetExitExcept_zero _)
    have ih3 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 eBr).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2, ih3]
  | tvars, ΓK, ΓR, Γ, _, .sub e _ => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .tryCatch body handler => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 body).trans (applyLetExitExcept_zero _)
    have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 handler).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
  | tvars, ΓK, ΓR, Γ, _, .raise e => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    dsimp only [synthExprTR, synthExpr]; simp only [ih]
  | tvars, ΓK, ΓR, Γ, _, .refineCast ty _ val cond => by
    cases ty with
    | refine rId args valArgs unfolded =>
      have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 val).trans (applyLetExitExcept_zero _)
      have ih2 := (synthExprTR_eq Δ R D tvars ΓK ΓR (shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)) 0 cond).trans
        (applyLetExitExcept_zero _)
      dsimp only [synthExprTR, synthExpr]; simp only [ih1, ih2]
    | _ => rfl

private theorem synthTupleListTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (es : List Expr),
      synthTupleListTR Δ R D tvars ΓK ΓR Γ es = synthTupleList Δ R D tvars ΓK ΓR Γ es
  | _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, e :: es => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    have ih2 := synthTupleListTR_eq Δ R D tvars ΓK ΓR Γ es
    dsimp only [synthTupleListTR, synthTupleList]; simp only [ih1, ih2]

private theorem synthFieldListTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (fs : List (PString × Expr)),
      synthFieldListTR Δ R D tvars ΓK ΓR Γ fs = synthFieldList Δ R D tvars ΓK ΓR Γ fs
  | _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, (_, e) :: fs => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    have ih2 := synthFieldListTR_eq Δ R D tvars ΓK ΓR Γ fs
    dsimp only [synthFieldListTR, synthFieldList]; simp only [ih1, ih2]

private theorem checkArgListTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (es : List Expr) (ts : List Ty),
      checkArgListTR Δ R D tvars ΓK ΓR Γ es ts = checkArgList Δ R D tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [] => rfl
  | _, _, _, _, [], _ :: _ => rfl
  | _, _, _, _, _ :: _, [] => rfl
  | tvars, ΓK, ΓR, Γ, e :: es, t :: ts => by
    have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)
    have ih2 := checkArgListTR_eq Δ R D tvars ΓK ΓR Γ es ts
    dsimp only [checkArgListTR, checkArgList]; simp only [ih1, ih2]

private theorem checkTableRowsTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (rows : List (List Expr)) (colTys : List Ty),
      checkTableRowsTR Δ R D tvars ΓK ΓR Γ rows colTys = checkTableRows Δ R D tvars ΓK ΓR Γ rows colTys
  | _, _, _, _, [], _ => rfl
  | tvars, ΓK, ΓR, Γ, r :: rs, colTys => by
    have ih1 := checkArgListTR_eq Δ R D tvars ΓK ΓR Γ r colTys
    have ih2 := checkTableRowsTR_eq Δ R D tvars ΓK ΓR Γ rs colTys
    dsimp only [checkTableRowsTR, checkTableRows]; simp only [ih1, ih2]

private theorem checkRecBodiesTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (k tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty) (ss : List RecSig) (bs : List Expr),
      checkRecBodiesTR Δ R D k tvars ΓK ΓR Γ_rec ss bs = checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs
  | _, _, _, _, _, ss, [] => by cases ss <;> rfl
  | _, _, _, _, _, [], _ :: _ => rfl
  | k, tvars, ΓK, ΓR, Γ_rec, (pbs, ps, rt) :: restS, b :: bs => by
    have ih1 := (synthExprTR_eq Δ R D
      (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).1
      (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.1
      (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.1
      ((ps.map (shiftValTy k)).map (openArrowTy ps.length 0) ++
        (enterPolyBinders tvars ΓK ΓR Γ_rec pbs).2.2.2.map (shiftValTy ps.length)) 0 b).trans
      (applyLetExitExcept_zero _)
    have ih2 := checkRecBodiesTR_eq Δ R D k tvars ΓK ΓR Γ_rec restS bs
    dsimp only [checkRecBodiesTR, checkRecBodies]; simp only [ih1, ih2]

private theorem checkCasesBranchesTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (adt : AdtDecl) (tyArgs : List Ty)
      (retTy : Ty) (brs : List (Nat × Expr)),
      checkCasesBranchesTR Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs =
        checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy brs
  | _, _, _, _, _, _, _, [] => rfl
  | tvars, ΓK, ΓR, Γ, adt, tyArgs, retTy, (vIdx, body) :: rest => by
    cases hv : adt.variants[vIdx]? with
    | none => simp [checkCasesBranchesTR, checkCasesBranches, hv]
    | some vdecl =>
      have ih1 := (synthExprTR_eq Δ R D tvars ΓK ΓR
        ((instantiateVariantFields vdecl tyArgs).map (shiftValTy (instantiateVariantFields vdecl tyArgs).length) ++
          Γ.map (shiftValTy (instantiateVariantFields vdecl tyArgs).length)) 0 body).trans
        (applyLetExitExcept_zero _)
      have ih2 := checkCasesBranchesTR_eq Δ R D tvars ΓK ΓR Γ adt tyArgs retTy rest
      dsimp only [checkCasesBranchesTR, checkCasesBranches]; simp only [hv, ih1, ih2]

private theorem checkCasesElseTR_eq (Δ : Adts) (R : Refines) (D : Defs) :
    ∀ (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (numVars : Nat)
      (brs : List (Nat × Expr)) (retTy : Ty) (eb : Option Expr),
      checkCasesElseTR Δ R D tvars ΓK ΓR Γ numVars brs retTy eb =
        checkCasesElse Δ R D tvars ΓK ΓR Γ numVars brs retTy eb
  | _, _, _, _, _, _, _, none => rfl
  | tvars, ΓK, ΓR, Γ, _, _, _, some elseE => by
    have ih := (synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 elseE).trans (applyLetExitExcept_zero _)
    dsimp only [checkCasesElseTR, checkCasesElse]; simp only [ih]
end

def synthExprFast (Δ : Adts) (R : Refines) (D : Defs) (tvars : Nat)
    (ΓK ΓR : List (List ColKey)) (Γ : List Ty) (e : Expr) : Except String Ty :=
  synthExprTR Δ R D tvars ΓK ΓR Γ 0 e

@[csimp] theorem synthExpr_csimp : @synthExpr = @synthExprFast := by
  funext Δ R D tvars ΓK ΓR Γ e
  exact ((synthExprTR_eq Δ R D tvars ΓK ΓR Γ 0 e).trans (applyLetExitExcept_zero _)).symm

def checkDefList (Δ : Adts) (R : Refines) (D : Defs) : List DefEntry → Except String Unit
  | [] => .ok ()
  | d :: ds =>
    if isVal d.body && checkInputAllocs Δ d.body && freeFrom 0 0 0 d.ty &&
       WfTy Δ 0 [] [] d.ty && WfRefineTy R D 0 [] true d.ty then do
      let bTy ← synthExpr Δ R D 0 [] [] [] d.body
      if strictSubCheck subCheckFuel bTy d.ty then
        checkDefList Δ R D ds
      else .error "def type mismatch"
    else .error "invalid def entry"

def checkProgram (p : Program) : Except String Unit :=
  if checkWfAdts p.adts && checkWfRefinesFull p.adts p.refines p.defs &&
     checkHooksInDefs p.adts p.defs && checkRefinesInDefs p.refines p.defs &&
     checkInputAllocs p.adts p.main && freeFrom 0 0 0 p.mainTy &&
     WfTy p.adts 0 [] [] p.mainTy && WfRefineTy p.refines p.defs 0 [] true p.mainTy then do
    checkDefList p.adts p.refines p.defs p.defs
    let mainActual ← synthExpr p.adts p.refines p.defs 0 [] [] [] p.main
    if strictSubCheck subCheckFuel mainActual p.mainTy then
      .ok ()
    else .error "main expression type mismatch"
  else .error "ill-formed program declarations or annotations"

class CheckerRefineInv (R : Refines) [RI : RefineTypeInv] : Prop where
  cast_ok : ∀ {Δ : Adts} {rId : Nat} {rd : RefineDecl} {args : List (Variance × Ty)}
    {valArgs : List ValIndex} {cond : Expr},
    R[rId]? = some rd →
    args.length = rd.variances.length →
    valArgs.length = rd.valParamTys.length →
    checkRefineCastCond rd (args.map Prod.snd) valArgs cond = true →
    RI.castCond Δ rId cond

theorem trivialCheckerRefineInv (R : Refines) : @CheckerRefineInv R trivialRefineInv :=
  let _ : RefineTypeInv := trivialRefineInv
  { cast_ok := fun _ _ _ _ => trivial }

section
set_option linter.unusedSectionVars false
variable [RI : RefineTypeInv]

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem sepTy_of_getElem {ΓK ΓR : List (List ColKey)} :
    ∀ {l : List Ty} {i : Nat} {t : Ty},
      SepTyList ΓK ΓR l = true → l[i]? = some t → SepTy ΓK ΓR t = true
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, hs, h => by simp [SepTyList] at hs; cases h; exact hs.1
  | _ :: rest, i + 1, _, hs, h => by
    simp [SepTyList] at hs
    exact sepTy_of_getElem (l := rest) hs.2 h

theorem sepTyList_append {ΓK ΓR : List (List ColKey)} :
    ∀ {l1 l2 : List Ty},
      SepTyList ΓK ΓR l1 = true → SepTyList ΓK ΓR l2 = true → SepTyList ΓK ΓR (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | _ :: _, _, h1, h2 => by simp [SepTyList] at h1 ⊢; exact ⟨h1.1, sepTyList_append h1.2 h2⟩

theorem sepTy_from_empty {ΓK ΓR : List (List ColKey)} {t : Ty}
    (hs : SepTy [] [] t = true) : SepTy ΓK ΓR t = true := by
  have hv : AllRenValid [] [] ΓK ΓR (fun i => i) (fun i => i) := by
    refine ⟨fun _ _ h => h, ?_, ?_⟩
    · intro k1 k2 hk
      cases k1 with
      | lit s1 =>
        cases k2 with
        | lit s2 => exact hk
        | kvar j => simp [KeyApart] at hk
      | kvar i =>
        cases k2 <;> simp [KeyApart] at hk
    · intro r k hr
      simp [RowApart] at hr
  have h1 := sepTy_renameAll (ρT := fun i => i) hv hs
  rwa [renameAll_id] at h1

theorem sepTyList_map_shiftTy {ΓK ΓR : List (List ColKey)} (dt : Nat) :
    ∀ {l : List Ty}, SepTyList ΓK ΓR l = true → SepTyList ΓK ΓR (l.map (shiftAll dt 0 0)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp [SepTyList] at h ⊢
    have hv : AllRenValid ΓK ΓR ΓK ΓR (fun i => i + 0) (fun i => i + 0) :=
      ⟨fun _ _ he => by omega,
       fun k1 k2 hk => by
         have h1 : renameColKey (fun i => i + 0) k1 = k1 := by cases k1 <;> simp [renameColKey]
         have h2 : renameColKey (fun i => i + 0) k2 = k2 := by cases k2 <;> simp [renameColKey]
         rwa [h1, h2],
       fun r k hr => by
         have h1 : renameColKey (fun i => i + 0) k = k := by cases k <;> simp [renameColKey]
         rwa [h1]⟩
    exact ⟨sepTy_renameAll hv h.1, sepTyList_map_shiftTy dt h.2⟩

theorem sepTyList_map_shiftKey1 {ΓK ΓR : List (List ColKey)} (avoid : List ColKey) :
    ∀ {l : List Ty}, SepTyList ΓK ΓR l = true →
      SepTyList ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
        (l.map (shiftAll 0 1 0)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp [SepTyList] at h ⊢
    have ht := sepTy_renameAll (ρT := fun i => i + 0) (allRenValid_shiftKey1 ΓK ΓR avoid) h.1
    have heq : shiftAll 0 1 0 t = renameAll (fun i => i + 0) (fun i => i + 1) (fun i => i) t := by
      exact renameAll_ext (fun _ => rfl) (fun _ => rfl) (fun _ => by omega) t
    rw [← heq] at ht
    exact ⟨ht, sepTyList_map_shiftKey1 avoid h.2⟩

theorem sepTyList_map_shiftRow1 {ΓK ΓR : List (List ColKey)} (avoid : List ColKey) :
    ∀ {l : List Ty}, SepTyList ΓK ΓR l = true →
      SepTyList ΓK (avoid :: ΓR) (l.map (shiftAll 0 0 1)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp [SepTyList] at h ⊢
    have ht := sepTy_renameAll (ρT := fun i => i + 0) (allRenValid_shiftRow1 ΓK ΓR avoid) h.1
    have heq : shiftAll 0 0 1 t = renameAll (fun i => i + 0) (fun i => i) (fun i => i + 1) t := by
      exact renameAll_ext (fun _ => rfl) (fun _ => by omega) (fun _ => rfl) t
    rw [← heq] at ht
    exact ⟨ht, sepTyList_map_shiftRow1 avoid h.2⟩

private theorem wfTy_wrapPolyBinders {Δ : Adts} {ps : List Ty} {rt : Ty} :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty},
      checkPolyBindersWf ΓK.length pbs = true →
      (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR Γ pbs
       WfTyList Δ tvars' ΓK' ΓR' ps = true ∧ WfTy Δ tvars' ΓK' ΓR' rt = true) →
      WfTy Δ tvars ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true
  | [], _, _, _, _, _, h => by simp [wrapPolyBinders, WfTy, h.1, h.2]
  | .ty :: bs, _, _, _, _, hpb, h =>
    wfTy_wrapPolyBinders (pbs := bs) hpb h
  | .key avoid :: bs, _, ΓK, _, _, hpb, h => by
    simp [checkPolyBindersWf] at hpb
    have hlen : (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length = ΓK.length + 1 := by simp
    rw [← hlen] at hpb
    simp [wrapPolyBinders, WfTy, hpb.1, wfTy_wrapPolyBinders (pbs := bs) hpb.2 h]
  | .row avoid :: bs, _, _, _, _, hpb, h => by
    simp [checkPolyBindersWf] at hpb
    simp [wrapPolyBinders, WfTy, hpb.1, wfTy_wrapPolyBinders (pbs := bs) hpb.2 h]

private theorem enterPolyBinders_ctx_indep {ps : List Ty} {rt : Ty} {Δ : Adts} :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ1 Γ2 : List Ty},
      (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR Γ1 pbs
       WfTyList Δ tvars' ΓK' ΓR' ps && WfTy Δ tvars' ΓK' ΓR' rt) =
      (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR Γ2 pbs
       WfTyList Δ tvars' ΓK' ΓR' ps && WfTy Δ tvars' ΓK' ΓR' rt)
  | [], _, _, _, _, _ => rfl
  | .ty :: bs, _, _, _, _, _ => enterPolyBinders_ctx_indep (pbs := bs)
  | .key _ :: bs, _, _, _, _, _ => enterPolyBinders_ctx_indep (pbs := bs)
  | .row _ :: bs, _, _, _, _, _ => enterPolyBinders_ctx_indep (pbs := bs)

private theorem checkSigWf_to_wfTyList {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      WfTyList Δ tvars ΓK ΓR (sigRecTys sig) = true
  | [], _ => rfl
  | (pbs, ps, rt) :: rest, h => by
    simp only [checkSigWf, Bool.and_eq_true] at h
    simp only [sigRecTys, List.map_cons, WfTyList, Bool.and_eq_true]
    exact ⟨wfTy_wrapPolyBinders (Γ := []) h.1.1 h.1.2, checkSigWf_to_wfTyList h.2⟩

private theorem checkSigWf_getElem {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)} :
    ∀ {sig : List RecSig} {idx : Nat} {pbs : List PolyBinder} {ps : List Ty} {rt : Ty},
      checkSigWf Δ tvars ΓK ΓR sig = true →
      sig[idx]? = some (pbs, ps, rt) →
      WfTy Δ tvars ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true
  | [], _, _, _, _, _, hg => by simp at hg
  | (pbs0, ps0, rt0) :: _, 0, _, _, _, hs, hg => by
    cases hg
    simp only [checkSigWf, Bool.and_eq_true] at hs
    exact wfTy_wrapPolyBinders (Γ := []) hs.1.1 hs.1.2
  | _ :: rest, idx + 1, _, _, _, hs, hg => by
    simp only [checkSigWf, Bool.and_eq_true] at hs
    exact checkSigWf_getElem (sig := rest) hs.2 hg

private theorem enterPolyBinders_preserves :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty},
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      checkPolyBindersWf ΓK.length pbs = true →
      let (tvars', ΓK', ΓR', Γ') := enterPolyBinders tvars ΓK ΓR Γ pbs
      WfKeyCtx ΓK' = true ∧
      SepTyList ΓK' ΓR' Γ' = true ∧
      freeFromList tvars' ΓK'.length ΓR'.length Γ' = true
  | [], _, _, _, _, hwfK, hsepΓ, hfreeΓ, _ => ⟨hwfK, hsepΓ, hfreeΓ⟩
  | .ty :: bs, _, _, _, _, hwfK, hsepΓ, hfreeΓ, hpb =>
    enterPolyBinders_preserves (pbs := bs) hwfK
      (sepTyList_map_shiftTy 1 hsepΓ)
      (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfreeΓ)
      hpb
  | .key avoid :: bs, tvars, ΓK, ΓR, Γ, hwfK, hsepΓ, hfreeΓ, hpb => by
    simp [checkPolyBindersWf] at hpb
    have hlenK : (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length = ΓK.length + 1 := by simp
    have hlenR : (ΓR.map (shiftKeyList 1)).length = ΓK.length - ΓK.length + ΓR.length := by simp
    have hf' : freeFromList tvars (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length
        (ΓR.map (shiftKeyList 1)).length (Γ.map (shiftAll 0 1 0)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfreeΓ
    rw [← hlenK] at hpb
    exact enterPolyBinders_preserves (pbs := bs)
      (wfKeyCtx_enterKey avoid hwfK)
      (sepTyList_map_shiftKey1 avoid hsepΓ)
      hf'
      hpb.2
  | .row avoid :: bs, tvars, ΓK, ΓR, Γ, hwfK, hsepΓ, hfreeΓ, hpb => by
    simp [checkPolyBindersWf] at hpb
    have hf' : freeFromList tvars ΓK.length (avoid :: ΓR).length (Γ.map (shiftAll 0 0 1)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfreeΓ
    exact enterPolyBinders_preserves (pbs := bs)
      hwfK
      (sepTyList_map_shiftRow1 avoid hsepΓ)
      hf'
      hpb.2

private theorem sepTy_applyPolyArgs {Δ : Adts} {tvars : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) :
    ∀ {args : List PolyArg} {u res : Ty},
      SepTy ΓK ΓR u = true →
      applyPolyArgs Δ tvars ΓK ΓR args u = some res →
      SepTy ΓK ΓR res = true
  | [], _, _, hu, h => by cases h; exact hu
  | arg :: rest, u, _, hu, h => by
    cases arg with
    | ty argTy =>
      cases u with
      | forall_ b =>
        simp only [applyPolyArgs] at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact sepTy_applyPolyArgs hwfK (sepTy_substTy0 (b := b) hwfK (wfTy_to_sepTy hc.1) hc.2 hu) h
        · cases h
      | _ => simp [applyPolyArgs] at h
    | key k =>
      cases u <;> simp only [applyPolyArgs] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact sepTy_applyPolyArgs hwfK (sepTy_substAll (allSubstValid_substKey0 hwfK hc.2) hu) h
      · cases h
    | row sch =>
      cases u <;> simp only [applyPolyArgs] at h <;> try cases h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        exact sepTy_applyPolyArgs hwfK
          (sepTy_substAll (allSubstValid_substRow0 hwfK (wfSchema_to_sepSchema hc.1.1) hc.2) hu) h
      · cases h

theorem sepTyList_substTyList_any {ΓK ΓR : List (List ColKey)}
    {tyArgs : List Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hsepArgs : SepTyList ΓK ΓR tyArgs = true)
    (hnmArgs : noSurfaceMethList tyArgs = true) :
    ∀ {fs : List (PString × Ty)},
      (∀ p ∈ fs, SepTy [] [] p.2 = true) →
      SepTyList ΓK ΓR (fs.map (fun (_, ft) => substTyList tyArgs ft)) = true
  | [], _ => rfl
  | (_, ft) :: rest, hall => by
    simp only [List.map_cons, SepTyList, Bool.and_eq_true]
    have hft : SepTy ΓK ΓR ft = true := sepTy_from_empty (hall _ List.mem_cons_self)
    have hv : AllSubstValid ΓK ΓR ΓK ΓR
        (fun i => match tyArgs[i]? with | some u => u | none => .tvar (i - tyArgs.length))
        ColKey.kvar idRowSubst := by
      refine ⟨hwfK, ?_, fun _ _ hk => by rwa [substColKey_id, substColKey_id],
        fun _ => rfl, fun _ => rfl, ?_⟩
      · intro i
        cases hg : tyArgs[i]? with
        | none =>
          simp only [hg]
          exact ⟨rfl, rfl⟩
        | some u =>
          simp only [hg]
          have hn : ∀ {l : List Ty} {idx : Nat} {x : Ty},
              noSurfaceMethList l = true → l[idx]? = some x → noSurfaceMeth x = true := by
            intro l idx x hn hget
            induction l generalizing idx with
            | nil => simp at hget
            | cons hd tl ih =>
              simp [noSurfaceMethList] at hn
              cases idx with
              | zero => cases hget; exact hn.1
              | succ m => exact ih hn.2 hget
          exact ⟨sepTy_of_getElem hsepArgs hg, hn hnmArgs hg⟩
      · intro r k hr
        rw [substColKey_id]
        simp [idRowSubst, KeyApartFromSchema, Schema.entries, Schema.tail, hr]
    exact ⟨sepTy_substAll hv hft,
      sepTyList_substTyList_any hwfK hsepArgs hnmArgs (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩

theorem freeFromList_substTyList_any {nt nk nr : Nat} {tyArgs : List Ty}
    (hfArgs : freeFromList nt nk nr tyArgs = true) :
    ∀ {fs : List (PString × Ty)},
      (∀ p ∈ fs, freeFrom tyArgs.length 0 0 p.2 = true) →
      freeFromList nt nk nr (fs.map (fun (_, ft) => substTyList tyArgs ft)) = true
  | [], _ => rfl
  | (_, ft) :: rest, hall => by
    simp only [List.map_cons, freeFromList, Bool.and_eq_true]
    have hft0 : freeFrom tyArgs.length nk nr ft = true :=
      freeFrom_mono (hall _ List.mem_cons_self) (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _)
    have hft : freeFrom nt nk nr (substTyList tyArgs ft) = true := by
      refine freeFrom_substAll hft0 ?_ (fun i hi => by simp [freeColKey, hi])
        (fun i hi => by simp [idRowSubst, freeFromSchema, freeFromKeyFields, freeFromRowTail, hi])
      intro i hi
      rw [List.getElem?_eq_getElem hi]
      exact freeFrom_of_getElem hfArgs (List.getElem?_eq_getElem hi)
    exact ⟨hft, freeFromList_substTyList_any hfArgs (fun p hp => hall p (List.mem_cons_of_mem _ hp))⟩

private theorem hasType_subCheck {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {S T : Ty}
    (hwfK : WfKeyCtx ΓK = true)
    (hsepS : SepTy ΓK ΓR S = true)
    (hsepT : SepTy ΓK ΓR T = true)
    (hfreeT : freeFrom tvars ΓK.length ΓR.length T = true)
    (he : HasType Δ D [] tvars ΓK ΓR Γ e S)
    (hsc : strictSubCheck subCheckFuel S T = true) :
    HasType Δ D [] tvars ΓK ΓR Γ e T :=
  .t_subsumption he hfreeT (strictSubCheck_sepSub hwfK hsepS hsepT hsc)

private theorem hasType_to_top {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {S : Ty}
    (hsepS : SepTy ΓK ΓR S = true)
    (hnmS : noSurfaceMeth S = true)
    (he : HasType Δ D [] tvars ΓK ΓR Γ e S) :
    HasType Δ D [] tvars ΓK ΓR Γ e .top :=
  .t_subsumption he rfl (.sep_top hsepS hnmS)

theorem sepTyFields_recExtend {ΓK ΓR : List (List ColKey)}
    {baseFs updTys : List (PString × Ty)}
    (hb : SepTyFields ΓK ΓR baseFs = true)
    (hu : SepTyFields ΓK ΓR updTys = true) :
    SepTyFields ΓK ΓR (recExtendFields baseFs updTys) = true := by
  have hrep : ∀ {l : List (PString × Ty)}, SepTyFields ΓK ΓR l = true →
      SepTyFields ΓK ΓR (replaceRecordFields updTys l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, t⟩
      simp [SepTyFields] at hl
      simp only [replaceRecordFields]
      cases hlk : lookupField updTys k with
      | some u => simp [SepTyFields, sepTy_of_lookupField hu hlk, ih hl.2]
      | none => simp [SepTyFields, hl.1, ih hl.2]
  have happ : ∀ {l : List (PString × Ty)}, SepTyFields ΓK ΓR l = true →
      SepTyFields ΓK ΓR (appendNewRecordFields baseFs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, u⟩
      simp [SepTyFields] at hl
      simp only [appendNewRecordFields]
      cases lookupField baseFs k with
      | some _ => exact ih hl.2
      | none => simp [SepTyFields, hl.1, ih hl.2]
  have hmrg : ∀ {l1 l2 : List (PString × Ty)},
      SepTyFields ΓK ΓR l1 = true → SepTyFields ΓK ΓR l2 = true →
      SepTyFields ΓK ΓR (l1 ++ l2) = true := by
    intro l1 l2 h1 h2
    induction l1 with
    | nil => exact h2
    | cons _ _ ih => simp [SepTyFields] at h1 ⊢; exact ⟨h1.1, ih h1.2⟩
  exact hmrg (hrep hb) (happ hu)

theorem distinctStrings_to_pairwiseLit (ΓK : List (List ColKey)) :
    ∀ {ss : List PString}, distinctStrings ss = true → pairwiseKeyApart ΓK (ss.map ColKey.lit) = true
  | [], _ => rfl
  | s :: ss, h => by
    simp [distinctStrings] at h
    simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
    refine ⟨?_, distinctStrings_to_pairwiseLit ΓK h.2⟩
    intro k hk
    obtain ⟨s2, hs2, rfl⟩ := List.mem_map.mp hk
    simp only [KeyApart, bne_iff_ne]
    intro heq
    subst heq
    exact h.1 hs2

private theorem checkOpenOverrides_sound {ΓK ΓR : List (List ColKey)} {sObj : Schema}
    (hwfK : WfKeyCtx ΓK = true)
    (hsepObj : SepSchema ΓK ΓR sObj = true) :
    ∀ {updTys : List (PString × Ty)},
      SepTyFields ΓK ΓR updTys = true →
      checkOpenOverrides subCheckFuel sObj updTys = true →
      OpenOverrideFields ΓK ΓR sObj updTys
  | [], _, _ => .nil
  | (k, uTy) :: rest, hsepU, hc => by
    simp only [SepTyFields, Bool.and_eq_true] at hsepU
    simp only [checkOpenOverrides, Bool.and_eq_true] at hc
    have hkf : SepKeyFields ΓK ΓR sObj.entries = true := by
      cases sObj; simp only [SepSchema, Bool.and_eq_true] at hsepObj; exact hsepObj.1.1.2
    cases hlk : lookupColKey sObj.entries (.lit k) with
    | none => simp [hlk] at hc
    | some tDecl =>
      rw [hlk] at hc
      dsimp only at hc
      have htDecl : SepTy ΓK ΓR tDecl = true := sepTy_of_lookupColKey hkf hlk
      split at hc
      · rename_i hnm
        exact .cons_val hlk hnm (strictSubCheck_sepSub hwfK hsepU.1 htDecl hc.1)
          (checkOpenOverrides_sound hwfK hsepObj hsepU.2 hc.2)
      · cases uTy with
        | meth selfU fnTy =>
          simp only [Bool.and_eq_true] at hc
          have hselfU : SepTy ΓK ΓR selfU = true := by
            simp [SepTy] at hsepU; exact hsepU.1.1.1
          have hfn : SepTy ΓK ΓR fnTy = true := by
            simp [SepTy] at hsepU; exact hsepU.1.1.2
          exact .cons_meth hlk
            (strictValidSelfCheck_sepSub hwfK hsepObj hselfU hc.1.1)
            (strictSubCheck_sepSub hwfK hfn htDecl hc.1.2)
            (checkOpenOverrides_sound hwfK hsepObj hsepU.2 hc.2)
        | _ => simp at hc

private theorem sepKeyFields_to_sepTyList {ΓK ΓR : List (List ColKey)} :
    ∀ {es : List (ColKey × Ty)}, SepKeyFields ΓK ΓR es = true → SepTyList ΓK ΓR (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: _, h => by simp [SepKeyFields] at h; simp [SepTyList, h.1, sepKeyFields_to_sepTyList h.2]

private theorem noSurfaceMethKeyFields_to_list :
    ∀ {es : List (ColKey × Ty)}, noSurfaceMethKeyFields es = true → noSurfaceMethList (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: _, h => by simp [noSurfaceMethKeyFields] at h; simp [noSurfaceMethList, h.1, noSurfaceMethKeyFields_to_list h.2]

private theorem freeFromKeyFields_to_list {nt nk nr : Nat} :
    ∀ {es : List (ColKey × Ty)}, freeFromKeyFields nt nk nr es = true → freeFromList nt nk nr (es.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: _, h => by simp [freeFromKeyFields] at h; simp [freeFromList, h.1.2, freeFromKeyFields_to_list h.2]

private theorem schemaAllColsTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : SepSchema ΓK ΓR s = true)
    (hf : freeFromSchema nt nk nr s = true) :
    SepTy ΓK ΓR (schemaAllColsTy s) = true ∧
    noSurfaceMeth (schemaAllColsTy s) = true ∧
    freeFrom nt nk nr (schemaAllColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    have hnm_es : noSurfaceMethList (es.map Prod.snd) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact noSurfaceMethKeyFields_to_list hs.1.1.1.2
    have hkf_es : SepTyList ΓK ΓR (es.map Prod.snd) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact sepKeyFields_to_sepTyList hs.1.1.2
    have hff_es : freeFromList nt nk nr (es.map Prod.snd) = true := by
      simp [freeFromSchema] at hf; exact freeFromKeyFields_to_list hf.1
    cases tl with
    | closed =>
      simp only [schemaAllColsTy, Schema.tail, Schema.entries]
      exact ⟨sepTy_joinTyList hkf_es, noSurfaceMeth_joinTyList hnm_es, freeFrom_joinTyList hff_es⟩
    | slush u =>
      have hu_sep : SepTy ΓK ΓR u = true := by
        simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.1
      have hu_nm : noSurfaceMeth u = true := by
        simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.2
      have hu_ff : freeFrom nt nk nr u = true := by
        simp [freeFromSchema, freeFromRowTail] at hf; exact hf.2
      simp only [schemaAllColsTy, schemaSlushRetTy, Schema.tail, Schema.entries]
      exact ⟨sepTy_joinTyList (by simp [SepTyList, hu_sep, hkf_es]),
        noSurfaceMeth_joinTyList (by simp [noSurfaceMethList, hu_nm, hnm_es]),
        freeFrom_joinTyList (by simp [freeFromList, hu_ff, hff_es])⟩
    | rvar _ => exact ⟨rfl, rfl, rfl⟩

private theorem sepSchemaSub_of_schemaAllColsTy {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {s : Schema} {v : Ty}
    (hs : SepSchema ΓK ΓR s = true)
    (hv : SepTy ΓK ΓR v = true)
    (hnm : noSurfaceMeth v = true)
    (hsub : SepSub ΓK ΓR (schemaAllColsTy s) v) :
    SepSchemaSub ΓK ΓR s (.mk [] (.slush v) false) ∧
    SepSchemaSub ΓK ΓR s (.mk s.entries (.slush v) false) := by
  have hkf_es : SepTyList ΓK ΓR (s.entries.map Prod.snd) = true := by
    cases s; simp only [SepSchema, Bool.and_eq_true] at hs; exact sepKeyFields_to_sepTyList hs.1.1.2
  have hcols_all : ∀ t ∈ s.entries.map Prod.snd, SepSub ΓK ΓR t (schemaAllColsTy s) := by
    intro t ht
    cases s with
    | mk es tl ord =>
      cases tl with
      | closed => exact mem_sepSub_joinTyList hwfK hkf_es ht
      | slush u =>
        have hu_sep : SepTy ΓK ΓR u = true := by
          simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.1
        exact mem_sepSub_joinTyList hwfK (by simp [SepTyList, hu_sep, hkf_es]) (List.mem_cons_of_mem _ ht)
      | rvar _ =>
        have ht_sep : ∀ {l : List Ty}, SepTyList ΓK ΓR l = true → ∀ x ∈ l, SepTy ΓK ΓR x = true := by
          intro l hl x hx
          induction l with
          | nil => cases hx
          | cons hd rest ih =>
            simp [SepTyList] at hl
            cases List.mem_cons.mp hx with
            | inl h => subst h; exact hl.1
            | inr h => exact ih hl.2 h
        have ht_nm : ∀ {l : List (ColKey × Ty)}, noSurfaceMethKeyFields l = true → ∀ x ∈ l.map Prod.snd, noSurfaceMeth x = true := by
          intro l hl x hx
          induction l with
          | nil => cases hx
          | cons hd rest ih =>
            simp [noSurfaceMethKeyFields] at hl
            cases List.mem_cons.mp hx with
            | inl h => subst h; exact hl.1
            | inr h => exact ih hl.2 h
        have hnm_es0 : noSurfaceMethKeyFields es = true := by
          simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.2
        exact .sep_top (ht_sep hkf_es t ht) (ht_nm hnm_es0 t ht)
  have hcols : ∀ t ∈ s.entries.map Prod.snd, SepSub ΓK ΓR t v :=
    fun t ht => .sep_trans (hcols_all t ht) hsub
  have htl : SepTailSlush ΓK ΓR s.tail v := by
    cases s with
    | mk es tl ord =>
      cases tl with
      | closed => exact .closed
      | slush u =>
        have hu_sep : SepTy ΓK ΓR u = true := by
          simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.1
        have hu_sub : SepSub ΓK ΓR u (schemaAllColsTy (.mk es (.slush u) ord)) :=
          mem_sepSub_joinTyList hwfK (by simp [SepTyList, hu_sep, hkf_es]) List.mem_cons_self
        exact .slush (.sep_trans hu_sub hsub)
      | rvar _ => exact .rvar hsub
  exact ⟨sepSchemaSub_to_empty_slush hs hv hnm hcols htl,
    sepSchemaSub_keep_entries_slush hwfK hs hv hnm htl⟩

private theorem schemaTailColsTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)} {s : Schema}
    (hs : SepSchema ΓK ΓR s = true)
    (hf : freeFromSchema nt nk nr s = true) :
    SepTy ΓK ΓR (schemaTailColsTy s) = true ∧
    noSurfaceMeth (schemaTailColsTy s) = true ∧
    freeFrom nt nk nr (schemaTailColsTy s) = true := by
  cases s with
  | mk es tl ord =>
    cases tl with
    | closed => exact ⟨rfl, rfl, rfl⟩
    | slush u =>
      have hu_sep : SepTy ΓK ΓR u = true := by
        simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.1
      have hu_nm : noSurfaceMeth u = true := by
        simp only [SepSchema, SepRowTail, Bool.and_eq_true] at hs; exact hs.1.2.2
      have hu_ff : freeFrom nt nk nr u = true := by
        simp [freeFromSchema, freeFromRowTail] at hf; exact hf.2
      exact ⟨hu_sep, hu_nm, hu_ff⟩
    | rvar _ => exact ⟨rfl, rfl, rfl⟩

private theorem sepSchemaSub_keep_of_schemaTailColsTy {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {s : Schema} {v : Ty}
    (hs : SepSchema ΓK ΓR s = true)
    (hv : SepTy ΓK ΓR v = true)
    (hnm : noSurfaceMeth v = true)
    (hsub : SepSub ΓK ΓR (schemaTailColsTy s) v) :
    SepSchemaSub ΓK ΓR s (.mk s.entries (.slush v) false) := by
  have htl : SepTailSlush ΓK ΓR s.tail v := by
    cases s with
    | mk es tl ord =>
      cases tl with
      | closed => exact .closed
      | slush u => exact .slush hsub
      | rvar _ => exact .rvar hsub
  exact sepSchemaSub_keep_entries_slush hwfK hs hv hnm htl

private theorem sepSchema_hconcat_static {ΓK ΓR : List (List ColKey)}
    {s1 : Schema} {es2 : List (ColKey × Ty)} {ord2 : Bool}
    (hs1 : SepSchema ΓK ΓR s1 = true)
    (hs2 : SepSchema ΓK ΓR (.mk es2 .closed ord2) = true)
    (hnsl : !isSlushTail s1.tail = true)
    (hap : es2.all (fun (k2, _) => KeyApartFromSchema ΓK ΓR k2 s1) = true) :
    SepSchema ΓK ΓR (.mk (s1.entries ++ es2) s1.tail (s1.ordered && ord2)) = true := by
  cases s1 with
  | mk es1 tl1 ord1 =>
    have hpw1 : pairwiseKeyApart ΓK (es1.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.1
    have hnm1 : noSurfaceMethKeyFields es1 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.1.2
    have hkf1 : SepKeyFields ΓK ΓR es1 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.1.1.2
    have hpw2 : pairwiseKeyApart ΓK (es2.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.1
    have hnm2 : noSurfaceMethKeyFields es2 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.1.2
    have hkf2 : SepKeyFields ΓK ΓR es2 = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs2; exact hs2.1.1.2
    have hpw_all : pairwiseKeyApart ΓK ((es1 ++ es2).map Prod.fst) = true := by
      rw [List.map_append]
      refine pairwiseKeyApart_append hpw1 hpw2 ?_
      intro x hx y hy
      obtain ⟨⟨kx, tx⟩, hpx, rfl⟩ := List.mem_map.mp hx
      obtain ⟨⟨ky, ty⟩, hpy, rfl⟩ := List.mem_map.mp hy
      have hka := List.all_eq_true.mp hap (ky, ty) hpy
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
      rw [keyApart_symm]
      exact hka.1 (kx, tx) hpx
    have hnm_app : ∀ {l1 l2 : List (ColKey × Ty)},
        noSurfaceMethKeyFields l1 = true → noSurfaceMethKeyFields l2 = true →
        noSurfaceMethKeyFields (l1 ++ l2) = true := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => exact h2
      | cons _ _ ih => simp [noSurfaceMethKeyFields] at h1 ⊢; exact ⟨h1.1, ih h1.2⟩
    have hkf_app : ∀ {l1 l2 : List (ColKey × Ty)},
        SepKeyFields ΓK ΓR l1 = true → SepKeyFields ΓK ΓR l2 = true →
        SepKeyFields ΓK ΓR (l1 ++ l2) = true := by
      intro l1 l2 h1 h2
      induction l1 with
      | nil => exact h2
      | cons _ _ ih => simp [SepKeyFields] at h1 ⊢; exact ⟨h1.1, ih h1.2⟩
    cases tl1 with
    | slush _ => simp [Schema.tail, isSlushTail] at hnsl
    | closed =>
      simp only [Schema.entries, Schema.tail, SepSchema, SepRowTail, Bool.and_eq_true]
      exact ⟨⟨⟨⟨hpw_all, hnm_app hnm1 hnm2⟩, hkf_app hkf1 hkf2⟩, trivial⟩, trivial⟩
    | rvar r =>
      have hord1 : !ord1 = true := by simp only [SepSchema, Bool.and_eq_true] at hs1; exact hs1.2.1
      have hord1_f : ord1 = false := by cases ord1 <;> simp at hord1 ⊢
      subst hord1_f
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, SepRowTail, Bool.false_and, Bool.and_eq_true, List.all_eq_true] at hs1 ⊢
      refine ⟨⟨⟨⟨hpw_all, hnm_app hnm1 hnm2⟩, hkf_app hkf1 hkf2⟩, trivial⟩, rfl, ?_⟩
      intro p hp
      cases List.mem_append.mp hp with
      | inl hp1 => exact hs1.2.2 p hp1
      | inr hp2 =>
        have hka := List.all_eq_true.mp hap p hp2
        simp only [KeyApartFromSchema, Schema.tail, Bool.and_eq_true] at hka
        exact hka.2

theorem sepSchema_replaceCol {ΓK ΓR : List (List ColKey)}
    {s : Schema} {k : ColKey} {vTy : Ty}
    (hs : SepSchema ΓK ΓR s = true)
    (hv : SepTy ΓK ΓR vTy = true)
    (hnm : noSurfaceMeth vTy = true) :
    SepSchema ΓK ΓR (.mk (replaceColEntries k vTy s.entries) s.tail s.ordered) = true := by
  cases s with
  | mk es tl ord =>
    have hfst : ∀ (l : List (ColKey × Ty)), (replaceColEntries k vTy l).map Prod.fst = l.map Prod.fst := by
      intro l
      induction l with
      | nil => rfl
      | cons p rest ih => rcases p with ⟨ek, et⟩; simp only [replaceColEntries]; split <;> simp [ih]
    have hnm_rep : ∀ {l : List (ColKey × Ty)}, noSurfaceMethKeyFields l = true →
        noSurfaceMethKeyFields (replaceColEntries k vTy l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨ek, et⟩
        simp [noSurfaceMethKeyFields] at hl
        simp only [replaceColEntries]
        split <;> simp [noSurfaceMethKeyFields, hnm, hl.1, ih hl.2]
    have hkf_rep : ∀ {l : List (ColKey × Ty)}, SepKeyFields ΓK ΓR l = true →
        SepKeyFields ΓK ΓR (replaceColEntries k vTy l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p rest ih =>
        rcases p with ⟨ek, et⟩
        simp [SepKeyFields] at hl
        simp only [replaceColEntries]
        split <;> simp [SepKeyFields, hv, hl.1, ih hl.2]
    cases tl with
    | closed =>
      simp only [Schema.entries, Schema.tail, SepSchema, SepRowTail, Bool.and_eq_true] at hs ⊢
      rw [hfst]
      exact ⟨⟨⟨⟨hs.1.1.1.1, hnm_rep hs.1.1.1.2⟩, hkf_rep hs.1.1.2⟩, trivial⟩, trivial⟩
    | slush u =>
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, Bool.and_eq_true] at hs ⊢
      rw [hfst]
      exact ⟨⟨⟨⟨hs.1.1.1.1, hnm_rep hs.1.1.1.2⟩, hkf_rep hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
    | rvar r =>
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, SepRowTail, Bool.and_eq_true, List.all_eq_true] at hs ⊢
      rw [hfst]
      refine ⟨⟨⟨⟨hs.1.1.1.1, hnm_rep hs.1.1.1.2⟩, hkf_rep hs.1.1.2⟩, trivial⟩, hs.2.1, ?_⟩
      intro p hp
      have hfm : p.1 ∈ (replaceColEntries k vTy es).map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
      rw [hfst] at hfm
      obtain ⟨p0, hp0, heqk⟩ := List.mem_map.mp hfm
      rw [← heqk]
      exact hs.2.2 p0 hp0

theorem sepSchema_dropCol {ΓK ΓR : List (List ColKey)} {s : Schema} {k : ColKey}
    (hs : SepSchema ΓK ΓR s = true) :
    SepSchema ΓK ΓR (.mk (dropColEntries k s.entries) s.tail s.ordered) = true := by
  cases s with
  | mk es tl ord =>
    have hmem_drop : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty}, p ∈ dropColEntries k l → p ∈ l := by
      intro l p hp
      induction l with
      | nil => cases hp
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp only [dropColEntries] at hp
        split at hp
        · exact List.mem_cons_of_mem _ (ih hp)
        · cases List.mem_cons.mp hp with
          | inl h => subst h; exact List.mem_cons_self
          | inr h => exact List.mem_cons_of_mem _ (ih h)
    have hpw_drop : ∀ {l : List (ColKey × Ty)}, pairwiseKeyApart ΓK (l.map Prod.fst) = true →
        pairwiseKeyApart ΓK ((dropColEntries k l).map Prod.fst) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hl
        simp only [dropColEntries]
        split
        · exact ih hl.2
        · simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
          refine ⟨?_, ih hl.2⟩
          intro y hy
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
          exact hl.1 p.1 (List.mem_map.mpr ⟨p, hmem_drop hp, rfl⟩)
    have hnm_drop : ∀ {l : List (ColKey × Ty)}, noSurfaceMethKeyFields l = true →
        noSurfaceMethKeyFields (dropColEntries k l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp [noSurfaceMethKeyFields] at hl
        simp only [dropColEntries]
        split
        · exact ih hl.2
        · simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
    have hkf_drop : ∀ {l : List (ColKey × Ty)}, SepKeyFields ΓK ΓR l = true →
        SepKeyFields ΓK ΓR (dropColEntries k l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp [SepKeyFields] at hl
        simp only [dropColEntries]
        split
        · exact ih hl.2
        · simp [SepKeyFields, hl.1, ih hl.2]
    cases tl with
    | closed =>
      simp only [Schema.entries, Schema.tail, SepSchema, SepRowTail, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨⟨⟨hpw_drop hs.1.1.1.1, hnm_drop hs.1.1.1.2⟩, hkf_drop hs.1.1.2⟩, trivial⟩, trivial⟩
    | slush u =>
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨⟨⟨hpw_drop hs.1.1.1.1, hnm_drop hs.1.1.1.2⟩, hkf_drop hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
    | rvar r =>
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, SepRowTail, Bool.and_eq_true, List.all_eq_true] at hs ⊢
      exact ⟨⟨⟨⟨hpw_drop hs.1.1.1.1, hnm_drop hs.1.1.1.2⟩, hkf_drop hs.1.1.2⟩, trivial⟩, hs.2.1,
        fun p hp => hs.2.2 p (hmem_drop hp)⟩

theorem sepSchema_renameCol {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true)
    {s : Schema} {kOld kNew : ColKey}
    (hs : SepSchema ΓK ΓR s = true)
    (hap : KeyApartFromSchema ΓK ΓR kNew s = true) :
    SepSchema ΓK ΓR (.mk (renameColEntries kOld kNew s.entries) s.tail s.ordered) = true := by
  cases s with
  | mk es tl ord =>
    have hka_es : ∀ p ∈ es, KeyApart ΓK kNew p.1 = true := by
      simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hap
      exact hap.1
    have hmem_ren : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
        pairwiseKeyApart ΓK (l.map Prod.fst) = true →
        p ∈ renameColEntries kOld kNew l →
        p ∈ l ∨ p.1 = kNew := by
      intro l p hpw hp
      induction l with
      | nil => cases hp
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hpw
        simp only [renameColEntries] at hp
        split at hp
        · cases List.mem_cons.mp hp with
          | inl h => subst h; exact Or.inr rfl
          | inr h =>
            cases ih hpw.2 h with
            | inl hm => exact Or.inl (List.mem_cons_of_mem _ hm)
            | inr hk => exact Or.inr hk
        · cases List.mem_cons.mp hp with
          | inl h => subst h; exact Or.inl List.mem_cons_self
          | inr h =>
            cases ih hpw.2 h with
            | inl hm => exact Or.inl (List.mem_cons_of_mem _ hm)
            | inr hk => exact Or.inr hk
    have hnot_old : ∀ {l : List (ColKey × Ty)} {p : ColKey × Ty},
        (∀ x ∈ l.map Prod.fst, KeyApart ΓK kOld x = true) →
        p ∈ renameColEntries kOld kNew l → p ∈ l := by
      intro l p hall hp
      induction l with
      | nil => cases hp
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        have hne : kOld ≠ ek := keyApart_ne hwfK (hall ek List.mem_cons_self)
        have hb : (ek == kOld) = false := by
          cases h : (ek == kOld)
          · rfl
          · exact False.elim (hne (LawfulBEq.eq_of_beq h).symm)
        simp only [renameColEntries, hb] at hp
        cases List.mem_cons.mp hp with
        | inl h => subst h; exact List.mem_cons_self
        | inr h =>
          exact List.mem_cons_of_mem _
            (ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) h)
    have hpw_ren : ∀ {l : List (ColKey × Ty)},
        (∀ p ∈ l, p ∈ es) →
        pairwiseKeyApart ΓK (l.map Prod.fst) = true →
        pairwiseKeyApart ΓK ((renameColEntries kOld kNew l).map Prod.fst) = true := by
      intro l hsub hpw
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true] at hpw
        simp only [renameColEntries]
        by_cases heq : (ek == kOld) = true
        · have hek : ek = kOld := LawfulBEq.eq_of_beq heq
          subst hek
          simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
          refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hpw.2⟩
          intro y hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          have hq_mem : q ∈ rest := hnot_old hpw.1 hq
          exact hka_es q (hsub q (List.mem_cons_of_mem _ hq_mem))
        · have hb : (ek == kOld) = false := by
            cases hh : (ek == kOld)
            · rfl
            · exact False.elim (heq hh)
          simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
          refine ⟨?_, ih (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) hpw.2⟩
          intro y hy
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
          cases hmem_ren hpw.2 hq with
          | inl hqm => exact hpw.1 q.1 (List.mem_map.mpr ⟨q, hqm, rfl⟩)
          | inr hqk =>
            rw [hqk, keyApart_symm]
            exact hka_es (ek, et) (hsub (ek, et) List.mem_cons_self)
    have hnm_ren : ∀ {l : List (ColKey × Ty)}, noSurfaceMethKeyFields l = true →
        noSurfaceMethKeyFields (renameColEntries kOld kNew l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp [noSurfaceMethKeyFields] at hl
        simp only [renameColEntries]
        split <;> simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
    have hkf_ren : ∀ {l : List (ColKey × Ty)}, SepKeyFields ΓK ΓR l = true →
        SepKeyFields ΓK ΓR (renameColEntries kOld kNew l) = true := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd rest ih =>
        rcases hd with ⟨ek, et⟩
        simp [SepKeyFields] at hl
        simp only [renameColEntries]
        split <;> simp [SepKeyFields, hl.1, ih hl.2]
    cases tl with
    | closed =>
      simp only [Schema.entries, Schema.tail, SepSchema, SepRowTail, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨⟨⟨hpw_ren (fun _ hp => hp) hs.1.1.1.1, hnm_ren hs.1.1.1.2⟩, hkf_ren hs.1.1.2⟩, trivial⟩, trivial⟩
    | slush u =>
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, Bool.and_eq_true] at hs ⊢
      exact ⟨⟨⟨⟨hpw_ren (fun _ hp => hp) hs.1.1.1.1, hnm_ren hs.1.1.1.2⟩, hkf_ren hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
    | rvar r =>
      have hpw0 : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
        simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
      simp only [Schema.entries, Schema.tail, Schema.ordered, SepSchema, SepRowTail, Bool.and_eq_true, List.all_eq_true] at hs ⊢
      refine ⟨⟨⟨⟨hpw_ren (fun _ hp => hp) hpw0, hnm_ren hs.1.1.1.2⟩, hkf_ren hs.1.1.2⟩, trivial⟩, hs.2.1, ?_⟩
      intro p hp
      cases hmem_ren hpw0 hp with
      | inl hpm => exact hs.2.2 p hpm
      | inr hpk =>
        rw [hpk]
        simp only [KeyApartFromSchema, Schema.tail, Bool.and_eq_true] at hap
        exact hap.2

theorem sepSchema_selectLookup {ΓK ΓR : List (List ColKey)}
    {es : List (ColKey × Ty)}
    (hnm : noSurfaceMethKeyFields es = true)
    (hkf : SepKeyFields ΓK ΓR es = true) :
    ∀ {ks : List ColKey} {outEs : List (ColKey × Ty)},
      selectLookupCols es ks = some outEs →
      outEs.map Prod.fst = ks ∧
      noSurfaceMethKeyFields outEs = true ∧
      SepKeyFields ΓK ΓR outEs = true
  | [], _, h => by simp [selectLookupCols] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  | k :: ks, _, h => by
    simp only [selectLookupCols] at h
    cases hlk : lookupColKey es k with
    | none => simp [hlk] at h
    | some t =>
      cases hrest : selectLookupCols es ks with
      | none => simp [hlk, hrest] at h
      | some rest =>
        simp [hlk, hrest] at h
        subst h
        obtain ⟨hfst, hnm_r, hkf_r⟩ := sepSchema_selectLookup hnm hkf hrest
        have hnmt : ∀ {l : List (ColKey × Ty)} {k0 : ColKey} {t0 : Ty},
            noSurfaceMethKeyFields l = true → lookupColKey l k0 = some t0 → noSurfaceMeth t0 = true := by
          intro l k0 t0 hn hl
          induction l with
          | nil => simp [lookupColKey] at hl
          | cons p r ih =>
            simp [noSurfaceMethKeyFields] at hn
            simp [lookupColKey] at hl
            split at hl
            · cases hl; exact hn.1
            · exact ih hn.2 hl
        exact ⟨by simp [hfst],
          by simp [noSurfaceMethKeyFields, hnmt hnm hlk, hnm_r],
          by simp [SepKeyFields, sepTy_of_lookupColKey hkf hlk, hkf_r]⟩

private theorem hasTypeSelectCols_of_extract {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts : List Ty} {ks : List ColKey},
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts →
      extractSingKeys ts = some ks →
      HasTypeSelectCols Δ D [] tvars ΓK ΓR Γ es ks
  | [], [], _, .nil, h => by simp [extractSingKeys] at h; subst h; exact .nil
  | _ :: _, t :: ts, _, .cons ht hts, h => by
    cases t <;> simp only [extractSingKeys] at h <;> try cases h
    cases hex : extractSingKeys ts with
    | none => simp [hex] at h
    | some ks0 =>
      simp [hex] at h
      subst h
      exact .cons ht (hasTypeSelectCols_of_extract hts hex)

private theorem hasTypeArgs_str_of_allSubStr {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
    (hwfK : WfKeyCtx ΓK = true) :
    ∀ {es : List Expr} {ts : List Ty},
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts →
      SepTyList ΓK ΓR ts = true →
      allSubStr ts = true →
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es (List.replicate es.length .str)
  | [], [], .nil, _, _ => .nil
  | _ :: _, _ :: _, .cons ht hts, hsep, hall => by
    simp [SepTyList] at hsep
    simp [allSubStr] at hall
    exact .cons (hasType_subCheck hwfK hsep.1 rfl rfl ht hall.1)
      (hasTypeArgs_str_of_allSubStr hwfK hts hsep.2 hall.2)

private theorem synthFieldList_fst {Δ : Adts} {R : Refines} {D : Defs} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts → fts.map Prod.fst = fs.map Prod.fst
  | [], _, h => by unfold synthFieldList at h; cases h; rfl
  | (_, _) :: _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, _, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hfs, hret⟩ := bind_ok_inv hrest
    cases hret
    simp [synthFieldList_fst hfs]

private theorem subCheck_singStr_str (k : ColKey) : strictSubCheck subCheckFuel (.singStr k) .str = true := by
  simp [subCheckFuel, strictSubCheck, subCheckGen, tyEq, scStruct]

private theorem hasType_unfoldRefineHead {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty}
    (hsepT : SepTy ΓK ΓR T = true)
    (hfΓ : freeFromList tvars ΓK.length ΓR.length Γ = true)
    (he : HasType Δ D [] tvars ΓK ΓR Γ e T) :
    HasType Δ D [] tvars ΓK ΓR Γ e (unfoldRefineHead T) ∧
    SepTy ΓK ΓR (unfoldRefineHead T) = true :=
  ⟨.t_subsumption he (freeFrom_unfoldRefineHead (hasType_freeFrom he hfΓ)) (sepSub_unfoldRefineHead hsepT),
   sepTy_unfoldRefineHead hsepT⟩

mutual
private def genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr ck => .singStr ck
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r =>
    .arrow (genValIdxMapList drop remap (d + 1) (flipEscapePol pol) ps)
      (genValIdxMap drop remap (d + 1) pol r)
  | .meth s fn =>
    .meth (genValIdxMap drop remap d (flipEscapePol pol) s)
      (genValIdxMap drop remap d pol fn)
  | .forall_ b => .forall_ (genValIdxMap drop remap d pol b)
  | .forallKey av b => .forallKey av (genValIdxMap drop remap d pol b)
  | .forallRow av b => .forallRow av (genValIdxMap drop remap d pol b)
  | .mu b => .mu b
  | .tuple ts => .tuple (genValIdxMapList drop remap d pol ts)
  | .record fs =>
    if distinctStrings (fs.map Prod.fst) then .record (genValIdxMapFields drop remap d pol fs)
    else .record fs
  | .openRec s =>
    if !s.ordered && !isSlushTail s.tail then .openRec (genValIdxMapSchema drop remap d .inv s)
    else .openRec s
  | .table s => .table (genValIdxMapSchema drop remap d pol s)
  | .row s => .row (genValIdxMapSchema drop remap d pol s)
  | .ref t => .ref (genValIdxMap drop remap d .inv t)
  | .rawArray t => .rawArray (genValIdxMap drop remap d .inv t)
  | .data id args => .data id (genValIdxMapVarList drop remap d pol args)
  | .refine id args vas u =>
    let u' := genValIdxMap drop remap d pol u
    if drop d vas && pol == .cov then u'
    else .refine id (genValIdxMapVarList drop remap d pol args) (vas.map (remap d)) u'
  | .union a b =>
    .union (genValIdxMap drop remap d pol a) (genValIdxMap drop remap d pol b)

private def genValIdxMapRowTail (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : RowTail → RowTail
  | .closed => .closed
  | .slush t => .slush (genValIdxMap drop remap d pol t)
  | .rvar i => .rvar i

private def genValIdxMapSchema (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : Schema → Schema
  | .mk es tl ord =>
    .mk (genValIdxMapKeyFields drop remap d pol es) (genValIdxMapRowTail drop remap d pol tl) ord

private def genValIdxMapKeyFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (ck, t) :: fs => (ck, genValIdxMap drop remap d pol t) :: genValIdxMapKeyFields drop remap d pol fs

private def genValIdxMapList (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List Ty → List Ty
  | [] => []
  | t :: ts => genValIdxMap drop remap d pol t :: genValIdxMapList drop remap d pol ts

private def genValIdxMapFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (nm, t) :: fs => (nm, genValIdxMap drop remap d pol t) :: genValIdxMapFields drop remap d pol fs

private def genValIdxMapVarList (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: vs =>
    (v, genValIdxMap drop remap d (combineEscapePol pol v) t) :: genValIdxMapVarList drop remap d pol vs
end

mutual
private theorem mapValIdxInTy_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (t : Ty), mapValIdxInTy f d t = genValIdxMap (fun _ _ => false) f d .inv t
  | _, .num | _, .str | _, .singStr _ | _, .bool | _, .nothing | _, .top | _, .bot | _, .tvar _ | _, .mu _ => rfl
  | d, .arrow ps r => by
    simp [mapValIdxInTy, genValIdxMap, flipEscapePol, mapValIdxInTyList_eq_gen f (d + 1) ps, mapValIdxInTy_eq_gen f (d + 1) r]
  | d, .meth s fn => by
    simp [mapValIdxInTy, genValIdxMap, flipEscapePol, mapValIdxInTy_eq_gen f d s, mapValIdxInTy_eq_gen f d fn]
  | d, .forall_ b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d b]
  | d, .forallKey av b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d b]
  | d, .forallRow av b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d b]
  | d, .tuple ts => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTyList_eq_gen f d ts]
  | d, .record fs => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInFields_eq_gen f d fs]
  | d, .openRec s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_gen f d s]
  | d, .table s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_gen f d s]
  | d, .row s => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInSchema_eq_gen f d s]
  | d, .ref t => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d t]
  | d, .rawArray t => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d t]
  | d, .data id args => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInVarList_eq_gen f d args]
  | d, .refine id args vas u => by
    simp [mapValIdxInTy, genValIdxMap, mapValIdxInVarList_eq_gen f d args, mapValIdxInTy_eq_gen f d u]
  | d, .union a b => by simp [mapValIdxInTy, genValIdxMap, mapValIdxInTy_eq_gen f d a, mapValIdxInTy_eq_gen f d b]

private theorem mapValIdxInRowTail_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (tl : RowTail), mapValIdxInRowTail f d tl = genValIdxMapRowTail (fun _ _ => false) f d .inv tl
  | _, .closed | _, .rvar _ => rfl
  | d, .slush t => by simp [mapValIdxInRowTail, genValIdxMapRowTail, mapValIdxInTy_eq_gen f d t]

private theorem mapValIdxInSchema_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (s : Schema), mapValIdxInSchema f d s = genValIdxMapSchema (fun _ _ => false) f d .inv s
  | d, .mk es tl ord => by
    simp [mapValIdxInSchema, genValIdxMapSchema, mapValIdxInKeyFields_eq_gen f d es, mapValIdxInRowTail_eq_gen f d tl]

private theorem mapValIdxInKeyFields_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (es : List (ColKey × Ty)), mapValIdxInKeyFields f d es = genValIdxMapKeyFields (fun _ _ => false) f d .inv es
  | _, [] => rfl
  | d, (ck, t) :: rest => by
    simp [mapValIdxInKeyFields, genValIdxMapKeyFields, mapValIdxInTy_eq_gen f d t, mapValIdxInKeyFields_eq_gen f d rest]

private theorem mapValIdxInTyList_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (ts : List Ty), mapValIdxInTyList f d ts = genValIdxMapList (fun _ _ => false) f d .inv ts
  | _, [] => rfl
  | d, t :: ts => by
    simp [mapValIdxInTyList, genValIdxMapList, mapValIdxInTy_eq_gen f d t, mapValIdxInTyList_eq_gen f d ts]

private theorem mapValIdxInFields_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (fs : List (PString × Ty)), mapValIdxInFields f d fs = genValIdxMapFields (fun _ _ => false) f d .inv fs
  | _, [] => rfl
  | d, (nm, t) :: rest => by
    simp [mapValIdxInFields, genValIdxMapFields, mapValIdxInTy_eq_gen f d t, mapValIdxInFields_eq_gen f d rest]

private theorem mapValIdxInVarList_eq_gen (f : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (vs : List (Variance × Ty)), mapValIdxInVarList f d vs = genValIdxMapVarList (fun _ _ => false) f d .inv vs
  | _, [] => rfl
  | d, (v, t) :: rest => by
    simp [mapValIdxInVarList, genValIdxMapVarList, combineEscapePol, mapValIdxInTy_eq_gen f d t, mapValIdxInVarList_eq_gen f d rest]
end

private def exitDropFn (k : Nat) : Nat → List ValIndex → Bool :=
  fun _ vas => vas.any (fun | .local i => i < k | _ => false)

private def exitRemapFn (k : Nat) : Nat → ValIndex → ValIndex :=
  fun _ vi =>
    match vi with
    | .local i => if i < k then .unres else .local (i - k)
    | _ => vi

mutual
private theorem exitValBindersInTy_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (t : Ty),
      exitValBindersInTy k pol t = genValIdxMap (exitDropFn k) (exitRemapFn k) d pol t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .mu _ => rfl
  | d, pol, .arrow ps r => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTyList_eq_gen k (d + 1) (flipEscapePol pol) ps,
      exitValBindersInTy_eq_gen k (d + 1) pol r]
  | d, pol, .meth s fn => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d (flipEscapePol pol) s,
      exitValBindersInTy_eq_gen k d pol fn]
  | d, pol, .forall_ b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d pol b]
  | d, pol, .forallKey av b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d pol b]
  | d, pol, .forallRow av b => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d pol b]
  | d, pol, .tuple ts => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTyList_eq_gen k d pol ts]
  | d, pol, .record fs => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInFields_eq_gen k d pol fs]
  | d, pol, .openRec s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_gen k d .inv s]
  | d, pol, .table s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_gen k d pol s]
  | d, pol, .row s => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInSchema_eq_gen k d pol s]
  | d, pol, .ref t => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d .inv t]
  | d, pol, .rawArray t => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d .inv t]
  | d, pol, .data id args => by simp [exitValBindersInTy, genValIdxMap, exitValBindersInVarList_eq_gen k d pol args]
  | d, pol, .refine id args vas u => by
    have hvas : vas.map (fun | .local i => if i < k then .unres else .local (i - k) | vi => vi) =
        vas.map (exitRemapFn k d) := List.map_congr_left (fun vi _ => by cases vi <;> rfl)
    change (if ((exitDropFn k d vas && (pol == .cov)) = true) then exitValBindersInTy k pol u
        else .refine id (exitValBindersInVarList k pol args)
          (vas.map (fun | .local i => if i < k then .unres else .local (i - k) | vi => vi))
          (exitValBindersInTy k pol u)) =
      (if ((exitDropFn k d vas && (pol == .cov)) = true) then genValIdxMap (exitDropFn k) (exitRemapFn k) d pol u
        else .refine id (genValIdxMapVarList (exitDropFn k) (exitRemapFn k) d pol args)
          (vas.map (exitRemapFn k d))
          (genValIdxMap (exitDropFn k) (exitRemapFn k) d pol u))
    rw [hvas, exitValBindersInVarList_eq_gen k d pol args, exitValBindersInTy_eq_gen k d pol u]
  | d, pol, .union a b => by
    simp [exitValBindersInTy, genValIdxMap, exitValBindersInTy_eq_gen k d pol a, exitValBindersInTy_eq_gen k d pol b]

private theorem exitValBindersInRowTail_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (tl : RowTail),
      exitValBindersInRowTail k pol tl = genValIdxMapRowTail (exitDropFn k) (exitRemapFn k) d pol tl
  | _, _, .closed | _, _, .rvar _ => rfl
  | d, pol, .slush t => by simp [exitValBindersInRowTail, genValIdxMapRowTail, exitValBindersInTy_eq_gen k d pol t]

private theorem exitValBindersInSchema_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (s : Schema),
      exitValBindersInSchema k pol s = genValIdxMapSchema (exitDropFn k) (exitRemapFn k) d pol s
  | d, pol, .mk es tl ord => by
    simp [exitValBindersInSchema, genValIdxMapSchema, exitValBindersInKeyFields_eq_gen k d pol es,
      exitValBindersInRowTail_eq_gen k d pol tl]

private theorem exitValBindersInKeyFields_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (es : List (ColKey × Ty)),
      exitValBindersInKeyFields k pol es = genValIdxMapKeyFields (exitDropFn k) (exitRemapFn k) d pol es
  | _, _, [] => rfl
  | d, pol, (ck, t) :: rest => by
    simp [exitValBindersInKeyFields, genValIdxMapKeyFields, exitValBindersInTy_eq_gen k d pol t,
      exitValBindersInKeyFields_eq_gen k d pol rest]

private theorem exitValBindersInTyList_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (ts : List Ty),
      exitValBindersInTyList k pol ts = genValIdxMapList (exitDropFn k) (exitRemapFn k) d pol ts
  | _, _, [] => rfl
  | d, pol, t :: ts => by
    simp [exitValBindersInTyList, genValIdxMapList, exitValBindersInTy_eq_gen k d pol t,
      exitValBindersInTyList_eq_gen k d pol ts]

private theorem exitValBindersInFields_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (fs : List (PString × Ty)),
      exitValBindersInFields k pol fs = genValIdxMapFields (exitDropFn k) (exitRemapFn k) d pol fs
  | _, _, [] => rfl
  | d, pol, (nm, t) :: rest => by
    simp [exitValBindersInFields, genValIdxMapFields, exitValBindersInTy_eq_gen k d pol t,
      exitValBindersInFields_eq_gen k d pol rest]

private theorem exitValBindersInVarList_eq_gen (k : Nat) :
    ∀ (d : Nat) (pol : EscapePol) (vs : List (Variance × Ty)),
      exitValBindersInVarList k pol vs = genValIdxMapVarList (exitDropFn k) (exitRemapFn k) d pol vs
  | _, _, [] => rfl
  | d, pol, (v, t) :: rest => by
    simp [exitValBindersInVarList, genValIdxMapVarList,
      exitValBindersInTy_eq_gen k d (combineEscapePol pol v) t,
      exitValBindersInVarList_eq_gen k d pol rest]
end

private def substParamDropFn (actuals : List (Option ValIndex)) : Nat → List ValIndex → Bool :=
  fun td vas => vas.any (fun
    | .param ad p =>
      if ad == td then
        match actuals[p]? with
        | some (some _) => false
        | _ => true
      else false
    | _ => false)

private def substParamRemapFn (actuals : List (Option ValIndex)) : Nat → ValIndex → ValIndex :=
  fun td vi =>
    match vi with
    | .param ad p =>
      if ad < td then .param ad p
      else if ad == td then
        match actuals[p]? with
        | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
        | some (some repl) => repl
        | _ => .unres
      else .param (ad - 1) p
    | _ => vi

mutual
private theorem substArrowParamsInTy_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (t : Ty),
      substArrowParamsInTy actuals td pol t =
        genValIdxMap (substParamDropFn actuals) (substParamRemapFn actuals) td pol t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .mu _ => rfl
  | td, pol, .arrow ps r => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTyList_eq_gen actuals (td + 1) (flipEscapePol pol) ps,
      substArrowParamsInTy_eq_gen actuals (td + 1) pol r]
  | td, pol, .meth s fn => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTy_eq_gen actuals td (flipEscapePol pol) s,
      substArrowParamsInTy_eq_gen actuals td pol fn]
  | td, pol, .forall_ b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_gen actuals td pol b]
  | td, pol, .forallKey av b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_gen actuals td pol b]
  | td, pol, .forallRow av b => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_gen actuals td pol b]
  | td, pol, .tuple ts => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTyList_eq_gen actuals td pol ts]
  | td, pol, .record fs => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInFields_eq_gen actuals td pol fs]
  | td, pol, .openRec s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_gen actuals td .inv s]
  | td, pol, .table s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_gen actuals td pol s]
  | td, pol, .row s => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInSchema_eq_gen actuals td pol s]
  | td, pol, .ref t => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_gen actuals td .inv t]
  | td, pol, .rawArray t => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInTy_eq_gen actuals td .inv t]
  | td, pol, .data id args => by simp [substArrowParamsInTy, genValIdxMap, substArrowParamsInVarList_eq_gen actuals td pol args]
  | td, pol, .refine id args vas u => by
    have hvas : vas.map (fun
          | .param ad p =>
            if ad < td then .param ad p
            else if ad == td then
              match actuals[p]? with
              | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
              | some (some repl) => repl
              | _ => .unres
            else .param (ad - 1) p
          | vi => vi) = vas.map (substParamRemapFn actuals td) :=
      List.map_congr_left (fun vi _ => by cases vi <;> rfl)
    change (if ((substParamDropFn actuals td vas && (pol == .cov)) = true) then substArrowParamsInTy actuals td pol u
        else .refine id (substArrowParamsInVarList actuals td pol args)
          (vas.map (fun
            | .param ad p =>
              if ad < td then .param ad p
              else if ad == td then
                match actuals[p]? with
                | some (some (.param outerAd outerP)) => .param (outerAd + td) outerP
                | some (some repl) => repl
                | _ => .unres
              else .param (ad - 1) p
            | vi => vi))
          (substArrowParamsInTy actuals td pol u)) =
      (if ((substParamDropFn actuals td vas && (pol == .cov)) = true) then
          genValIdxMap (substParamDropFn actuals) (substParamRemapFn actuals) td pol u
        else .refine id (genValIdxMapVarList (substParamDropFn actuals) (substParamRemapFn actuals) td pol args)
          (vas.map (substParamRemapFn actuals td))
          (genValIdxMap (substParamDropFn actuals) (substParamRemapFn actuals) td pol u))
    rw [hvas, substArrowParamsInVarList_eq_gen actuals td pol args, substArrowParamsInTy_eq_gen actuals td pol u]
  | td, pol, .union a b => by
    simp [substArrowParamsInTy, genValIdxMap,
      substArrowParamsInTy_eq_gen actuals td pol a, substArrowParamsInTy_eq_gen actuals td pol b]

private theorem substArrowParamsInRowTail_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (tl : RowTail),
      substArrowParamsInRowTail actuals td pol tl =
        genValIdxMapRowTail (substParamDropFn actuals) (substParamRemapFn actuals) td pol tl
  | _, _, .closed | _, _, .rvar _ => rfl
  | td, pol, .slush t => by simp [substArrowParamsInRowTail, genValIdxMapRowTail, substArrowParamsInTy_eq_gen actuals td pol t]

private theorem substArrowParamsInSchema_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (s : Schema),
      substArrowParamsInSchema actuals td pol s =
        genValIdxMapSchema (substParamDropFn actuals) (substParamRemapFn actuals) td pol s
  | td, pol, .mk es tl ord => by
    simp [substArrowParamsInSchema, genValIdxMapSchema,
      substArrowParamsInKeyFields_eq_gen actuals td pol es,
      substArrowParamsInRowTail_eq_gen actuals td pol tl]

private theorem substArrowParamsInKeyFields_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (es : List (ColKey × Ty)),
      substArrowParamsInKeyFields actuals td pol es =
        genValIdxMapKeyFields (substParamDropFn actuals) (substParamRemapFn actuals) td pol es
  | _, _, [] => rfl
  | td, pol, (ck, t) :: rest => by
    simp [substArrowParamsInKeyFields, genValIdxMapKeyFields,
      substArrowParamsInTy_eq_gen actuals td pol t,
      substArrowParamsInKeyFields_eq_gen actuals td pol rest]

private theorem substArrowParamsInTyList_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (ts : List Ty),
      substArrowParamsInTyList actuals td pol ts =
        genValIdxMapList (substParamDropFn actuals) (substParamRemapFn actuals) td pol ts
  | _, _, [] => rfl
  | td, pol, t :: ts => by
    simp [substArrowParamsInTyList, genValIdxMapList,
      substArrowParamsInTy_eq_gen actuals td pol t,
      substArrowParamsInTyList_eq_gen actuals td pol ts]

private theorem substArrowParamsInFields_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (fs : List (PString × Ty)),
      substArrowParamsInFields actuals td pol fs =
        genValIdxMapFields (substParamDropFn actuals) (substParamRemapFn actuals) td pol fs
  | _, _, [] => rfl
  | td, pol, (nm, t) :: rest => by
    simp [substArrowParamsInFields, genValIdxMapFields,
      substArrowParamsInTy_eq_gen actuals td pol t,
      substArrowParamsInFields_eq_gen actuals td pol rest]

private theorem substArrowParamsInVarList_eq_gen (actuals : List (Option ValIndex)) :
    ∀ (td : Nat) (pol : EscapePol) (vs : List (Variance × Ty)),
      substArrowParamsInVarList actuals td pol vs =
        genValIdxMapVarList (substParamDropFn actuals) (substParamRemapFn actuals) td pol vs
  | _, _, [] => rfl
  | td, pol, (v, t) :: rest => by
    simp [substArrowParamsInVarList, genValIdxMapVarList,
      substArrowParamsInTy_eq_gen actuals td (combineEscapePol pol v) t,
      substArrowParamsInVarList_eq_gen actuals td pol rest]
end

private theorem genValIdxMapFields_fst (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (fs : List (PString × Ty)), (genValIdxMapFields drop remap d pol fs).map Prod.fst = fs.map Prod.fst
  | [] => rfl
  | (nm, _) :: rest => congrArg (nm :: ·) (genValIdxMapFields_fst drop remap d pol rest)

private theorem genValIdxMapKeyFields_fst (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)), (genValIdxMapKeyFields drop remap d pol es).map Prod.fst = es.map Prod.fst
  | [] => rfl
  | (ck, _) :: rest => congrArg (ck :: ·) (genValIdxMapKeyFields_fst drop remap d pol rest)

private theorem genValIdxMapKeyFields_snd (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)),
      (genValIdxMapKeyFields drop remap d pol es).map Prod.snd =
        genValIdxMapList drop remap d pol (es.map Prod.snd)
  | [] => rfl
  | (_, t) :: rest => congrArg (genValIdxMap drop remap d pol t :: ·) (genValIdxMapKeyFields_snd drop remap d pol rest)

private theorem genValIdxMapKeyFields_all_fst (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) (p : ColKey → Bool) :
    ∀ (es : List (ColKey × Ty)),
      (genValIdxMapKeyFields drop remap d pol es).all (fun (k, _) => p k) = es.all (fun (k, _) => p k)
  | [] => rfl
  | (ck, _) :: rest => congrArg (p ck && ·) (genValIdxMapKeyFields_all_fst drop remap d pol p rest)

private theorem noSurfaceMeth_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) (t : Ty),
      noSurfaceMeth (genValIdxMap drop remap d pol t) = noSurfaceMeth t
  | _, _, .num | _, _, .str | _, _, .singStr _ | _, _, .bool | _, _, .nothing
  | _, _, .top | _, _, .bot | _, _, .tvar _ | _, _, .arrow _ _ | _, _, .meth _ _
  | _, _, .forall_ _ | _, _, .forallKey _ _ | _, _, .forallRow _ _ | _, _, .mu _
  | _, _, .tuple _ | _, _, .table _ | _, _, .row _ | _, _, .ref _ | _, _, .rawArray _
  | _, _, .data _ _ => rfl
  | _, _, .record _ => by simp only [genValIdxMap]; split <;> rfl
  | _, _, .openRec _ => by simp only [genValIdxMap]; split <;> rfl
  | d, pol, .refine _ _ _ u => by
    simp only [genValIdxMap, noSurfaceMeth]
    split <;> simp [noSurfaceMeth, noSurfaceMeth_genValIdxMap drop remap d pol u]
  | d, pol, .union a b => by
    simp [genValIdxMap, noSurfaceMeth,
      noSurfaceMeth_genValIdxMap drop remap d pol a,
      noSurfaceMeth_genValIdxMap drop remap d pol b]

private theorem noSurfaceMethKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ (es : List (ColKey × Ty)),
      noSurfaceMethKeyFields (genValIdxMapKeyFields drop remap d pol es) = noSurfaceMethKeyFields es
  | [] => rfl
  | (_, t) :: rest => by
    simp [genValIdxMapKeyFields, noSurfaceMethKeyFields,
      noSurfaceMeth_genValIdxMap drop remap d pol t,
      noSurfaceMethKeyFields_genValIdxMap drop remap d pol rest]

private theorem isCallableMethFnTy_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ (d : Nat) (pol : EscapePol) {t : Ty},
      isCallableMethFnTy t = true → isCallableMethFnTy (genValIdxMap drop remap d pol t) = true
  | _, _, .arrow _ _, _ => rfl
  | d, pol, .forall_ b, h => isCallableMethFnTy_genValIdxMap drop remap d pol (t := b) h
  | d, pol, .forallKey _ b, h => isCallableMethFnTy_genValIdxMap drop remap d pol (t := b) h
  | d, pol, .forallRow _ b, h => isCallableMethFnTy_genValIdxMap drop remap d pol (t := b) h
  | _, _, .num, h | _, _, .str, h | _, _, .singStr _, h | _, _, .bool, h | _, _, .nothing, h
  | _, _, .top, h | _, _, .bot, h | _, _, .tvar _, h | _, _, .meth _ _, h | _, _, .mu _, h
  | _, _, .tuple _, h | _, _, .record _, h | _, _, .openRec _, h | _, _, .table _, h
  | _, _, .row _, h | _, _, .ref _, h | _, _, .rawArray _, h | _, _, .data _ _, h
  | _, _, .refine _ _ _ _, h | _, _, .union _ _, h => by simp [isCallableMethFnTy] at h

mutual
private theorem sepTy_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {t : Ty},
      SepTy ΓK ΓR t = true → SepTy ΓK ΓR (genValIdxMap drop remap d pol t) = true
  | _, _, _, _, .num, _ | _, _, _, _, .str, _ | _, _, _, _, .singStr _, _
  | _, _, _, _, .bool, _ | _, _, _, _, .nothing, _ | _, _, _, _, .top, _
  | _, _, _, _, .bot, _ | _, _, _, _, .tvar _, _ => rfl
  | _, _, _, _, .mu _, h => h
  | _, _, d, pol, .arrow ps r, h => by
    simp [SepTy, genValIdxMap] at h ⊢
    exact ⟨sepTyList_genValIdxMap drop remap (d + 1) (flipEscapePol pol) h.1,
      sepTy_genValIdxMap drop remap (d + 1) pol h.2⟩
  | _, _, d, pol, .meth s fn, h => by
    simp only [SepTy, genValIdxMap, Bool.and_eq_true] at h ⊢
    exact ⟨⟨sepTy_genValIdxMap drop remap d (flipEscapePol pol) h.1.1,
      sepTy_genValIdxMap drop remap d pol h.1.2⟩,
      isCallableMethFnTy_genValIdxMap drop remap d pol h.2⟩
  | _, _, d, pol, .forall_ b, h => sepTy_genValIdxMap drop remap d pol (t := b) h
  | _, _, d, pol, .forallKey _ b, h => sepTy_genValIdxMap drop remap d pol (t := b) h
  | _, _, d, pol, .forallRow _ b, h => sepTy_genValIdxMap drop remap d pol (t := b) h
  | _, _, d, pol, .tuple ts, h => sepTyList_genValIdxMap drop remap d pol (ts := ts) h
  | _, _, d, pol, .record fs, h => by
    simp only [genValIdxMap]
    split
    · exact sepTyFields_genValIdxMap drop remap d pol (fs := fs) h
    · exact h
  | _, _, d, _, .openRec s, h => by
    simp only [genValIdxMap]
    split
    · exact sepSchema_genValIdxMap drop remap d .inv (s := s) h
    · exact h
  | _, _, d, pol, .table s, h => sepSchema_genValIdxMap drop remap d pol (s := s) h
  | _, _, d, pol, .row s, h => sepSchema_genValIdxMap drop remap d pol (s := s) h
  | _, _, d, _, .ref t, h => sepTy_genValIdxMap drop remap d .inv (t := t) h
  | _, _, d, _, .rawArray t, h => sepTy_genValIdxMap drop remap d .inv (t := t) h
  | _, _, d, pol, .data _ args, h => sepTyVars_genValIdxMap drop remap d pol (vs := args) h
  | _, _, d, pol, .refine _ args _ u, h => by
    simp only [SepTy, Bool.and_eq_true] at h
    simp only [genValIdxMap]
    split
    · exact sepTy_genValIdxMap drop remap d pol (t := u) h.2
    · simp only [SepTy, Bool.and_eq_true]
      exact ⟨sepTyVars_genValIdxMap drop remap d pol (vs := args) h.1,
        sepTy_genValIdxMap drop remap d pol (t := u) h.2⟩
  | _, _, d, pol, .union a b, h => by
    simp [SepTy, genValIdxMap] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d pol h.1, sepTy_genValIdxMap drop remap d pol h.2⟩

private theorem sepRowTail_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {tl : RowTail},
      SepRowTail ΓK ΓR tl = true → SepRowTail ΓK ΓR (genValIdxMapRowTail drop remap d pol tl) = true
  | _, _, _, _, .closed, _ | _, _, _, _, .rvar _, _ => rfl
  | _, _, d, pol, .slush t, h => by
    simp [SepRowTail, genValIdxMapRowTail, noSurfaceMeth_genValIdxMap] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d pol h.1, h.2⟩

private theorem sepSchema_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {s : Schema},
      SepSchema ΓK ΓR s = true → SepSchema ΓK ΓR (genValIdxMapSchema drop remap d pol s) = true
  | _, _, d, pol, .mk es tl ord, h => by
    simp only [SepSchema, genValIdxMapSchema, genValIdxMapKeyFields_fst,
      noSurfaceMethKeyFields_genValIdxMap, Bool.and_eq_true] at h ⊢
    refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2⟩, sepKeyFields_genValIdxMap drop remap d pol h.1.1.2⟩,
      sepRowTail_genValIdxMap drop remap d pol h.1.2⟩, ?_⟩
    cases tl with
    | closed => trivial
    | slush _ => exact h.2
    | rvar r =>
      dsimp only [genValIdxMapRowTail] at h ⊢
      rw [genValIdxMapKeyFields_all_fst]
      exact h.2

private theorem sepKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      SepKeyFields ΓK ΓR es = true → SepKeyFields ΓK ΓR (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (_, t) :: rest, h => by
    simp [SepKeyFields, genValIdxMapKeyFields] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d pol h.1, sepKeyFields_genValIdxMap drop remap d pol h.2⟩

private theorem sepTyList_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {ts : List Ty},
      SepTyList ΓK ΓR ts = true → SepTyList ΓK ΓR (genValIdxMapList drop remap d pol ts) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, t :: ts, h => by
    simp [SepTyList, genValIdxMapList] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d pol h.1, sepTyList_genValIdxMap drop remap d pol h.2⟩

private theorem sepTyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      SepTyFields ΓK ΓR fs = true → SepTyFields ΓK ΓR (genValIdxMapFields drop remap d pol fs) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (_, t) :: rest, h => by
    simp [SepTyFields, genValIdxMapFields] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d pol h.1, sepTyFields_genValIdxMap drop remap d pol h.2⟩

private theorem sepTyVars_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      SepTyVars ΓK ΓR vs = true → SepTyVars ΓK ΓR (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, _, _, [], _ => rfl
  | _, _, d, pol, (v, t) :: rest, h => by
    simp [SepTyVars, genValIdxMapVarList] at h ⊢
    exact ⟨sepTy_genValIdxMap drop remap d (combineEscapePol pol v) h.1,
      sepTyVars_genValIdxMap drop remap d pol h.2⟩
end

mutual
private theorem freeFrom_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {t : Ty},
      freeFrom nt nk nr t = true → freeFrom nt nk nr (genValIdxMap drop remap d pol t) = true
  | _, _, _, _, _, .num, _ | _, _, _, _, _, .str, _ | _, _, _, _, _, .bool, _
  | _, _, _, _, _, .nothing, _ | _, _, _, _, _, .top, _ | _, _, _, _, _, .bot, _ => rfl
  | _, _, _, _, _, .singStr _, h | _, _, _, _, _, .tvar _, h | _, _, _, _, _, .mu _, h => h
  | _, _, _, d, pol, .arrow ps r, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFromList_genValIdxMap drop remap (d + 1) (flipEscapePol pol) h.1,
      freeFrom_genValIdxMap drop remap (d + 1) pol h.2⟩
  | _, _, _, d, pol, .meth s fn, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFrom_genValIdxMap drop remap d (flipEscapePol pol) h.1,
      freeFrom_genValIdxMap drop remap d pol h.2⟩
  | _, _, _, d, pol, .forall_ b, h => freeFrom_genValIdxMap drop remap d pol (t := b) h
  | _, _, _, d, pol, .forallKey _ b, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨h.1, freeFrom_genValIdxMap drop remap d pol (t := b) h.2⟩
  | _, _, _, d, pol, .forallRow _ b, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨h.1, freeFrom_genValIdxMap drop remap d pol (t := b) h.2⟩
  | _, _, _, d, pol, .tuple ts, h => freeFromList_genValIdxMap drop remap d pol (ts := ts) h
  | _, _, _, d, pol, .record fs, h => by
    simp only [genValIdxMap]
    split
    · exact freeFromFields_genValIdxMap drop remap d pol (fs := fs) h
    · exact h
  | _, _, _, d, _, .openRec s, h => by
    simp only [genValIdxMap]
    split
    · exact freeFromSchema_genValIdxMap drop remap d .inv (s := s) h
    · exact h
  | _, _, _, d, pol, .table s, h => freeFromSchema_genValIdxMap drop remap d pol (s := s) h
  | _, _, _, d, pol, .row s, h => freeFromSchema_genValIdxMap drop remap d pol (s := s) h
  | _, _, _, d, _, .ref t, h => freeFrom_genValIdxMap drop remap d .inv (t := t) h
  | _, _, _, d, _, .rawArray t, h => freeFrom_genValIdxMap drop remap d .inv (t := t) h
  | _, _, _, d, pol, .data _ args, h => freeFromVars_genValIdxMap drop remap d pol (vs := args) h
  | _, _, _, d, pol, .refine _ args _ u, h => by
    simp only [freeFrom, Bool.and_eq_true] at h
    simp only [genValIdxMap]
    split
    · exact freeFrom_genValIdxMap drop remap d pol (t := u) h.2
    · simp only [freeFrom, Bool.and_eq_true]
      exact ⟨freeFromVars_genValIdxMap drop remap d pol (vs := args) h.1,
        freeFrom_genValIdxMap drop remap d pol (t := u) h.2⟩
  | _, _, _, d, pol, .union a b, h => by
    simp [freeFrom, genValIdxMap] at h ⊢
    exact ⟨freeFrom_genValIdxMap drop remap d pol h.1, freeFrom_genValIdxMap drop remap d pol h.2⟩

private theorem freeFromRowTail_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {tl : RowTail},
      freeFromRowTail nt nk nr tl = true → freeFromRowTail nt nk nr (genValIdxMapRowTail drop remap d pol tl) = true
  | _, _, _, _, _, .closed, _ => rfl
  | _, _, _, _, _, .rvar _, h => h
  | _, _, _, d, pol, .slush t, h => freeFrom_genValIdxMap drop remap d pol (t := t) h

private theorem freeFromSchema_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {s : Schema},
      freeFromSchema nt nk nr s = true → freeFromSchema nt nk nr (genValIdxMapSchema drop remap d pol s) = true
  | _, _, _, d, pol, .mk es tl _, h => by
    simp [freeFromSchema, genValIdxMapSchema] at h ⊢
    exact ⟨freeFromKeyFields_genValIdxMap drop remap d pol h.1,
      freeFromRowTail_genValIdxMap drop remap d pol h.2⟩

private theorem freeFromKeyFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      freeFromKeyFields nt nk nr es = true → freeFromKeyFields nt nk nr (genValIdxMapKeyFields drop remap d pol es) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (_, t) :: rest, h => by
    simp [freeFromKeyFields, genValIdxMapKeyFields] at h ⊢
    exact ⟨⟨h.1.1, freeFrom_genValIdxMap drop remap d pol h.1.2⟩,
      freeFromKeyFields_genValIdxMap drop remap d pol h.2⟩

private theorem freeFromList_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {ts : List Ty},
      freeFromList nt nk nr ts = true → freeFromList nt nk nr (genValIdxMapList drop remap d pol ts) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, t :: ts, h => by
    simp [freeFromList, genValIdxMapList] at h ⊢
    exact ⟨freeFrom_genValIdxMap drop remap d pol h.1, freeFromList_genValIdxMap drop remap d pol h.2⟩

private theorem freeFromFields_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      freeFromFields nt nk nr fs = true → freeFromFields nt nk nr (genValIdxMapFields drop remap d pol fs) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (_, t) :: rest, h => by
    simp [freeFromFields, genValIdxMapFields] at h ⊢
    exact ⟨freeFrom_genValIdxMap drop remap d pol h.1, freeFromFields_genValIdxMap drop remap d pol h.2⟩

private theorem freeFromVars_genValIdxMap (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {nt nk nr : Nat} (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      freeFromVars nt nk nr vs = true → freeFromVars nt nk nr (genValIdxMapVarList drop remap d pol vs) = true
  | _, _, _, _, _, [], _ => rfl
  | _, _, _, d, pol, (v, t) :: rest, h => by
    simp [freeFromVars, genValIdxMapVarList] at h ⊢
    exact ⟨freeFrom_genValIdxMap drop remap d (combineEscapePol pol v) h.1,
      freeFromVars_genValIdxMap drop remap d pol h.2⟩
end

private def EscapeSubRel (ΓK ΓR : List (List ColKey)) (pol : EscapePol) (t t' : Ty) : Prop :=
  match pol with
  | .cov => SepSub ΓK ΓR t t'
  | .contra => SepSub ΓK ΓR t' t
  | .inv => SepSub ΓK ΓR t t' ∧ SepSub ΓK ΓR t' t

private theorem escapeSubRel_refl {ΓK ΓR : List (List ColKey)} (pol : EscapePol) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) : EscapeSubRel ΓK ΓR pol t t := by
  cases pol with
  | cov => exact .sep_refl hs
  | contra => exact .sep_refl hs
  | inv => exact ⟨.sep_refl hs, .sep_refl hs⟩

private theorem sepCovList_to_sepContraList {ΓK ΓR : List (List ColKey)} :
    ∀ {xs ys : List Ty}, SepCovList ΓK ΓR ys xs → SepContraList ΓK ΓR xs ys
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (sepCovList_to_sepContraList hs)

private theorem lookupField_of_distinct :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      distinctStrings (fs.map Prod.fst) = true →
      (k, t) ∈ fs →
      lookupField fs k = some t
  | [], _, _, _, hm => by cases hm
  | (k', t') :: rest, k, t, hdist, hm => by
    simp only [List.map_cons, distinctStrings, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hdist
    cases List.mem_cons.mp hm with
    | inl heq =>
      cases heq
      simp [lookupField]
    | inr hrest =>
      have hne : (k' == k) = false := by
        cases hb : (k' == k)
        · rfl
        · have hk : k' = k := LawfulBEq.eq_of_beq hb
          subst hk
          exact False.elim (hdist.1 (List.mem_map.mpr ⟨(k', t), hrest, rfl⟩))
      simp [lookupField, hne, lookupField_of_distinct hdist.2 hrest]

private theorem mem_genValIdxMapFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ {fs : List (PString × Ty)} {k : PString} {t : Ty},
      (k, t) ∈ fs → (k, genValIdxMap drop remap d pol t) ∈ genValIdxMapFields drop remap d pol fs
  | [], _, _, hm => by cases hm
  | (_, _) :: _, _, _, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact List.mem_cons_self
    | inr h => exact List.mem_cons_of_mem _ (mem_genValIdxMapFields drop remap d pol h)

private theorem mem_genValIdxMapKeyFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ {es : List (ColKey × Ty)} {k : ColKey} {t : Ty},
      (k, t) ∈ es → (k, genValIdxMap drop remap d pol t) ∈ genValIdxMapKeyFields drop remap d pol es
  | [], _, _, hm => by cases hm
  | (_, _) :: _, _, _, hm => by
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact List.mem_cons_self
    | inr h => exact List.mem_cons_of_mem _ (mem_genValIdxMapKeyFields drop remap d pol h)

private theorem mem_of_mem_genValIdxMapKeyFields (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex)
    (d : Nat) (pol : EscapePol) :
    ∀ {es : List (ColKey × Ty)} {p : ColKey × Ty},
      p ∈ genValIdxMapKeyFields drop remap d pol es →
      ∃ t0, (p.1, t0) ∈ es ∧ p.2 = genValIdxMap drop remap d pol t0
  | [], _, hm => by cases hm
  | (k0, t0) :: _, _, hm => by
    cases List.mem_cons.mp hm with
    | inl h => subst h; exact ⟨t0, List.mem_cons_self, rfl⟩
    | inr h =>
      obtain ⟨t1, hm1, heq1⟩ := mem_of_mem_genValIdxMapKeyFields drop remap d pol h
      exact ⟨t1, List.mem_cons_of_mem _ hm1, heq1⟩

mutual
private theorem genValIdxMap_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {t : Ty},
      SepTy ΓK ΓR t = true → EscapeSubRel ΓK ΓR pol t (genValIdxMap drop remap d pol t)
  | _, _, _, _, pol, .num, hs | _, _, _, _, pol, .str, hs | _, _, _, _, pol, .singStr _, hs
  | _, _, _, _, pol, .bool, hs | _, _, _, _, pol, .nothing, hs | _, _, _, _, pol, .top, hs
  | _, _, _, _, pol, .bot, hs | _, _, _, _, pol, .tvar _, hs | _, _, _, _, pol, .mu _, hs =>
    escapeSubRel_refl pol hs
  | _, _, hwfK, d, pol, .arrow ps r, hs => by
    simp only [SepTy, Bool.and_eq_true] at hs
    have ihPs := genValIdxMapList_sub drop remap hwfK (d + 1) (flipEscapePol pol) hs.1
    have ihR := genValIdxMap_sub drop remap hwfK (d + 1) pol hs.2
    cases pol with
    | cov =>
      simp only [flipEscapePol] at ihPs
      exact .sep_arrow (sepCovList_to_sepContraList ihPs) ihR
    | contra =>
      simp only [flipEscapePol] at ihPs
      exact .sep_arrow (sepCovList_to_sepContraList ihPs) ihR
    | inv =>
      simp only [flipEscapePol] at ihPs
      exact ⟨.sep_arrow (sepCovList_to_sepContraList ihPs.2) ihR.1,
        .sep_arrow (sepCovList_to_sepContraList ihPs.1) ihR.2⟩
  | _, _, hwfK, d, pol, .meth s fn, hs => by
    simp only [SepTy, Bool.and_eq_true] at hs
    have ihS := genValIdxMap_sub drop remap hwfK d (flipEscapePol pol) hs.1.1
    have ihFn := genValIdxMap_sub drop remap hwfK d pol hs.1.2
    have hc' := isCallableMethFnTy_genValIdxMap drop remap d pol hs.2
    cases pol with
    | cov => exact .sep_meth hs.2 hc' ihS ihFn
    | contra => exact .sep_meth hc' hs.2 ihS ihFn
    | inv => exact ⟨.sep_meth hs.2 hc' ihS.2 ihFn.1, .sep_meth hc' hs.2 ihS.1 ihFn.2⟩
  | _, _, hwfK, d, pol, .forall_ b, hs => by
    have ihB := genValIdxMap_sub drop remap hwfK d pol (t := b) hs
    cases pol with
    | cov => exact .sep_forall ihB
    | contra => exact .sep_forall ihB
    | inv => exact ⟨.sep_forall ihB.1, .sep_forall ihB.2⟩
  | _, _, hwfK, d, pol, .forallKey av b, hs => by
    have ihB := genValIdxMap_sub drop remap (wfKeyCtx_enterKey av hwfK) d pol (t := b) hs
    cases pol with
    | cov => exact .sep_forallKey ihB
    | contra => exact .sep_forallKey ihB
    | inv => exact ⟨.sep_forallKey ihB.1, .sep_forallKey ihB.2⟩
  | _, _, hwfK, d, pol, .forallRow av b, hs => by
    have ihB := genValIdxMap_sub drop remap hwfK d pol (t := b) hs
    cases pol with
    | cov => exact .sep_forallRow ihB
    | contra => exact .sep_forallRow ihB
    | inv => exact ⟨.sep_forallRow ihB.1, .sep_forallRow ihB.2⟩
  | _, _, hwfK, d, pol, .tuple ts, hs => by
    have ihTs := genValIdxMapList_sub drop remap hwfK d pol (ts := ts) hs
    cases pol with
    | cov => exact .sep_tuple ihTs
    | contra => exact .sep_tuple ihTs
    | inv => exact ⟨.sep_tuple ihTs.1, .sep_tuple ihTs.2⟩
  | ΓK, ΓR, hwfK, d, pol, .record fs, hs => by
    simp only [genValIdxMap]
    split
    · rename_i hdist
      have ihFs {k : PString} {t : Ty} (hm : (k, t) ∈ fs) :
          EscapeSubRel ΓK ΓR pol t (genValIdxMap drop remap d pol t) :=
        genValIdxMapFields_sub drop remap hwfK d pol (fs := fs) hs hm
      have hs' : SepTyFields ΓK ΓR (genValIdxMapFields drop remap d pol fs) = true :=
        sepTyFields_genValIdxMap drop remap d pol hs
      have hdist' : distinctStrings ((genValIdxMapFields drop remap d pol fs).map Prod.fst) = true := by
        rwa [genValIdxMapFields_fst]
      have hcov_loop : ∀ {rem : List (PString × Ty)},
          (∀ p ∈ rem, p ∈ fs) →
          (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR t (genValIdxMap drop remap d pol t)) →
          SepRecFields ΓK ΓR fs (genValIdxMapFields drop remap d pol rem) := by
        intro rem
        induction rem with
        | nil => intros; exact .nil
        | cons hd rest ihr =>
          intro hmem hsub
          rcases hd with ⟨k, t⟩
          have hlk := lookupField_of_distinct hdist (hmem (k, t) List.mem_cons_self)
          exact .cons_keep hlk (hsub List.mem_cons_self)
            (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
              (fun hm => hsub (List.mem_cons_of_mem _ hm)))
      have hcon_loop : ∀ {rem : List (PString × Ty)},
          (∀ p ∈ rem, p ∈ fs) →
          (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR (genValIdxMap drop remap d pol t) t) →
          SepRecFields ΓK ΓR (genValIdxMapFields drop remap d pol fs) rem := by
        intro rem
        induction rem with
        | nil => intros; exact .nil
        | cons hd rest ihr =>
          intro hmem hsub
          rcases hd with ⟨k, t⟩
          have hmem' := mem_genValIdxMapFields drop remap d pol (hmem (k, t) List.mem_cons_self)
          have hlk' := lookupField_of_distinct hdist' hmem'
          exact .cons_keep hlk' (hsub List.mem_cons_self)
            (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
              (fun hm => hsub (List.mem_cons_of_mem _ hm)))
      cases pol with
      | cov =>
        exact .sep_record hs (hcov_loop (fun _ hp => hp) (fun hm => ihFs hm))
      | contra =>
        exact .sep_record hs' (hcon_loop (fun _ hp => hp) (fun hm => ihFs hm))
      | inv =>
        exact ⟨.sep_record hs (hcov_loop (fun _ hp => hp) (fun hm => (ihFs hm).1)),
          .sep_record hs' (hcon_loop (fun _ hp => hp) (fun hm => (ihFs hm).2))⟩
    · exact escapeSubRel_refl pol hs
  | ΓK, ΓR, hwfK, d, pol, .openRec (.mk es tl ord), hs => by
    simp only [genValIdxMap]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have hs' : SepSchema ΓK ΓR (genValIdxMapSchema drop remap d .inv (.mk es tl ord)) = true :=
        sepSchema_genValIdxMap drop remap d .inv hs
      have hord_f : ord = false := by cases ord <;> simp [Schema.ordered] at hcond ⊢
      subst hord_f
      have htl_eq : genValIdxMapRowTail drop remap d .inv tl = tl := by
        cases tl with
        | closed => rfl
        | rvar _ => rfl
        | slush _ => simp [Schema.tail, isSlushTail] at hcond
      have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
        simp only [SepTy, SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
      have hkf : SepKeyFields ΓK ΓR es = true := by
        simp only [SepTy, SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
      have hpw' : pairwiseKeyApart ΓK ((genValIdxMapKeyFields drop remap d .inv es).map Prod.fst) = true := by
        rwa [genValIdxMapKeyFields_fst]
      have ihEs {k : ColKey} {t : Ty} (hm : (k, t) ∈ es) :
          EscapeSubRel ΓK ΓR .inv t (genValIdxMap drop remap d .inv t) :=
        genValIdxMapKeyFields_sub drop remap hwfK d .inv (es := es) hkf hm
      have hpres12 : ∀ p ∈ es, (lookupColKey (genValIdxMapKeyFields drop remap d .inv es) p.1).isSome = true := by
        intro p hp
        cases p with
        | mk k t =>
          exact isSome_lookupColKey_of_mem (p := (k, genValIdxMap drop remap d .inv t))
            (mem_genValIdxMapKeyFields drop remap d .inv hp)
      have hpres21 : ∀ p ∈ genValIdxMapKeyFields drop remap d .inv es, (lookupColKey es p.1).isSome = true := by
        intro p hp
        obtain ⟨t0, hm0, _⟩ := mem_of_mem_genValIdxMapKeyFields drop remap d .inv hp
        exact isSome_lookupColKey_of_mem (p := (p.1, t0)) hm0
      have hinv12 : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) →
          SepKeyLookupInv ΓK ΓR es (genValIdxMapKeyFields drop remap d .inv rem) := by
        intro rem
        induction rem with
        | nil => intro _; exact .nil
        | cons hd rest ihr =>
          intro hmem
          rcases hd with ⟨k, t⟩
          have hp := hmem (k, t) List.mem_cons_self
          have hlk := lookupColKey_of_mem_pairwise hwfK hpw hp
          have hsub := ihEs hp
          exact .cons hlk hsub.1 hsub.2 (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
      have hinv21 : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) →
          SepKeyLookupInv ΓK ΓR (genValIdxMapKeyFields drop remap d .inv es) rem := by
        intro rem
        induction rem with
        | nil => intro _; exact .nil
        | cons hd rest ihr =>
          intro hmem
          rcases hd with ⟨k, t⟩
          have hp := hmem (k, t) List.mem_cons_self
          have hp' := mem_genValIdxMapKeyFields drop remap d .inv hp
          have hlk' := lookupColKey_of_mem_pairwise hwfK hpw' hp'
          have hsub := ihEs hp
          exact .cons hlk' hsub.2 hsub.1 (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
      dsimp only [genValIdxMapSchema] at hs' ⊢
      rw [htl_eq] at hs' ⊢
      have h12 : SepSub ΓK ΓR (.openRec (.mk es tl false))
          (.openRec (.mk (genValIdxMapKeyFields drop remap d .inv es) tl false)) :=
        .sep_open_same hs hs' hpres12 (hinv12 (fun _ hp => hp))
      have h21 : SepSub ΓK ΓR (.openRec (.mk (genValIdxMapKeyFields drop remap d .inv es) tl false))
          (.openRec (.mk es tl false)) :=
        .sep_open_same hs' hs hpres21 (hinv21 (fun _ hp => hp))
      cases pol with
      | cov => exact h12
      | contra => exact h21
      | inv => exact ⟨h12, h21⟩
    · exact escapeSubRel_refl pol hs
  | _, _, hwfK, d, pol, .table s, hs => by
    have ihS := genValIdxMapSchema_sub drop remap hwfK d pol (s := s) hs
    cases pol with
    | cov => exact .sep_table ihS
    | contra => exact .sep_table ihS
    | inv => exact ⟨.sep_table ihS.1, .sep_table ihS.2⟩
  | _, _, hwfK, d, pol, .row (.mk es tl false), hs => by
    have hs' := sepSchema_genValIdxMap drop remap d pol (s := .mk es tl false) hs
    have ihS := genValIdxMapSchema_sub drop remap hwfK d pol (s := .mk es tl false) hs
    cases pol with
    | cov => exact .sep_row hs hs' ihS
    | contra => exact .sep_row hs' hs ihS
    | inv => exact ⟨.sep_row hs hs' ihS.1, .sep_row hs' hs ihS.2⟩
  | _, _, hwfK, d, pol, .row (.mk es tl true), hs => by
    have hs' := sepSchema_genValIdxMap drop remap d pol (s := .mk es tl true) hs
    have ihS := genValIdxMapSchema_sub drop remap hwfK d pol (s := .mk es tl false)
      (sepSchema_withOrdered (s := .mk es tl true) hs)
    cases pol with
    | cov => exact .sep_row hs hs' ihS
    | contra => exact .sep_row hs' hs ihS
    | inv => exact ⟨.sep_row hs hs' ihS.1, .sep_row hs' hs ihS.2⟩
  | _, _, hwfK, d, pol, .ref t, hs => by
    have ihT := genValIdxMap_sub drop remap hwfK d .inv (t := t) hs
    cases pol with
    | cov => exact .sep_ref ihT.1 ihT.2
    | contra => exact .sep_ref ihT.2 ihT.1
    | inv => exact ⟨.sep_ref ihT.1 ihT.2, .sep_ref ihT.2 ihT.1⟩
  | _, _, hwfK, d, pol, .rawArray t, hs => by
    have ihT := genValIdxMap_sub drop remap hwfK d .inv (t := t) hs
    cases pol with
    | cov => exact .sep_rawArray ihT.1 ihT.2
    | contra => exact .sep_rawArray ihT.2 ihT.1
    | inv => exact ⟨.sep_rawArray ihT.1 ihT.2, .sep_rawArray ihT.2 ihT.1⟩
  | _, _, hwfK, d, pol, .data _ args, hs => by
    have ihArgs := genValIdxMapVarList_sub drop remap hwfK d pol (vs := args) hs
    cases pol with
    | cov => exact .sep_data ihArgs
    | contra => exact .sep_data ihArgs
    | inv => exact ⟨.sep_data ihArgs.1, .sep_data ihArgs.2⟩
  | _, _, hwfK, d, pol, .refine _ args _ u, hs => by
    simp only [SepTy, Bool.and_eq_true] at hs
    have ihArgs := genValIdxMapVarList_sub drop remap hwfK d pol (vs := args) hs.1
    have ihU := genValIdxMap_sub drop remap hwfK d pol (t := u) hs.2
    simp only [genValIdxMap]
    split
    · rename_i hdrop
      simp only [Bool.and_eq_true] at hdrop
      cases pol with
      | cov => exact .sep_refine_unfold hs.1 ihU
      | contra => exact absurd hdrop.2 (by decide)
      | inv => exact absurd hdrop.2 (by decide)
    · cases pol with
      | cov => exact .sep_refine_same ihArgs ihU
      | contra => exact .sep_refine_same ihArgs ihU
      | inv => exact ⟨.sep_refine_same ihArgs.1 ihU.1, .sep_refine_same ihArgs.2 ihU.2⟩
  | _, _, hwfK, d, pol, .union a b, hs => by
    simp only [SepTy, Bool.and_eq_true] at hs
    have hsA' := sepTy_genValIdxMap drop remap d pol hs.1
    have hsB' := sepTy_genValIdxMap drop remap d pol hs.2
    have ihA := genValIdxMap_sub drop remap hwfK d pol (t := a) hs.1
    have ihB := genValIdxMap_sub drop remap hwfK d pol (t := b) hs.2
    cases pol with
    | cov => exact .sep_union_elim (.sep_union_l hsB' ihA) (.sep_union_r hsA' ihB)
    | contra => exact .sep_union_elim (.sep_union_l hs.2 ihA) (.sep_union_r hs.1 ihB)
    | inv =>
      exact ⟨.sep_union_elim (.sep_union_l hsB' ihA.1) (.sep_union_r hsA' ihB.1),
        .sep_union_elim (.sep_union_l hs.2 ihA.2) (.sep_union_r hs.1 ihB.2)⟩
termination_by _ _ _ _ _ t _ => sizeOf t
decreasing_by
  all_goals
    simp only [Ty.arrow.sizeOf_spec, Ty.meth.sizeOf_spec, Ty.forall_.sizeOf_spec,
      Ty.forallKey.sizeOf_spec, Ty.forallRow.sizeOf_spec, Ty.tuple.sizeOf_spec, Ty.record.sizeOf_spec,
      Ty.openRec.sizeOf_spec, Ty.table.sizeOf_spec, Ty.row.sizeOf_spec, Ty.ref.sizeOf_spec,
      Ty.rawArray.sizeOf_spec, Ty.data.sizeOf_spec, Ty.refine.sizeOf_spec, Ty.union.sizeOf_spec,
      Schema.mk.sizeOf_spec, Bool.false.sizeOf_spec, Bool.true.sizeOf_spec]
    omega

private theorem genValIdxMapRowTail_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {tl : RowTail},
      SepRowTail ΓK ΓR tl = true →
      match tl with
      | .slush u => EscapeSubRel ΓK ΓR pol u (genValIdxMap drop remap d pol u)
      | _ => True
  | _, _, _, _, _, .closed, _ | _, _, _, _, _, .rvar _, _ => trivial
  | _, _, hwfK, d, pol, .slush u, hs => by
    simp [SepRowTail] at hs
    exact genValIdxMap_sub drop remap hwfK d pol (t := u) hs.1
termination_by _ _ _ _ _ tl _ => sizeOf tl
decreasing_by all_goals (simp only [RowTail.slush.sizeOf_spec]; omega)

private theorem genValIdxMapSchema_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {s : Schema},
      SepSchema ΓK ΓR s = true →
      match pol with
      | .cov => SepSchemaSub ΓK ΓR s (genValIdxMapSchema drop remap d pol s)
      | .contra => SepSchemaSub ΓK ΓR (genValIdxMapSchema drop remap d pol s) s
      | .inv =>
        SepSchemaSub ΓK ΓR s (genValIdxMapSchema drop remap d pol s) ∧
        SepSchemaSub ΓK ΓR (genValIdxMapSchema drop remap d pol s) s
  | ΓK, ΓR, hwfK, d, pol, .mk es tl ord, hs => by
    have hs' := sepSchema_genValIdxMap drop remap d pol (s := .mk es tl ord) hs
    have hpw : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
    have hkf : SepKeyFields ΓK ΓR es = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
    have hrt : SepRowTail ΓK ΓR tl = true := by
      simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.2
    have hpw' : pairwiseKeyApart ΓK ((genValIdxMapKeyFields drop remap d pol es).map Prod.fst) = true := by
      rwa [genValIdxMapKeyFields_fst]
    have ihEs {k : ColKey} {t : Ty} (hm : (k, t) ∈ es) :
        EscapeSubRel ΓK ΓR pol t (genValIdxMap drop remap d pol t) :=
      genValIdxMapKeyFields_sub drop remap hwfK d pol (es := es) hkf hm
    have ihTl := genValIdxMapRowTail_sub drop remap hwfK d pol (tl := tl) hrt
    have hpres12 : ∀ p ∈ es, (lookupColKey (genValIdxMapKeyFields drop remap d pol es) p.1).isSome = true := by
      intro p hp
      cases p with
      | mk k t =>
        exact isSome_lookupColKey_of_mem (p := (k, genValIdxMap drop remap d pol t))
          (mem_genValIdxMapKeyFields drop remap d pol hp)
    have hpres21 : ∀ p ∈ genValIdxMapKeyFields drop remap d pol es, (lookupColKey es p.1).isSome = true := by
      intro p hp
      obtain ⟨t0, hm0, _⟩ := mem_of_mem_genValIdxMapKeyFields drop remap d pol hp
      exact isSome_lookupColKey_of_mem (p := (p.1, t0)) hm0
    have hkl12 : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) →
        (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR t (genValIdxMap drop remap d pol t)) →
        SepKeyLookup ΓK ΓR es (genValIdxMapKeyFields drop remap d pol rem) := by
      intro rem
      induction rem with
      | nil => intros; exact .nil
      | cons hd rest ihr =>
        intro hmem hsub
        rcases hd with ⟨k, t⟩
        have hp := hmem (k, t) List.mem_cons_self
        have hlk := lookupColKey_of_mem_pairwise hwfK hpw hp
        exact .cons hlk (hsub List.mem_cons_self)
          (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
            (fun hm => hsub (List.mem_cons_of_mem _ hm)))
    have hkl21 : ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ es) →
        (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR (genValIdxMap drop remap d pol t) t) →
        SepKeyLookup ΓK ΓR (genValIdxMapKeyFields drop remap d pol es) rem := by
      intro rem
      induction rem with
      | nil => intros; exact .nil
      | cons hd rest ihr =>
        intro hmem hsub
        rcases hd with ⟨k, t⟩
        have hp := hmem (k, t) List.mem_cons_self
        have hp' := mem_genValIdxMapKeyFields drop remap d pol hp
        have hlk' := lookupColKey_of_mem_pairwise hwfK hpw' hp'
        exact .cons hlk' (hsub List.mem_cons_self)
          (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
            (fun hm => hsub (List.mem_cons_of_mem _ hm)))
    have hcov12 : ∀ {rem : List (ColKey × Ty)},
        (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR t (genValIdxMap drop remap d pol t)) →
        SepCovList ΓK ΓR (rem.map Prod.snd) ((genValIdxMapKeyFields drop remap d pol rem).map Prod.snd) := by
      intro rem
      induction rem with
      | nil => intros; exact .nil
      | cons hd rest ihr =>
        intro hsub
        rcases hd with ⟨k, t⟩
        exact .cons (hsub List.mem_cons_self) (ihr (fun hm => hsub (List.mem_cons_of_mem _ hm)))
    have hcov21 : ∀ {rem : List (ColKey × Ty)},
        (∀ {k t}, (k, t) ∈ rem → SepSub ΓK ΓR (genValIdxMap drop remap d pol t) t) →
        SepCovList ΓK ΓR ((genValIdxMapKeyFields drop remap d pol rem).map Prod.snd) (rem.map Prod.snd) := by
      intro rem
      induction rem with
      | nil => intros; exact .nil
      | cons hd rest ihr =>
        intro hsub
        rcases hd with ⟨k, t⟩
        exact .cons (hsub List.mem_cons_self) (ihr (fun hm => hsub (List.mem_cons_of_mem _ hm)))
    have hdrop_present : ∀ {esA esB : List (ColKey × Ty)} (uB : Ty),
        (∀ p ∈ esA, (lookupColKey esB p.1).isSome = true) →
        ∀ {rem : List (ColKey × Ty)}, (∀ p ∈ rem, p ∈ esA) →
          SepSlushDropped ΓK ΓR esA esB uB rem := by
      intro esA esB uB hpres rem
      induction rem with
      | nil => intro _; exact .nil
      | cons hd rest ihr =>
        intro hmem
        exact .cons_present (hpres hd (hmem hd List.mem_cons_self))
          (ihr (fun q hq => hmem q (List.mem_cons_of_mem _ hq)))
    cases tl with
    | closed =>
      cases ord with
      | true =>
        have hfst : es.map Prod.fst = (genValIdxMapKeyFields drop remap d pol es).map Prod.fst :=
          (genValIdxMapKeyFields_fst drop remap d pol es).symm
        cases pol with
        | cov => exact .ordered hs hs' hfst (hcov12 (fun hm => ihEs hm))
        | contra => exact .ordered hs' hs hfst.symm (hcov21 (fun hm => ihEs hm))
        | inv =>
          exact ⟨.ordered hs hs' hfst (hcov12 (fun hm => (ihEs hm).1)),
            .ordered hs' hs hfst.symm (hcov21 (fun hm => (ihEs hm).2))⟩
      | false =>
        cases pol with
        | cov => exact .unordered_closed hs hs' hpres12 (hkl12 (fun _ hp => hp) (fun hm => ihEs hm))
        | contra => exact .unordered_closed hs' hs hpres21 (hkl21 (fun _ hp => hp) (fun hm => ihEs hm))
        | inv =>
          exact ⟨.unordered_closed hs hs' hpres12 (hkl12 (fun _ hp => hp) (fun hm => (ihEs hm).1)),
            .unordered_closed hs' hs hpres21 (hkl21 (fun _ hp => hp) (fun hm => (ihEs hm).2))⟩
    | rvar r =>
      have hord_f : ord = false := by
        simp only [SepSchema, Bool.and_eq_true] at hs
        cases ord <;> simp at hs ⊢
      subst hord_f
      cases pol with
      | cov => exact .unordered_rvar hs hs' hpres12 (hkl12 (fun _ hp => hp) (fun hm => ihEs hm))
      | contra => exact .unordered_rvar hs' hs hpres21 (hkl21 (fun _ hp => hp) (fun hm => ihEs hm))
      | inv =>
        exact ⟨.unordered_rvar hs hs' hpres12 (hkl12 (fun _ hp => hp) (fun hm => (ihEs hm).1)),
          .unordered_rvar hs' hs hpres21 (hkl21 (fun _ hp => hp) (fun hm => (ihEs hm).2))⟩
    | slush u =>
      have hord_f : ord = false := by
        simp only [SepSchema, Bool.and_eq_true] at hs
        cases ord <;> simp at hs ⊢
      subst hord_f
      dsimp only at ihTl
      cases pol with
      | cov =>
        exact .unordered_slush hs hs'
          (hkl12 (fun _ hp => hp) (fun hm => ihEs hm))
          (hdrop_present _ hpres12 (fun _ hp => hp))
          (.slush ihTl)
      | contra =>
        exact .unordered_slush hs' hs
          (hkl21 (fun _ hp => hp) (fun hm => ihEs hm))
          (hdrop_present _ hpres21 (fun _ hp => hp))
          (.slush ihTl)
      | inv =>
        exact ⟨.unordered_slush hs hs'
            (hkl12 (fun _ hp => hp) (fun hm => (ihEs hm).1))
            (hdrop_present _ hpres12 (fun _ hp => hp))
            (.slush ihTl.1),
          .unordered_slush hs' hs
            (hkl21 (fun _ hp => hp) (fun hm => (ihEs hm).2))
            (hdrop_present _ hpres21 (fun _ hp => hp))
            (.slush ihTl.2)⟩
termination_by _ _ _ _ _ s _ => sizeOf s
decreasing_by all_goals (simp only [Schema.mk.sizeOf_spec]; omega)

private theorem genValIdxMapKeyFields_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {es : List (ColKey × Ty)},
      SepKeyFields ΓK ΓR es = true →
      ∀ {k : ColKey} {t : Ty}, (k, t) ∈ es → EscapeSubRel ΓK ΓR pol t (genValIdxMap drop remap d pol t)
  | _, _, _, _, _, [], _, _, _, hm => by cases hm
  | _, _, hwfK, d, pol, (_, t0) :: rest, hs, _, _, hm => by
    simp [SepKeyFields] at hs
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact genValIdxMap_sub drop remap hwfK d pol (t := t0) hs.1
    | inr h => exact genValIdxMapKeyFields_sub drop remap hwfK d pol hs.2 h
termination_by _ _ _ _ _ es _ _ _ _ => sizeOf es
decreasing_by all_goals (simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)

private theorem genValIdxMapList_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {ts : List Ty},
      SepTyList ΓK ΓR ts = true →
      match pol with
      | .cov => SepCovList ΓK ΓR ts (genValIdxMapList drop remap d pol ts)
      | .contra => SepCovList ΓK ΓR (genValIdxMapList drop remap d pol ts) ts
      | .inv =>
        SepCovList ΓK ΓR ts (genValIdxMapList drop remap d pol ts) ∧
        SepCovList ΓK ΓR (genValIdxMapList drop remap d pol ts) ts
  | _, _, _, _, pol, [], _ => by
    cases pol with
    | cov => exact .nil
    | contra => exact .nil
    | inv => exact ⟨.nil, .nil⟩
  | _, _, hwfK, d, pol, t :: ts, hs => by
    simp [SepTyList] at hs
    have ihT := genValIdxMap_sub drop remap hwfK d pol (t := t) hs.1
    have ihTs := genValIdxMapList_sub drop remap hwfK d pol (ts := ts) hs.2
    cases pol with
    | cov => exact .cons ihT ihTs
    | contra => exact .cons ihT ihTs
    | inv => exact ⟨.cons ihT.1 ihTs.1, .cons ihT.2 ihTs.2⟩
termination_by _ _ _ _ _ ts _ => sizeOf ts
decreasing_by all_goals (simp only [List.cons.sizeOf_spec]; omega)

private theorem genValIdxMapFields_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {fs : List (PString × Ty)},
      SepTyFields ΓK ΓR fs = true →
      ∀ {k : PString} {t : Ty}, (k, t) ∈ fs → EscapeSubRel ΓK ΓR pol t (genValIdxMap drop remap d pol t)
  | _, _, _, _, _, [], _, _, _, hm => by cases hm
  | _, _, hwfK, d, pol, (_, t0) :: rest, hs, _, _, hm => by
    simp [SepTyFields] at hs
    cases List.mem_cons.mp hm with
    | inl h => cases h; exact genValIdxMap_sub drop remap hwfK d pol (t := t0) hs.1
    | inr h => exact genValIdxMapFields_sub drop remap hwfK d pol hs.2 h
termination_by _ _ _ _ _ fs _ _ _ _ => sizeOf fs
decreasing_by all_goals (simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)

private theorem genValIdxMapVarList_sub (drop : Nat → List ValIndex → Bool) (remap : Nat → ValIndex → ValIndex) :
    ∀ {ΓK ΓR : List (List ColKey)} (_ : WfKeyCtx ΓK = true) (d : Nat) (pol : EscapePol) {vs : List (Variance × Ty)},
      SepTyVars ΓK ΓR vs = true →
      match pol with
      | .cov => SepDataArgs ΓK ΓR vs (genValIdxMapVarList drop remap d pol vs)
      | .contra => SepDataArgs ΓK ΓR (genValIdxMapVarList drop remap d pol vs) vs
      | .inv =>
        SepDataArgs ΓK ΓR vs (genValIdxMapVarList drop remap d pol vs) ∧
        SepDataArgs ΓK ΓR (genValIdxMapVarList drop remap d pol vs) vs
  | _, _, _, _, pol, [], _ => by
    cases pol with
    | cov => exact .nil
    | contra => exact .nil
    | inv => exact ⟨.nil, .nil⟩
  | _, _, hwfK, d, pol, (v, t) :: rest, hs => by
    simp [SepTyVars] at hs
    have hs' := sepTy_genValIdxMap drop remap d (combineEscapePol pol v) hs.1
    have ihT := genValIdxMap_sub drop remap hwfK d (combineEscapePol pol v) (t := t) hs.1
    have ihRest := genValIdxMapVarList_sub drop remap hwfK d pol (vs := rest) hs.2
    cases pol with
    | cov =>
      cases v with
      | cov => exact .cons_cov ihT ihRest
      | contra => exact .cons_contra ihT ihRest
      | inv => exact .cons_inv ihT.1 ihT.2 ihRest
      | bivar => exact .cons_bivar hs.1 hs' ihRest
    | contra =>
      cases v with
      | cov => exact .cons_cov ihT ihRest
      | contra => exact .cons_contra ihT ihRest
      | inv => exact .cons_inv ihT.2 ihT.1 ihRest
      | bivar => exact .cons_bivar hs' hs.1 ihRest
    | inv =>
      cases v with
      | cov => exact ⟨.cons_cov ihT.1 ihRest.1, .cons_cov ihT.2 ihRest.2⟩
      | contra => exact ⟨.cons_contra ihT.2 ihRest.1, .cons_contra ihT.1 ihRest.2⟩
      | inv => exact ⟨.cons_inv ihT.1 ihT.2 ihRest.1, .cons_inv ihT.2 ihT.1 ihRest.2⟩
      | bivar => exact ⟨.cons_bivar hs.1 hs' ihRest.1, .cons_bivar hs' hs.1 ihRest.2⟩
termination_by _ _ _ _ _ vs _ => sizeOf vs
decreasing_by all_goals (simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)
end

private theorem shiftValTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (n : Nat) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) (hf : freeFrom nt nk nr t = true) :
    SepTy ΓK ΓR (shiftValTy n t) = true ∧
    freeFrom nt nk nr (shiftValTy n t) = true ∧
    SepSub ΓK ΓR t (shiftValTy n t) ∧
    SepSub ΓK ΓR (shiftValTy n t) t := by
  unfold shiftValTy
  split
  · exact ⟨hs, hf, .sep_refl hs, .sep_refl hs⟩
  · rw [mapValIdxInTy_eq_gen]
    exact ⟨sepTy_genValIdxMap _ _ 0 .inv hs,
      freeFrom_genValIdxMap _ _ 0 .inv hf,
      genValIdxMap_sub _ _ hwfK 0 .inv hs⟩

private theorem openArrowTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (m td : Nat) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) (hf : freeFrom nt nk nr t = true) :
    SepTy ΓK ΓR (openArrowTy m td t) = true ∧
    freeFrom nt nk nr (openArrowTy m td t) = true ∧
    SepSub ΓK ΓR t (openArrowTy m td t) ∧
    SepSub ΓK ΓR (openArrowTy m td t) t := by
  unfold openArrowTy
  rw [mapValIdxInTy_eq_gen]
  exact ⟨sepTy_genValIdxMap _ _ 0 .inv hs,
    freeFrom_genValIdxMap _ _ 0 .inv hf,
    genValIdxMap_sub _ _ hwfK 0 .inv hs⟩

private theorem closeArrowTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (m td : Nat) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) (hf : freeFrom nt nk nr t = true) :
    SepTy ΓK ΓR (closeArrowTy m td t) = true ∧
    freeFrom nt nk nr (closeArrowTy m td t) = true ∧
    SepSub ΓK ΓR t (closeArrowTy m td t) := by
  unfold closeArrowTy
  rw [mapValIdxInTy_eq_gen]
  exact ⟨sepTy_genValIdxMap _ _ 0 .inv hs,
    freeFrom_genValIdxMap _ _ 0 .inv hf,
    (genValIdxMap_sub _ _ hwfK 0 .inv hs).1⟩

private theorem exitValBindersInTy_cov_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (k : Nat) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) (hf : freeFrom nt nk nr t = true) :
    SepTy ΓK ΓR (exitValBindersInTy k .cov t) = true ∧
    freeFrom nt nk nr (exitValBindersInTy k .cov t) = true ∧
    SepSub ΓK ΓR t (exitValBindersInTy k .cov t) := by
  rw [exitValBindersInTy_eq_gen k 0 .cov t]
  exact ⟨sepTy_genValIdxMap _ _ 0 .cov hs,
    freeFrom_genValIdxMap _ _ 0 .cov hf,
    genValIdxMap_sub _ _ hwfK 0 .cov hs⟩

private theorem substArrowParamsInTy_cov_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (actuals : List (Option ValIndex)) {t : Ty}
    (hs : SepTy ΓK ΓR t = true) (hf : freeFrom nt nk nr t = true) :
    SepTy ΓK ΓR (substArrowParamsInTy actuals 0 .cov t) = true ∧
    freeFrom nt nk nr (substArrowParamsInTy actuals 0 .cov t) = true ∧
    SepSub ΓK ΓR t (substArrowParamsInTy actuals 0 .cov t) := by
  rw [substArrowParamsInTy_eq_gen actuals 0 .cov t]
  exact ⟨sepTy_genValIdxMap _ _ 0 .cov hs,
    freeFrom_genValIdxMap _ _ 0 .cov hf,
    genValIdxMap_sub _ _ hwfK 0 .cov hs⟩

private theorem substArrowParamsInTyList_contra_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (actuals : List (Option ValIndex)) {ts : List Ty}
    (hs : SepTyList ΓK ΓR ts = true) (hf : freeFromList nt nk nr ts = true) :
    SepTyList ΓK ΓR (substArrowParamsInTyList actuals 0 .contra ts) = true ∧
    freeFromList nt nk nr (substArrowParamsInTyList actuals 0 .contra ts) = true ∧
    SepCovList ΓK ΓR (substArrowParamsInTyList actuals 0 .contra ts) ts := by
  rw [substArrowParamsInTyList_eq_gen actuals 0 .contra ts]
  exact ⟨sepTyList_genValIdxMap _ _ 0 .contra hs,
    freeFromList_genValIdxMap _ _ 0 .contra hf,
    genValIdxMapList_sub _ _ hwfK 0 .contra hs⟩

private theorem sepCovList_refl {ΓK ΓR : List (List ColKey)} :
    ∀ {l : List Ty}, SepTyList ΓK ΓR l = true → SepCovList ΓK ΓR l l
  | [], _ => .nil
  | _ :: _, h => by simp [SepTyList] at h; exact .cons (.sep_refl h.1) (sepCovList_refl h.2)

private theorem sepCovList_append {ΓK ΓR : List (List ColKey)} :
    ∀ {a1 a2 b1 b2 : List Ty},
      SepCovList ΓK ΓR a1 a2 → SepCovList ΓK ΓR b1 b2 → SepCovList ΓK ΓR (a1 ++ b1) (a2 ++ b2)
  | [], [], _, _, .nil, hb => hb
  | _ :: _, _ :: _, _, _, .cons h hs, hb => .cons h (sepCovList_append hs hb)

private theorem sepCovList_trans {ΓK ΓR : List (List ColKey)} :
    ∀ {l1 l2 l3 : List Ty},
      SepCovList ΓK ΓR l1 l2 → SepCovList ΓK ΓR l2 l3 → SepCovList ΓK ΓR l1 l3
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 hs1, .cons h2 hs2 =>
    .cons (.sep_trans h1 h2) (sepCovList_trans hs1 hs2)

private theorem sepCovList_getElem {ΓK ΓR : List (List ColKey)} :
    ∀ {l1 l2 : List Ty} {i : Nat} {t2 : Ty},
      SepCovList ΓK ΓR l1 l2 → l2[i]? = some t2 → ∃ t1, l1[i]? = some t1 ∧ SepSub ΓK ΓR t1 t2
  | [], [], _, _, .nil, hg => by simp at hg
  | t1 :: _, _ :: _, 0, _, .cons h _, hg => by cases hg; exact ⟨t1, rfl, h⟩
  | _ :: l1', _ :: l2', i + 1, _, .cons _ hs, hg => by
    simp at hg
    exact sepCovList_getElem (l1 := l1') (l2 := l2') hs hg

private theorem map_shiftValTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (n : Nat) :
    ∀ {l : List Ty},
      SepTyList ΓK ΓR l = true →
      freeFromList nt nk nr l = true →
      SepTyList ΓK ΓR (l.map (shiftValTy n)) = true ∧
      freeFromList nt nk nr (l.map (shiftValTy n)) = true ∧
      SepCovList ΓK ΓR l (l.map (shiftValTy n))
  | [], _, _ => ⟨rfl, rfl, .nil⟩
  | t :: ts, hs, hf => by
    simp [SepTyList] at hs
    simp [freeFromList] at hf
    obtain ⟨hsT, hfT, hsubT, _⟩ := shiftValTy_props hwfK n hs.1 hf.1
    obtain ⟨hsTs, hfTs, hsubTs⟩ := map_shiftValTy_props hwfK n hs.2 hf.2
    exact ⟨by simp [SepTyList, hsT, hsTs], by simp [freeFromList, hfT, hfTs], .cons hsubT hsubTs⟩

private theorem map_openArrowTy_props {nt nk nr : Nat} {ΓK ΓR : List (List ColKey)}
    (hwfK : WfKeyCtx ΓK = true) (m td : Nat) :
    ∀ {l : List Ty},
      SepTyList ΓK ΓR l = true →
      freeFromList nt nk nr l = true →
      SepTyList ΓK ΓR (l.map (openArrowTy m td)) = true ∧
      freeFromList nt nk nr (l.map (openArrowTy m td)) = true ∧
      SepCovList ΓK ΓR l (l.map (openArrowTy m td))
  | [], _, _ => ⟨rfl, rfl, .nil⟩
  | t :: ts, hs, hf => by
    simp [SepTyList] at hs
    simp [freeFromList] at hf
    obtain ⟨hsT, hfT, hsubT, _⟩ := openArrowTy_props hwfK m td hs.1 hf.1
    obtain ⟨hsTs, hfTs, hsubTs⟩ := map_openArrowTy_props hwfK m td hs.2 hf.2
    exact ⟨by simp [SepTyList, hsT, hsTs], by simp [freeFromList, hfT, hfTs], .cons hsubT hsubTs⟩

private theorem sepCovList_map_shiftTy {ΓK ΓR : List (List ColKey)} (dt : Nat) :
    ∀ {l1 l2 : List Ty}, SepCovList ΓK ΓR l1 l2 →
      SepCovList ΓK ΓR (l1.map (shiftAll dt 0 0)) (l2.map (shiftAll dt 0 0))
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons h hs => by
    have hv : AllRenValid ΓK ΓR ΓK ΓR (fun i => i + 0) (fun i => i + 0) :=
      ⟨fun _ _ he => by omega,
       fun k1 k2 hk => by cases k1 <;> cases k2 <;> simpa [renameColKey] using hk,
       fun _ k hr => by cases k <;> simpa [renameColKey] using hr⟩
    exact .cons (sepSub_renameAll h (fun i => i + dt) (fun i => i + 0) (fun i => i + 0) hv)
      (sepCovList_map_shiftTy dt hs)

private theorem sepCovList_map_shiftKey1 {ΓK ΓR : List (List ColKey)} (avoid : List ColKey) :
    ∀ {l1 l2 : List Ty}, SepCovList ΓK ΓR l1 l2 →
      SepCovList ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1))
        (l1.map (shiftAll 0 1 0)) (l2.map (shiftAll 0 1 0))
  | [], [], .nil => .nil
  | t1 :: _, t2 :: _, .cons h hs => by
    have hsub := sepSub_renameAll h (fun i => i + 0) (fun i => i + 1) (fun i => i) (allRenValid_shiftKey1 ΓK ΓR avoid)
    have heq1 : shiftAll 0 1 0 t1 = renameAll (fun i => i + 0) (fun i => i + 1) (fun i => i) t1 :=
      renameAll_ext (fun _ => rfl) (fun _ => rfl) (fun _ => by omega) t1
    have heq2 : shiftAll 0 1 0 t2 = renameAll (fun i => i + 0) (fun i => i + 1) (fun i => i) t2 :=
      renameAll_ext (fun _ => rfl) (fun _ => rfl) (fun _ => by omega) t2
    rw [← heq1, ← heq2] at hsub
    exact .cons hsub (sepCovList_map_shiftKey1 avoid hs)

private theorem sepCovList_map_shiftRow1 {ΓK ΓR : List (List ColKey)} (avoid : List ColKey) :
    ∀ {l1 l2 : List Ty}, SepCovList ΓK ΓR l1 l2 →
      SepCovList ΓK (avoid :: ΓR) (l1.map (shiftAll 0 0 1)) (l2.map (shiftAll 0 0 1))
  | [], [], .nil => .nil
  | t1 :: _, t2 :: _, .cons h hs => by
    have hsub := sepSub_renameAll h (fun i => i + 0) (fun i => i) (fun i => i + 1) (allRenValid_shiftRow1 ΓK ΓR avoid)
    have heq1 : shiftAll 0 0 1 t1 = renameAll (fun i => i + 0) (fun i => i) (fun i => i + 1) t1 :=
      renameAll_ext (fun _ => rfl) (fun _ => by omega) (fun _ => rfl) t1
    have heq2 : shiftAll 0 0 1 t2 = renameAll (fun i => i + 0) (fun i => i) (fun i => i + 1) t2 :=
      renameAll_ext (fun _ => rfl) (fun _ => by omega) (fun _ => rfl) t2
    rw [← heq1, ← heq2] at hsub
    exact .cons hsub (sepCovList_map_shiftRow1 avoid hs)

private theorem enterPolyBinders_fst_eq :
    ∀ (pbs : List PolyBinder) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ1 Γ2 : List Ty),
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).1 ∧
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).2.1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.1 ∧
      (enterPolyBinders tvars ΓK ΓR Γ1 pbs).2.2.1 = (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.2.1
  | [], _, _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | .ty :: bs, tvars, ΓK, ΓR, _Γ1, _Γ2 => enterPolyBinders_fst_eq bs (tvars + 1) ΓK ΓR _ _
  | .key av :: bs, tvars, ΓK, ΓR, _Γ1, _Γ2 =>
    enterPolyBinders_fst_eq bs tvars ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)) (ΓR.map (shiftKeyList 1)) _ _
  | .row av :: bs, tvars, ΓK, ΓR, _Γ1, _Γ2 =>
    enterPolyBinders_fst_eq bs tvars ΓK (av :: ΓR) _ _

private theorem enterPolyBinders_sepCovList :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ1 Γ2 : List Ty},
      SepCovList ΓK ΓR Γ1 Γ2 →
      SepCovList
        (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.1
        (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.2.1
        (enterPolyBinders tvars ΓK ΓR Γ1 pbs).2.2.2
        (enterPolyBinders tvars ΓK ΓR Γ2 pbs).2.2.2
  | [], _, _, _, _, _, h => h
  | .ty :: bs, _, _, _, _, _, h => enterPolyBinders_sepCovList (pbs := bs) (sepCovList_map_shiftTy 1 h)
  | .key av :: bs, _, _, _, _, _, h => enterPolyBinders_sepCovList (pbs := bs) (sepCovList_map_shiftKey1 av h)
  | .row av :: bs, _, _, _, _, _, h => enterPolyBinders_sepCovList (pbs := bs) (sepCovList_map_shiftRow1 av h)

private theorem unwrapPolyBinders_props {ps : List Ty} {rt : Ty} :
    ∀ {pbs : List PolyBinder} {tvars : Nat} {ΓK ΓR : List (List ColKey)} (Γ : List Ty),
      SepTy ΓK ΓR (wrapPolyBinders pbs (.arrow ps rt)) = true →
      freeFrom tvars ΓK.length ΓR.length (wrapPolyBinders pbs (.arrow ps rt)) = true →
      let ep := enterPolyBinders tvars ΓK ΓR Γ pbs
      SepTyList ep.2.1 ep.2.2.1 ps = true ∧
      freeFromList ep.1 ep.2.1.length ep.2.2.1.length ps = true
  | [], _, _, _, _, hs, hf => by
    simp [wrapPolyBinders, SepTy] at hs
    simp [wrapPolyBinders, freeFrom] at hf
    exact ⟨hs.1, hf.1⟩
  | .ty :: bs, tvars, ΓK, ΓR, Γ, hs, hf =>
    unwrapPolyBinders_props (pbs := bs) (tvars := tvars + 1) (Γ.map (shiftAll 1 0 0)) hs hf
  | .key av :: bs, tvars, ΓK, ΓR, Γ, hs, hf => by
    simp only [wrapPolyBinders, freeFrom, Bool.and_eq_true] at hf
    have hlenK : ((shiftKeyList 1 av) :: ΓK.map (shiftKeyList 1)).length = ΓK.length + 1 := by simp
    have hlenR : (ΓR.map (shiftKeyList 1)).length = ΓR.length := by simp
    rw [← hlenK, ← hlenR] at hf
    exact unwrapPolyBinders_props (pbs := bs) (Γ.map (shiftAll 0 1 0)) hs hf.2
  | .row av :: bs, tvars, ΓK, ΓR, Γ, hs, hf => by
    simp only [wrapPolyBinders, freeFrom, Bool.and_eq_true] at hf
    have hlenR : (av :: ΓR).length = ΓR.length + 1 := by simp
    rw [← hlenR] at hf
    exact unwrapPolyBinders_props (pbs := bs) (Γ.map (shiftAll 0 0 1)) hs hf.2

private theorem hasTypeArgs_covSub {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {es : List Expr} {ts1 ts2 : List Ty},
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts1 →
      SepCovList ΓK ΓR ts1 ts2 →
      freeFromList tvars ΓK.length ΓR.length ts2 = true →
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts2
  | [], [], [], .nil, .nil, _ => .nil
  | _ :: _, _ :: _, _ :: _, .cons ht hts, .cons hsub hsubs, hf => by
    simp [freeFromList] at hf
    exact .cons (.t_subsumption ht hf.1 hsub) (hasTypeArgs_covSub hts hsubs hf.2)

private theorem sepCovList_sepTyList_right {ΓK ΓR : List (List ColKey)} :
    ∀ {l1 l2 : List Ty}, SepCovList ΓK ΓR l1 l2 → SepTyList ΓK ΓR l2 = true
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hsub hrest => by
    simp [SepTyList, (sepSub_sepTy hsub).2, sepCovList_sepTyList_right hrest]

private theorem hasType_ctx_sub {Δ : Adts} {D : Defs} {ST : StoreTy} (hwfΔ : WfAdts Δ) :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ1 Γ2 : List Ty} {e : Expr} {T : Ty},
      HasType Δ D ST tvars ΓK ΓR Γ2 e T →
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      SepCovList ΓK ΓR Γ1 Γ2 →
      HasType Δ D ST tvars ΓK ΓR Γ1 e T := by
  intro tvars ΓK ΓR Γ1 Γ2 e T h hwfK hfΓ2 hcov
  have hrec := @HasType.rec Δ D ST RI
    (fun tvars ΓK ΓR Γ2 e T _ =>
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasType Δ D ST tvars ΓK ΓR Γ1 e T)
    (fun tvars ΓK ΓR Γ2 es ts _ =>
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasTypeArgs Δ D ST tvars ΓK ΓR Γ1 es ts)
    (fun tvars ΓK ΓR Γ2 fs fts _ =>
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasTypeFields Δ D ST tvars ΓK ΓR Γ1 fs fts)
    (fun tvars ΓK ΓR Γ2 rows colTys _ =>
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasTypeRows Δ D ST tvars ΓK ΓR Γ1 rows colTys)
    (fun tvars ΓK ΓR Γ2 es ks _ =>
      WfKeyCtx ΓK = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasTypeSelectCols Δ D ST tvars ΓK ΓR Γ1 es ks)
    (fun tvars ΓK ΓR Γ_rec2 sig bodies _ =>
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR (sigRecTys sig) = true →
      freeFromList tvars ΓK.length ΓR.length (sigRecTys sig) = true →
      freeFromList tvars ΓK.length ΓR.length Γ_rec2 = true →
      ∀ {Γ_rec1 : List Ty}, SepCovList ΓK ΓR Γ_rec1 Γ_rec2 → HasTypeBodies Δ D ST tvars ΓK ΓR Γ_rec1 sig bodies)
    (fun tvars ΓK ΓR Γ2 adt tyArgs retTy branches _ =>
      WfKeyCtx ΓK = true →
      (∃ (adtId : Nat), Δ[adtId]? = some adt) →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length Γ2 = true →
      ∀ {Γ1 : List Ty}, SepCovList ΓK ΓR Γ1 Γ2 → HasTypeBranches Δ D ST tvars ΓK ΓR Γ1 adt tyArgs retTy branches)
  refine hrec ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h hwfK hfΓ2 hcov
  · intro _ _ _ _ _ _ hg2 _ hf2 _ hc
    obtain ⟨t1, hg1, hsub⟩ := sepCovList_getElem hc hg2
    exact .t_subsumption (.t_bvar hg1) (freeFrom_of_getElem hf2 hg2) hsub
  · intro _ _ _ _ _ _ hd hf hs _ _ _ _; exact .t_gvar hd hf hs
  · intros; exact .t_lit_num
  · intros; exact .t_lit_str
  · intros; exact .t_lit_bool
  · intros; exact .t_lit_nothing
  · intro _ _ _ _ _ _ _ hsepP hfP _ ih wk hf2 _ hc
    exact .t_lam hsepP hfP (ih wk (freeFromList_append hfP hf2) (sepCovList_append (sepCovList_refl hsepP) hc))
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 hsepS hfS h5 h6 h7 _ ih wk hf2 _ hc
    exact .t_recLam h1 h2 hsepS hfS h5 h6 h7
      (ih wk hsepS hfS (freeFromList_append hfS hf2) (sepCovList_append (sepCovList_refl hsepS) hc))
  · intro _ _ _ _ _ _ _ _ h1 hsepS hfS _ _ ih1 ih2 wk hf2 _ hc
    have hc' := sepCovList_append (sepCovList_refl hsepS) hc
    have hf' := freeFromList_append hfS hf2
    exact .t_letrec h1 hsepS hfS (ih1 wk hsepS hfS hf' hc') (ih2 wk hf' hc')
  · intro _ _ _ _ _ _ _ hsepS hv hfS hcall _ ih wk hf2 _ hc
    exact .t_methVal hsepS hv hfS hcall
      (ih wk (by simp [freeFromList, hfS, hf2]) (.cons (.sep_refl hsepS) hc))
  · intro _ _ _ _ _ _ hp _ ih wk hf2 _ hc
    exact .t_tyLam hp (ih wk (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hf2)
      (sepCovList_map_shiftTy 1 hc))
  · intro _ _ _ _ _ _ _ _ h1 h2 h3 ih wk hf2 _ hc; exact .t_tyApp (ih wk hf2 hc) h1 h2 h3
  · intro tv0 ΓK0 ΓR0 Γ0 av _ _ hp hw _ ih wk hf2 _ hc
    have hf2' : freeFromList tv0 (shiftKeyList 1 av :: ΓK0.map (shiftKeyList 1)).length
        (ΓR0.map (shiftKeyList 1)).length (Γ0.map (shiftAll 0 1 0)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hf2
    exact .t_keyLam hp hw (ih (wfKeyCtx_enterKey av wk) hf2' (sepCovList_map_shiftKey1 av hc))
  · intro _ _ _ _ _ _ _ _ _ hw ha ih wk hf2 _ hc; exact .t_keyApp (ih wk hf2 hc) hw ha
  · intro tv0 ΓK0 ΓR0 Γ0 av _ _ hp hw _ ih wk hf2 _ hc
    have hf2' : freeFromList tv0 ΓK0.length (av :: ΓR0).length (Γ0.map (shiftAll 0 0 1)) = true := by
      simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hf2
    exact .t_rowLam hp hw (ih wk hf2' (sepCovList_map_shiftRow1 av hc))
  · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 ih wk hf2 _ hc; exact .t_rowApp (ih wk hf2 hc) h1 h2 h3 h4
  · intro _ _ _ _ _ _ h1 h2 _ ih wk hf2 _ hc; exact .t_fold h1 h2 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_unfold (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_tuple (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ hg ih wk hf2 _ hc; exact .t_tupleGet (ih wk hf2 hc) hg
  · intro _ _ _ _ _ _ _ hd _ ih wk hf2 _ hc; exact .t_record hd (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 hn h2 h3 h4 _ _ ihRaw ih wk hf2 _ hc
    exact .t_record_val h1 hn h2 h3 h4 (ihRaw wk hf2 hc) (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 ih wk hf2 _ hc; exact .t_getField (ih wk hf2 hc) h1 h2
  · intro _ _ _ _ _ _ _ _ _ h1 h2 ih wk hf2 _ hc; exact .t_getFieldDirect (ih wk hf2 hc) h1 h2
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 ih wk hf2 _ hc; exact .t_getField_meth (ih wk hf2 hc) h1 h2
  · intro _ _ _ _ _ _ _ _ h1 _ h2 h3 ih wk hf2 _ hc; exact .t_getField_open h1 (ih wk hf2 hc) h2 h3
  · intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_recExtend_rec h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2 wk hf2 _ hc; exact .t_recExtend_open h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h0 h1 h2 h3 _ ih wk hf2 _ hc; exact .t_instFields h0 h1 h2 h3 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 h2 _ ih wk hf2 _ hc; exact .t_rowLit h1 h2 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowLit1_static h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowLit1_slush h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowGet_static h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowGet_slush (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowGet_slush_apart h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowHas (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_rowColCount (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_rowColNameN (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih wk hf2 _ hc; exact .t_tableLit h1 h2 h3 h4 h5 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 h2 h3 _ ih wk hf2 _ hc; exact .t_tableEmpty1_static h1 h2 h3 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ h1 h2 h3 _ ih wk hf2 _ hc; exact .t_tableEmpty1_slush h1 h2 h3 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_tableEmptyFromRow (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_tableLen (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_tableColCount (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableColNameN (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableRowN (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableCell_static h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableCell_slush (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ h1 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableCell_slush_apart h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableCellIndex (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableRow (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_tableEmpty (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableAddRow (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableStack (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableHConcat_static h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableHConcat_slush h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableReplaceCol_static h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableReplaceCol_slush h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableDrop_static h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 h2 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableDrop_slush h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableRename_static h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_tableRename_slush h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableSelect_static h1 h2 h3 h4 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2 wk hf2 _ hc; exact .t_tableSelect_slush h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ hloc h1 h2 h3 _ _ _ _; exact .t_refVal hloc h1 h2 h3
  · intro _ _ _ _ _ _ h1 h2 h3 _ ih wk hf2 _ hc; exact .t_allocRef h1 h2 h3 (ih wk hf2 hc)
  · intro _ _ _ _ _ h1 h2 h3 _ _ _ _; exact .t_allocUninit h1 h2 h3
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_deref (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_setRef (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ hloc h1 h2 h3 _ _ _ _; exact .t_arrVal hloc h1 h2 h3
  · intro _ _ _ _ _ _ h1 h2 h3 _ ih wk hf2 _ hc; exact .t_rawArrayLit h1 h2 h3 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 h2 h3 _ _ ih1 ih2 wk hf2 _ hc; exact .t_rawArrayOf h1 h2 h3 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_rawArrayGet (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_rawArraySet (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_rawArrayLen (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ ih wk hf2 _ hc; exact .t_adtCtor h1 h2 h3 h4 h5 h6 (ih wk hf2 hc)
  · intro _ _ _ _ adtId _ _ _ _ _ hadt hlen hsepA hfA hnmA hsepR hfR _ _ hcovB ih1 ih2 wk hf2 _ hc
    exact .t_cases_exhaustive hadt hlen hsepA hfA hnmA hsepR hfR (ih1 wk hf2 hc)
      (ih2 wk ⟨adtId, hadt⟩ hlen hsepA hfA hnmA hf2 hc) hcovB
  · intro _ _ _ _ adtId _ _ _ _ _ _ hadt hlen hsepA hfA hnmA hsepR hfR _ _ _ ih1 ih2 ih3 wk hf2 _ hc
    exact .t_cases_else hadt hlen hsepA hfA hnmA hsepR hfR (ih1 wk hf2 hc)
      (ih2 wk ⟨adtId, hadt⟩ hlen hsepA hfA hnmA hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ hlt _ ih wk hf2 _ hc; exact .t_isAdt hlt (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 _ ih wk hf2 _ hc; exact .t_isVariant h1 h2 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ h1 _ _ ih1 ih2 wk hf2 _ hc; exact .t_asTag h1 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_app (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h0 h1 _ ih wk hf2 _ hc; exact .t_primApp h0 h1 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ ih1 ih2 wk hf2 _ hc; exact .t_structEq2 h1 h2 h3 h4 (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ _ _ ih0 ih1 ih2 wk hf2 _ hc; exact .t_structWithin3 h1 h2 h3 h4 (ih0 wk hf2 hc) (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 _ ih wk hf2 _ hc; exact .t_eqStep h1 (ih wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ hsepT hfT _ _ ih1 ih2 wk hf2 _ hc
    exact .t_let hsepT hfT (ih1 wk hf2 hc)
      (ih2 wk (by simp [freeFromList, hfT, hf2]) (.cons (.sep_refl hsepT) hc))
  · intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 ih3 wk hf2 _ hc; exact .t_if (ih1 wk hf2 hc) (ih2 wk hf2 hc) (ih3 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_seq (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ _ _ h1 h2 ih wk hf2 _ hc; exact .t_sub (ih wk hf2 hc) h1 h2
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .t_tryCatch (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intro _ _ _ _ _ _ ih wk hf2 _ hc; exact .t_raise (ih wk hf2 hc)
  · intro tv0 ΓK0 ΓR0 _ _ _ _ u _ _ _ hsepT hfT _ _ hri ih1 ih2 wk hf2 _ hc
    have hsepU : SepTy ΓK0 ΓR0 u = true := by simp [SepTy] at hsepT; exact hsepT.2
    have hfU : freeFrom tv0 ΓK0.length ΓR0.length u = true := by simp [freeFrom] at hfT; exact hfT.2
    exact .t_refineCast hsepT hfT (ih1 wk hf2 hc)
      (ih2 wk (by simp [freeFromList, hfU, hf2]) (.cons (.sep_refl hsepU) hc)) hri
  · intro _ _ _ _ _ _ _ _ _ _ _ hv h1 h2 _ _ hri ih1 ih2 wk hf2 _ hc
    exact .t_refineCheck hv h1 h2 (ih1 wk hf2 hc) (ih2 wk hf2 hc) hri
  · intro _ _ _ _ _ _ _ _ _ hv h1 h2 _ hri ih wk hf2 _ hc
    exact .t_refine_val hv h1 h2 (ih wk hf2 hc) hri
  · intro _ _ _ _ _ _ _ _ h1 h2 ih wk hf2 _ hc; exact .t_subsumption (ih wk hf2 hc) h1 h2
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .cons (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .cons (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .cons (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intros; exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ ih1 ih2 wk hf2 _ hc; exact .cons (ih1 wk hf2 hc) (ih2 wk hf2 hc)
  · intros; exact .nil
  · intro tv0 ΓK0 ΓR0 Γ_rec2 pbs ps rt ss _ _ hpb _ _ ih1 ih2 wk hsepSS hfSS hf2 Γ_rec1 hc
    simp only [sigRecTys, List.map_cons, SepTyList, Bool.and_eq_true] at hsepSS
    simp only [sigRecTys, List.map_cons, freeFromList, Bool.and_eq_true] at hfSS
    have hpres := enterPolyBinders_preserves wk (sepCovList_sepTyList_right hc) hf2 hpb
    obtain ⟨hsepPs, hfPs⟩ := unwrapPolyBinders_props Γ_rec2 hsepSS.1 hfSS.1
    have hcov' := enterPolyBinders_sepCovList (pbs := pbs) (tvars := tv0) hc
    obtain ⟨heq1, heq2, heq3⟩ := enterPolyBinders_fst_eq pbs tv0 ΓK0 ΓR0 Γ_rec1 Γ_rec2
    have hb1 := ih1 hpres.1 (freeFromList_append hfPs hpres.2.2)
      (sepCovList_append (sepCovList_refl hsepPs) hcov')
    rw [← heq1, ← heq2, ← heq3] at hb1
    exact .cons hpb hb1 (ih2 wk hsepSS.2 hfSS.2 hf2 hc)
  · intros; exact .nil
  · intro _ _ _ _ adt tyArgs _ _ _ _ vdecl hvar _ _ ih1 ih2 wk ⟨adtId, hadt⟩ hlen hsepA hfA hnmA hf2 _ hc
    have hadt_wf : checkAdtWf Δ adt = true :=
      List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)
    have hvdecl_wf : checkVariantWf Δ adt.variances vdecl = true := by
      simp [checkAdtWf] at hadt_wf
      exact hadt_wf.1.2 vdecl (List.mem_of_getElem? hvar)
    have hfields_wf : ∀ p ∈ vdecl.fields, WfTy Δ adt.variances.length [] [] p.2 = true := by
      simp [checkVariantWf] at hvdecl_wf
      intro p hp
      exact (hvdecl_wf.2 p.1 p.2 hp).1.1
    have hsepInst := sepTyList_substTyList_any wk hsepA hnmA
      (fun p hp => wfTy_to_sepTy (hfields_wf p hp))
    have hfInst := freeFromList_substTyList_any hfA
      (fun p hp => by rw [hlen]; exact wfTy_to_freeFrom (hfields_wf p hp))
    exact .cons hvar
      (ih1 wk (freeFromList_append hfInst hf2) (sepCovList_append (sepCovList_refl hsepInst) hc))
      (ih2 wk ⟨adtId, hadt⟩ hlen hsepA hfA hnmA hf2 hc)

mutual
theorem synthExpr_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthExpr Δ R D tvars ΓK ΓR Γ e = .ok T →
      HasType Δ D [] tvars ΓK ΓR Γ e T ∧ SepTy ΓK ΓR T = true
  | _, _, _, Γ, .bvar i, _, _, _, hsepΓ, _, h => by
    unfold synthExpr at h
    cases hget : Γ[i]? with
    | none => simp [hget] at h
    | some t =>
      simp [hget] at h; cases h
      exact ⟨.t_bvar hget, sepTy_of_getElem hsepΓ hget⟩
  | _, _, _, _, .gvar i, _, _, _, _, _, h => by
    unfold synthExpr at h
    cases hget : D[i]? with
    | none => simp [hget] at h
    | some d =>
      simp only [hget] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        exact ⟨.t_gvar hget hc.1 hc.2, sepTy_from_empty hc.2⟩
      · cases h
  | _, _, _, _, .lit l, _, _, _, _, _, h => by
    cases l <;> unfold synthExpr at h <;> cases h
    · exact ⟨.t_lit_num, rfl⟩
    · exact ⟨.t_lit_str, rfl⟩
    · exact ⟨.t_lit_bool, rfl⟩
    · exact ⟨.t_lit_nothing, rfl⟩
  | _, _, _, Γ, .lam paramTys body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfP0
      simp only [Bool.and_eq_true] at hwfP0
      rcases hwfP0 with ⟨hwfP, _⟩
      obtain ⟨retTyInner, hbody, hret⟩ := bind_ok_inv h
      cases hret
      have hsepP := wfTyList_to_sepTyList hwfP
      have hfP := wfTyList_to_freeFrom hwfP
      obtain ⟨hsPO, hfPO, hcovPO⟩ := map_openArrowTy_props hwfK paramTys.length 0 hsepP hfP
      obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK paramTys.length hsepΓ hfΓ
      have hfInner := freeFromList_append hfPO hfΓS
      obtain ⟨htB, hsepRI⟩ := synthExpr_sound hwfΔ hwfK (sepTyList_append hsPO hsΓS) hfInner hbody
      have hfRI := hasType_freeFrom htB hfInner
      obtain ⟨hsepRC, hfRC, hsubRC⟩ := closeArrowTy_props hwfK paramTys.length 0 hsepRI hfRI
      have htBc : HasType Δ D [] _ _ _ _ body (closeArrowTy paramTys.length 0 retTyInner) :=
        .t_subsumption htB hfRC hsubRC
      have htBu := hasType_ctx_sub hwfΔ htBc hwfK hfInner (sepCovList_append hcovPO hcovΓS)
      exact ⟨.t_lam hsepP hfP htBu, by simp [SepTy, hsepP, hsepRC]⟩
    · cases h
  | tvars, ΓK, ΓR, Γ, .recLam sig bodies idx pArgs, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb0
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb0
      rcases hsb0 with ⟨⟨⟨hlenSB, hsigWf⟩, _⟩, _⟩
      cases hidx : sig[idx]? with
      | none => simp [hidx] at h
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        simp only [hidx] at h
        cases happ : applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | none => simp [happ] at h
        | some resTy =>
          simp only [happ] at h
          obtain ⟨_, hbodies, hret⟩ := bind_ok_inv h
          cases hret
          have hwfSig := checkSigWf_to_wfTyList hsigWf
          have hsepSig := wfTyList_to_sepTyList hwfSig
          have hfSig := wfTyList_to_freeFrom hwfSig
          have hwfEntry := checkSigWf_getElem hsigWf hidx
          have hrel := applyPolyArgs_to_rel happ
          have hfRes := freeFrom_applyPolyArgsRel (wfTy_to_freeFrom hwfEntry) hrel
          have hsepRes := sepTy_applyPolyArgs hwfK (wfTy_to_sepTy hwfEntry) happ
          obtain ⟨hsSigS, hfSigS, hcovSigS⟩ := map_shiftValTy_props hwfK sig.length hsepSig hfSig
          obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK sig.length hsepΓ hfΓ
          have htB := checkRecBodies_sound hwfΔ hwfK
            (sepTyList_append hsSigS hsΓS)
            (freeFromList_append hfSigS hfΓS)
            (sepCovList_append hcovSigS hcovΓS)
            hsigWf hbodies
          exact ⟨.t_recLam hlenSB hidx hsepSig hfSig hsepRes hfRes hrel htB, hsepRes⟩
    · cases h
  | _, _, _, Γ, .letrec sig bodies body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb0
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb0
      rcases hsb0 with ⟨⟨hlenSB, hsigWf⟩, _⟩
      obtain ⟨_, hbodies, hrest⟩ := bind_ok_inv h
      obtain ⟨bodyTyInner, hbody, hret⟩ := bind_ok_inv hrest
      cases hret
      have hwfSig := checkSigWf_to_wfTyList hsigWf
      have hsepSig := wfTyList_to_sepTyList hwfSig
      have hfSig := wfTyList_to_freeFrom hwfSig
      obtain ⟨hsSigS, hfSigS, hcovSigS⟩ := map_shiftValTy_props hwfK sig.length hsepSig hfSig
      obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK sig.length hsepΓ hfΓ
      have hsepRecS := sepTyList_append hsSigS hsΓS
      have hfRecS := freeFromList_append hfSigS hfΓS
      have hcovRec := sepCovList_append hcovSigS hcovΓS
      have htBs := checkRecBodies_sound hwfΔ hwfK hsepRecS hfRecS hcovRec hsigWf hbodies
      obtain ⟨htBI, hsepTI⟩ := synthExpr_sound hwfΔ hwfK hsepRecS hfRecS hbody
      have hfTI := hasType_freeFrom htBI hfRecS
      obtain ⟨hsepTE, hfTE, hsubTE⟩ := exitValBindersInTy_cov_props hwfK sig.length hsepTI hfTI
      have htBE := HasType.t_subsumption htBI hfTE hsubTE
      have htBU := hasType_ctx_sub hwfΔ htBE hwfK hfRecS hcovRec
      exact ⟨.t_letrec hlenSB hsepSig hfSig htBs htBU, hsepTE⟩
    · cases h
  | tvars, ΓK, ΓR, Γ, .methVal selfTy fnBody, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfS, _⟩, hvself⟩
      obtain ⟨fnTyInner, hbody, hret⟩ := bind_ok_inv h
      dsimp only at hret
      split at hret
      · rename_i hcall
        cases hret
        have hsepS := wfTy_to_sepTy hwfS
        have hfS := wfTy_to_freeFrom hwfS
        obtain ⟨hsSS, hfSS, hsubSS, _⟩ := shiftValTy_props hwfK 1 hsepS hfS
        obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK 1 hsepΓ hfΓ
        have hsepΓ' : SepTyList ΓK ΓR (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) = true := by
          simp [SepTyList, hsSS, hsΓS]
        have hfΓ' : freeFromList tvars ΓK.length ΓR.length (shiftValTy 1 selfTy :: Γ.map (shiftValTy 1)) = true := by
          simp [freeFromList, hfSS, hfΓS]
        obtain ⟨htBI, hsepFnI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ' hfΓ' hbody
        have hfFnI := hasType_freeFrom htBI hfΓ'
        obtain ⟨hsepFn, hfFn, hsubFn⟩ := exitValBindersInTy_cov_props hwfK 1 hsepFnI hfFnI
        have htBE := HasType.t_subsumption htBI hfFn hsubFn
        have htBU := hasType_ctx_sub hwfΔ htBE hwfK hfΓ' (.cons hsubSS hcovΓS)
        exact ⟨.t_methVal hsepS hvself hfS hcall htBU, by simp [SepTy, hsepS, hsepFn, hcall]⟩
      · cases hret
    · cases h
  | _, _, _, _, .tyLam body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hps
      obtain ⟨bodyTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hwfK
        (sepTyList_map_shiftTy 1 hsepΓ)
        (by simpa using freeFromList_map_shiftAll (dt := 1) (dk := 0) (dr := 0) hfΓ)
        hbody
      exact ⟨.t_tyLam hps htB, hsepB⟩
    · cases h
  | _, _, _, _, .tyApp e argTy, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfA, _⟩, hnmA⟩
      obtain ⟨fnTy0, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE0, hsepFn0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      obtain ⟨htE, hsepFn⟩ := hasType_unfoldRefineHead hsepFn0 hfΓ htE0
      generalize unfoldRefineHead fnTy0 = fnTy at htE hsepFn hrest
      cases fnTy with
      | forall_ bodyTy =>
        cases hrest
        have hsepA := wfTy_to_sepTy hwfA
        exact ⟨.t_tyApp htE hsepA (wfTy_to_freeFrom hwfA) hnmA,
          sepTy_substTy0 hwfK hsepA hnmA hsepFn⟩
      | _ => cases hrest
    · cases h
  | tvars, ΓK, ΓR, Γ, .keyLam avoid body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bodyTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      have hfΓ' : freeFromList tvars (shiftKeyList 1 avoid :: ΓK.map (shiftKeyList 1)).length
          (ΓR.map (shiftKeyList 1)).length (Γ.map (shiftAll 0 1 0)) = true := by
        simpa using freeFromList_map_shiftAll (dt := 0) (dk := 1) (dr := 0) hfΓ
      obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ (wfKeyCtx_enterKey avoid hwfK)
        (sepTyList_map_shiftKey1 avoid hsepΓ) hfΓ' hbody
      exact ⟨.t_keyLam hc.1 hc.2 htB, hsepB⟩
    · cases h
  | _, ΓK, _, _, .keyApp e k, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwk
      obtain ⟨fnTy0, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE0, hsepFn0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      obtain ⟨htE, hsepFn⟩ := hasType_unfoldRefineHead hsepFn0 hfΓ htE0
      generalize unfoldRefineHead fnTy0 = fnTy at htE hsepFn hrest
      cases fnTy with
      | forallKey avoid bodyTy =>
        simp only at hrest
        split at hrest
        · rename_i hap
          cases hrest
          exact ⟨.t_keyApp htE hwk hap,
            sepTy_substAll (allSubstValid_substKey0 hwfK hap) hsepFn⟩
        · cases hrest
      | _ => cases hrest
    · cases h
  | tvars, ΓK, ΓR, Γ, .rowLam avoid body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨bodyTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      have hfΓ' : freeFromList tvars ΓK.length (avoid :: ΓR).length (Γ.map (shiftAll 0 0 1)) = true := by
        simpa using freeFromList_map_shiftAll (dt := 0) (dk := 0) (dr := 1) hfΓ
      obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hwfK
        (sepTyList_map_shiftRow1 avoid hsepΓ) hfΓ' hbody
      exact ⟨.t_rowLam hc.1 hc.2 htB, hsepB⟩
    · cases h
  | _, _, _, _, .rowApp e sch, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsch0
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsch0
      rcases hsch0 with ⟨⟨hwfSch, _⟩, hord⟩
      obtain ⟨fnTy0, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE0, hsepFn0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      obtain ⟨htE, hsepFn⟩ := hasType_unfoldRefineHead hsepFn0 hfΓ htE0
      generalize unfoldRefineHead fnTy0 = fnTy at htE hsepFn hrest
      cases fnTy with
      | forallRow avoid bodyTy =>
        simp only at hrest
        split at hrest
        · rename_i hap
          cases hrest
          have hsepSch := wfSchema_to_sepSchema hwfSch
          exact ⟨.t_rowApp htE hsepSch (wfSchema_to_freeFromSchema hwfSch) hord hap,
            sepTy_substAll (allSubstValid_substRow0 hwfK hsepSch hap) hsepFn⟩
        · cases hrest
      | _ => cases hrest
    · cases h
  | _, _, _, _, .fold muTy e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    cases muTy with
    | mu body =>
      simp only at h
      split at h
      · rename_i hwf0
        simp only [Bool.and_eq_true] at hwf0
        rcases hwf0 with ⟨hwf, _⟩
        obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
        obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
        split at hrest
        · rename_i hsub
          cases hrest
          have hsepMu := wfTy_to_sepTy hwf
          have hfMu := wfTy_to_freeFrom hwf
          have hsepUnf := sepTy_substTy0 (b := body) hwfK hsepMu rfl hsepMu
          have hfUnf := freeFrom_substTy0 (b := body) hfMu hfMu
          exact ⟨.t_fold hsepMu hfMu (hasType_subCheck hwfK hsepE hsepUnf hfUnf htE hsub), hsepMu⟩
        · cases hrest
      · cases h
    | _ => cases h
  | _, _, _, _, .unfold e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
    generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
    cases eTy with
    | mu body =>
      cases hrest
      exact ⟨.t_unfold htE, sepTy_substTy0 (b := body) hwfK hsepE rfl hsepE⟩
    | _ => cases hrest
  | _, _, _, _, .tuple _ es, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨ts, hes, hret⟩ := bind_ok_inv h
    cases hret
    obtain ⟨htEs, hsepTs⟩ := synthTupleList_sound hwfΔ hwfK hsepΓ hfΓ hes
    exact ⟨.t_tuple htEs, hsepTs⟩
  | _, _, _, _, .tupleGet e idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
    generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
    cases eTy with
    | tuple ts =>
      cases hget : ts[idx]? with
      | none => simp [hget] at hrest
      | some t =>
        simp [hget] at hrest; cases hrest
        exact ⟨.t_tupleGet htE hget, sepTy_of_getElem hsepE hget⟩
    | _ => cases hrest
  | _, _, _, _, .record _ fs, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist
      obtain ⟨fts, hfs, hret⟩ := bind_ok_inv h
      cases hret
      obtain ⟨htFs, hsepFts⟩ := synthFieldList_sound hwfΔ hwfK hsepΓ hfΓ hfs
      exact ⟨.t_record hdist htFs, hsepFts⟩
    · cases h
  | _, ΓK, ΓR, _, .recExtend base updates, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist
      obtain ⟨baseTy0, hbase, hrest⟩ := bind_ok_inv h
      obtain ⟨updTys, hupds, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htBase0, hsepBase0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hbase
      obtain ⟨htBase, hsepBase⟩ := hasType_unfoldRefineHead hsepBase0 hfΓ htBase0
      generalize unfoldRefineHead baseTy0 = baseTy at htBase hsepBase hrest2
      obtain ⟨htUpds, hsepUpds⟩ := synthFieldList_sound hwfΔ hwfK hsepΓ hfΓ hupds
      cases baseTy with
      | record baseFs =>
        cases hrest2
        exact ⟨.t_recExtend_rec hdist htBase htUpds,
          sepTyFields_recExtend hsepBase hsepUpds⟩
      | openRec s =>
        simp only at hrest2
        split at hrest2
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases hrest2
          have hsepObj : SepSchema ΓK ΓR (s.withOrdered false) = true :=
            sepSchema_withOrdered hsepBase
          exact ⟨.t_recExtend_open hdist hsepBase
              (checkOpenOverrides_sound hwfK hsepObj hsepUpds hc.2) htBase htUpds,
            hsepObj⟩
        · cases hrest2
      | _ => cases hrest2
    · cases h
  | tvars, ΓK, ΓR, _, .instFields e insts, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist0
      simp only [Bool.and_eq_true] at hdist0
      rcases hdist0 with ⟨⟨hdist, _⟩, _⟩
      obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
      generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
      cases eTy with
      | record fts =>
        simp only at hrest
        split at hrest
        · rename_i hcond
          simp only [Bool.and_eq_true] at hcond
          cases happ : applyInstFieldTys Δ tvars ΓK ΓR insts fts with
          | none => simp [happ] at hrest
          | some outFts =>
            simp [happ] at hrest
            cases hrest
            have hrel := applyInstFieldTys_to_rel happ
            exact ⟨.t_instFields hcond.1 hdist hcond.2 hrel htE,
              sepTyFields_applyInstFieldTysRel hwfK hsepE hrel⟩
        · cases hrest
      | _ => cases hrest
    · cases h
  | _, ΓK, ΓR, _, .getField e k, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
    generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
    cases eTy with
    | record fts =>
      cases hlk : lookupField fts k with
      | none => simp [hlk] at hrest
      | some t =>
        simp only [hlk] at hrest
        split at hrest
        · rename_i hnm
          cases hrest
          exact ⟨.t_getField htE hlk hnm, sepTy_of_lookupField hsepE hlk⟩
        · cases t with
          | meth selfTy fnTy =>
            simp only at hrest
            split at hrest
            · rename_i hvself
              cases hrest
              have hm_sep := sepTy_of_lookupField hsepE hlk
              simp [SepTy] at hm_sep
              exact ⟨.t_getField_meth htE hlk (strictValidSelfCheck_sepSub hwfK hsepE hm_sep.1.1 hvself),
                hm_sep.1.2⟩
            · cases hrest
          | _ => cases hrest
    | openRec s =>
      cases hlk : lookupColKey s.entries (.lit k) with
      | none => simp [hlk] at hrest
      | some t =>
        simp only [hlk] at hrest
        split at hrest
        · rename_i hnm
          cases hrest
          have hkf : SepKeyFields ΓK ΓR s.entries = true := by
            cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepE; exact hsepE.1.1.2
          exact ⟨.t_getField_open hsepE htE hlk hnm, sepTy_of_lookupColKey hkf hlk⟩
        · cases hrest
    | _ => cases hrest
  | tvars, ΓK, ΓR, _, .getFieldDirect e k, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
    generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
    have hfE := hasType_freeFrom htE hfΓ
    cases eTy with
    | record fts =>
      cases hlk : lookupField fts k with
      | none => simp [hlk] at hrest
      | some t =>
        simp only [hlk] at hrest
        split at hrest
        · rename_i hnm
          cases hrest
          exact ⟨.t_getFieldDirect htE hlk hnm, sepTy_of_lookupField hsepE hlk⟩
        · cases hrest
    | openRec s =>
      cases hlk : lookupColKey s.entries (.lit k) with
      | none => simp [hlk] at hrest
      | some t =>
        simp only [hlk] at hrest
        split at hrest
        · rename_i hnm
          cases hrest
          have hkf : SepKeyFields ΓK ΓR s.entries = true := by
            cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepE; exact hsepE.1.1.2
          have hffk : freeFromKeyFields tvars ΓK.length ΓR.length s.entries = true := by
            cases s; simp [freeFrom, freeFromSchema] at hfE; exact hfE.1
          exact ⟨t_getFieldDirect_open hsepE (freeFrom_of_lookupColKey hffk hlk) htE hlk hnm,
            sepTy_of_lookupColKey hkf hlk⟩
        · cases hrest
    | _ => cases hrest
  | _, ΓK, ΓR, _, .rowLit _ fs, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist
      obtain ⟨fts, hfs, hrest⟩ := bind_ok_inv h
      obtain ⟨htFs, hsepFts⟩ := synthFieldList_sound hwfΔ hwfK hsepΓ hfΓ hfs
      split at hrest
      · rename_i hnm
        cases hrest
        have hdistFts : distinctStrings (fts.map Prod.fst) = true := by rwa [synthFieldList_fst hfs]
        have hpw : pairwiseKeyApart ΓK ((fts.map (fun (k, t) => (ColKey.lit k, t))).map Prod.fst) = true := by
          have heq : (fts.map (fun (k, t) => (ColKey.lit k, t))).map Prod.fst = (fts.map Prod.fst).map ColKey.lit := by
            simp only [List.map_map]
            exact List.map_congr_left (fun ⟨_, _⟩ _ => rfl)
          rw [heq]
          exact distinctStrings_to_pairwiseLit ΓK hdistFts
        have hnmK : ∀ {l : List (PString × Ty)}, noSurfaceMethFields l = true →
            noSurfaceMethKeyFields (l.map (fun (k, t) => (.lit k, t))) = true := by
          intro l hl
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [noSurfaceMethFields] at hl; simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
        have hkfK : ∀ {l : List (PString × Ty)}, SepTyFields ΓK ΓR l = true →
            SepKeyFields ΓK ΓR (l.map (fun (k, t) => (.lit k, t))) = true := by
          intro l hl
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [SepTyFields] at hl; simp [SepKeyFields, hl.1, ih hl.2]
        exact ⟨.t_rowLit hdist hnm htFs, by
          simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
          exact ⟨⟨⟨⟨hpw, hnmK hnm⟩, hkfK hsepFts⟩, trivial⟩, trivial⟩⟩
      · cases hrest
    · cases h
  | _, _, _, _, .rowLit1 col val, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨colTy, hcol, hrest⟩ := bind_ok_inv h
    obtain ⟨valTy, hval, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    obtain ⟨htVal, hsepVal⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hval
    split at hrest2
    · rename_i hnm
      cases colTy with
      | singStr k =>
        cases hrest2
        exact ⟨.t_rowLit1_static hnm htCol htVal,
          by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnm, hsepVal]⟩
      | _ =>
        simp only at hrest2
        split at hrest2
        · rename_i hsc
          cases hrest2
          exact ⟨.t_rowLit1_slush hnm (hasType_subCheck hwfK hsepCol rfl rfl htCol hsc) htVal,
            by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnm, hsepVal]⟩
        · cases hrest2
    · cases hrest2
  | tvars, ΓK, ΓR, Γ, .rowGet row col, T, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow0, hsepRow0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htRow, hsepRow⟩ := hasType_unfoldRefineHead hsepRow0 hfΓ htRow0
    generalize unfoldRefineHead rowTy0 = rowTy at htRow hsepRow hrest2
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases rowTy with
    | row s =>
      simp only at hrest2
      have hkf : SepKeyFields ΓK ΓR s.entries = true := by
        cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepRow; exact hsepRow.1.1.2
      have hslush_case :
          (if strictSubCheck subCheckFuel colTy .str then
            match s.tail with | .slush u => Except.ok (schemaSlushRetTy s u) | _ => Except.error "row-get dynamic lookup requires slush row"
           else Except.error "row-get column must be string") = Except.ok T →
          HasType Δ D [] tvars ΓK ΓR Γ (.rowGet row col) T ∧ SepTy ΓK ΓR T = true := by
        intro hsrest
        split at hsrest
        · rename_i hsc
          have hfRow : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htRow hfΓ
          cases htl : s.tail with
          | slush u =>
            rw [htl] at hsrest
            cases hsrest
            obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepRow hfRow
            have heq_ret : schemaAllColsTy s = schemaSlushRetTy s u := by simp [schemaAllColsTy, htl]
            rw [heq_ret] at hu_sep hu_nm hu_ff
            have hact_wo : schemaAllColsTy (s.withOrdered false) = schemaAllColsTy s := by cases s; rfl
            have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK (sepSchema_withOrdered hsepRow) hu_sep hu_nm
              (by rw [hact_wo, heq_ret]; exact .sep_refl hu_sep)).1
            have hsepTarget : SepSchema ΓK ΓR (.mk [] (.slush (schemaSlushRetTy s u)) false) = true := by
              simp only [SepSchema, SepRowTail, Bool.and_eq_true]
              exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hu_sep, hu_nm⟩, rfl⟩
            have hfreeTarget : freeFrom tvars ΓK.length ΓR.length (.row (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
              simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
            have htRow' := HasType.t_subsumption htRow hfreeTarget (.sep_row hsepRow hsepTarget hsub_s)
            exact ⟨.t_rowGet_slush htRow' (hasType_subCheck hwfK hsepCol rfl rfl htCol hsc), hu_sep⟩
          | closed => rw [htl] at hsrest; cases hsrest
          | rvar _ => rw [htl] at hsrest; cases hsrest
        · cases hsrest
      have hapart_case :
          (match slushApartTy ΓK ΓR colTy s with
            | some u => Except.ok u
            | none =>
              if strictSubCheck subCheckFuel colTy .str then
                match s.tail with | .slush u => Except.ok (schemaSlushRetTy s u) | _ => Except.error "row-get dynamic lookup requires slush row"
              else Except.error "row-get column must be string") = Except.ok T →
          HasType Δ D [] tvars ΓK ΓR Γ (.rowGet row col) T ∧ SepTy ΓK ΓR T = true := by
        intro hr
        cases hapt : slushApartTy ΓK ΓR colTy s with
        | none => simp only [hapt] at hr; exact hslush_case hr
        | some u =>
          simp only [hapt] at hr
          cases hr
          obtain ⟨k, hcT, htl, hapk⟩ := slushApartTy_some hapt
          subst hcT
          rcases s with ⟨es, tl, ord⟩
          simp only [Schema.tail] at htl
          subst htl
          have hsepU : SepTy ΓK ΓR T = true := by
            simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hsepRow; exact hsepRow.1.2.1
          exact ⟨.t_rowGet_slush_apart hapk htRow htCol, hsepU⟩
      cases colTy with
      | singStr k =>
        cases hlk : lookupColKey s.entries k with
        | some t =>
          simp [hlk] at hrest2; cases hrest2
          exact ⟨.t_rowGet_static hsepRow hlk htRow htCol, sepTy_of_lookupColKey hkf hlk⟩
        | none =>
          simp only [hlk] at hrest2
          exact hapart_case hrest2
      | _ => exact hapart_case hrest2
    | _ => cases hrest2
  | _, _, _, _, .rowHas row col, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow0, hsepRow0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htRow, _⟩ := hasType_unfoldRefineHead hsepRow0 hfΓ htRow0
    generalize unfoldRefineHead rowTy0 = rowTy at htRow hrest2
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases rowTy with
    | row s =>
      simp only at hrest2
      split at hrest2
      · rename_i hsc
        cases hrest2
        exact ⟨.t_rowHas htRow (hasType_subCheck hwfK hsepCol rfl rfl htCol hsc), rfl⟩
      · cases hrest2
    | _ => cases hrest2
  | _, _, _, _, .rowColCount row, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨htRow0, hsepRow0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htRow, _⟩ := hasType_unfoldRefineHead hsepRow0 hfΓ htRow0
    generalize unfoldRefineHead rowTy0 = rowTy at htRow hrest
    cases rowTy with
    | row s => cases hrest; exact ⟨.t_rowColCount htRow, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .rowColNameN row idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow0, hsepRow0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htRow, _⟩ := hasType_unfoldRefineHead hsepRow0 hfΓ htRow0
    generalize unfoldRefineHead rowTy0 = rowTy at htRow hrest2
    obtain ⟨htIdx, hsepIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hidx
    cases rowTy with
    | row s =>
      simp only at hrest2
      split at hrest2
      · rename_i hsc
        cases hrest2
        exact ⟨.t_rowColNameN htRow (hasType_subCheck hwfK hsepIdx rfl rfl htIdx hsc), rfl⟩
      · cases hrest2
    | _ => cases hrest2
  | _, ΓK, ΓR, _, .tableLit _ cols hintTys rows, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hc0
      simp only [Bool.and_eq_true, beq_iff_eq] at hc0
      rcases hc0 with ⟨⟨⟨⟨hdist, hlen⟩, hwfH⟩, _⟩, hnmH⟩
      obtain ⟨_, hrows, hret⟩ := bind_ok_inv h
      cases hret
      have hsepH := wfTyList_to_sepTyList hwfH
      have hfH := wfTyList_to_freeFrom hwfH
      have htRows := checkTableRows_sound hwfΔ hwfK hsepΓ hfΓ hsepH hfH hrows
      have hfst : ∀ {cs : List PString} {ts : List Ty}, cs.length = ts.length →
          ((cs.zip ts).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cs.map ColKey.lit := by
        intro cs ts hlen'
        induction cs generalizing ts with
        | nil => rfl
        | cons c cs' ih =>
          cases ts with
          | nil => cases hlen'
          | cons t ts' => simp [ih (Nat.succ.inj hlen')]
      have hnmZ : ∀ {cs : List PString} {ts : List Ty}, noSurfaceMethList ts = true →
          noSurfaceMethKeyFields ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
        intro cs ts hn
        induction cs generalizing ts with
        | nil => rfl
        | cons _ _ ih =>
          cases ts with
          | nil => rfl
          | cons _ _ => simp [noSurfaceMethList] at hn; simp [noSurfaceMethKeyFields, hn.1, ih hn.2]
      have hkfZ : ∀ {cs : List PString} {ts : List Ty}, SepTyList ΓK ΓR ts = true →
          SepKeyFields ΓK ΓR ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
        intro cs ts hs
        induction cs generalizing ts with
        | nil => rfl
        | cons _ _ ih =>
          cases ts with
          | nil => rfl
          | cons _ _ => simp [SepTyList] at hs; simp [SepKeyFields, hs.1, ih hs.2]
      have hpw : pairwiseKeyApart ΓK (((cols.zip hintTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
        rw [hfst hlen]
        exact distinctStrings_to_pairwiseLit ΓK hdist
      exact ⟨.t_tableLit hdist hlen hsepH hfH hnmH htRows, by
        simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
        exact ⟨⟨⟨⟨hpw, hnmZ hnmH⟩, hkfZ hsepH⟩, trivial⟩, trivial⟩⟩
    · cases h
  | _, _, _, _, .tableEmpty1 col valTy, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfV0
      simp only [Bool.and_eq_true] at hwfV0
      rcases hwfV0 with ⟨⟨hwfV, _⟩, hnmV⟩
      obtain ⟨colTy, hcol, hrest⟩ := bind_ok_inv h
      obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
      have hsepV := wfTy_to_sepTy hwfV
      have hfV := wfTy_to_freeFrom hwfV
      cases colTy with
      | singStr k =>
        cases hrest
        exact ⟨.t_tableEmpty1_static hsepV hfV hnmV htCol,
          by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnmV, hsepV]⟩
      | _ =>
        simp only at hrest
        split at hrest
        · rename_i hsc
          cases hrest
          exact ⟨.t_tableEmpty1_slush hsepV hfV hnmV (hasType_subCheck hwfK hsepCol rfl rfl htCol hsc),
            by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hnmV, hsepV]⟩
        · cases hrest
    · cases h
  | _, _, _, _, .tableEmptyFromRow row, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy0, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨htRow0, hsepRow0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htRow, hsepRow⟩ := hasType_unfoldRefineHead hsepRow0 hfΓ htRow0
    generalize unfoldRefineHead rowTy0 = rowTy at htRow hsepRow hrest
    cases rowTy with
    | row s => cases hrest; exact ⟨.t_tableEmptyFromRow htRow, sepSchema_withOrdered hsepRow⟩
    | _ => cases hrest
  | _, _, _, _, .tableLen tbl, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, _⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hrest
    cases tblTy with
    | table _ => cases hrest; exact ⟨.t_tableLen htTbl, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .tableColCount tbl, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, _⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hrest
    cases tblTy with
    | table _ => cases hrest; exact ⟨.t_tableColCount htTbl, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .tableColNameN tbl idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, _⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hrest2
    obtain ⟨htIdx, hsepIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hidx
    cases tblTy with
    | table _ =>
      simp only at hrest2
      split at hrest2
      · rename_i hsc
        cases hrest2
        exact ⟨.t_tableColNameN htTbl (hasType_subCheck hwfK hsepIdx rfl rfl htIdx hsc), rfl⟩
      · cases hrest2
    | _ => cases hrest2
  | _, _, _, _, .tableRowN tbl idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest2
    obtain ⟨htIdx, hsepIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hidx
    cases tblTy with
    | table s =>
      simp only at hrest2
      split at hrest2
      · rename_i hsc
        cases hrest2
        exact ⟨.t_tableRowN htTbl (hasType_subCheck hwfK hsepIdx rfl rfl htIdx hsc),
          sepSchema_withOrdered hsepTbl⟩
      · cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, Γ, .tableCell tbl rowIdx col, T, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowIdxTy, hridx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨colTy, hcol, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest3
    obtain ⟨htRIdx, hsepRIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hridx
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases tblTy with
    | table s =>
      simp only at hrest3
      split at hrest3
      · rename_i hscR
        have htRIdx' := hasType_subCheck hwfK hsepRIdx rfl rfl htRIdx hscR
        have hkf : SepKeyFields ΓK ΓR s.entries = true := by
          cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.1.2
        have hslush_case :
            (if strictSubCheck subCheckFuel colTy .str then
              match s.tail with | .slush u => Except.ok (schemaSlushRetTy s u) | _ => Except.error "table-cell dynamic lookup requires slush table"
             else Except.error "table-cell column must be string") = Except.ok T →
            HasType Δ D [] tvars ΓK ΓR Γ (.tableCell tbl rowIdx col) T ∧ SepTy ΓK ΓR T = true := by
          intro hsrest
          split at hsrest
          · rename_i hscC
            have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
            cases htl : s.tail with
            | slush u =>
              rw [htl] at hsrest; cases hsrest
              obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepTbl hfTbl
              have heq_ret : schemaAllColsTy s = schemaSlushRetTy s u := by simp [schemaAllColsTy, htl]
              rw [heq_ret] at hu_sep hu_nm hu_ff
              have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm
                (by rw [heq_ret]; exact .sep_refl hu_sep)).1
              have hfreeTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
                simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
              have htTbl' := HasType.t_subsumption htTbl hfreeTarget (.sep_table hsub_s)
              exact ⟨.t_tableCell_slush htTbl' htRIdx' (hasType_subCheck hwfK hsepCol rfl rfl htCol hscC), hu_sep⟩
            | closed => rw [htl] at hsrest; cases hsrest
            | rvar _ => rw [htl] at hsrest; cases hsrest
          · cases hsrest
        have hapart_case :
            (match slushApartTy ΓK ΓR colTy s with
              | some u => Except.ok u
              | none =>
                if strictSubCheck subCheckFuel colTy .str then
                  match s.tail with | .slush u => Except.ok (schemaSlushRetTy s u) | _ => Except.error "table-cell dynamic lookup requires slush table"
                else Except.error "table-cell column must be string") = Except.ok T →
            HasType Δ D [] tvars ΓK ΓR Γ (.tableCell tbl rowIdx col) T ∧ SepTy ΓK ΓR T = true := by
          intro hr
          cases hapt : slushApartTy ΓK ΓR colTy s with
          | none => simp only [hapt] at hr; exact hslush_case hr
          | some u =>
            simp only [hapt] at hr
            cases hr
            obtain ⟨k, hcT, htl, hapk⟩ := slushApartTy_some hapt
            subst hcT
            rcases s with ⟨es, tl, ord⟩
            simp only [Schema.tail] at htl
            subst htl
            have hsepU : SepTy ΓK ΓR T = true := by
              simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.2.1
            exact ⟨.t_tableCell_slush_apart hapk htTbl htRIdx' htCol, hsepU⟩
        cases colTy with
        | singStr k =>
          cases hlk : lookupColKey s.entries k with
          | some t =>
            simp [hlk] at hrest3; cases hrest3
            exact ⟨.t_tableCell_static hsepTbl hlk htTbl htRIdx' htCol, sepTy_of_lookupColKey hkf hlk⟩
          | none => simp only [hlk] at hrest3; exact hapart_case hrest3
        | _ => exact hapart_case hrest3
      · cases hrest3
    | _ => cases hrest3
  | tvars, ΓK, ΓR, Γ, .tableCellIndex tbl rowIdx colIdx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowIdxTy, hridx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨colIdxTy, hcidx, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest3
    obtain ⟨htRIdx, hsepRIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hridx
    obtain ⟨htCIdx, hsepCIdx⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcidx
    cases tblTy with
    | table s =>
      simp only at hrest3
      split at hrest3
      · rename_i hscs
        simp only [Bool.and_eq_true] at hscs
        cases hrest3
        have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
        obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepTbl hfTbl
        have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm (.sep_refl hu_sep)).1
        have hfreeTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush (schemaAllColsTy s)) false)) = true := by
          simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
        have htTbl' := HasType.t_subsumption htTbl hfreeTarget (.sep_table hsub_s)
        exact ⟨.t_tableCellIndex htTbl'
          (hasType_subCheck hwfK hsepRIdx rfl rfl htRIdx hscs.1)
          (hasType_subCheck hwfK hsepCIdx rfl rfl htCIdx hscs.2), hu_sep⟩
      · cases hrest3
    | _ => cases hrest3
  | tvars, ΓK, ΓR, Γ, .tableRow tbl args, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest
    cases tblTy with
    | table s =>
      rcases s with ⟨es, tl, ord⟩
      cases tl <;> cases ord <;> simp only at hrest <;> try cases hrest
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv hrest
      cases hret
      have hkf : SepKeyFields ΓK ΓR es = true := by
        simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.1.2
      have hff : freeFromKeyFields tvars ΓK.length ΓR.length es = true := by
        have hfT := hasType_freeFrom htTbl hfΓ
        simp [freeFrom, freeFromSchema] at hfT; exact hfT.1
      have htArgs := checkArgList_sound hwfΔ hwfK hsepΓ hfΓ
        (sepKeyFields_to_sepTyList hkf) (freeFromKeyFields_to_list hff) hargs
      exact ⟨.t_tableRow htTbl htArgs, sepSchema_withOrdered hsepTbl⟩
    | _ => cases hrest
  | _, _, _, _, .tableEmpty tbl, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest
    cases tblTy with
    | table s => cases hrest; exact ⟨.t_tableEmpty htTbl, hsepTbl⟩
    | _ => cases hrest
  | tvars, ΓK, ΓR, Γ, .tableAddRow tbl row, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowTy, hrow, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest2
    obtain ⟨htRow, hsepRow⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    cases tblTy with
    | table s =>
      simp only at hrest2
      split at hrest2
      · rename_i hsc
        cases hrest2
        have hfRowT : freeFrom tvars ΓK.length ΓR.length (.row (s.withOrdered false)) = true := by
          have hfT := hasType_freeFrom htTbl hfΓ
          cases s; exact hfT
        exact ⟨.t_tableAddRow htTbl
          (hasType_subCheck hwfK hsepRow (sepSchema_withOrdered hsepTbl) hfRowT htRow hsc),
          hsepTbl⟩
      · cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, Γ, .tableStack t1 t2, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨ty1_0, ht1, hrest⟩ := bind_ok_inv h
    obtain ⟨ty2_0, ht2, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨h1_0, hsep1_0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht1
    obtain ⟨h2_0, hsep2_0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht2
    obtain ⟨h1, hsep1⟩ := hasType_unfoldRefineHead hsep1_0 hfΓ h1_0
    obtain ⟨h2, hsep2⟩ := hasType_unfoldRefineHead hsep2_0 hfΓ h2_0
    generalize unfoldRefineHead ty1_0 = ty1 at h1 hsep1 hrest2
    generalize unfoldRefineHead ty2_0 = ty2 at h2 hsep2 hrest2
    cases ty1 with
    | table s1 =>
      cases ty2 with
      | table s2 =>
        simp only at hrest2
        have hf1 := hasType_freeFrom h1 hfΓ
        have hf2 := hasType_freeFrom h2 hfΓ
        split at hrest2
        · rename_i hsc
          cases hrest2
          exact ⟨.t_tableStack h1 (hasType_subCheck hwfK hsep2 hsep1 hf1 h2 hsc), hsep1⟩
        · split at hrest2
          · rename_i _ hscU
            cases hrest2
            have hsep1U : SepTy ΓK ΓR (.table (s1.withOrdered false)) = true := sepSchema_withOrdered hsep1
            have hsep2U : SepTy ΓK ΓR (.table (s2.withOrdered false)) = true := sepSchema_withOrdered hsep2
            have hf1U : freeFrom tvars ΓK.length ΓR.length (.table (s1.withOrdered false)) = true := by cases s1; exact hf1
            have hf2U : freeFrom tvars ΓK.length ΓR.length (.table (s2.withOrdered false)) = true := by cases s2; exact hf2
            have h1' := HasType.t_subsumption h1 hf1U (.sep_table (sepSchemaSub_withOrdered_false hwfK hsep1))
            have h2a := HasType.t_subsumption h2 hf2U (.sep_table (sepSchemaSub_withOrdered_false hwfK hsep2))
            have h2' := hasType_subCheck hwfK hsep2U hsep1U hf1U h2a hscU
            exact ⟨.t_tableStack h1' h2', hsep1U⟩
          · cases hrest2
      | _ => cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, Γ, .tableHConcat t1 t2, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨ty1_0, ht1, hrest⟩ := bind_ok_inv h
    obtain ⟨ty2_0, ht2, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨h1_0, hsep1_0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht1
    obtain ⟨h2_0, hsep2_0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht2
    obtain ⟨h1, hsep1⟩ := hasType_unfoldRefineHead hsep1_0 hfΓ h1_0
    obtain ⟨h2, hsep2⟩ := hasType_unfoldRefineHead hsep2_0 hfΓ h2_0
    generalize unfoldRefineHead ty1_0 = ty1 at h1 hsep1 hrest2
    generalize unfoldRefineHead ty2_0 = ty2 at h2 hsep2 hrest2
    cases ty1 with
    | table s1 =>
      cases ty2 with
      | table s2 =>
        have hf1 : freeFromSchema tvars ΓK.length ΓR.length s1 = true := hasType_freeFrom h1 hfΓ
        have hf2 : freeFromSchema tvars ΓK.length ΓR.length s2 = true := hasType_freeFrom h2 hfΓ
        have hslush_both :
            let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy s2]
            HasType Δ D [] tvars ΓK ΓR Γ (.tableHConcat t1 t2) (.table (.mk s1.entries (.slush slushTy) false)) ∧
            SepTy ΓK ΓR (.table (.mk s1.entries (.slush slushTy) false)) = true := by
          let slushTy := joinTyList [schemaTailColsTy s1, schemaAllColsTy s2]
          obtain ⟨hs1_c, hnm1_c, hf1_c⟩ := schemaTailColsTy_props hsep1 hf1
          obtain ⟨hs2_c, hnm2_c, hf2_c⟩ := schemaAllColsTy_props hsep2 hf2
          have hsl_list : SepTyList ΓK ΓR [schemaTailColsTy s1, schemaAllColsTy s2] = true := by
            simp [SepTyList, hs1_c, hs2_c]
          have hu_sep : SepTy ΓK ΓR slushTy = true := sepTy_joinTyList hsl_list
          have hu_nm : noSurfaceMeth slushTy = true :=
            noSurfaceMeth_joinTyList (by simp [noSurfaceMethList, hnm1_c, hnm2_c])
          have hu_ff : freeFrom tvars ΓK.length ΓR.length slushTy = true :=
            freeFrom_joinTyList (by simp [freeFromList, hf1_c, hf2_c])
          have hsub1 := sepSchemaSub_keep_of_schemaTailColsTy hwfK hsep1 hu_sep hu_nm
            (mem_sepSub_joinTyList hwfK hsl_list List.mem_cons_self)
          have hsub2 := (sepSchemaSub_of_schemaAllColsTy hwfK hsep2 hu_sep hu_nm
            (mem_sepSub_joinTyList hwfK hsl_list (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hf1_es : freeFromKeyFields tvars ΓK.length ΓR.length s1.entries = true := by
            cases s1; simp [freeFromSchema] at hf1; exact hf1.1
          have hfTarget1 : freeFrom tvars ΓK.length ΓR.length (.table (.mk s1.entries (.slush slushTy) false)) = true := by
            simp [freeFrom, freeFromSchema, freeFromRowTail, hf1_es, hu_ff]
          have hfTarget2 : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush slushTy) false)) = true := by
            simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
          have hsepTarget1 : SepSchema ΓK ΓR (.mk s1.entries (.slush slushTy) false) = true := by
            cases s1
            simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hsep1 ⊢
            exact ⟨⟨⟨⟨hsep1.1.1.1.1, hsep1.1.1.1.2⟩, hsep1.1.1.2⟩, hu_sep, hu_nm⟩, rfl⟩
          exact ⟨.t_tableHConcat_slush hsepTarget1
            (.t_subsumption h1 hfTarget1 (.sep_table hsub1))
            (.t_subsumption h2 hfTarget2 (.sep_table hsub2)), hsepTarget1⟩
        cases s2 with
        | mk es2 tl2 ord2 =>
          cases tl2 with
          | closed =>
            simp only at hrest2
            split at hrest2
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              cases hrest2
              exact ⟨.t_tableHConcat_static hsep1 hsep2 hc.2 h1 h2,
                sepSchema_hconcat_static hsep1 hsep2 hc.1 hc.2⟩
            · split at hrest2
              · cases hrest2; exact hslush_both
              · cases hrest2
          | slush _ =>
            simp only at hrest2
            split at hrest2
            · cases hrest2; exact hslush_both
            · cases hrest2
          | rvar _ =>
            simp only at hrest2
            split at hrest2
            · cases hrest2; exact hslush_both
            · cases hrest2
      | _ => cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, Γ, .tableReplaceCol tbl col valsTbl, T, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨valsTy0, hvals, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest3
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    obtain ⟨htVals0, hsepVals0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hvals
    obtain ⟨htVals, hsepVals⟩ := hasType_unfoldRefineHead hsepVals0 hfΓ htVals0
    generalize unfoldRefineHead valsTy0 = valsTy at htVals hsepVals hrest3
    cases tblTy with
    | table s =>
      cases valsTy with
      | table sv =>
        have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
        have hfVals : freeFromSchema tvars ΓK.length ΓR.length sv = true := hasType_freeFrom htVals hfΓ
        have hslush_mk : ∀ (u : Ty) (sv0 : Schema),
            s.tail = .slush u →
            sv0.entries = sv.entries → sv0.tail = sv.tail →
            strictSubCheck subCheckFuel colTy .str = true →
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv0]
            HasType Δ D [] tvars ΓK ΓR Γ (.tableReplaceCol tbl col valsTbl) (.table (.mk [] (.slush slushTy) false)) ∧
            SepTy ΓK ΓR (.table (.mk [] (.slush slushTy) false)) = true := by
          intro u sv0 htl he_eq htl_eq hscC
          let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv0]
          have hact_eq : schemaAllColsTy sv0 = schemaAllColsTy sv := by
            simp [schemaAllColsTy, schemaSlushRetTy, he_eq, htl_eq]
          have hu_sep0 : SepTy ΓK ΓR u = true := by
            cases s; simp [Schema.tail] at htl; subst htl
            simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.2.1
          have hu_nm0 : noSurfaceMeth u = true := by
            cases s; simp [Schema.tail] at htl; subst htl
            simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.2.2
          have hu_ff0 : freeFrom tvars ΓK.length ΓR.length u = true := by
            cases s; simp [Schema.tail] at htl; subst htl
            simp [freeFromSchema, freeFromRowTail] at hfTbl; exact hfTbl.2
          obtain ⟨hs_c, hnm_s, hf_s⟩ := schemaAllColsTy_props hsepTbl hfTbl
          obtain ⟨hv_c, hnm_v, hf_v⟩ := schemaAllColsTy_props hsepVals hfVals
          rw [← hact_eq] at hv_c hnm_v hf_v
          have hsl_list : SepTyList ΓK ΓR [u, schemaAllColsTy s, schemaAllColsTy sv0] = true := by
            simp [SepTyList, hu_sep0, hs_c, hv_c]
          have hu_sep : SepTy ΓK ΓR slushTy = true := sepTy_joinTyList hsl_list
          have hu_nm : noSurfaceMeth slushTy = true :=
            noSurfaceMeth_joinTyList (by simp [noSurfaceMethList, hu_nm0, hnm_s, hnm_v])
          have hu_ff : freeFrom tvars ΓK.length ΓR.length slushTy = true :=
            freeFrom_joinTyList (by simp [freeFromList, hu_ff0, hf_s, hf_v])
          have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm
            (mem_sepSub_joinTyList hwfK hsl_list (List.mem_cons_of_mem _ List.mem_cons_self))).1
          have hmem_v : SepSub ΓK ΓR (schemaAllColsTy sv) slushTy := by
            rw [← hact_eq]
            exact mem_sepSub_joinTyList hwfK hsl_list
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          have hsub_v := (sepSchemaSub_of_schemaAllColsTy hwfK hsepVals hu_sep hu_nm hmem_v).1
          have hfTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush slushTy) false)) = true := by
            simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
          exact ⟨.t_tableReplaceCol_slush hu_sep hu_nm
            (.t_subsumption htTbl hfTarget (.sep_table hsub_s))
            (hasType_subCheck hwfK hsepCol rfl rfl htCol hscC)
            (.t_subsumption htVals hfTarget (.sep_table hsub_v)),
            by
              simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
              exact ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hu_sep, hu_nm⟩, rfl⟩⟩
        have hdyn :
            (if strictSubCheck subCheckFuel colTy .str then
              match s.tail with
              | .slush u => Except.ok (.table (.mk [] (.slush (joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv])) false))
              | _ => Except.error "table-replace-col dynamic requires slush table"
             else Except.error "table-replace-col invalid column or vals table") = Except.ok T →
            HasType Δ D [] tvars ΓK ΓR Γ (.tableReplaceCol tbl col valsTbl) T ∧ SepTy ΓK ΓR T = true := by
          intro hd
          split at hd
          · rename_i hscC
            cases htl : s.tail with
            | slush u => rw [htl] at hd; cases hd; exact hslush_mk u sv htl rfl rfl hscC
            | closed => rw [htl] at hd; cases hd
            | rvar _ => rw [htl] at hd; cases hd
          · cases hd
        cases colTy with
        | singStr k =>
          cases sv with
          | mk esv tlv ordv =>
            cases esv with
            | nil => exact hdyn hrest3
            | cons pv restv =>
              rcases pv with ⟨kv, vTy⟩
              cases restv with
              | cons _ _ => exact hdyn hrest3
              | nil =>
                cases tlv with
                | slush _ => exact hdyn hrest3
                | rvar _ => exact hdyn hrest3
                | closed =>
                  simp only at hrest3
                  split at hrest3
                  · rename_i his
                    cases hrest3
                    have hv_nm : noSurfaceMeth vTy = true := by
                      simp only [SepTy, SepSchema, noSurfaceMethKeyFields, Bool.and_eq_true] at hsepVals
                      exact hsepVals.1.1.1.2.1
                    have hv_sep : SepTy ΓK ΓR vTy = true := by
                      simp only [SepTy, SepSchema, SepKeyFields, Bool.and_eq_true] at hsepVals
                      exact hsepVals.1.1.2.1
                    exact ⟨.t_tableReplaceCol_static hsepTbl his hv_nm htTbl htCol htVals,
                      sepSchema_replaceCol hsepTbl hv_sep hv_nm⟩
                  · cases htl : s.tail with
                    | slush u =>
                      rw [htl] at hrest3; cases hrest3
                      exact hslush_mk u (.mk [(kv, vTy)] .closed false) htl rfl rfl (subCheck_singStr_str k)
                    | closed => rw [htl] at hrest3; cases hrest3
                    | rvar _ => rw [htl] at hrest3; cases hrest3
        | _ => exact hdyn hrest3
      | _ => cases hrest3
    | _ => cases hrest3
  | tvars, ΓK, ΓR, Γ, .tableDrop tbl col, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest2
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases tblTy with
    | table s =>
      have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
      have hslush_drop : ∀ (u : Ty), s.tail = .slush u → strictSubCheck subCheckFuel colTy .str = true →
          HasType Δ D [] tvars ΓK ΓR Γ (.tableDrop tbl col) (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) ∧
          SepTy ΓK ΓR (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
        intro u htl hscC
        obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepTbl hfTbl
        have heq_ret : schemaAllColsTy s = schemaSlushRetTy s u := by simp [schemaAllColsTy, htl]
        rw [heq_ret] at hu_sep hu_nm hu_ff
        have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm
          (by rw [heq_ret]; exact .sep_refl hu_sep)).1
        have hfTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
          simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
        exact ⟨.t_tableDrop_slush hu_sep hu_nm
          (.t_subsumption htTbl hfTarget (.sep_table hsub_s))
          (hasType_subCheck hwfK hsepCol rfl rfl htCol hscC),
          by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hu_sep, hu_nm]⟩
      cases colTy with
      | singStr k =>
        simp only at hrest2
        split at hrest2
        · rename_i his
          cases hrest2
          exact ⟨.t_tableDrop_static hsepTbl his htTbl htCol, sepSchema_dropCol hsepTbl⟩
        · cases htl : s.tail with
          | slush u =>
            rw [htl] at hrest2; cases hrest2
            exact hslush_drop u htl (subCheck_singStr_str k)
          | closed => rw [htl] at hrest2; cases hrest2
          | rvar _ => rw [htl] at hrest2; cases hrest2
      | _ =>
        simp only at hrest2
        split at hrest2
        · rename_i hscC
          cases htl : s.tail with
          | slush u => rw [htl] at hrest2; cases hrest2; exact hslush_drop u htl hscC
          | closed => rw [htl] at hrest2; cases hrest2
          | rvar _ => rw [htl] at hrest2; cases hrest2
        · cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, Γ, .tableRename tbl oldCol newCol, T, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨oldTy, hold, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨newTy, hnew, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
    generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest3
    obtain ⟨htOld, hsepOld⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hold
    obtain ⟨htNew, hsepNew⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hnew
    cases tblTy with
    | table s =>
      have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
      have hslush_ren : ∀ (u : Ty), s.tail = .slush u →
          strictSubCheck subCheckFuel oldTy .str = true →
          strictSubCheck subCheckFuel newTy .str = true →
          HasType Δ D [] tvars ΓK ΓR Γ (.tableRename tbl oldCol newCol) (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) ∧
          SepTy ΓK ΓR (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
        intro u htl hscO hscN
        obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepTbl hfTbl
        have heq_ret : schemaAllColsTy s = schemaSlushRetTy s u := by simp [schemaAllColsTy, htl]
        rw [heq_ret] at hu_sep hu_nm hu_ff
        have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm
          (by rw [heq_ret]; exact .sep_refl hu_sep)).1
        have hfTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
          simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
        exact ⟨.t_tableRename_slush hu_sep hu_nm
          (.t_subsumption htTbl hfTarget (.sep_table hsub_s))
          (hasType_subCheck hwfK hsepOld rfl rfl htOld hscO)
          (hasType_subCheck hwfK hsepNew rfl rfl htNew hscN),
          by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hu_sep, hu_nm]⟩
      have hdyn :
          (if strictSubCheck subCheckFuel oldTy .str && strictSubCheck subCheckFuel newTy .str then
            match s.tail with
            | .slush u => Except.ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
            | _ => Except.error "table-rename dynamic requires slush table"
           else Except.error "table-rename columns must be string") = Except.ok T →
          HasType Δ D [] tvars ΓK ΓR Γ (.tableRename tbl oldCol newCol) T ∧ SepTy ΓK ΓR T = true := by
        intro hd
        split at hd
        · rename_i hscs
          simp only [Bool.and_eq_true] at hscs
          cases htl : s.tail with
          | slush u => rw [htl] at hd; cases hd; exact hslush_ren u htl hscs.1 hscs.2
          | closed => rw [htl] at hd; cases hd
          | rvar _ => rw [htl] at hd; cases hd
        · cases hd
      cases oldTy with
      | singStr kOld =>
        cases newTy with
        | singStr kNew =>
          simp only at hrest3
          split at hrest3
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            cases hrest3
            exact ⟨.t_tableRename_static hsepTbl hc.1 hc.2 htTbl htOld htNew,
              sepSchema_renameCol hwfK hsepTbl hc.2⟩
          · cases htl : s.tail with
            | slush u =>
              rw [htl] at hrest3; cases hrest3
              exact hslush_ren u htl (subCheck_singStr_str kOld) (subCheck_singStr_str kNew)
            | closed => rw [htl] at hrest3; cases hrest3
            | rvar _ => rw [htl] at hrest3; cases hrest3
        | _ => exact hdyn hrest3
      | _ => exact hdyn hrest3
    | _ => cases hrest3
  | tvars, ΓK, ΓR, Γ, .tableSelect tbl colsExprs, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hneB
      have hne : colsExprs ≠ [] := by cases colsExprs <;> simp at hneB ⊢
      obtain ⟨tblTy0, htbl, hrest⟩ := bind_ok_inv h
      obtain ⟨colTys, hcols, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htTbl0, hsepTbl0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
      obtain ⟨htTbl, hsepTbl⟩ := hasType_unfoldRefineHead hsepTbl0 hfΓ htTbl0
      generalize unfoldRefineHead tblTy0 = tblTy at htTbl hsepTbl hrest2
      obtain ⟨htCols, hsepCols⟩ := synthTupleList_sound hwfΔ hwfK hsepΓ hfΓ hcols
      cases tblTy with
      | table s =>
        have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
        have hslush_sel : ∀ (u : Ty), s.tail = .slush u → allSubStr colTys = true →
            HasType Δ D [] tvars ΓK ΓR Γ (.tableSelect tbl colsExprs) (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) ∧
            SepTy ΓK ΓR (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
          intro u htl hallS
          obtain ⟨hu_sep, hu_nm, hu_ff⟩ := schemaAllColsTy_props hsepTbl hfTbl
          have heq_ret : schemaAllColsTy s = schemaSlushRetTy s u := by simp [schemaAllColsTy, htl]
          rw [heq_ret] at hu_sep hu_nm hu_ff
          have hsub_s := (sepSchemaSub_of_schemaAllColsTy hwfK hsepTbl hu_sep hu_nm
            (by rw [heq_ret]; exact .sep_refl hu_sep)).1
          have hfTarget : freeFrom tvars ΓK.length ΓR.length (.table (.mk [] (.slush (schemaSlushRetTy s u)) false)) = true := by
            simp [freeFrom, freeFromSchema, freeFromKeyFields, freeFromRowTail, hu_ff]
          exact ⟨.t_tableSelect_slush hne hu_sep hu_nm
            (.t_subsumption htTbl hfTarget (.sep_table hsub_s))
            (hasTypeArgs_str_of_allSubStr hwfK htCols hsepCols hallS),
            by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hu_sep, hu_nm]⟩
        simp only at hrest2
        cases hex : extractSingKeys colTys with
        | some ks =>
          simp only [hex] at hrest2
          cases hsel : selectLookupCols s.entries ks with
          | some outEs =>
            simp only [hsel] at hrest2
            split at hrest2
            · rename_i hpw
              cases hrest2
              have hnm_es : noSurfaceMethKeyFields s.entries = true := by
                cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.1.1.2
              have hkf_es : SepKeyFields ΓK ΓR s.entries = true := by
                cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepTbl; exact hsepTbl.1.1.2
              obtain ⟨hfst_out, hnm_out, hkf_out⟩ := sepSchema_selectLookup hnm_es hkf_es hsel
              exact ⟨.t_tableSelect_static hsepTbl hne hpw hsel htTbl (hasTypeSelectCols_of_extract htCols hex),
                by simp [SepTy, SepSchema, SepRowTail, hfst_out, hpw, hnm_out, hkf_out]⟩
            · cases hrest2
          | none =>
            simp only [hsel] at hrest2
            have hall_of_ext : ∀ {ts : List Ty} {ks0 : List ColKey},
                extractSingKeys ts = some ks0 → allSubStr ts = true := by
              intro ts ks0 he
              induction ts generalizing ks0 with
              | nil => rfl
              | cons t rest ih =>
                cases t <;> simp only [extractSingKeys] at he <;> try cases he
                cases hr : extractSingKeys rest with
                | none => rw [hr] at he; cases he
                | some ks1 => simp [allSubStr, subCheck_singStr_str, ih hr]
            cases htl : s.tail with
            | slush u => rw [htl] at hrest2; cases hrest2; exact hslush_sel u htl (hall_of_ext hex)
            | closed => rw [htl] at hrest2; cases hrest2
            | rvar _ => rw [htl] at hrest2; cases hrest2
        | none =>
          simp only [hex] at hrest2
          split at hrest2
          · rename_i hallS
            cases htl : s.tail with
            | slush u => rw [htl] at hrest2; cases hrest2; exact hslush_sel u htl hallS
            | closed => rw [htl] at hrest2; cases hrest2
            | rvar _ => rw [htl] at hrest2; cases hrest2
          · cases hrest2
      | _ => cases hrest2
    · cases h
  | _, _, _, _, .refVal _, _, _, _, _, _, h => by simp [synthExpr] at h
  | _, ΓK, ΓR, _, .allocRef ty init, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfT, _⟩, hnmT⟩
      obtain ⟨initTy, hi, hrest⟩ := bind_ok_inv h
      obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
      split at hrest
      · rename_i hsub
        cases hrest
        have hsepT := wfTy_to_sepTy hwfT
        have hfT := wfTy_to_freeFrom hwfT
        exact ⟨.t_allocRef hsepT hfT hnmT (hasType_subCheck hwfK hsepI hsepT hfT htI hsub), hsepT⟩
      · cases hrest
    · cases h
  | _, _, _, _, .allocUninit ty, _, _, _, _, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfT, _⟩, hnmT⟩
      cases h
      have hsepT := wfTy_to_sepTy hwfT
      have hfT := wfTy_to_freeFrom hwfT
      exact ⟨.t_allocUninit hsepT hfT hnmT, hsepT⟩
    · cases h
  | _, _, _, _, .deref e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy0, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE0, hsepE0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htE, hsepE⟩ := hasType_unfoldRefineHead hsepE0 hfΓ htE0
    generalize unfoldRefineHead eTy0 = eTy at htE hsepE hrest
    cases eTy with
    | ref ty => cases hrest; exact ⟨.t_deref htE, hsepE⟩
    | _ => cases hrest
  | tvars, ΓK, ΓR, _, .setRef r v, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rTy0, hr, hrest⟩ := bind_ok_inv h
    obtain ⟨vTy, hv, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htR0, hsepR0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hr
    obtain ⟨htR, hsepR⟩ := hasType_unfoldRefineHead hsepR0 hfΓ htR0
    generalize unfoldRefineHead rTy0 = rTy at htR hsepR hrest2
    obtain ⟨htV, hsepV⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hv
    cases rTy with
    | ref ty =>
      simp only at hrest2
      split at hrest2
      · rename_i hsub
        cases hrest2
        have hfT : freeFrom tvars ΓK.length ΓR.length ty = true := by
          simpa [freeFrom] using hasType_freeFrom htR hfΓ
        exact ⟨.t_setRef htR (hasType_subCheck hwfK hsepV hsepR hfT htV hsub), rfl⟩
      · cases hrest2
    | _ => cases hrest2
  | _, _, _, _, .arrVal _, _, _, _, _, _, h => by simp [synthExpr] at h
  | tvars, ΓK, ΓR, _, .rawArrayLit elemTy elems, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfT, _⟩, hnmT⟩
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
      cases hret
      have hsepT := wfTy_to_sepTy hwfT
      have hfT := wfTy_to_freeFrom hwfT
      have hsepRep : ∀ n, SepTyList ΓK ΓR (List.replicate n elemTy) = true := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp [List.replicate, SepTyList, hsepT, ih]
      have hfRep : ∀ n, freeFromList tvars ΓK.length ΓR.length (List.replicate n elemTy) = true := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp [List.replicate, freeFromList, hfT, ih]
      exact ⟨.t_rawArrayLit hsepT hfT hnmT
        (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ (hsepRep elems.length) (hfRep elems.length) hargs), hsepT⟩
    · cases h
  | _, ΓK, ΓR, _, .rawArrayOf elemTy init count, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf0
      simp only [Bool.and_eq_true] at hwf0
      rcases hwf0 with ⟨⟨hwfT, _⟩, hnmT⟩
      obtain ⟨initTy, hi, hrest⟩ := bind_ok_inv h
      obtain ⟨countTy, hc, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
      obtain ⟨htC, hsepC⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hc
      split at hrest2
      · rename_i hsub
        simp only [Bool.and_eq_true] at hsub
        cases hrest2
        have hsepT := wfTy_to_sepTy hwfT
        have hfT := wfTy_to_freeFrom hwfT
        exact ⟨.t_rawArrayOf hsepT hfT hnmT
          (hasType_subCheck hwfK hsepI hsepT hfT htI hsub.1)
          (hasType_subCheck hwfK hsepC rfl rfl htC hsub.2), hsepT⟩
      · cases hrest2
    · cases h
  | _, _, _, _, .rawArrayGet arr idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨arrTy0, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hi, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htA0, hsepA0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
    obtain ⟨htA, hsepA⟩ := hasType_unfoldRefineHead hsepA0 hfΓ htA0
    generalize unfoldRefineHead arrTy0 = arrTy at htA hsepA hrest2
    obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
    cases arrTy with
    | rawArray elemTy =>
      simp only at hrest2
      split at hrest2
      · rename_i hsub
        cases hrest2
        exact ⟨.t_rawArrayGet htA (hasType_subCheck hwfK hsepI rfl rfl htI hsub), hsepA⟩
      · cases hrest2
    | _ => cases hrest2
  | tvars, ΓK, ΓR, _, .rawArraySet arr idx val, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨arrTy0, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hi, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨valTy, hv, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htA0, hsepA0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
    obtain ⟨htA, hsepA⟩ := hasType_unfoldRefineHead hsepA0 hfΓ htA0
    generalize unfoldRefineHead arrTy0 = arrTy at htA hsepA hrest3
    obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
    obtain ⟨htV, hsepV⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hv
    cases arrTy with
    | rawArray elemTy =>
      simp only at hrest3
      split at hrest3
      · rename_i hsub
        simp only [Bool.and_eq_true] at hsub
        cases hrest3
        have hfT : freeFrom tvars ΓK.length ΓR.length elemTy = true := by
          simpa [freeFrom] using hasType_freeFrom htA hfΓ
        exact ⟨.t_rawArraySet htA
          (hasType_subCheck hwfK hsepI rfl rfl htI hsub.1)
          (hasType_subCheck hwfK hsepV hsepA hfT htV hsub.2), hsepA⟩
      · cases hrest3
    | _ => cases hrest3
  | _, _, _, _, .rawArrayLen arr, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨arrTy0, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨htA0, hsepA0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
    obtain ⟨htA, _⟩ := hasType_unfoldRefineHead hsepA0 hfΓ htA0
    generalize unfoldRefineHead arrTy0 = arrTy at htA hrest
    cases arrTy with
    | rawArray _ => cases hrest; exact ⟨.t_rawArrayLen htA, rfl⟩
    | _ => cases hrest
  | _, ΓK, ΓR, _, .adtCtor adtId varIdx tyArgs _ args, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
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
          · rename_i hwf0
            simp only [Bool.and_eq_true] at hwf0
            rcases hwf0 with ⟨⟨hwfA, _⟩, hnmA⟩
            obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
            cases hret
            have hsepA := wfTyList_to_sepTyList hwfA
            have hfA := wfTyList_to_freeFrom hwfA
            have hadt_wf : checkAdtWf Δ adt = true :=
              List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)
            have hvdecl_wf : checkVariantWf Δ adt.variances vdecl = true := by
              simp [checkAdtWf] at hadt_wf
              exact hadt_wf.1.2 vdecl (List.mem_of_getElem? hvar)
            have hfields_wf : ∀ p ∈ vdecl.fields, WfTy Δ adt.variances.length [] [] p.2 = true := by
              simp [checkVariantWf] at hvdecl_wf
              intro p hp
              exact (hvdecl_wf.2 p.1 p.2 hp).1.1
            have hsepInst := sepTyList_substTyList_any hwfK hsepA hnmA
              (fun p hp => wfTy_to_sepTy (hfields_wf p hp))
            have hfInst := freeFromList_substTyList_any hfA
              (fun p hp => by rw [hlen]; exact wfTy_to_freeFrom (hfields_wf p hp))
            have htArgs := checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepInst hfInst hargs
            have hsepZip : ∀ {vs : List Variance} {ts : List Ty},
                SepTyList ΓK ΓR ts = true → SepTyVars ΓK ΓR (vs.zip ts) = true := by
              intro vs ts hs
              induction vs generalizing ts with
              | nil => rfl
              | cons _ _ ih =>
                cases ts with
                | nil => rfl
                | cons _ _ => simp [SepTyList] at hs; simp [SepTyVars, hs.1, ih hs.2]
            exact ⟨.t_adtCtor hadt hvar hlen hsepA hfA hnmA htArgs, hsepZip hsepA⟩
          · cases h
        · cases h
  | tvars, ΓK, ΓR, Γ, .cases_ adtId tyArgs retTy scrut branches elseBr, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt] at h
      split at h
      · rename_i hlenB
        have hlen : tyArgs.length = adt.variances.length := LawfulBEq.eq_of_beq hlenB
        split at h
        · rename_i hwf0
          simp only [Bool.and_eq_true] at hwf0
          rcases hwf0 with ⟨⟨⟨⟨hwfA, _⟩, hnmA⟩, hwfR⟩, _⟩
          obtain ⟨sTy, hscrut, hrest⟩ := bind_ok_inv h
          obtain ⟨htScrut0, hsepScrut0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hscrut
          split at hrest
          · rename_i hsubS
            obtain ⟨_, hbrs, hrest2⟩ := bind_ok_inv hrest
            obtain ⟨_, helse, hret⟩ := bind_ok_inv hrest2
            cases hret
            have hsepA := wfTyList_to_sepTyList hwfA
            have hfA := wfTyList_to_freeFrom hwfA
            have hsepR := wfTy_to_sepTy hwfR
            have hfR := wfTy_to_freeFrom hwfR
            have hsepZip : ∀ {vs : List Variance} {ts : List Ty},
                SepTyList ΓK ΓR ts = true → SepTyVars ΓK ΓR (vs.zip ts) = true := by
              intro vs ts hs
              induction vs generalizing ts with
              | nil => rfl
              | cons _ _ ih =>
                cases ts with
                | nil => rfl
                | cons _ _ => simp [SepTyList] at hs; simp [SepTyVars, hs.1, ih hs.2]
            have htScrut : HasType Δ D [] tvars ΓK ΓR Γ scrut (.data adtId (adt.variances.zip tyArgs)) :=
              hasType_subCheck hwfK hsepScrut0 (hsepZip hsepA) (freeFromVars_zip hfA) htScrut0 hsubS
            have htBrs := checkCasesBranches_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hnmA hsepR hfR hbrs
            exact ⟨checkCasesElse_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hnmA hsepR hfR htScrut htBrs helse,
              hsepR⟩
          · cases hrest
        · cases h
      · cases h
  | _, _, _, _, .isAdt adtId e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hlt
      obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
      split at hret
      · rename_i hnmE
        cases hret
        obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
        exact ⟨.t_isAdt hlt (hasType_to_top hsepE hnmE htE), rfl⟩
      · cases hret
    · cases h
  | _, _, _, _, .isVariant adtId varIdx e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    cases hadt : Δ[adtId]? with
    | none => simp [hadt] at h
    | some adt =>
      simp only [hadt] at h
      split at h
      · rename_i hlt
        obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
        split at hret
        · rename_i hnmE
          cases hret
          obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
          exact ⟨.t_isVariant hadt hlt (hasType_to_top hsepE hnmE htE), rfl⟩
        · cases hret
      · cases h
  | tvars, ΓK, ΓR, _, .asTag tag s e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hvalid
      obtain ⟨sTy, hs, hrest⟩ := bind_ok_inv h
      obtain ⟨eTy, he, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htS, hsepS⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hs
      obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      split at hrest2
      · rename_i hsub
        simp only [Bool.and_eq_true] at hsub
        cases hrest2
        have hsepT : SepTy ΓK ΓR tag.toTy = true := by cases tag <;> rfl
        have hfT : freeFrom tvars ΓK.length ΓR.length tag.toTy = true := by cases tag <;> rfl
        exact ⟨.t_asTag hvalid (hasType_to_top hsepS hsub.1 htS)
          (hasType_subCheck hwfK hsepE hsepT hfT htE hsub.2), hsepT⟩
      · cases hrest2
    · cases h
  | _, _, _, _, .app fn args, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨fnTy0, hfn, hrest⟩ := bind_ok_inv h
    obtain ⟨htFn0, hsepFn0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hfn
    obtain ⟨htFn, hsepFn⟩ := hasType_unfoldRefineHead hsepFn0 hfΓ htFn0
    generalize unfoldRefineHead fnTy0 = fnTy at htFn hsepFn hrest
    cases fnTy with
    | arrow paramTys retTy =>
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv hrest
      cases hret
      have hfFn := hasType_freeFrom htFn hfΓ
      simp [SepTy] at hsepFn
      simp [freeFrom] at hfFn
      obtain ⟨hsepInstP, hfInstP, hcovInstP⟩ :=
        substArrowParamsInTyList_contra_props hwfK (args.map extractArgValIdx) hsepFn.1 hfFn.1
      have htArgsInst := checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepInstP hfInstP hargs
      have htArgs := hasTypeArgs_covSub htArgsInst hcovInstP hfFn.1
      obtain ⟨hsepRet, hfRet, hsubRet⟩ :=
        substArrowParamsInTy_cov_props hwfK (args.map extractArgValIdx) hsepFn.2 hfFn.2
      exact ⟨.t_subsumption (.t_app htFn htArgs) hfRet hsubRet, hsepRet⟩
    | _ => cases hrest
  | tvars, ΓK, ΓR, _, .primApp p args, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    cases heq2 : isStructEq2Prim p with
    | some isNow =>
      rw [heq2] at h
      cases args with
      | nil => cases h
      | cons e1 rest1 =>
        cases rest1 with
        | nil => cases h
        | cons e2 rest2 =>
          cases rest2 with
          | cons _ _ => cases h
          | nil =>
            obtain ⟨t1, he1, hr1⟩ := bind_ok_inv h
            obtain ⟨t2, he2, hr2⟩ := bind_ok_inv hr1
            split at hr2
            · rename_i hcond
              cases hr2
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨ht1, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he1
              obtain ⟨ht2, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he2
              exact ⟨.t_structEq2 heq2 hcond.1.1 hcond.1.2 hcond.2 ht1 ht2, rfl⟩
            · cases hr2
    | none =>
      rw [heq2] at h
      cases hw3 : isStructWithin3Prim p with
      | some isNow =>
        rw [hw3] at h
        cases args with
        | nil => cases h
        | cons tol rest1 =>
          cases rest1 with
          | nil => cases h
          | cons e1 rest2 =>
            cases rest2 with
            | nil => cases h
            | cons e2 rest3 =>
              cases rest3 with
              | cons _ _ => cases h
              | nil =>
                obtain ⟨tolTy, htol, hr0⟩ := bind_ok_inv h
                obtain ⟨t1, he1, hr1⟩ := bind_ok_inv hr0
                obtain ⟨t2, he2, hr2⟩ := bind_ok_inv hr1
                split at hr2
                · rename_i hcond
                  cases hr2
                  simp only [Bool.and_eq_true] at hcond
                  obtain ⟨htTol, hsepTol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htol
                  obtain ⟨ht1, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he1
                  obtain ⟨ht2, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he2
                  have htTolNum := hasType_subCheck hwfK hsepTol rfl rfl htTol hcond.1.1.1
                  exact ⟨.t_structWithin3 hw3 hcond.1.1.2 hcond.1.2 hcond.2 htTolNum ht1 ht2, rfl⟩
                · cases hr2
      | none =>
        rw [hw3] at h
        obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
        cases hret
        have hnotEq : isStructEqPrim p = false := by simp [isStructEqPrim, heq2, hw3]
        have hdp : δ_ty p = ((δ_ty p).1, (δ_ty p).2) := by cases p <;> rfl
        have hsepP : SepTyList ΓK ΓR (δ_ty p).1 = true := by cases p <;> rfl
        have hfP : freeFromList tvars ΓK.length ΓR.length (δ_ty p).1 = true := by
          have hc : freeFromList 0 0 0 (δ_ty p).1 = true := by cases p <;> rfl
          have hm : ∀ {l : List Ty}, freeFromList 0 0 0 l = true → freeFromList tvars ΓK.length ΓR.length l = true := by
            intro l hl
            induction l with
            | nil => rfl
            | cons _ _ ih => simp [freeFromList] at hl ⊢; exact ⟨freeFrom_of_closed hl.1, ih hl.2⟩
          exact hm hc
        have hsepR : SepTy ΓK ΓR (δ_ty p).2 = true := by cases p <;> rfl
        exact ⟨.t_primApp hnotEq hdp (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepP hfP hargs), hsepR⟩
  | tvars, ΓK, ΓR, _, .eqStep sId rId mId args, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hprot
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
      cases hret
      exact ⟨.t_eqStep hprot (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ rfl rfl hargs), rfl⟩
    · cases h
  | tvars, ΓK, ΓR, Γ, .let_ ty val body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfT0
      simp only [Bool.and_eq_true] at hwfT0
      rcases hwfT0 with ⟨hwfT, _⟩
      obtain ⟨valTy, hval, hrest⟩ := bind_ok_inv h
      obtain ⟨htVal, hsepVal⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hval
      split at hrest
      · rename_i hsub
        obtain ⟨bodyTyInner, hbody, hret⟩ := bind_ok_inv hrest
        cases hret
        have hsepT := wfTy_to_sepTy hwfT
        have hfT := wfTy_to_freeFrom hwfT
        obtain ⟨hsTS, hfTS, hsubTS, _⟩ := shiftValTy_props hwfK 1 hsepT hfT
        obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK 1 hsepΓ hfΓ
        have hfInner : freeFromList tvars ΓK.length ΓR.length (shiftValTy 1 ty :: Γ.map (shiftValTy 1)) = true := by
          simp [freeFromList, hfTS, hfΓS]
        obtain ⟨htBI, hsepBI⟩ := synthExpr_sound hwfΔ hwfK
          (by simp [SepTyList, hsTS, hsΓS])
          hfInner
          hbody
        have hfBI := hasType_freeFrom htBI hfInner
        obtain ⟨hsepBE, hfBE, hsubBE⟩ := exitValBindersInTy_cov_props hwfK 1 hsepBI hfBI
        have htBE := HasType.t_subsumption htBI hfBE hsubBE
        have htBU := hasType_ctx_sub hwfΔ htBE hwfK hfInner (.cons hsubTS hcovΓS)
        exact ⟨.t_let hsepT hfT (hasType_subCheck hwfK hsepVal hsepT hfT htVal hsub) htBU, hsepBE⟩
      · cases hrest
    · cases h
  | tvars, ΓK, ΓR, _, .if_ cond tBr eBr, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨cTy, hc, hrest⟩ := bind_ok_inv h
    obtain ⟨htC, hsepC⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hc
    split at hrest
    · rename_i hcSub
      obtain ⟨tTy, ht, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨eTy, he, hrest3⟩ := bind_ok_inv hrest2
      have htCond := hasType_subCheck hwfK hsepC rfl rfl htC hcSub
      obtain ⟨htT, hsepT⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht
      obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      have hfT := hasType_freeFrom htT hfΓ
      have hfE := hasType_freeFrom htE hfΓ
      split at hrest3
      · rename_i hte
        cases hrest3
        exact ⟨.t_if htCond (hasType_subCheck hwfK hsepT hsepE hfE htT hte) htE, hsepE⟩
      · split at hrest3
        · rename_i _ het
          cases hrest3
          exact ⟨.t_if htCond htT (hasType_subCheck hwfK hsepE hsepT hfT htE het), hsepT⟩
        · cases hrest3
          have hfU : freeFrom tvars ΓK.length ΓR.length (.union tTy eTy) = true := by simp [freeFrom, hfT, hfE]
          exact ⟨.t_if htCond
            (.t_subsumption htT hfU (.sep_union_l hsepE (.sep_refl hsepT)))
            (.t_subsumption htE hfU (.sep_union_r hsepT (.sep_refl hsepE))),
            by simp [SepTy, hsepT, hsepE]⟩
    · cases hrest
  | _, _, _, _, .seq e1 e2, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨_, he1, he2⟩ := bind_ok_inv h
    obtain ⟨ht1, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he1
    obtain ⟨ht2, hsep2⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he2
    exact ⟨.t_seq ht1 ht2, hsep2⟩
  | _, _, _, _, .sub e U, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfU0
      simp only [Bool.and_eq_true] at hwfU0
      rcases hwfU0 with ⟨hwfU, _⟩
      obtain ⟨S, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE, hsepS⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      split at hrest
      · rename_i hsub
        cases hrest
        have hsepU := wfTy_to_sepTy hwfU
        exact ⟨.t_sub htE (wfTy_to_freeFrom hwfU) (strictSubCheck_sepSub hwfK hsepS hsepU hsub),
          hsepU⟩
      · cases hrest
    · cases h
  | tvars, ΓK, ΓR, _, .tryCatch body handler, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨bTy, hbody, hrest1⟩ := bind_ok_inv h
    obtain ⟨hTy0, hhdl, hrest2⟩ := bind_ok_inv hrest1
    obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hbody
    obtain ⟨htH0, hsepH0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hhdl
    obtain ⟨htH, hsepH⟩ := hasType_unfoldRefineHead hsepH0 hfΓ htH0
    generalize unfoldRefineHead hTy0 = hTy at htH hsepH hrest2
    cases hTy with
    | arrow ps rTy =>
      cases ps with
      | cons p1 ps1 =>
        cases ps1 with
        | cons p2 ps2 =>
          cases ps2 with
          | nil =>
            simp only at hrest2
            split at hrest2
            · rename_i hdom
              simp only [Bool.and_eq_true] at hdom
              simp [SepTy, SepTyList] at hsepH
              obtain ⟨⟨hsepP1, hsepP2⟩, hsepR⟩ := hsepH
              have hfB : freeFrom tvars ΓK.length ΓR.length bTy = true := hasType_freeFrom htB hfΓ
              have hfR : freeFrom tvars ΓK.length ΓR.length rTy = true := by
                have hfH := hasType_freeFrom htH hfΓ
                simp [freeFrom] at hfH
                exact hfH.2
              have hparamSub : SepContraList ΓK ΓR [p1, p2] [.str, .top] :=
                .cons (strictSubCheck_sepSub hwfK rfl hsepP1 hdom.1)
                  (.cons (strictSubCheck_sepSub hwfK rfl hsepP2 hdom.2) .nil)
              split at hrest2
              · rename_i hsubBR
                cases hrest2
                exact ⟨.t_tryCatch
                  (hasType_subCheck hwfK hsepB hsepR hfR htB hsubBR)
                  (.t_subsumption htH (by simp [freeFrom, freeFromList, hfR]) (.sep_arrow hparamSub (.sep_refl hsepR))),
                  hsepR⟩
              · split at hrest2
                · rename_i _ hsubRB
                  cases hrest2
                  exact ⟨.t_tryCatch
                    htB
                    (.t_subsumption htH (by simp [freeFrom, freeFromList, hfB])
                      (.sep_arrow hparamSub (strictSubCheck_sepSub hwfK hsepR hsepB hsubRB))),
                    hsepB⟩
                · cases hrest2
                  have hfU : freeFrom tvars ΓK.length ΓR.length (.union bTy rTy) = true := by
                    simp [freeFrom, hfB, hfR]
                  exact ⟨.t_tryCatch
                    (.t_subsumption htB hfU (.sep_union_l hsepR (.sep_refl hsepB)))
                    (.t_subsumption htH (by simp [freeFrom, freeFromList, hfB, hfR])
                      (.sep_arrow hparamSub (.sep_union_r hsepB (.sep_refl hsepR)))),
                    by simp [SepTy, hsepB, hsepR]⟩
            · cases hrest2
          | cons _ _ => cases hrest2
        | nil => cases hrest2
      | nil => cases hrest2
    | num | str | singStr _ | bool | nothing | top | bot | tvar _ | meth _ _
    | forall_ _ | forallKey _ _ | forallRow _ _ | mu _ | tuple _ | record _
    | openRec _ | table _ | row _ | ref _ | rawArray _ | data _ _ | refine _ _ _ _ | union _ _ => cases hrest2
  | _, _, _, _, .raise e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
    split at hret
    · rename_i hnmE
      cases hret
      obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      exact ⟨.t_raise (hasType_to_top hsepE hnmE htE), rfl⟩
    · cases hret
  | tvars, ΓK, ΓR, Γ, .refineCast ty lbl val cond, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    cases ty with
    | refine rId args valArgs unfolded =>
      simp only at h
      split at h
      · rename_i hwfT0
        simp only [Bool.and_eq_true] at hwfT0
        rcases hwfT0 with ⟨hwfT, hwfRefT⟩
        cases hrd : R[rId]? with
        | none => simp [hrd] at h
        | some rd =>
          simp only [hrd] at h
          split at h
          · rename_i hchkCond
            have hwfRef0 := hwfRefT
            simp only [WfRefineTy, hrd, Bool.and_eq_true, beq_iff_eq] at hwfRef0
            have hargsLen : args.length = rd.variances.length := by
              have hl := congrArg List.length hwfRef0.1.1.1.1.1
              simpa using hl
            have hvalArgsLen : valArgs.length = rd.valParamTys.length := hwfRef0.1.1.1.1.2
            obtain ⟨valTy, hval, hrest⟩ := bind_ok_inv h
            obtain ⟨htVal, hsepVal⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hval
            split at hrest
            · rename_i hsubV
              have hsepT := wfTy_to_sepTy hwfT
              have hfT := wfTy_to_freeFrom hwfT
              have hsepU : SepTy ΓK ΓR unfolded = true := by simp [SepTy] at hsepT; exact hsepT.2
              have hfU : freeFrom tvars ΓK.length ΓR.length unfolded = true := by simp [freeFrom] at hfT; exact hfT.2
              obtain ⟨hsUS, hfUS, hsubUS, _⟩ := shiftValTy_props hwfK 1 hsepU hfU
              obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK 1 hsepΓ hfΓ
              obtain ⟨condTy, hcond, hrest2⟩ := bind_ok_inv hrest
              have hfCondCtx : freeFromList tvars ΓK.length ΓR.length (shiftValTy 1 unfolded :: Γ.map (shiftValTy 1)) = true := by
                simp [freeFromList, hfUS, hfΓS]
              obtain ⟨htCond0, hsepCond⟩ := synthExpr_sound hwfΔ hwfK
                (by simp [SepTyList, hsUS, hsΓS])
                hfCondCtx
                hcond
              split at hrest2
              · rename_i hsubC
                cases hrest2
                have htCondB := hasType_subCheck hwfK hsepCond rfl rfl htCond0 hsubC
                have htCondU := hasType_ctx_sub hwfΔ htCondB hwfK hfCondCtx (.cons hsubUS hcovΓS)
                exact ⟨.t_refineCast hsepT hfT
                  (hasType_subCheck hwfK hsepVal hsepU hfU htVal hsubV)
                  htCondU
                  (CheckerRefineInv.cast_ok hrd hargsLen hvalArgsLen hchkCond), hsepT⟩
              · cases hrest2
            · cases hrest
          · cases h
      · cases h
    | _ => cases h
  | _, _, _, _, .refineCheck _ _ _ _, _, _, _, _, _, h => by simp [synthExpr] at h

theorem synthTupleList_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthTupleList Δ R D tvars ΓK ΓR Γ es = .ok ts →
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts ∧ SepTyList ΓK ΓR ts = true
  | _, _, _, _, [], _, _, _, _, _, h => by unfold synthTupleList at h; cases h; exact ⟨.nil, rfl⟩
  | _, _, _, _, _ :: _, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthTupleList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hes, hret⟩ := bind_ok_inv hrest
    cases hret
    obtain ⟨htE, hsepT⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htEs, hsepTs⟩ := synthTupleList_sound hwfΔ hwfK hsepΓ hfΓ hes
    exact ⟨.cons htE htEs, by simp [SepTyList, hsepT, hsepTs]⟩

theorem synthFieldList_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {fs : List (PString × Expr)} {fts : List (PString × Ty)},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthFieldList Δ R D tvars ΓK ΓR Γ fs = .ok fts →
      HasTypeFields Δ D [] tvars ΓK ΓR Γ fs fts ∧ SepTyFields ΓK ΓR fts = true
  | _, _, _, _, [], _, _, _, _, _, h => by unfold synthFieldList at h; cases h; exact ⟨.nil, rfl⟩
  | _, _, _, _, (_, _) :: _, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthFieldList at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hfs, hret⟩ := bind_ok_inv hrest
    cases hret
    obtain ⟨htE, hsepT⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    obtain ⟨htFs, hsepFts⟩ := synthFieldList_sound hwfΔ hwfK hsepΓ hfΓ hfs
    exact ⟨.cons htE htFs, by simp [SepTyFields, hsepT, hsepFts]⟩

theorem checkArgList_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      SepTyList ΓK ΓR ts = true →
      freeFromList tvars ΓK.length ΓR.length ts = true →
      checkArgList Δ R D tvars ΓK ΓR Γ es ts = .ok () →
      HasTypeArgs Δ D [] tvars ΓK ΓR Γ es ts
  | _, _, _, _, [], [], _, _, _, _, _, _, _ => .nil
  | _, _, _, _, [], _ :: _, _, _, _, _, _, _, h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, [], _, _, _, _, _, _, h => by simp [checkArgList] at h
  | _, _, _, _, _ :: _, _ :: _, hwfΔ, hwfK, hsepΓ, hfΓ, hsepTs, hfTs, h => by
    unfold checkArgList at h
    simp [SepTyList] at hsepTs
    simp [freeFromList] at hfTs
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    split at hrest
    · rename_i hsub
      exact .cons (hasType_subCheck hwfK hsepE hsepTs.1 hfTs.1 htE hsub)
        (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepTs.2 hfTs.2 hrest)
    · cases hrest

theorem checkTableRows_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rows : List (List Expr)} {colTys : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      SepTyList ΓK ΓR colTys = true →
      freeFromList tvars ΓK.length ΓR.length colTys = true →
      checkTableRows Δ R D tvars ΓK ΓR Γ rows colTys = .ok () →
      HasTypeRows Δ D [] tvars ΓK ΓR Γ rows colTys
  | _, _, _, _, [], _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _ :: _, _, hwfΔ, hwfK, hsepΓ, hfΓ, hsepC, hfC, h => by
    unfold checkTableRows at h
    obtain ⟨_, hr, hrs⟩ := bind_ok_inv h
    exact .cons (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepC hfC hr)
      (checkTableRows_sound hwfΔ hwfK hsepΓ hfΓ hsepC hfC hrs)

theorem checkRecBodies_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {k tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec0 Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ_rec = true →
      freeFromList tvars ΓK.length ΓR.length Γ_rec = true →
      SepCovList ΓK ΓR Γ_rec0 Γ_rec →
      checkSigWf Δ tvars ΓK ΓR ss = true →
      checkRecBodies Δ R D k tvars ΓK ΓR Γ_rec ss bs = .ok () →
      HasTypeBodies Δ D [] tvars ΓK ΓR Γ_rec0 ss bs
  | _, _, _, _, _, _, [], [], _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, h => by simp [checkRecBodies] at h
  | _, _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, h => by simp [checkRecBodies] at h
  | k, tvars, ΓK, ΓR, Γ_rec0, Γ_rec, (pbs, ps, rt) :: restS, _ :: _, hwfΔ, hwfK, hsepΓ, hfΓ, hcovRec, hsig, h => by
    unfold checkRecBodies at h
    simp only [checkSigWf, Bool.and_eq_true] at hsig
    have hctx : (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                 WfTyList Δ tvars' ΓK' ΓR' ps && WfTy Δ tvars' ΓK' ΓR' rt) = true := by
      rw [enterPolyBinders_ctx_indep (Γ2 := [])]
      simp [hsig.1.2.1, hsig.1.2.2]
    have hpres := enterPolyBinders_preserves hwfK hsepΓ hfΓ hsig.1.1
    have hcovEp := enterPolyBinders_sepCovList (pbs := pbs) (tvars := tvars) hcovRec
    obtain ⟨heq1, heq2, heq3⟩ := enterPolyBinders_fst_eq pbs tvars ΓK ΓR Γ_rec0 Γ_rec
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      rw [hep] at hctx hpres hcovEp heq1 heq2 heq3
      dsimp only at hpres hcovEp heq1 heq2 heq3
      simp only [Bool.and_eq_true] at hctx
      simp only [hep] at h
      obtain ⟨_, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        have hsepPs := wfTyList_to_sepTyList hctx.1
        have hfPs := wfTyList_to_freeFrom hctx.1
        have hsepRt := wfTy_to_sepTy hctx.2
        have hfRt := wfTy_to_freeFrom hctx.2
        obtain ⟨hsPsK, hfPsK, hcovPsK⟩ := map_shiftValTy_props hpres.1 k hsepPs hfPs
        obtain ⟨hsPsI, hfPsI, hcovPsI⟩ := map_openArrowTy_props hpres.1 ps.length 0 hsPsK hfPsK
        obtain ⟨hsRecM, hfRecM, hcovRecM⟩ := map_shiftValTy_props hpres.1 ps.length hpres.2.1 hpres.2.2
        obtain ⟨hsRtK, hfRtK, _, hsubRtK_back⟩ := shiftValTy_props hpres.1 k hsepRt hfRt
        obtain ⟨hsRtI, hfRtI, _, hsubRtI_back⟩ := openArrowTy_props hpres.1 ps.length 0 hsRtK hfRtK
        have hfBodyCtx := freeFromList_append hfPsI hfRecM
        obtain ⟨htB0, hsepB0⟩ := synthExpr_sound hwfΔ hpres.1
          (sepTyList_append hsPsI hsRecM)
          hfBodyCtx
          hb
        have htB1 := hasType_subCheck hpres.1 hsepB0 hsRtI hfRtI htB0 hsub
        have htB2 := HasType.t_subsumption htB1 hfRt (.sep_trans hsubRtI_back hsubRtK_back)
        have htB3 := hasType_ctx_sub hwfΔ htB2 hpres.1 hfBodyCtx
          (sepCovList_append (sepCovList_trans hcovPsK hcovPsI) (sepCovList_trans hcovEp hcovRecM))
        rw [← heq1, ← heq2, ← heq3] at htB3
        exact .cons hsig.1.1 htB3
          (checkRecBodies_sound hwfΔ hwfK hsepΓ hfΓ hcovRec hsig.2 hrest)
      · cases hrest

theorem checkCasesBranches_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adtId : Nat} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty} {branches : List (Nat × Expr)},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      SepTy ΓK ΓR retTy = true →
      freeFrom tvars ΓK.length ΓR.length retTy = true →
      checkCasesBranches Δ R D tvars ΓK ΓR Γ adt tyArgs retTy branches = .ok () →
      HasTypeBranches Δ D [] tvars ΓK ΓR Γ adt tyArgs retTy branches
  | _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, Γ, _, adt, tyArgs, retTy, (vIdx, _) :: _, hwfΔ, hwfK, hsepΓ, hfΓ, hadt, hlen, hsepA, hfA, hnmA, hsepR, hfR, h => by
    unfold checkCasesBranches at h
    cases hvar : adt.variants[vIdx]? with
    | none => simp [hvar] at h
    | some vdecl =>
      simp only [hvar] at h
      obtain ⟨_, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        have hadt_wf : checkAdtWf Δ adt = true :=
          List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)
        have hvdecl_wf : checkVariantWf Δ adt.variances vdecl = true := by
          simp [checkAdtWf] at hadt_wf
          exact hadt_wf.1.2 vdecl (List.mem_of_getElem? hvar)
        have hfields_wf : ∀ p ∈ vdecl.fields, WfTy Δ adt.variances.length [] [] p.2 = true := by
          simp [checkVariantWf] at hvdecl_wf
          intro p hp
          exact (hvdecl_wf.2 p.1 p.2 hp).1.1
        have hsepInst := sepTyList_substTyList_any hwfK hsepA hnmA
          (fun p hp => wfTy_to_sepTy (hfields_wf p hp))
        have hfInst := freeFromList_substTyList_any hfA
          (fun p hp => by rw [hlen]; exact wfTy_to_freeFrom (hfields_wf p hp))
        let m := (instantiateVariantFields vdecl tyArgs).length
        obtain ⟨hsInstS, hfInstS, hcovInstS⟩ := map_shiftValTy_props hwfK m hsepInst hfInst
        obtain ⟨hsΓS, hfΓS, hcovΓS⟩ := map_shiftValTy_props hwfK m hsepΓ hfΓ
        obtain ⟨hsRS, hfRS, _, hsubRS_back⟩ := shiftValTy_props hwfK m hsepR hfR
        have hfBrCtx := freeFromList_append hfInstS hfΓS
        obtain ⟨htB0, hsepB0⟩ := synthExpr_sound hwfΔ hwfK
          (sepTyList_append hsInstS hsΓS)
          hfBrCtx
          hb
        have htB1 := hasType_subCheck hwfK hsepB0 hsRS hfRS htB0 hsub
        have htB2 := HasType.t_subsumption htB1 hfR hsubRS_back
        have htB3 := hasType_ctx_sub hwfΔ htB2 hwfK hfBrCtx (sepCovList_append hcovInstS hcovΓS)
        exact .cons hvar htB3
          (checkCasesBranches_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hnmA hsepR hfR hrest)
      · cases hrest

theorem checkCasesElse_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {adtId : Nat} {adt : AdtDecl} {tyArgs : List Ty} {retTy : Ty}
      {scrut : Expr} {branches : List (Nat × Expr)} {elseBr : Option Expr},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      Δ[adtId]? = some adt →
      tyArgs.length = adt.variances.length →
      SepTyList ΓK ΓR tyArgs = true →
      freeFromList tvars ΓK.length ΓR.length tyArgs = true →
      noSurfaceMethList tyArgs = true →
      SepTy ΓK ΓR retTy = true →
      freeFrom tvars ΓK.length ΓR.length retTy = true →
      HasType Δ D [] tvars ΓK ΓR Γ scrut (.data adtId (adt.variances.zip tyArgs)) →
      HasTypeBranches Δ D [] tvars ΓK ΓR Γ adt tyArgs retTy branches →
      checkCasesElse Δ R D tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr = .ok () →
      HasType Δ D [] tvars ΓK ΓR Γ (.cases_ adtId tyArgs retTy scrut branches elseBr) retTy
  | _, _, _, _, _, _, _, _, _, _, none, _, _, _, _, hadt, hlen, hsepA, hfA, hnmA, hsepR, hfR, hscrut, hbrs, h => by
    unfold checkCasesElse at h
    split at h
    · rename_i hcov
      exact .t_cases_exhaustive hadt hlen hsepA hfA hnmA hsepR hfR hscrut hbrs hcov
    · cases h
  | _, _, _, _, _, _, _, _, _, _, some _, hwfΔ, hwfK, hsepΓ, hfΓ, hadt, hlen, hsepA, hfA, hnmA, hsepR, hfR, hscrut, hbrs, h => by
    unfold checkCasesElse at h
    obtain ⟨_, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    split at hrest
    · rename_i hsub
      exact .t_cases_else hadt hlen hsepA hfA hnmA hsepR hfR hscrut hbrs
        (hasType_subCheck hwfK hsepE hsepR hfR htE hsub)
    · cases hrest
end

theorem checkDefList_sound {Δ : Adts} {R : Refines} {D : Defs} [CheckerRefineInv R] (hwfΔ : WfAdts Δ) :
    ∀ {ds : List DefEntry}, checkDefList Δ R D ds = .ok () →
      ∀ d ∈ ds,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ D [] 0 [] [] [] d.body d.ty
  | [], _, _, hd => by cases hd
  | _ :: _, h, d, hd => by
    unfold checkDefList at h
    split at h
    · rename_i hcond0
      simp only [Bool.and_eq_true] at hcond0
      rcases hcond0 with ⟨⟨⟨⟨hval, _⟩, hfree⟩, hwfT⟩, _⟩
      obtain ⟨bTy, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        cases List.mem_cons.mp hd with
        | inl heq =>
          subst heq
          obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ rfl rfl rfl hb
          exact ⟨hval, hfree, hwfT,
            hasType_subCheck rfl hsepB (wfTy_to_sepTy hwfT) hfree htB hsub⟩
        | inr hmem =>
          exact checkDefList_sound hwfΔ hrest d hmem
      · cases hrest
    · cases h

end

theorem checkProgram_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p := by
  let _ : RefineTypeInv := trivialRefineInv
  have _ : CheckerRefineInv p.refines := trivialCheckerRefineInv p.refines
  unfold checkProgram at h
  split at h
  · rename_i hp0
    simp only [Bool.and_eq_true] at hp0
    rcases hp0 with ⟨⟨⟨⟨⟨⟨⟨hwfAdts, hwfRefFull⟩, hhooks⟩, hrefDefs⟩, _⟩, hfreeM⟩, hwfM⟩, _⟩
    simp only [checkWfRefinesFull, Bool.and_eq_true] at hwfRefFull
    obtain ⟨_, hdefs, hrest⟩ := bind_ok_inv h
    obtain ⟨mainActual, hmain, hsubB⟩ := bind_ok_inv hrest
    split at hsubB
    · rename_i hsub
      obtain ⟨htM, hsepM⟩ := synthExpr_sound hwfAdts rfl rfl rfl hmain
      exact ⟨hwfAdts, hwfRefFull.1, checkHooksInDefs_sound hhooks, checkRefinesInDefs_sound hrefDefs,
        checkDefList_sound hwfAdts hdefs, hfreeM, hwfM,
        hasType_subCheck rfl hsepM (wfTy_to_sepTy hwfM) hfreeM htM hsub⟩
    · cases hsubB
  · cases h

theorem synthCheck_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p :=
  checkProgram_sound h

end StaticPyret
