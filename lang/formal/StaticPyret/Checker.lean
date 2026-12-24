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

mutual
def checkInputAllocs (Δ : Adts) : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ => true
  | .lam _ body => checkInputAllocs Δ body
  | .recLam _ bodies _ _ => checkInputAllocsList Δ bodies
  | .letrec _ bodies body => checkInputAllocsList Δ bodies && checkInputAllocs Δ body
  | .methVal _ _ body => checkInputAllocs Δ body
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
  | .recExtend _ base updates => checkInputAllocs Δ base && checkInputAllocsFields Δ updates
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

def checkInputAllocsList (Δ : Adts) : List Expr → Bool
  | [] => true
  | e :: es => checkInputAllocs Δ e && checkInputAllocsList Δ es

def checkInputAllocsFields (Δ : Adts) : List (String × Expr) → Bool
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
  | t :: ts => subCheck subCheckFuel t .str && allSubStr ts

mutual
def synthExpr (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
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
    if WfTyList Δ tvars ΓK ΓR paramTys then do
      let retTy ← synthExpr Δ D tvars ΓK ΓR (paramTys ++ Γ) body
      .ok (.arrow paramTys retTy)
    else .error "ill-formed lam parameter types"
  | .recLam sig bodies idx pArgs =>
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig then
      match sig[idx]? with
      | some (pbs, ps, rt) =>
        match applyPolyArgs Δ tvars ΓK ΓR pArgs (wrapPolyBinders pbs (.arrow ps rt)) with
        | some resTy => do
          checkRecBodies Δ D tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies
          .ok resTy
        | none => .error "rec-lam poly argument mismatch"
      | none => .error "rec-lam index out of bounds"
    else .error "rec-lam signature/body mismatch"
  | .letrec sig bodies body =>
    if sig.length == bodies.length && checkSigWf Δ tvars ΓK ΓR sig then do
      checkRecBodies Δ D tvars ΓK ΓR (sigRecTys sig ++ Γ) sig bodies
      synthExpr Δ D tvars ΓK ΓR (sigRecTys sig ++ Γ) body
    else .error "letrec signature/body mismatch"
  | .methVal selfTy ps body =>
    if WfTy Δ tvars ΓK ΓR selfTy && validMethSelfTy selfTy && WfTyList Δ tvars ΓK ΓR ps then do
      let retTy ← synthExpr Δ D tvars ΓK ΓR (ps ++ [selfTy] ++ Γ) body
      .ok (.meth selfTy ps retTy)
    else .error "ill-formed method types"
  | .tyLam body =>
    if isPolySafe body then do
      let bodyTy ← synthExpr Δ D (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) body
      .ok (.forall_ bodyTy)
    else .error "ty-lam body is not value-safe"
  | .tyApp e argTy =>
    if WfTy Δ tvars ΓK ΓR argTy && noSurfaceMeth argTy then do
      let fnTy ← synthExpr Δ D tvars ΓK ΓR Γ e
      match fnTy with
      | .forall_ bodyTy => .ok (substTy0 argTy bodyTy)
      | _ => .error "ty-app on non-forall type"
    else .error "ill-formed ty-app argument type"
  | .keyLam avoid body =>
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExpr Δ D tvars
        ((shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1))
        (ΓR.map (shiftKeyList 1))
        (Γ.map (shiftAll 0 1 0)) body
      .ok (.forallKey avoid bodyTy)
    else .error "invalid key-lam"
  | .keyApp e k =>
    if WfColKey ΓK.length k then do
      let fnTy ← synthExpr Δ D tvars ΓK ΓR Γ e
      match fnTy with
      | .forallKey avoid bodyTy =>
        if avoid.all (KeyApart ΓK k) then .ok (substKey0 k bodyTy)
        else .error "key-app apartness violation"
      | _ => .error "key-app on non-forall-key type"
    else .error "ill-formed key-app argument"
  | .rowLam avoid body =>
    if isPolySafe body && WfColKeyList ΓK.length avoid then do
      let bodyTy ← synthExpr Δ D tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) body
      .ok (.forallRow avoid bodyTy)
    else .error "invalid row-lam"
  | .rowApp e sch =>
    if WfSchema Δ tvars ΓK ΓR sch && !sch.ordered then do
      let fnTy ← synthExpr Δ D tvars ΓK ΓR Γ e
      match fnTy with
      | .forallRow avoid bodyTy =>
        if avoid.all (fun ak => KeyApartFromSchema ΓK ΓR ak sch) then
          .ok (substRow0 sch bodyTy)
        else .error "row-app apartness violation"
      | _ => .error "row-app on non-forall-row type"
    else .error "ill-formed row-app argument"
  | .fold muTy e =>
    match muTy with
    | .mu body =>
      if WfTy Δ tvars ΓK ΓR (.mu body) then do
        let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
        if subCheck subCheckFuel eTy (substTy0 (.mu body) body) then
          .ok (.mu body)
        else .error "fold body type mismatch"
      else .error "ill-formed mu type in fold"
    | _ => .error "fold target must be mu type"
  | .unfold e => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    match eTy with
    | .mu body => .ok (substTy0 (.mu body) body)
    | _ => .error "unfold on non-mu type"
  | .tuple _ es => do
    let ts ← synthTupleList Δ D tvars ΓK ΓR Γ es
    .ok (.tuple ts)
  | .tupleGet e idx => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    match eTy with
    | .tuple ts =>
      match ts[idx]? with
      | some t => .ok t
      | none => .error "tuple index out of bounds"
    | _ => .error "tuple-get on non-tuple type"
  | .record _ fs =>
    if distinctStrings (fs.map Prod.fst) then do
      let fts ← synthFieldList Δ D tvars ΓK ΓR Γ fs
      .ok (.record fts)
    else .error "duplicate field in record literal"
  | .recExtend lateMeths base updates =>
    if distinctStrings (updates.map Prod.fst) then do
      let baseTy ← synthExpr Δ D tvars ΓK ΓR Γ base
      let updTys ← synthFieldList Δ D tvars ΓK ΓR Γ updates
      match baseTy with
      | .record baseFs =>
        if distinctStrings lateMeths &&
           checkLateMethsInBase lateMeths updTys baseFs &&
           checkKeptRecExtend lateMeths updTys baseFs then
          .ok (.record (recExtendFields baseFs updTys))
        else .error "rec-extend cannot preserve unoverridden method field"
      | .openRec (.mk es tl ord) =>
        if lateMeths.isEmpty && noSurfaceMethFields updTys && !isSlushTail tl &&
           checkNewOpenApart ΓK ΓR (.mk es tl ord) updTys then
          .ok (.openRec (.mk (openRecExtendEntries es updTys) tl false))
        else .error "invalid rec-extend on open record"
      | _ => .error "rec-extend on non-record type"
    else .error "duplicate field in rec-extend"
  | .getField e k => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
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
    | .openRec s =>
      match lookupColKey s.entries (.lit k) with
      | some t =>
        if noSurfaceMeth t then .ok t
        else .error "surface method in open record"
      | none => .error "missing open-record field"
    | _ => .error "get-field on non-record type"
  | .getFieldDirect e k => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    match eTy with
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
      let fts ← synthFieldList Δ D tvars ΓK ΓR Γ fs
      if noSurfaceMethFields fts then
        .ok (.row (.mk (fts.map (fun (k, t) => (.lit k, t))) .closed false))
      else .error "method in row literal"
    else .error "duplicate column in row literal"
  | .rowLit1 col val => do
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    let valTy ← synthExpr Δ D tvars ΓK ΓR Γ val
    if noSurfaceMeth valTy then
      match colTy with
      | .singStr k => .ok (.row (.mk [(k, valTy)] .closed false))
      | _ =>
        if subCheck subCheckFuel colTy .str then
          .ok (.row (.mk [] (.slush valTy) false))
        else .error "row-lit-1 column must be string"
    else .error "method in row-lit-1"
  | .rowGet row col => do
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    match rowTy with
    | .row s =>
      match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
      | some t => .ok t
      | none =>
        match slushApartTy ΓK ΓR colTy s with
        | some u => .ok u
        | none =>
          if subCheck subCheckFuel colTy .str then
            match s.tail with
            | .slush u => .ok (schemaSlushRetTy s u)
            | _ => .error "row-get dynamic lookup requires slush row"
          else .error "row-get column must be string"
    | _ => .error "row-get on non-row"
  | .rowHas row col => do
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    match rowTy with
    | .row _ =>
      if subCheck subCheckFuel colTy .str then .ok .bool
      else .error "row-has column must be string"
    | _ => .error "row-has on non-row"
  | .rowColCount row => do
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    match rowTy with
    | .row _ => .ok .num
    | _ => .error "row-col-count on non-row"
  | .rowColNameN row idx => do
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    let idxTy ← synthExpr Δ D tvars ΓK ΓR Γ idx
    match rowTy with
    | .row _ =>
      if subCheck subCheckFuel idxTy .num then .ok .str
      else .error "row-col-name-n index must be num"
    | _ => .error "row-col-name-n on non-row"
  | .tableLit _ cols hintTys rows =>
    if distinctStrings cols && cols.length == hintTys.length &&
       WfTyList Δ tvars ΓK ΓR hintTys && noSurfaceMethList hintTys then do
      checkTableRows Δ D tvars ΓK ΓR Γ rows hintTys
      .ok (.table (.mk ((cols.zip hintTys).map (fun (c, t) => (.lit c, t))) .closed true))
    else .error "ill-formed table literal"
  | .tableEmpty1 col valTy =>
    if WfTy Δ tvars ΓK ΓR valTy && noSurfaceMeth valTy then do
      let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
      match colTy with
      | .singStr k => .ok (.table (.mk [(k, valTy)] .closed true))
      | _ =>
        if subCheck subCheckFuel colTy .str then
          .ok (.table (.mk [] (.slush valTy) false))
        else .error "table-empty-1 column must be string"
    else .error "ill-formed table-empty-1 value type"
  | .tableEmptyFromRow row => do
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    match rowTy with
    | .row s => .ok (.table (s.withOrdered false))
    | _ => .error "table-empty-from-row on non-row"
  | .tableLen tbl => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    match tblTy with
    | .table _ => .ok .num
    | _ => .error "table-len on non-table"
  | .tableColCount tbl => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    match tblTy with
    | .table _ => .ok .num
    | _ => .error "table-col-count on non-table"
  | .tableColNameN tbl idx => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let idxTy ← synthExpr Δ D tvars ΓK ΓR Γ idx
    match tblTy with
    | .table _ =>
      if subCheck subCheckFuel idxTy .num then .ok .str
      else .error "table-col-name-n index must be num"
    | _ => .error "table-col-name-n on non-table"
  | .tableRowN tbl idx => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let idxTy ← synthExpr Δ D tvars ΓK ΓR Γ idx
    match tblTy with
    | .table s =>
      if subCheck subCheckFuel idxTy .num then .ok (.row (s.withOrdered false))
      else .error "table-row-n index must be num"
    | _ => .error "table-row-n on non-table"
  | .tableCell tbl rowIdx col => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let rowIdxTy ← synthExpr Δ D tvars ΓK ΓR Γ rowIdx
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    match tblTy with
    | .table s =>
      if subCheck subCheckFuel rowIdxTy .num then
        match (match colTy with | .singStr k => lookupColKey s.entries k | _ => none) with
        | some t => .ok t
        | none =>
          match slushApartTy ΓK ΓR colTy s with
          | some u => .ok u
          | none =>
            if subCheck subCheckFuel colTy .str then
              match s.tail with
              | .slush u => .ok (schemaSlushRetTy s u)
              | _ => .error "table-cell dynamic lookup requires slush table"
            else .error "table-cell column must be string"
      else .error "table-cell row index must be num"
    | _ => .error "table-cell on non-table"
  | .tableCellIndex tbl rowIdx colIdx => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let rowIdxTy ← synthExpr Δ D tvars ΓK ΓR Γ rowIdx
    let colIdxTy ← synthExpr Δ D tvars ΓK ΓR Γ colIdx
    match tblTy with
    | .table s =>
      if subCheck subCheckFuel rowIdxTy .num && subCheck subCheckFuel colIdxTy .num then
        .ok (schemaAllColsTy s)
      else .error "table-cell-index indices must be num"
    | _ => .error "table-cell-index on non-table"
  | .tableRow tbl args => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    match tblTy with
    | .table (.mk es .closed true) =>
      checkArgList Δ D tvars ΓK ΓR Γ args (es.map Prod.snd)
      .ok (.row (.mk es .closed false))
    | _ => .error "table-row requires ordered closed table"
  | .tableEmpty tbl => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    match tblTy with
    | .table s => .ok (.table s)
    | _ => .error "table-empty on non-table"
  | .tableAddRow tbl row => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let rowTy ← synthExpr Δ D tvars ΓK ΓR Γ row
    match tblTy with
    | .table s =>
      if subCheck subCheckFuel rowTy (.row (s.withOrdered false)) then
        .ok (.table s)
      else .error "table-add-row schema mismatch"
    | _ => .error "table-add-row on non-table"
  | .tableStack t1 t2 => do
    let ty1 ← synthExpr Δ D tvars ΓK ΓR Γ t1
    let ty2 ← synthExpr Δ D tvars ΓK ΓR Γ t2
    match ty1, ty2 with
    | .table s1, .table s2 =>
      if subCheck subCheckFuel (.table s2) (.table s1) then
        .ok (.table s1)
      else if subCheck subCheckFuel (.table (s2.withOrdered false)) (.table (s1.withOrdered false)) then
        .ok (.table (s1.withOrdered false))
      else .error "table-stack schema mismatch"
    | _, _ => .error "table-stack on non-table"
  | .tableHConcat t1 t2 => do
    let ty1 ← synthExpr Δ D tvars ΓK ΓR Γ t1
    let ty2 ← synthExpr Δ D tvars ΓK ΓR Γ t2
    match ty1, ty2 with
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
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    let valsTy ← synthExpr Δ D tvars ΓK ΓR Γ valsTbl
    match tblTy, valsTy with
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
        if subCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u =>
            let slushTy := joinTyList [u, schemaAllColsTy s, schemaAllColsTy sv]
            .ok (.table (.mk [] (.slush slushTy) false))
          | _ => .error "table-replace-col dynamic requires slush table"
        else .error "table-replace-col invalid column or vals table"
    | _, _ => .error "table-replace-col on non-table"
  | .tableDrop tbl col => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let colTy ← synthExpr Δ D tvars ΓK ΓR Γ col
    match tblTy with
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
        if subCheck subCheckFuel colTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-drop dynamic requires slush table"
        else .error "table-drop column must be string"
    | _ => .error "table-drop on non-table"
  | .tableRename tbl oldCol newCol => do
    let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
    let oldTy ← synthExpr Δ D tvars ΓK ΓR Γ oldCol
    let newTy ← synthExpr Δ D tvars ΓK ΓR Γ newCol
    match tblTy with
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
        if subCheck subCheckFuel oldTy .str && subCheck subCheckFuel newTy .str then
          match s.tail with
          | .slush u => .ok (.table (.mk [] (.slush (schemaSlushRetTy s u)) false))
          | _ => .error "table-rename dynamic requires slush table"
        else .error "table-rename columns must be string"
    | _ => .error "table-rename on non-table"
  | .tableSelect tbl colsExprs =>
    if !colsExprs.isEmpty then do
      let tblTy ← synthExpr Δ D tvars ΓK ΓR Γ tbl
      let colTys ← synthTupleList Δ D tvars ΓK ΓR Γ colsExprs
      match tblTy with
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
    if WfTy Δ tvars ΓK ΓR ty && noSurfaceMeth ty then do
      let initTy ← synthExpr Δ D tvars ΓK ΓR Γ init
      if subCheck subCheckFuel initTy ty then .ok (.ref ty)
      else .error "alloc-ref initial value type mismatch"
    else .error "ill-formed alloc-ref type"
  | .allocUninit ty =>
    if WfTy Δ tvars ΓK ΓR ty && noSurfaceMeth ty then .ok (.ref ty)
    else .error "ill-formed alloc-uninit type"
  | .deref e => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    match eTy with
    | .ref ty => .ok ty
    | _ => .error "deref on non-ref type"
  | .setRef r v => do
    let rTy ← synthExpr Δ D tvars ΓK ΓR Γ r
    let vTy ← synthExpr Δ D tvars ΓK ΓR Γ v
    match rTy with
    | .ref ty =>
      if subCheck subCheckFuel vTy ty then .ok .nothing
      else .error "set-ref value type mismatch"
    | _ => .error "set-ref on non-ref type"
  | .arrVal _ => .error "forged arr-val in surface syntax"
  | .rawArrayLit elemTy elems =>
    if WfTy Δ tvars ΓK ΓR elemTy && noSurfaceMeth elemTy then do
      checkArgList Δ D tvars ΓK ΓR Γ elems (List.replicate elems.length elemTy)
      .ok (.rawArray elemTy)
    else .error "ill-formed raw-array-lit element type"
  | .rawArrayOf elemTy init count =>
    if WfTy Δ tvars ΓK ΓR elemTy && noSurfaceMeth elemTy then do
      let initTy ← synthExpr Δ D tvars ΓK ΓR Γ init
      let countTy ← synthExpr Δ D tvars ΓK ΓR Γ count
      if subCheck subCheckFuel initTy elemTy && subCheck subCheckFuel countTy .num then
        .ok (.rawArray elemTy)
      else .error "raw-array-of argument type mismatch"
    else .error "ill-formed raw-array-of element type"
  | .rawArrayGet arr idx => do
    let arrTy ← synthExpr Δ D tvars ΓK ΓR Γ arr
    let idxTy ← synthExpr Δ D tvars ΓK ΓR Γ idx
    match arrTy with
    | .rawArray elemTy =>
      if subCheck subCheckFuel idxTy .num then .ok elemTy
      else .error "raw-array-get index must be num"
    | _ => .error "raw-array-get on non-raw-array"
  | .rawArraySet arr idx val => do
    let arrTy ← synthExpr Δ D tvars ΓK ΓR Γ arr
    let idxTy ← synthExpr Δ D tvars ΓK ΓR Γ idx
    let valTy ← synthExpr Δ D tvars ΓK ΓR Γ val
    match arrTy with
    | .rawArray elemTy =>
      if subCheck subCheckFuel idxTy .num && subCheck subCheckFuel valTy elemTy then
        .ok (.rawArray elemTy)
      else .error "raw-array-set argument type mismatch"
    | _ => .error "raw-array-set on non-raw-array"
  | .rawArrayLen arr => do
    let arrTy ← synthExpr Δ D tvars ΓK ΓR Γ arr
    match arrTy with
    | .rawArray _ => .ok .num
    | _ => .error "raw-array-len on non-raw-array"
  | .adtCtor adtId varIdx tyArgs _ args =>
    match Δ[adtId]? with
    | some adt =>
      match adt.variants[varIdx]? with
      | some vdecl =>
        if tyArgs.length == adt.variances.length then
          if WfTyList Δ tvars ΓK ΓR tyArgs && noSurfaceMethList tyArgs then do
            checkArgList Δ D tvars ΓK ΓR Γ args (instantiateVariantFields vdecl tyArgs)
            .ok (.data adtId (adt.variances.zip tyArgs))
          else .error "ill-formed adt-ctor type arguments"
        else .error "adt-ctor type argument arity mismatch"
      | none => .error "adt-ctor variant index out of bounds"
    | none => .error "adt-ctor unknown adt id"
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    match Δ[adtId]? with
    | some adt =>
      if tyArgs.length == adt.variances.length then
        if WfTyList Δ tvars ΓK ΓR tyArgs && noSurfaceMethList tyArgs && WfTy Δ tvars ΓK ΓR retTy then do
          let sTy ← synthExpr Δ D tvars ΓK ΓR Γ scrut
          if subCheck subCheckFuel sTy (.data adtId (adt.variances.zip tyArgs)) then do
            checkCasesBranches Δ D tvars ΓK ΓR Γ adt tyArgs retTy branches
            checkCasesElse Δ D tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr
            .ok retTy
          else .error "cases scrutinee type mismatch"
        else .error "ill-formed cases types"
      else .error "cases type argument arity mismatch"
    | none => .error "cases unknown adt id"
  | .isAdt adtId e =>
    if adtId < Δ.length then do
      let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
      if noSurfaceMeth eTy then .ok .bool
      else .error "is-adt on bare method"
    else .error "is-adt unknown adt id"
  | .isVariant adtId varIdx e =>
    match Δ[adtId]? with
    | some adt =>
      if varIdx < adt.variants.length then do
        let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
        if noSurfaceMeth eTy then .ok .bool
        else .error "is-variant on bare method"
      else .error "is-variant unknown variant index"
    | none => .error "is-variant unknown adt id"
  | .asTag tag s e =>
    if validGroundTag Δ tag then do
      let sTy ← synthExpr Δ D tvars ΓK ΓR Γ s
      let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
      if noSurfaceMeth sTy && subCheck subCheckFuel eTy tag.toTy then
        .ok tag.toTy
      else .error "as-tag fallback type mismatch"
    else .error "as-tag invalid ground tag"
  | .app fn args => do
    let fnTy ← synthExpr Δ D tvars ΓK ΓR Γ fn
    match fnTy with
    | .arrow paramTys retTy =>
      checkArgList Δ D tvars ΓK ΓR Γ args paramTys
      .ok retTy
    | _ => .error "application of non-arrow type"
  | .primApp p args =>
    match isStructEq2Prim p with
    | some isNow =>
      match args with
      | [e1, e2] => do
        let t1 ← synthExpr Δ D tvars ΓK ΓR Γ e1
        let t2 ← synthExpr Δ D tvars ΓK ΓR Γ e2
        if (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) && noSurfaceMeth t1 && noSurfaceMeth t2 then
          .ok .bool
        else .error "structural equality prim requires unhooked non-method operand"
      | _ => .error "structural equality prim arity mismatch"
    | none =>
      match isStructWithin3Prim p with
      | some isNow =>
        match args with
        | [tol, e1, e2] => do
          let tolTy ← synthExpr Δ D tvars ΓK ΓR Γ tol
          let t1 ← synthExpr Δ D tvars ΓK ΓR Γ e1
          let t2 ← synthExpr Δ D tvars ΓK ΓR Γ e2
          if subCheck subCheckFuel tolTy .num &&
             (noEqualsHook Δ isNow t1 || noEqualsHook Δ isNow t2) &&
             noSurfaceMeth t1 && noSurfaceMeth t2 then
            .ok .bool
          else .error "structural within prim requires num tolerance and unhooked non-method operand"
        | _ => .error "structural within prim arity mismatch"
      | none => do
        let dp := δ_ty p
        checkArgList Δ D tvars ΓK ΓR Γ args dp.1
        .ok dp.2
  | .eqStep sId rId mId args =>
    if isEqStepAdt Δ sId rId mId then do
      checkArgList Δ D tvars ΓK ΓR Γ args [.top, .top, .bool, .num, .num]
      .ok (.data sId [])
    else .error "invalid eq-step protocol adts"
  | .let_ ty val body =>
    if WfTy Δ tvars ΓK ΓR ty then do
      let valTy ← synthExpr Δ D tvars ΓK ΓR Γ val
      if subCheck subCheckFuel valTy ty then
        synthExpr Δ D tvars ΓK ΓR (ty :: Γ) body
      else .error "let binding type mismatch"
    else .error "ill-formed let annotation"
  | .if_ cond tBr eBr => do
    let cTy ← synthExpr Δ D tvars ΓK ΓR Γ cond
    if subCheck subCheckFuel cTy .bool then
      let tTy ← synthExpr Δ D tvars ΓK ΓR Γ tBr
      let eTy ← synthExpr Δ D tvars ΓK ΓR Γ eBr
      if subCheck subCheckFuel tTy eTy then .ok eTy
      else if subCheck subCheckFuel eTy tTy then .ok tTy
      else .ok (.union tTy eTy)
    else .error "if condition must be bool"
  | .seq e1 e2 => do
    let _ ← synthExpr Δ D tvars ΓK ΓR Γ e1
    synthExpr Δ D tvars ΓK ΓR Γ e2
  | .sub e T =>
    if WfTy Δ tvars ΓK ΓR T then do
      let S ← synthExpr Δ D tvars ΓK ΓR Γ e
      if subCheck subCheckFuel S T then .ok T
      else .error "invalid subtype coercion"
    else .error "ill-formed target type in sub"
  | .tryCatch body handler => do
    let bTy ← synthExpr Δ D tvars ΓK ΓR Γ body
    let hTy ← synthExpr Δ D tvars ΓK ΓR Γ handler
    match hTy with
    | .arrow [p1, p2] rTy =>
      if subCheck subCheckFuel .str p1 && subCheck subCheckFuel .top p2 then
        if subCheck subCheckFuel bTy rTy then .ok rTy
        else if subCheck subCheckFuel rTy bTy then .ok bTy
        else .ok (.union bTy rTy)
      else .error "try-catch handler parameter type mismatch"
    | _ => .error "try-catch handler must be 2-arg arrow"
  | .raise e => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    if noSurfaceMeth eTy then .ok .bot
    else .error "raise on bare method"

def synthTupleList (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → Except String (List Ty)
  | [] => .ok []
  | e :: es => do
    let t ← synthExpr Δ D tvars ΓK ΓR Γ e
    let ts ← synthTupleList Δ D tvars ΓK ΓR Γ es
    .ok (t :: ts)

def synthFieldList (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (String × Expr) → Except String (List (String × Ty))
  | [] => .ok []
  | (k, e) :: fs => do
    let t ← synthExpr Δ D tvars ΓK ΓR Γ e
    let fts ← synthFieldList Δ D tvars ΓK ΓR Γ fs
    .ok ((k, t) :: fts)

def checkArgList (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List Expr → List Ty → Except String Unit
  | [], [] => .ok ()
  | e :: es, t :: ts => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ e
    if subCheck subCheckFuel eTy t then
      checkArgList Δ D tvars ΓK ΓR Γ es ts
    else .error "argument type mismatch"
  | _, _ => .error "argument arity mismatch"

def checkTableRows (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty) :
    List (List Expr) → List Ty → Except String Unit
  | [], _ => .ok ()
  | r :: rs, colTys => do
    checkArgList Δ D tvars ΓK ΓR Γ r colTys
    checkTableRows Δ D tvars ΓK ΓR Γ rs colTys

def checkRecBodies (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ_rec : List Ty)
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
      let bTy ← synthExpr Δ D tvars' ΓK' ΓR' (ps ++ Γ_rec') b
      if subCheck subCheckFuel bTy rt then
        checkRecBodies Δ D tvars ΓK ΓR Γ_rec restS bs
      else .error "recursive function body type mismatch"

def checkCasesBranches (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (adt : AdtDecl) (tyArgs : List Ty) (retTy : Ty) : List (Nat × Expr) → Except String Unit
  | [] => .ok ()
  | (vIdx, body) :: rest =>
    match adt.variants[vIdx]? with
    | some vdecl => do
      let bTy ← synthExpr Δ D tvars ΓK ΓR (instantiateVariantFields vdecl tyArgs ++ Γ) body
      if subCheck subCheckFuel bTy retTy then
        checkCasesBranches Δ D tvars ΓK ΓR Γ adt tyArgs retTy rest
      else .error "cases branch return type mismatch"
    | none => .error "cases branch variant index out of bounds"

def checkCasesElse (Δ : Adts) (D : Defs) (tvars : Nat) (ΓK ΓR : List (List ColKey)) (Γ : List Ty)
    (numVars : Nat) (branches : List (Nat × Expr)) (retTy : Ty) : Option Expr → Except String Unit
  | none =>
    if branchesCoverAll numVars branches then .ok ()
    else .error "non-exhaustive cases without else branch"
  | some elseE => do
    let eTy ← synthExpr Δ D tvars ΓK ΓR Γ elseE
    if subCheck subCheckFuel eTy retTy then .ok ()
    else .error "cases else branch type mismatch"
end

def checkDefList (Δ : Adts) (D : Defs) : List DefEntry → Except String Unit
  | [] => .ok ()
  | d :: ds =>
    if isVal d.body && checkInputAllocs Δ d.body && freeFrom 0 0 0 d.ty && WfTy Δ 0 [] [] d.ty then do
      let bTy ← synthExpr Δ D 0 [] [] [] d.body
      if subCheck subCheckFuel bTy d.ty then
        checkDefList Δ D ds
      else .error "def type mismatch"
    else .error "invalid def entry"

def checkProgram (p : Program) : Except String Unit :=
  if checkWfAdts p.adts && checkHooksInDefs p.adts p.defs && checkInputAllocs p.adts p.main &&
     freeFrom 0 0 0 p.mainTy && WfTy p.adts 0 [] [] p.mainTy then do
    checkDefList p.adts p.defs p.defs
    let mainActual ← synthExpr p.adts p.defs 0 [] [] [] p.main
    if subCheck subCheckFuel mainActual p.mainTy then
      .ok ()
    else .error "main expression type mismatch"
  else .error "ill-formed program declarations or annotations"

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
    ∀ {fs : List (String × Ty)},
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
    ∀ {fs : List (String × Ty)},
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
    (hsc : subCheck subCheckFuel S T = true) :
    HasType Δ D [] tvars ΓK ΓR Γ e T :=
  .t_subsumption he hfreeT (subCheck_sepSub hwfK hsepS hsepT hsc)

private theorem hasType_to_top {Δ : Adts} {D : Defs}
    {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {S : Ty}
    (hsepS : SepTy ΓK ΓR S = true)
    (hnmS : noSurfaceMeth S = true)
    (he : HasType Δ D [] tvars ΓK ΓR Γ e S) :
    HasType Δ D [] tvars ΓK ΓR Γ e .top :=
  .t_subsumption he rfl (.sep_top hsepS hnmS)

theorem sepTyFields_recExtend {ΓK ΓR : List (List ColKey)}
    {baseFs updTys : List (String × Ty)}
    (hb : SepTyFields ΓK ΓR baseFs = true)
    (hu : SepTyFields ΓK ΓR updTys = true) :
    SepTyFields ΓK ΓR (recExtendFields baseFs updTys) = true := by
  have hrep : ∀ {l : List (String × Ty)}, SepTyFields ΓK ΓR l = true →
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
  have happ : ∀ {l : List (String × Ty)}, SepTyFields ΓK ΓR l = true →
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
  have hmrg : ∀ {l1 l2 : List (String × Ty)},
      SepTyFields ΓK ΓR l1 = true → SepTyFields ΓK ΓR l2 = true →
      SepTyFields ΓK ΓR (l1 ++ l2) = true := by
    intro l1 l2 h1 h2
    induction l1 with
    | nil => exact h2
    | cons _ _ ih => simp [SepTyFields] at h1 ⊢; exact ⟨h1.1, ih h1.2⟩
  exact hmrg (hrep hb) (happ hu)

theorem distinctStrings_to_pairwiseLit (ΓK : List (List ColKey)) :
    ∀ {ss : List String}, distinctStrings ss = true → pairwiseKeyApart ΓK (ss.map ColKey.lit) = true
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

private theorem sepSchema_openRecExtend {ΓK ΓR : List (List ColKey)}
    {es : List (ColKey × Ty)} {tl : RowTail} {ord : Bool} {updTys : List (String × Ty)}
    (hs : SepSchema ΓK ΓR (.mk es tl ord) = true)
    (hnsl : !isSlushTail tl = true)
    (hdist : distinctStrings (updTys.map Prod.fst) = true)
    (hnm : noSurfaceMethFields updTys = true)
    (hsepU : SepTyFields ΓK ΓR updTys = true)
    (hap : checkNewOpenApart ΓK ΓR (.mk es tl ord) updTys = true) :
    SepSchema ΓK ΓR (.mk (openRecExtendEntries es updTys) tl false) = true := by
  have hpw_es : pairwiseKeyApart ΓK (es.map Prod.fst) = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.1
  have hnm_es : noSurfaceMethKeyFields es = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.1.2
  have hkf_es : SepKeyFields ΓK ΓR es = true := by
    simp only [SepSchema, Bool.and_eq_true] at hs; exact hs.1.1.2
  have hnm_lookup : ∀ {l : List (String × Ty)} {k : String} {u : Ty},
      noSurfaceMethFields l = true → lookupField l k = some u → noSurfaceMeth u = true := by
    intro l k u hn hl
    induction l with
    | nil => simp [lookupField] at hl
    | cons p rest ih =>
      simp [noSurfaceMethFields] at hn
      simp [lookupField] at hl
      split at hl
      · cases hl; exact hn.1
      · exact ih hn.2 hl
  have hrep_fst : ∀ (l : List (ColKey × Ty)), (replaceOpenEntries updTys l).map Prod.fst = l.map Prod.fst := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ck, t⟩
      cases ck with
      | lit k =>
        simp only [replaceOpenEntries]
        cases lookupField updTys k <;> simp [ih]
      | kvar i => simp [replaceOpenEntries, ih]
  have hrep_nm : ∀ {l : List (ColKey × Ty)}, noSurfaceMethKeyFields l = true →
      noSurfaceMethKeyFields (replaceOpenEntries updTys l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ck, t⟩
      simp [noSurfaceMethKeyFields] at hl
      cases ck with
      | lit k =>
        simp only [replaceOpenEntries]
        cases hlk : lookupField updTys k with
        | some u => simp [noSurfaceMethKeyFields, hnm_lookup hnm hlk, ih hl.2]
        | none => simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
      | kvar _ => simp [replaceOpenEntries, noSurfaceMethKeyFields, hl.1, ih hl.2]
  have hrep_kf : ∀ {l : List (ColKey × Ty)}, SepKeyFields ΓK ΓR l = true →
      SepKeyFields ΓK ΓR (replaceOpenEntries updTys l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨ck, t⟩
      simp [SepKeyFields] at hl
      cases ck with
      | lit k =>
        simp only [replaceOpenEntries]
        cases hlk : lookupField updTys k with
        | some u => simp [SepKeyFields, sepTy_of_lookupField hsepU hlk, ih hl.2]
        | none => simp [SepKeyFields, hl.1, ih hl.2]
      | kvar _ => simp [replaceOpenEntries, SepKeyFields, hl.1, ih hl.2]
  have happ_mem : ∀ {l : List (String × Ty)} {ck : ColKey} {u : Ty},
      checkNewOpenApart ΓK ΓR (.mk es tl ord) l = true →
      (ck, u) ∈ appendNewOpenEntries es l →
      ∃ k, ck = .lit k ∧ KeyApartFromSchema ΓK ΓR (.lit k) (.mk es tl false) = true ∧ k ∈ l.map Prod.fst := by
    intro l ck u ha hm
    induction l with
    | nil => cases hm
    | cons p rest ih =>
      rcases p with ⟨k0, u0⟩
      simp only [checkNewOpenApart, Schema.entries, Schema.withOrdered, Bool.and_eq_true] at ha
      simp only [appendNewOpenEntries] at hm
      cases hlk : lookupColKey es (.lit k0) with
      | some _ =>
        rw [hlk] at hm
        obtain ⟨k, hck, hka, hkm⟩ := ih ha.2 hm
        exact ⟨k, hck, hka, List.mem_cons_of_mem _ hkm⟩
      | none =>
        rw [hlk] at hm
        rw [hlk] at ha
        cases List.mem_cons.mp hm with
        | inl heq => cases heq; exact ⟨k0, rfl, ha.1, List.mem_cons_self⟩
        | inr hrest =>
          obtain ⟨k, hck, hka, hkm⟩ := ih ha.2 hrest
          exact ⟨k, hck, hka, List.mem_cons_of_mem _ hkm⟩
  have happ_pw : ∀ {l : List (String × Ty)},
      distinctStrings (l.map Prod.fst) = true →
      checkNewOpenApart ΓK ΓR (.mk es tl ord) l = true →
      pairwiseKeyApart ΓK ((appendNewOpenEntries es l).map Prod.fst) = true := by
    intro l hd ha
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k0, u0⟩
      simp only [List.map_cons, distinctStrings, Bool.and_eq_true] at hd
      simp only [checkNewOpenApart, Bool.and_eq_true] at ha
      simp only [appendNewOpenEntries]
      cases hlk : lookupColKey es (.lit k0) with
      | some _ => exact ih hd.2 ha.2
      | none =>
        simp only [List.map_cons, pairwiseKeyApart, Bool.and_eq_true, List.all_eq_true]
        refine ⟨?_, ih hd.2 ha.2⟩
        intro ck hck
        obtain ⟨⟨ck', u'⟩, hp', rfl⟩ := List.mem_map.mp hck
        obtain ⟨k', rfl, _, hkm⟩ := happ_mem ha.2 hp'
        simp only [KeyApart, bne_iff_ne]
        intro heq
        subst heq
        simp at hd
        obtain ⟨⟨_, u''⟩, hpu, rfl⟩ := List.mem_map.mp hkm
        exact hd.1 u'' hpu
  have happ_nm : ∀ {l : List (String × Ty)}, noSurfaceMethFields l = true →
      noSurfaceMethKeyFields (appendNewOpenEntries es l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k0, u0⟩
      simp [noSurfaceMethFields] at hl
      simp only [appendNewOpenEntries]
      cases lookupColKey es (.lit k0) with
      | some _ => exact ih hl.2
      | none => simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
  have happ_kf : ∀ {l : List (String × Ty)}, SepTyFields ΓK ΓR l = true →
      SepKeyFields ΓK ΓR (appendNewOpenEntries es l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k0, u0⟩
      simp [SepTyFields] at hl
      simp only [appendNewOpenEntries]
      cases lookupColKey es (.lit k0) with
      | some _ => exact ih hl.2
      | none => simp [SepKeyFields, hl.1, ih hl.2]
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
  have hpw_all : pairwiseKeyApart ΓK ((openRecExtendEntries es updTys).map Prod.fst) = true := by
    simp only [openRecExtendEntries, List.map_append]
    refine pairwiseKeyApart_append (by rw [hrep_fst]; exact hpw_es) (happ_pw hdist hap) ?_
    intro x hx y hy
    rw [hrep_fst] at hx
    obtain ⟨⟨kx, tx⟩, hpx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨ky, uy⟩, hpy, rfl⟩ := List.mem_map.mp hy
    obtain ⟨k', rfl, hka, _⟩ := happ_mem hap hpy
    simp only [KeyApartFromSchema, Schema.entries, Bool.and_eq_true, List.all_eq_true] at hka
    rw [keyApart_symm]
    exact hka.1 (kx, tx) hpx
  have hnm_all := hnm_app (hrep_nm hnm_es) (happ_nm hnm)
  have hkf_all := hkf_app (hrep_kf hkf_es) (happ_kf hsepU)
  cases tl with
  | slush _ => simp [isSlushTail] at hnsl
  | closed =>
    simp only [SepSchema, SepRowTail, Bool.and_eq_true]
    exact ⟨⟨⟨⟨hpw_all, hnm_all⟩, hkf_all⟩, trivial⟩, trivial⟩
  | rvar r =>
    simp only [SepSchema, SepRowTail, Bool.and_eq_true, List.all_eq_true] at hs ⊢
    refine ⟨⟨⟨⟨hpw_all, hnm_all⟩, hkf_all⟩, trivial⟩, rfl, ?_⟩
    intro p hp
    cases List.mem_append.mp hp with
    | inl hp1 =>
      have hfst : p.1 ∈ (replaceOpenEntries updTys es).map Prod.fst := List.mem_map.mpr ⟨p, hp1, rfl⟩
      rw [hrep_fst] at hfst
      obtain ⟨p0, hp0, heqk⟩ := List.mem_map.mp hfst
      rw [← heqk]
      exact hs.2.2 p0 hp0
    | inr hp2 =>
      rcases p with ⟨ck, u⟩
      obtain ⟨k', rfl, hka, _⟩ := happ_mem hap hp2
      simp only [KeyApartFromSchema, Schema.tail, Bool.and_eq_true] at hka
      exact hka.2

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

private theorem synthFieldList_fst {Δ : Adts} {D : Defs} {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} :
    ∀ {fs : List (String × Expr)} {fts : List (String × Ty)},
      synthFieldList Δ D tvars ΓK ΓR Γ fs = .ok fts → fts.map Prod.fst = fs.map Prod.fst
  | [], _, h => by unfold synthFieldList at h; cases h; rfl
  | (_, _) :: _, _, h => by
    unfold synthFieldList at h
    obtain ⟨_, _, hrest⟩ := bind_ok_inv h
    obtain ⟨_, hfs, hret⟩ := bind_ok_inv hrest
    cases hret
    simp [synthFieldList_fst hfs]

private theorem subCheck_singStr_str (k : ColKey) : subCheck subCheckFuel (.singStr k) .str = true := by
  simp [subCheckFuel, subCheck, tyEq, scStruct]

mutual
theorem synthExpr_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {e : Expr} {T : Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthExpr Δ D tvars ΓK ΓR Γ e = .ok T →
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
  | _, _, _, _, .lam paramTys body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfP
      obtain ⟨retTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      have hsepP := wfTyList_to_sepTyList hwfP
      have hfP := wfTyList_to_freeFrom hwfP
      obtain ⟨htB, hsepR⟩ := synthExpr_sound hwfΔ hwfK (sepTyList_append hsepP hsepΓ)
        (freeFromList_append hfP hfΓ) hbody
      exact ⟨.t_lam hsepP hfP htB, by simp [SepTy, hsepP, hsepR]⟩
    · cases h
  | tvars, ΓK, ΓR, Γ, .recLam sig bodies idx pArgs, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb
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
          have hwfSig := checkSigWf_to_wfTyList hsb.2
          have hsepSig := wfTyList_to_sepTyList hwfSig
          have hfSig := wfTyList_to_freeFrom hwfSig
          have hwfEntry := checkSigWf_getElem hsb.2 hidx
          have hrel := applyPolyArgs_to_rel happ
          have hfRes := freeFrom_applyPolyArgsRel (wfTy_to_freeFrom hwfEntry) hrel
          have hsepRes := sepTy_applyPolyArgs hwfK (wfTy_to_sepTy hwfEntry) happ
          have htB := checkRecBodies_sound hwfΔ hwfK (sepTyList_append hsepSig hsepΓ)
            (freeFromList_append hfSig hfΓ) hsb.2 hbodies
          exact ⟨.t_recLam hsb.1 hidx hsepSig hfSig hsepRes hfRes hrel htB, hsepRes⟩
    · cases h
  | _, _, _, _, .letrec sig bodies body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hsb
      simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      obtain ⟨_, hbodies, hbody⟩ := bind_ok_inv h
      have hwfSig := checkSigWf_to_wfTyList hsb.2
      have hsepSig := wfTyList_to_sepTyList hwfSig
      have hfSig := wfTyList_to_freeFrom hwfSig
      have htBs := checkRecBodies_sound hwfΔ hwfK (sepTyList_append hsepSig hsepΓ)
        (freeFromList_append hfSig hfΓ) hsb.2 hbodies
      obtain ⟨htB, hsepT⟩ := synthExpr_sound hwfΔ hwfK (sepTyList_append hsepSig hsepΓ)
        (freeFromList_append hfSig hfΓ) hbody
      exact ⟨.t_letrec hsb.1 hsepSig hfSig htBs htB, hsepT⟩
    · cases h
  | _, _, _, _, .methVal selfTy ps body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨retTy, hbody, hret⟩ := bind_ok_inv h
      cases hret
      have hsepS := wfTy_to_sepTy hwf.1.1
      have hsepP := wfTyList_to_sepTyList hwf.2
      have hfS := wfTy_to_freeFrom hwf.1.1
      have hfP := wfTyList_to_freeFrom hwf.2
      have hsepΓ' : SepTyList _ _ (ps ++ [selfTy] ++ _) = true :=
        sepTyList_append (sepTyList_append hsepP (by simp [SepTyList, hsepS])) hsepΓ
      have hfΓ' : freeFromList _ _ _ (ps ++ [selfTy] ++ _) = true :=
        freeFromList_append (freeFromList_append hfP (by simp [freeFromList, hfS])) hfΓ
      obtain ⟨htB, hsepR⟩ := synthExpr_sound hwfΔ hwfK hsepΓ' hfΓ' hbody
      exact ⟨.t_methVal hsepS hwf.1.2 hsepP hfS hfP htB, by simp [SepTy, hsepS, hsepP, hsepR]⟩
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
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨fnTy, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE, hsepFn⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      cases fnTy with
      | forall_ bodyTy =>
        cases hrest
        have hsepA := wfTy_to_sepTy hwf.1
        exact ⟨.t_tyApp htE hsepA (wfTy_to_freeFrom hwf.1) hwf.2,
          sepTy_substTy0 hwfK hsepA hwf.2 hsepFn⟩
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
      obtain ⟨fnTy, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE, hsepFn⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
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
    · rename_i hsch
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsch
      obtain ⟨fnTy, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE, hsepFn⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      cases fnTy with
      | forallRow avoid bodyTy =>
        simp only at hrest
        split at hrest
        · rename_i hap
          cases hrest
          have hsepSch := wfSchema_to_sepSchema hsch.1
          exact ⟨.t_rowApp htE hsepSch (wfSchema_to_freeFromSchema hsch.1) hsch.2 hap,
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
      · rename_i hwf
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
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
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
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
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
  | _, ΓK, ΓR, _, .recExtend lateMeths base updates, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hdist
      obtain ⟨baseTy, hbase, hrest⟩ := bind_ok_inv h
      obtain ⟨updTys, hupds, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htBase, hsepBase⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hbase
      obtain ⟨htUpds, hsepUpds⟩ := synthFieldList_sound hwfΔ hwfK hsepΓ hfΓ hupds
      have hdistU : distinctStrings (updTys.map Prod.fst) = true := by
        rwa [synthFieldList_fst hupds]
      cases baseTy with
      | record baseFs =>
        simp only at hrest2
        split at hrest2
        · rename_i hkept
          simp only [Bool.and_eq_true] at hkept
          cases hrest2
          exact ⟨.t_recExtend_rec hkept.1.1 hdist hkept.1.2 hkept.2 htBase htUpds,
            sepTyFields_recExtend hsepBase hsepUpds⟩
        · cases hrest2
      | openRec s =>
        rcases s with ⟨es, tl, ord⟩
        simp only at hrest2
        split at hrest2
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases hrest2
          cases lateMeths with
          | cons _ _ => cases hc.1.1.1
          | nil =>
            exact ⟨.t_recExtend_open hdist hc.1.1.2 hsepBase hsepUpds hc.2 htBase htUpds,
              sepSchema_openRecExtend hsepBase hc.1.2 hdistU hc.1.1.2 hsepUpds hc.2⟩
        · cases hrest2
      | _ => cases hrest2
    · cases h
  | tvars, ΓK, ΓR, _, .getField e k, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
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
          exact ⟨.t_getField htE hlk hnm, sepTy_of_lookupField hsepE hlk⟩
        · cases t with
          | meth selfTy ps r =>
            simp only at hrest
            split at hrest
            · rename_i hvself
              cases hrest
              have hm_sep := sepTy_of_lookupField hsepE hlk
              have hm_ff := freeFrom_of_lookupField hfE hlk
              simp [SepTy] at hm_sep
              simp [freeFrom] at hm_ff
              have hfArr : freeFrom tvars ΓK.length ΓR.length (.arrow ps r) = true := by
                simp [freeFrom, hm_ff.1.2, hm_ff.2]
              exact ⟨t_getField_meth hwfK hsepE hfArr htE hlk hvself,
                by simp [SepTy, hm_sep.1.2, hm_sep.2]⟩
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
          have hffk : freeFromKeyFields tvars ΓK.length ΓR.length s.entries = true := by
            cases s; simp [freeFrom, freeFromSchema] at hfE; exact hfE.1
          exact ⟨t_getField_open hsepE (freeFrom_of_lookupColKey hffk hlk) htE hlk hnm,
            sepTy_of_lookupColKey hkf hlk⟩
        · cases hrest
    | _ => cases hrest
  | tvars, ΓK, ΓR, _, .getFieldDirect e k, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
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
        have hnmK : ∀ {l : List (String × Ty)}, noSurfaceMethFields l = true →
            noSurfaceMethKeyFields (l.map (fun (k, t) => (.lit k, t))) = true := by
          intro l hl
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [noSurfaceMethFields] at hl; simp [noSurfaceMethKeyFields, hl.1, ih hl.2]
        have hkfK : ∀ {l : List (String × Ty)}, SepTyFields ΓK ΓR l = true →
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
    obtain ⟨rowTy, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow, hsepRow⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases rowTy with
    | row s =>
      simp only at hrest2
      have hkf : SepKeyFields ΓK ΓR s.entries = true := by
        cases s; simp only [SepTy, SepSchema, Bool.and_eq_true] at hsepRow; exact hsepRow.1.1.2
      have hslush_case :
          (if subCheck subCheckFuel colTy .str then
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
              if subCheck subCheckFuel colTy .str then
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
    obtain ⟨rowTy, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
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
    obtain ⟨rowTy, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨htRow, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    cases rowTy with
    | row s => cases hrest; exact ⟨.t_rowColCount htRow, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .rowColNameN row idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htRow, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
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
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨_, hrows, hret⟩ := bind_ok_inv h
      cases hret
      have hsepH := wfTyList_to_sepTyList hc.1.2
      have hfH := wfTyList_to_freeFrom hc.1.2
      have htRows := checkTableRows_sound hwfΔ hwfK hsepΓ hfΓ hsepH hfH hrows
      have hfst : ∀ {cs : List String} {ts : List Ty}, cs.length = ts.length →
          ((cs.zip ts).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst = cs.map ColKey.lit := by
        intro cs ts hlen
        induction cs generalizing ts with
        | nil => rfl
        | cons c cs' ih =>
          cases ts with
          | nil => cases hlen
          | cons t ts' => simp [ih (Nat.succ.inj hlen)]
      have hnmZ : ∀ {cs : List String} {ts : List Ty}, noSurfaceMethList ts = true →
          noSurfaceMethKeyFields ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
        intro cs ts hn
        induction cs generalizing ts with
        | nil => rfl
        | cons _ _ ih =>
          cases ts with
          | nil => rfl
          | cons _ _ => simp [noSurfaceMethList] at hn; simp [noSurfaceMethKeyFields, hn.1, ih hn.2]
      have hkfZ : ∀ {cs : List String} {ts : List Ty}, SepTyList ΓK ΓR ts = true →
          SepKeyFields ΓK ΓR ((cs.zip ts).map (fun (c, t) => (.lit c, t))) = true := by
        intro cs ts hs
        induction cs generalizing ts with
        | nil => rfl
        | cons _ _ ih =>
          cases ts with
          | nil => rfl
          | cons _ _ => simp [SepTyList] at hs; simp [SepKeyFields, hs.1, ih hs.2]
      have hpw : pairwiseKeyApart ΓK (((cols.zip hintTys).map (fun (c, t) => (ColKey.lit c, t))).map Prod.fst) = true := by
        rw [hfst hc.1.1.2]
        exact distinctStrings_to_pairwiseLit ΓK hc.1.1.1
      exact ⟨.t_tableLit hc.1.1.1 hc.1.1.2 hsepH hfH hc.2 htRows, by
        simp only [SepTy, SepSchema, SepRowTail, Bool.and_eq_true]
        exact ⟨⟨⟨⟨hpw, hnmZ hc.2⟩, hkfZ hsepH⟩, trivial⟩, trivial⟩⟩
    · cases h
  | _, _, _, _, .tableEmpty1 col valTy, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfV
      simp only [Bool.and_eq_true] at hwfV
      obtain ⟨colTy, hcol, hrest⟩ := bind_ok_inv h
      obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
      have hsepV := wfTy_to_sepTy hwfV.1
      have hfV := wfTy_to_freeFrom hwfV.1
      cases colTy with
      | singStr k =>
        cases hrest
        exact ⟨.t_tableEmpty1_static hsepV hfV hwfV.2 htCol,
          by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hwfV.2, hsepV]⟩
      | _ =>
        simp only at hrest
        split at hrest
        · rename_i hsc
          cases hrest
          exact ⟨.t_tableEmpty1_slush hsepV hfV hwfV.2 (hasType_subCheck hwfK hsepCol rfl rfl htCol hsc),
            by simp [SepTy, SepSchema, pairwiseKeyApart, noSurfaceMethKeyFields, SepKeyFields, SepRowTail, hwfV.2, hsepV]⟩
        · cases hrest
    · cases h
  | _, _, _, _, .tableEmptyFromRow row, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rowTy, hrow, hrest⟩ := bind_ok_inv h
    obtain ⟨htRow, hsepRow⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hrow
    cases rowTy with
    | row s => cases hrest; exact ⟨.t_tableEmptyFromRow htRow, sepSchema_withOrdered hsepRow⟩
    | _ => cases hrest
  | _, _, _, _, .tableLen tbl, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    cases tblTy with
    | table _ => cases hrest; exact ⟨.t_tableLen htTbl, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .tableColCount tbl, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    cases tblTy with
    | table _ => cases hrest; exact ⟨.t_tableColCount htTbl, rfl⟩
    | _ => cases hrest
  | _, _, _, _, .tableColNameN tbl idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hidx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowIdxTy, hridx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨colTy, hcol, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
            (if subCheck subCheckFuel colTy .str then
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
                if subCheck subCheckFuel colTy .str then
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowIdxTy, hridx, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨colIdxTy, hcidx, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    cases tblTy with
    | table s => cases hrest; exact ⟨.t_tableEmpty htTbl, hsepTbl⟩
    | _ => cases hrest
  | tvars, ΓK, ΓR, Γ, .tableAddRow tbl row, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨rowTy, hrow, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    obtain ⟨ty1, ht1, hrest⟩ := bind_ok_inv h
    obtain ⟨ty2, ht2, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨h1, hsep1⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht1
    obtain ⟨h2, hsep2⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht2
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
    obtain ⟨ty1, ht1, hrest⟩ := bind_ok_inv h
    obtain ⟨ty2, ht2, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨h1, hsep1⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht1
    obtain ⟨h2, hsep2⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ht2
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨valsTy, hvals, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    obtain ⟨htVals, hsepVals⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hvals
    cases tblTy with
    | table s =>
      cases valsTy with
      | table sv =>
        have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
        have hfVals : freeFromSchema tvars ΓK.length ΓR.length sv = true := hasType_freeFrom htVals hfΓ
        have hslush_mk : ∀ (u : Ty) (sv0 : Schema),
            s.tail = .slush u →
            sv0.entries = sv.entries → sv0.tail = sv.tail →
            subCheck subCheckFuel colTy .str = true →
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
            (if subCheck subCheckFuel colTy .str then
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨colTy, hcol, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htCol, hsepCol⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hcol
    cases tblTy with
    | table s =>
      have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
      have hslush_drop : ∀ (u : Ty), s.tail = .slush u → subCheck subCheckFuel colTy .str = true →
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
    obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
    obtain ⟨oldTy, hold, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨newTy, hnew, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
    obtain ⟨htOld, hsepOld⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hold
    obtain ⟨htNew, hsepNew⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hnew
    cases tblTy with
    | table s =>
      have hfTbl : freeFromSchema tvars ΓK.length ΓR.length s = true := hasType_freeFrom htTbl hfΓ
      have hslush_ren : ∀ (u : Ty), s.tail = .slush u →
          subCheck subCheckFuel oldTy .str = true →
          subCheck subCheckFuel newTy .str = true →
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
          (if subCheck subCheckFuel oldTy .str && subCheck subCheckFuel newTy .str then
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
      obtain ⟨tblTy, htbl, hrest⟩ := bind_ok_inv h
      obtain ⟨colTys, hcols, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htTbl, hsepTbl⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ htbl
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
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨initTy, hi, hrest⟩ := bind_ok_inv h
      obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
      split at hrest
      · rename_i hsub
        cases hrest
        have hsepT := wfTy_to_sepTy hwf.1
        have hfT := wfTy_to_freeFrom hwf.1
        exact ⟨.t_allocRef hsepT hfT hwf.2 (hasType_subCheck hwfK hsepI hsepT hfT htI hsub), hsepT⟩
      · cases hrest
    · cases h
  | _, _, _, _, .allocUninit ty, _, _, _, _, _, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      cases h
      have hsepT := wfTy_to_sepTy hwf.1
      have hfT := wfTy_to_freeFrom hwf.1
      exact ⟨.t_allocUninit hsepT hfT hwf.2, hsepT⟩
    · cases h
  | _, _, _, _, .deref e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
    obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
    cases eTy with
    | ref ty => cases hrest; exact ⟨.t_deref htE, hsepE⟩
    | _ => cases hrest
  | tvars, ΓK, ΓR, _, .setRef r v, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨rTy, hr, hrest⟩ := bind_ok_inv h
    obtain ⟨vTy, hv, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htR, hsepR⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hr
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
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
      cases hret
      have hsepT := wfTy_to_sepTy hwf.1
      have hfT := wfTy_to_freeFrom hwf.1
      have hsepRep : ∀ n, SepTyList ΓK ΓR (List.replicate n elemTy) = true := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp [List.replicate, SepTyList, hsepT, ih]
      have hfRep : ∀ n, freeFromList tvars ΓK.length ΓR.length (List.replicate n elemTy) = true := by
        intro n; induction n with
        | zero => rfl
        | succ m ih => simp [List.replicate, freeFromList, hfT, ih]
      exact ⟨.t_rawArrayLit hsepT hfT hwf.2
        (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ (hsepRep elems.length) (hfRep elems.length) hargs), hsepT⟩
    · cases h
  | _, ΓK, ΓR, _, .rawArrayOf elemTy init count, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwf
      simp only [Bool.and_eq_true] at hwf
      obtain ⟨initTy, hi, hrest⟩ := bind_ok_inv h
      obtain ⟨countTy, hc, hrest2⟩ := bind_ok_inv hrest
      obtain ⟨htI, hsepI⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hi
      obtain ⟨htC, hsepC⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hc
      split at hrest2
      · rename_i hsub
        simp only [Bool.and_eq_true] at hsub
        cases hrest2
        have hsepT := wfTy_to_sepTy hwf.1
        have hfT := wfTy_to_freeFrom hwf.1
        exact ⟨.t_rawArrayOf hsepT hfT hwf.2
          (hasType_subCheck hwfK hsepI hsepT hfT htI hsub.1)
          (hasType_subCheck hwfK hsepC rfl rfl htC hsub.2), hsepT⟩
      · cases hrest2
    · cases h
  | _, _, _, _, .rawArrayGet arr idx, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨arrTy, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hi, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨htA, hsepA⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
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
    obtain ⟨arrTy, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨idxTy, hi, hrest2⟩ := bind_ok_inv hrest
    obtain ⟨valTy, hv, hrest3⟩ := bind_ok_inv hrest2
    obtain ⟨htA, hsepA⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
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
    obtain ⟨arrTy, ha, hrest⟩ := bind_ok_inv h
    obtain ⟨htA, _⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ ha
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
          · rename_i hwf
            simp only [Bool.and_eq_true] at hwf
            obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
            cases hret
            have hsepA := wfTyList_to_sepTyList hwf.1
            have hfA := wfTyList_to_freeFrom hwf.1
            have hadt_wf : checkAdtWf Δ adt = true :=
              List.all_eq_true.mp hwfΔ adt (List.mem_of_getElem? hadt)
            have hvdecl_wf : checkVariantWf Δ adt.variances vdecl = true := by
              simp [checkAdtWf] at hadt_wf
              exact hadt_wf.1.2 vdecl (List.mem_of_getElem? hvar)
            have hfields_wf : ∀ p ∈ vdecl.fields, WfTy Δ adt.variances.length [] [] p.2 = true := by
              simp [checkVariantWf] at hvdecl_wf
              intro p hp
              exact (hvdecl_wf.2 p.1 p.2 hp).1.1
            have hsepInst := sepTyList_substTyList_any hwfK hsepA hwf.2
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
            exact ⟨.t_adtCtor hadt hvar hlen hsepA hfA hwf.2 htArgs, hsepZip hsepA⟩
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
        · rename_i hwf
          simp only [Bool.and_eq_true] at hwf
          obtain ⟨sTy, hscrut, hrest⟩ := bind_ok_inv h
          obtain ⟨htScrut0, hsepScrut0⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hscrut
          split at hrest
          · rename_i hsubS
            obtain ⟨_, hbrs, hrest2⟩ := bind_ok_inv hrest
            obtain ⟨_, helse, hret⟩ := bind_ok_inv hrest2
            cases hret
            have hsepA := wfTyList_to_sepTyList hwf.1.1
            have hfA := wfTyList_to_freeFrom hwf.1.1
            have hsepR := wfTy_to_sepTy hwf.2
            have hfR := wfTy_to_freeFrom hwf.2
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
            have htBrs := checkCasesBranches_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hwf.1.2 hsepR hfR hbrs
            exact ⟨checkCasesElse_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hwf.1.2 hsepR hfR htScrut htBrs helse,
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
    obtain ⟨fnTy, hfn, hrest⟩ := bind_ok_inv h
    obtain ⟨htFn, hsepFn⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hfn
    cases fnTy with
    | arrow paramTys retTy =>
      obtain ⟨_, hargs, hret⟩ := bind_ok_inv hrest
      cases hret
      have hfFn := hasType_freeFrom htFn hfΓ
      simp [SepTy] at hsepFn
      simp [freeFrom] at hfFn
      exact ⟨.t_app htFn (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepFn.1 hfFn.1 hargs), hsepFn.2⟩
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
  | _, _, _, _, .let_ ty val body, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    split at h
    · rename_i hwfT
      obtain ⟨valTy, hval, hrest⟩ := bind_ok_inv h
      obtain ⟨htVal, hsepVal⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hval
      split at hrest
      · rename_i hsub
        have hsepT := wfTy_to_sepTy hwfT
        have hfT := wfTy_to_freeFrom hwfT
        obtain ⟨htBody, hsepBody⟩ := synthExpr_sound hwfΔ hwfK
          (by simp [SepTyList, hsepT, hsepΓ])
          (by simp [freeFromList, hfT, hfΓ])
          hrest
        exact ⟨.t_let hsepT hfT (hasType_subCheck hwfK hsepVal hsepT hfT htVal hsub) htBody, hsepBody⟩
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
    · rename_i hwfU
      obtain ⟨S, he, hrest⟩ := bind_ok_inv h
      obtain ⟨htE, hsepS⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      split at hrest
      · rename_i hsub
        cases hrest
        have hsepU := wfTy_to_sepTy hwfU
        exact ⟨.t_sub htE (wfTy_to_freeFrom hwfU) (subCheck_sepSub hwfK hsepS hsepU hsub),
          hsepU⟩
      · cases hrest
    · cases h
  | tvars, ΓK, ΓR, _, .tryCatch body handler, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨bTy, hbody, hrest1⟩ := bind_ok_inv h
    obtain ⟨hTy, hhdl, hrest2⟩ := bind_ok_inv hrest1
    obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hbody
    obtain ⟨htH, hsepH⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ hhdl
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
                .cons (subCheck_sepSub hwfK rfl hsepP1 hdom.1)
                  (.cons (subCheck_sepSub hwfK rfl hsepP2 hdom.2) .nil)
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
                      (.sep_arrow hparamSub (subCheck_sepSub hwfK hsepR hsepB hsubRB))),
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
    | num | str | singStr _ | bool | nothing | top | bot | tvar _ | meth _ _ _
    | forall_ _ | forallKey _ _ | forallRow _ _ | mu _ | tuple _ | record _
    | openRec _ | table _ | row _ | ref _ | rawArray _ | data _ _ | union _ _ => cases hrest2
  | _, _, _, _, .raise e, _, hwfΔ, hwfK, hsepΓ, hfΓ, h => by
    unfold synthExpr at h
    obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
    split at hret
    · rename_i hnmE
      cases hret
      obtain ⟨htE, hsepE⟩ := synthExpr_sound hwfΔ hwfK hsepΓ hfΓ he
      exact ⟨.t_raise (hasType_to_top hsepE hnmE htE), rfl⟩
    · cases hret

theorem synthTupleList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthTupleList Δ D tvars ΓK ΓR Γ es = .ok ts →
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

theorem synthFieldList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty}
      {fs : List (String × Expr)} {fts : List (String × Ty)},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      synthFieldList Δ D tvars ΓK ΓR Γ fs = .ok fts →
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

theorem checkArgList_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {es : List Expr} {ts : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      SepTyList ΓK ΓR ts = true →
      freeFromList tvars ΓK.length ΓR.length ts = true →
      checkArgList Δ D tvars ΓK ΓR Γ es ts = .ok () →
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

theorem checkTableRows_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ : List Ty} {rows : List (List Expr)} {colTys : List Ty},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ = true →
      freeFromList tvars ΓK.length ΓR.length Γ = true →
      SepTyList ΓK ΓR colTys = true →
      freeFromList tvars ΓK.length ΓR.length colTys = true →
      checkTableRows Δ D tvars ΓK ΓR Γ rows colTys = .ok () →
      HasTypeRows Δ D [] tvars ΓK ΓR Γ rows colTys
  | _, _, _, _, [], _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _ :: _, _, hwfΔ, hwfK, hsepΓ, hfΓ, hsepC, hfC, h => by
    unfold checkTableRows at h
    obtain ⟨_, hr, hrs⟩ := bind_ok_inv h
    exact .cons (checkArgList_sound hwfΔ hwfK hsepΓ hfΓ hsepC hfC hr)
      (checkTableRows_sound hwfΔ hwfK hsepΓ hfΓ hsepC hfC hrs)

theorem checkRecBodies_sound {Δ : Adts} {D : Defs} :
    ∀ {tvars : Nat} {ΓK ΓR : List (List ColKey)} {Γ_rec : List Ty} {ss : List RecSig} {bs : List Expr},
      WfAdts Δ →
      WfKeyCtx ΓK = true →
      SepTyList ΓK ΓR Γ_rec = true →
      freeFromList tvars ΓK.length ΓR.length Γ_rec = true →
      checkSigWf Δ tvars ΓK ΓR ss = true →
      checkRecBodies Δ D tvars ΓK ΓR Γ_rec ss bs = .ok () →
      HasTypeBodies Δ D [] tvars ΓK ΓR Γ_rec ss bs
  | _, _, _, _, [], [], _, _, _, _, _, _ => .nil
  | _, _, _, _, _ :: _, [], _, _, _, _, _, h => by simp [checkRecBodies] at h
  | _, _, _, _, [], _ :: _, _, _, _, _, _, h => by simp [checkRecBodies] at h
  | tvars, ΓK, ΓR, Γ_rec, (pbs, ps, rt) :: restS, _ :: _, hwfΔ, hwfK, hsepΓ, hfΓ, hsig, h => by
    unfold checkRecBodies at h
    simp only [checkSigWf, Bool.and_eq_true] at hsig
    have hctx : (let (tvars', ΓK', ΓR', _) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
                 WfTyList Δ tvars' ΓK' ΓR' ps && WfTy Δ tvars' ΓK' ΓR' rt) = true := by
      rw [enterPolyBinders_ctx_indep (Γ2 := [])]
      simp [hsig.1.2.1, hsig.1.2.2]
    have hpres := enterPolyBinders_preserves hwfK hsepΓ hfΓ hsig.1.1
    cases hep : enterPolyBinders tvars ΓK ΓR Γ_rec pbs with
    | mk tvars' restP =>
      rcases restP with ⟨ΓK', ΓR', Γ_rec'⟩
      rw [hep] at hctx hpres
      simp only [Bool.and_eq_true] at hctx
      simp only [hep] at h
      obtain ⟨_, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        have hsepPs := wfTyList_to_sepTyList hctx.1
        have hfPs := wfTyList_to_freeFrom hctx.1
        obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hpres.1
          (sepTyList_append hsepPs hpres.2.1)
          (freeFromList_append hfPs hpres.2.2)
          hb
        exact .cons hsig.1.1
          (by rw [hep]; exact hasType_subCheck hpres.1 hsepB (wfTy_to_sepTy hctx.2) (wfTy_to_freeFrom hctx.2) htB hsub)
          (checkRecBodies_sound hwfΔ hwfK hsepΓ hfΓ hsig.2 hrest)
      · cases hrest

theorem checkCasesBranches_sound {Δ : Adts} {D : Defs} :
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
      checkCasesBranches Δ D tvars ΓK ΓR Γ adt tyArgs retTy branches = .ok () →
      HasTypeBranches Δ D [] tvars ΓK ΓR Γ adt tyArgs retTy branches
  | _, _, _, _, _, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _ => .nil
  | _, _, _, _, _, adt, tyArgs, _, (vIdx, _) :: _, hwfΔ, hwfK, hsepΓ, hfΓ, hadt, hlen, hsepA, hfA, hnmA, hsepR, hfR, h => by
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
        obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ hwfK
          (sepTyList_append hsepInst hsepΓ)
          (freeFromList_append hfInst hfΓ)
          hb
        exact .cons hvar (hasType_subCheck hwfK hsepB hsepR hfR htB hsub)
          (checkCasesBranches_sound hwfΔ hwfK hsepΓ hfΓ hadt hlen hsepA hfA hnmA hsepR hfR hrest)
      · cases hrest

theorem checkCasesElse_sound {Δ : Adts} {D : Defs} :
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
      checkCasesElse Δ D tvars ΓK ΓR Γ adt.variants.length branches retTy elseBr = .ok () →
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

private theorem checkDefList_sound {Δ : Adts} {D : Defs} (hwfΔ : WfAdts Δ) :
    ∀ {ds : List DefEntry}, checkDefList Δ D ds = .ok () →
      ∀ d ∈ ds,
        isVal d.body = true ∧
        freeFrom 0 0 0 d.ty = true ∧
        WfTy Δ 0 [] [] d.ty = true ∧
        HasType Δ D [] 0 [] [] [] d.body d.ty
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
          obtain ⟨htB, hsepB⟩ := synthExpr_sound hwfΔ rfl rfl rfl hb
          exact ⟨hcond.1.1.1, hcond.1.2, hcond.2,
            hasType_subCheck rfl hsepB (wfTy_to_sepTy hcond.2) hcond.1.2 htB hsub⟩
        | inr hmem =>
          exact checkDefList_sound hwfΔ hrest d hmem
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
      obtain ⟨htM, hsepM⟩ := synthExpr_sound hp.1.1.1.1 rfl rfl rfl hmain
      exact ⟨hp.1.1.1.1, checkHooksInDefs_sound hp.1.1.1.2, checkDefList_sound hp.1.1.1.1 hdefs, hp.1.2, hp.2,
        hasType_subCheck rfl hsepM (wfTy_to_sepTy hp.2) hp.1.2 htM hsub⟩
    · cases hsubB
  · cases h

theorem synthCheck_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p :=
  checkProgram_sound h

end StaticPyret
