import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.DynSyntax
import StaticPyret.Prim

namespace StaticPyret

def branchArity (Δ : Adts) (adtId varIdx : Nat) : Nat :=
  match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
  | some vd => vd.fields.length
  | none => 0

def liftRen (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else k + ρ (i - k)

mutual
def dynRename (Δ : Adts) (ρ : Nat → Nat) : DynExpr → DynExpr
  | .bvar i => .bvar (ρ i)
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam arity body => .lam arity (dynRename Δ (liftRen arity ρ) body)
  | .recLam arities bodies idx =>
    .recLam arities (dynRenameBodies Δ arities arities.length ρ bodies) idx
  | .letrec arities bodies body =>
    .letrec arities (dynRenameBodies Δ arities arities.length ρ bodies)
      (dynRename Δ (liftRen arities.length ρ) body)
  | .methVal fnBody => .methVal (dynRename Δ (liftRen 1 ρ) fnBody)
  | .tuple alloc es => .tuple alloc (dynRenameExprs Δ ρ es)
  | .tupleGet e idx => .tupleGet (dynRename Δ ρ e) idx
  | .record alloc fs => .record alloc (dynRenameFields Δ ρ fs)
  | .recExtend base updates => .recExtend (dynRename Δ ρ base) (dynRenameFields Δ ρ updates)
  | .getField e k => .getField (dynRename Δ ρ e) k
  | .getFieldDirect e k => .getFieldDirect (dynRename Δ ρ e) k
  | .rowLit alloc fs => .rowLit alloc (dynRenameFields Δ ρ fs)
  | .rowLit1 col val => .rowLit1 (dynRename Δ ρ col) (dynRename Δ ρ val)
  | .rowGet row col => .rowGet (dynRename Δ ρ row) (dynRename Δ ρ col)
  | .rowHas row col => .rowHas (dynRename Δ ρ row) (dynRename Δ ρ col)
  | .rowColCount row => .rowColCount (dynRename Δ ρ row)
  | .rowColNameN row idx => .rowColNameN (dynRename Δ ρ row) (dynRename Δ ρ idx)
  | .tableLit alloc cols rows => .tableLit alloc cols (dynRenameRows Δ ρ rows)
  | .tableEmpty1 col => .tableEmpty1 (dynRename Δ ρ col)
  | .tableEmptyFromRow row => .tableEmptyFromRow (dynRename Δ ρ row)
  | .tableLen tbl => .tableLen (dynRename Δ ρ tbl)
  | .tableColCount tbl => .tableColCount (dynRename Δ ρ tbl)
  | .tableColNameN tbl idx => .tableColNameN (dynRename Δ ρ tbl) (dynRename Δ ρ idx)
  | .tableRowN tbl idx => .tableRowN (dynRename Δ ρ tbl) (dynRename Δ ρ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (dynRename Δ ρ tbl) (dynRename Δ ρ rowIdx) (dynRename Δ ρ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (dynRename Δ ρ tbl) (dynRename Δ ρ rowIdx) (dynRename Δ ρ colIdx)
  | .tableRow tbl args => .tableRow (dynRename Δ ρ tbl) (dynRenameExprs Δ ρ args)
  | .tableEmpty tbl => .tableEmpty (dynRename Δ ρ tbl)
  | .tableAddRow tbl row => .tableAddRow (dynRename Δ ρ tbl) (dynRename Δ ρ row)
  | .tableStack t1 t2 => .tableStack (dynRename Δ ρ t1) (dynRename Δ ρ t2)
  | .tableHConcat t1 t2 => .tableHConcat (dynRename Δ ρ t1) (dynRename Δ ρ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (dynRename Δ ρ tbl) (dynRename Δ ρ col) (dynRename Δ ρ valsTbl)
  | .tableDrop tbl col => .tableDrop (dynRename Δ ρ tbl) (dynRename Δ ρ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (dynRename Δ ρ tbl) (dynRename Δ ρ oldCol) (dynRename Δ ρ newCol)
  | .tableSelect tbl colsExprs => .tableSelect (dynRename Δ ρ tbl) (dynRenameExprs Δ ρ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef init => .allocRef (dynRename Δ ρ init)
  | .allocUninit => .allocUninit
  | .deref e => .deref (dynRename Δ ρ e)
  | .setRef r v => .setRef (dynRename Δ ρ r) (dynRename Δ ρ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elems => .rawArrayLit (dynRenameExprs Δ ρ elems)
  | .rawArrayOf init count => .rawArrayOf (dynRename Δ ρ init) (dynRename Δ ρ count)
  | .rawArrayGet arr idx => .rawArrayGet (dynRename Δ ρ arr) (dynRename Δ ρ idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (dynRename Δ ρ arr) (dynRename Δ ρ idx) (dynRename Δ ρ val)
  | .rawArrayLen arr => .rawArrayLen (dynRename Δ ρ arr)
  | .adtCtor adtId varIdx alloc args =>
    .adtCtor adtId varIdx alloc (dynRenameExprs Δ ρ args)
  | .cases_ adtId scrut branches elseBr =>
    .cases_ adtId (dynRename Δ ρ scrut)
      (dynRenameBranches Δ adtId ρ branches) (dynRenameOpt Δ ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (dynRename Δ ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (dynRename Δ ρ e)
  | .asTag tag s e => .asTag tag (dynRename Δ ρ s) (dynRename Δ ρ e)
  | .app fn args => .app (dynRename Δ ρ fn) (dynRenameExprs Δ ρ args)
  | .primApp p args => .primApp p (dynRenameExprs Δ ρ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (dynRenameExprs Δ ρ args)
  | .let_ val body => .let_ (dynRename Δ ρ val) (dynRename Δ (liftRen 1 ρ) body)
  | .if_ c t e => .if_ (dynRename Δ ρ c) (dynRename Δ ρ t) (dynRename Δ ρ e)
  | .seq e1 e2 => .seq (dynRename Δ ρ e1) (dynRename Δ ρ e2)
  | .tryCatch b h => .tryCatch (dynRename Δ ρ b) (dynRename Δ ρ h)
  | .raise e => .raise (dynRename Δ ρ e)
  | .refineCast lbl val cond =>
    .refineCast lbl (dynRename Δ ρ val) (dynRename Δ (liftRen 1 ρ) cond)
  | .refineCheck lbl val cond =>
    .refineCheck lbl (dynRename Δ ρ val) (dynRename Δ ρ cond)

def dynRenameExprs (Δ : Adts) (ρ : Nat → Nat) : List DynExpr → List DynExpr
  | [] => []
  | e :: es => dynRename Δ ρ e :: dynRenameExprs Δ ρ es

def dynRenameFields (Δ : Adts) (ρ : Nat → Nat) : List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, e) :: fs => (k, dynRename Δ ρ e) :: dynRenameFields Δ ρ fs

def dynRenameRows (Δ : Adts) (ρ : Nat → Nat) : List (List DynExpr) → List (List DynExpr)
  | [] => []
  | r :: rs => dynRenameExprs Δ ρ r :: dynRenameRows Δ ρ rs

def dynRenameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    List (Nat × DynExpr) → List (Nat × DynExpr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, dynRename Δ (liftRen (branchArity Δ adtId vIdx) ρ) b) :: dynRenameBranches Δ adtId ρ bs

def dynRenameOpt (Δ : Adts) (ρ : Nat → Nat) : Option DynExpr → Option DynExpr
  | none => none
  | some e => some (dynRename Δ ρ e)

def dynRenameBodies (Δ : Adts) (arities : List Nat) (nRec : Nat) (ρ : Nat → Nat) :
    List DynExpr → List DynExpr
  | [] => []
  | b :: bs =>
    match arities with
    | [] => dynRename Δ (liftRen nRec ρ) b :: dynRenameBodies Δ [] nRec ρ bs
    | ar :: ars => dynRename Δ (liftRen (ar + nRec) ρ) b :: dynRenameBodies Δ ars nRec ρ bs
end

def dynLiftN (Δ : Adts) (k : Nat) (σ : Nat → DynExpr) (i : Nat) : DynExpr :=
  if i < k then .bvar i else dynRename Δ (fun j => j + k) (σ (i - k))

mutual
def dynSubst (Δ : Adts) (σ : Nat → DynExpr) : DynExpr → DynExpr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam arity body => .lam arity (dynSubst Δ (dynLiftN Δ arity σ) body)
  | .recLam arities bodies idx =>
    .recLam arities (dynSubstBodies Δ arities arities.length σ bodies) idx
  | .letrec arities bodies body =>
    .letrec arities (dynSubstBodies Δ arities arities.length σ bodies)
      (dynSubst Δ (dynLiftN Δ arities.length σ) body)
  | .methVal fnBody => .methVal (dynSubst Δ (dynLiftN Δ 1 σ) fnBody)
  | .tuple alloc es => .tuple alloc (dynSubstExprs Δ σ es)
  | .tupleGet e idx => .tupleGet (dynSubst Δ σ e) idx
  | .record alloc fs => .record alloc (dynSubstFields Δ σ fs)
  | .recExtend base updates => .recExtend (dynSubst Δ σ base) (dynSubstFields Δ σ updates)
  | .getField e k => .getField (dynSubst Δ σ e) k
  | .getFieldDirect e k => .getFieldDirect (dynSubst Δ σ e) k
  | .rowLit alloc fs => .rowLit alloc (dynSubstFields Δ σ fs)
  | .rowLit1 col val => .rowLit1 (dynSubst Δ σ col) (dynSubst Δ σ val)
  | .rowGet row col => .rowGet (dynSubst Δ σ row) (dynSubst Δ σ col)
  | .rowHas row col => .rowHas (dynSubst Δ σ row) (dynSubst Δ σ col)
  | .rowColCount row => .rowColCount (dynSubst Δ σ row)
  | .rowColNameN row idx => .rowColNameN (dynSubst Δ σ row) (dynSubst Δ σ idx)
  | .tableLit alloc cols rows => .tableLit alloc cols (dynSubstRows Δ σ rows)
  | .tableEmpty1 col => .tableEmpty1 (dynSubst Δ σ col)
  | .tableEmptyFromRow row => .tableEmptyFromRow (dynSubst Δ σ row)
  | .tableLen tbl => .tableLen (dynSubst Δ σ tbl)
  | .tableColCount tbl => .tableColCount (dynSubst Δ σ tbl)
  | .tableColNameN tbl idx => .tableColNameN (dynSubst Δ σ tbl) (dynSubst Δ σ idx)
  | .tableRowN tbl idx => .tableRowN (dynSubst Δ σ tbl) (dynSubst Δ σ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (dynSubst Δ σ tbl) (dynSubst Δ σ rowIdx) (dynSubst Δ σ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (dynSubst Δ σ tbl) (dynSubst Δ σ rowIdx) (dynSubst Δ σ colIdx)
  | .tableRow tbl args => .tableRow (dynSubst Δ σ tbl) (dynSubstExprs Δ σ args)
  | .tableEmpty tbl => .tableEmpty (dynSubst Δ σ tbl)
  | .tableAddRow tbl row => .tableAddRow (dynSubst Δ σ tbl) (dynSubst Δ σ row)
  | .tableStack t1 t2 => .tableStack (dynSubst Δ σ t1) (dynSubst Δ σ t2)
  | .tableHConcat t1 t2 => .tableHConcat (dynSubst Δ σ t1) (dynSubst Δ σ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (dynSubst Δ σ tbl) (dynSubst Δ σ col) (dynSubst Δ σ valsTbl)
  | .tableDrop tbl col => .tableDrop (dynSubst Δ σ tbl) (dynSubst Δ σ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (dynSubst Δ σ tbl) (dynSubst Δ σ oldCol) (dynSubst Δ σ newCol)
  | .tableSelect tbl colsExprs => .tableSelect (dynSubst Δ σ tbl) (dynSubstExprs Δ σ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef init => .allocRef (dynSubst Δ σ init)
  | .allocUninit => .allocUninit
  | .deref e => .deref (dynSubst Δ σ e)
  | .setRef r v => .setRef (dynSubst Δ σ r) (dynSubst Δ σ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elems => .rawArrayLit (dynSubstExprs Δ σ elems)
  | .rawArrayOf init count => .rawArrayOf (dynSubst Δ σ init) (dynSubst Δ σ count)
  | .rawArrayGet arr idx => .rawArrayGet (dynSubst Δ σ arr) (dynSubst Δ σ idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (dynSubst Δ σ arr) (dynSubst Δ σ idx) (dynSubst Δ σ val)
  | .rawArrayLen arr => .rawArrayLen (dynSubst Δ σ arr)
  | .adtCtor adtId varIdx alloc args =>
    .adtCtor adtId varIdx alloc (dynSubstExprs Δ σ args)
  | .cases_ adtId scrut branches elseBr =>
    .cases_ adtId (dynSubst Δ σ scrut)
      (dynSubstBranches Δ adtId σ branches) (dynSubstOpt Δ σ elseBr)
  | .isAdt adtId e => .isAdt adtId (dynSubst Δ σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (dynSubst Δ σ e)
  | .asTag tag s e => .asTag tag (dynSubst Δ σ s) (dynSubst Δ σ e)
  | .app fn args => .app (dynSubst Δ σ fn) (dynSubstExprs Δ σ args)
  | .primApp p args => .primApp p (dynSubstExprs Δ σ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (dynSubstExprs Δ σ args)
  | .let_ val body => .let_ (dynSubst Δ σ val) (dynSubst Δ (dynLiftN Δ 1 σ) body)
  | .if_ c t e => .if_ (dynSubst Δ σ c) (dynSubst Δ σ t) (dynSubst Δ σ e)
  | .seq e1 e2 => .seq (dynSubst Δ σ e1) (dynSubst Δ σ e2)
  | .tryCatch b h => .tryCatch (dynSubst Δ σ b) (dynSubst Δ σ h)
  | .raise e => .raise (dynSubst Δ σ e)
  | .refineCast lbl val cond =>
    .refineCast lbl (dynSubst Δ σ val) (dynSubst Δ (dynLiftN Δ 1 σ) cond)
  | .refineCheck lbl val cond =>
    .refineCheck lbl (dynSubst Δ σ val) (dynSubst Δ σ cond)

def dynSubstExprs (Δ : Adts) (σ : Nat → DynExpr) : List DynExpr → List DynExpr
  | [] => []
  | e :: es => dynSubst Δ σ e :: dynSubstExprs Δ σ es

def dynSubstFields (Δ : Adts) (σ : Nat → DynExpr) : List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, e) :: fs => (k, dynSubst Δ σ e) :: dynSubstFields Δ σ fs

def dynSubstRows (Δ : Adts) (σ : Nat → DynExpr) : List (List DynExpr) → List (List DynExpr)
  | [] => []
  | r :: rs => dynSubstExprs Δ σ r :: dynSubstRows Δ σ rs

def dynSubstBranches (Δ : Adts) (adtId : Nat) (σ : Nat → DynExpr) :
    List (Nat × DynExpr) → List (Nat × DynExpr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, dynSubst Δ (dynLiftN Δ (branchArity Δ adtId vIdx) σ) b) :: dynSubstBranches Δ adtId σ bs

def dynSubstOpt (Δ : Adts) (σ : Nat → DynExpr) : Option DynExpr → Option DynExpr
  | none => none
  | some e => some (dynSubst Δ σ e)

def dynSubstBodies (Δ : Adts) (arities : List Nat) (nRec : Nat) (σ : Nat → DynExpr) :
    List DynExpr → List DynExpr
  | [] => []
  | b :: bs =>
    match arities with
    | [] => dynSubst Δ (dynLiftN Δ nRec σ) b :: dynSubstBodies Δ [] nRec σ bs
    | ar :: ars => dynSubst Δ (dynLiftN Δ (ar + nRec) σ) b :: dynSubstBodies Δ ars nRec σ bs
end

def dynSubstEnv (vs : List DynExpr) (i : Nat) : DynExpr :=
  if h : i < vs.length then vs[i] else .bvar (i - vs.length)

def dynSubstList (Δ : Adts) (vs : List DynExpr) (e : DynExpr) : DynExpr :=
  dynSubst Δ (dynSubstEnv vs) e

def mkDynRecLams (arities : List Nat) (bodies : List DynExpr) : List DynExpr :=
  (List.range arities.length).map (fun idx => .recLam arities bodies idx)

def findDynCasesBranch : List (Nat × DynExpr) → Nat → Option DynExpr
  | [], _ => none
  | (vIdx, body) :: rest, target =>
    if vIdx == target then some body else findDynCasesBranch rest target

def bindDynMethodSelf (Δ : Adts) (recVal : DynExpr) (fnBody : DynExpr) : DynExpr :=
  dynSubstList Δ [recVal] fnBody

def replaceDynRecExtendFields (uvs : List (PString × DynExpr)) :
    List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, fv) :: rest =>
    let fv' :=
      match lookupDynFieldExpr uvs k with
      | some uv => uv
      | none => fv
    (k, fv') :: replaceDynRecExtendFields uvs rest

def appendDynRecExtendFields (vfs : List (PString × DynExpr)) :
    List (PString × DynExpr) → List (PString × DynExpr)
  | [] => []
  | (k, uv) :: rest =>
    match lookupDynFieldExpr vfs k with
    | some _ => appendDynRecExtendFields vfs rest
    | none => (k, uv) :: appendDynRecExtendFields vfs rest

def mergeDynRecExtend (vfs uvs : List (PString × DynExpr)) :
    List (PString × DynExpr) :=
  replaceDynRecExtendFields uvs vfs ++ appendDynRecExtendFields vfs uvs

def checkExactIndex (nv : NumVal) (len : Nat) : Except DynErr Nat :=
  match nv with
  | .rough _ => .error .nonInteger
  | .exact n d =>
    if d != 1 then .error .nonInteger
    else if n < 0 then .error .indexOutOfBounds
    else
      let idx := n.toNat
      if idx < len then .ok idx
      else .error .indexOutOfBounds

def checkExactNonNegCount (nv : NumVal) : Except DynErr Nat :=
  match nv with
  | .rough _ => .error .nonInteger
  | .exact n d =>
    if d != 1 then .error .nonInteger
    else if n < 0 || n ≥ 50000000 then .error .domainError
    else .ok n.toNat

def evalDynRawArrayGet (vs : List DynExpr) (nv : NumVal) : Except DynErr DynExpr :=
  match checkExactIndex nv vs.length with
  | .error err => .error err
  | .ok i =>
    match vs[i]? with
    | some v => .ok v
    | none => .error .indexOutOfBounds

def findColIdx : List PString → PString → Option Nat
  | [], _ => none
  | c :: cs, target =>
    if c == target then some 0
    else
      match findColIdx cs target with
      | some j => some (j + 1)
      | none => none

def evalTableColIdxs (cols : List PString) : List PString → Option (List Nat)
  | [] => some []
  | target :: rest =>
    match findColIdx cols target, evalTableColIdxs cols rest with
    | some j, some js => some (j :: js)
    | _, _ => none

def projectDynRow (row : List DynExpr) : List Nat → Option (List DynExpr)
  | [] => some []
  | j :: js =>
    match row[j]?, projectDynRow row js with
    | some cell, some cells => some (cell :: cells)
    | _, _ => none

def projectDynRows : List (List DynExpr) → List Nat → Option (List (List DynExpr))
  | [], _ => some []
  | r :: rs, js =>
    match projectDynRow r js, projectDynRows rs js with
    | some r', some rs' => some (r' :: rs')
    | _, _ => none

def replaceColInDynRow : Nat → DynExpr → List DynExpr → Option (List DynExpr)
  | _, _, [] => none
  | 0, v, _ :: cs => some (v :: cs)
  | j + 1, v, c :: cs =>
    match replaceColInDynRow j v cs with
    | some cs' => some (c :: cs')
    | none => none

def replaceColInDynRows (j : Nat) : List (List DynExpr) → List (List DynExpr) → Option (List (List DynExpr))
  | [], [] => some []
  | r :: rs, [v] :: vrs =>
    match replaceColInDynRow j v r, replaceColInDynRows j rs vrs with
    | some r', some rs' => some (r' :: rs')
    | _, _ => none
  | _, _ => none

def dropIdxList {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | j + 1, x :: xs => x :: dropIdxList j xs

def renameColNames (kOld kNew : PString) : List PString → List PString
  | [] => []
  | c :: cs => (if c == kOld then kNew else c) :: renameColNames kOld kNew cs

def extractDynStrList : List DynExpr → Option (List PString)
  | [] => some []
  | .lit (.str s) :: es =>
    match extractDynStrList es with
    | some ss => some (s :: ss)
    | none => none
  | _ :: _ => none

def hconcatDynRows : List (List DynExpr) → List (List DynExpr) → Option (List (List DynExpr))
  | [], [] => some []
  | r1 :: rs1, r2 :: rs2 =>
    match hconcatDynRows rs1 rs2 with
    | some rest => some ((r1 ++ r2) :: rest)
    | none => none
  | _, _ => none

def evalDynRowColNameN (vfs : List (PString × DynExpr)) (nv : NumVal) : Except DynErr PString :=
  match checkExactIndex nv vfs.length with
  | .error err => .error err
  | .ok i =>
    match vfs[i]? with
    | some (c, _) => .ok c
    | none => .error .indexOutOfBounds

def evalTableColNameN (cols : List PString) (nv : NumVal) : Except DynErr PString :=
  match checkExactIndex nv cols.length with
  | .error err => .error err
  | .ok i =>
    match cols[i]? with
    | some c => .ok c
    | none => .error .indexOutOfBounds

def evalDynTableRowN (cols : List PString) (rows : List (List DynExpr)) (nv : NumVal) :
    Except DynErr (List (PString × DynExpr)) :=
  match checkExactIndex nv rows.length with
  | .error err => .error err
  | .ok i =>
    match rows[i]? with
    | some r => .ok (cols.zip r)
    | none => .error .indexOutOfBounds

def evalDynTableCell (cols : List PString) (rows : List (List DynExpr)) (nv : NumVal) (k : PString) :
    Except DynErr DynExpr :=
  match checkExactIndex nv rows.length with
  | .error err => .error err
  | .ok i =>
    match rows[i]?, findColIdx cols k with
    | some r, some j =>
      match r[j]? with
      | some cell => .ok cell
      | none => .error .indexOutOfBounds
    | _, none => .error .columnNotFound
    | none, _ => .error .indexOutOfBounds

def evalDynTableCellIndex (cols : List PString) (rows : List (List DynExpr)) (rnv cnv : NumVal) :
    Except DynErr DynExpr :=
  match checkExactIndex rnv rows.length with
  | .error err => .error err
  | .ok i =>
    match checkExactIndex cnv cols.length with
    | .error err => .error err
    | .ok j =>
      match rows[i]? with
      | some r =>
        match r[j]? with
        | some cell => .ok cell
        | none => .error .indexOutOfBounds
      | none => .error .indexOutOfBounds

def evalDynTableRow (cols : List PString) (vs : List DynExpr) : Except DynErr (List (PString × DynExpr)) :=
  if cols.length == vs.length then .ok (cols.zip vs)
  else .error .domainError

def evalDynTableAddRow (cols : List PString) (rows : List (List DynExpr)) (vfs : List (PString × DynExpr)) :
    Except DynErr (List (List DynExpr)) :=
  if vfs.map Prod.fst == cols then .ok (rows ++ [vfs.map Prod.snd])
  else .error .domainError

def evalDynTableStack (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) : Except DynErr (List (List DynExpr)) :=
  if cols1.length != cols2.length then .error .domainError
  else
    match evalTableColIdxs cols2 cols1 with
    | none => .error .columnNotFound
    | some perm =>
      match projectDynRows rows2 perm with
      | none => .error .domainError
      | some rows2' => .ok (rows1 ++ rows2')

def evalDynTableHConcat (cols1 : List PString) (rows1 : List (List DynExpr))
    (cols2 : List PString) (rows2 : List (List DynExpr)) : Except DynErr (List (List DynExpr)) :=
  if !(cols2.all (fun c => !(cols1.contains c))) then .error .domainError
  else
    match hconcatDynRows rows1 rows2 with
    | none => .error .domainError
    | some outRows => .ok outRows

def evalDynTableReplaceCol (cols : List PString) (rows : List (List DynExpr)) (k : PString)
    (vCols : List PString) (vRows : List (List DynExpr)) : Except DynErr (List (List DynExpr)) :=
  match findColIdx cols k with
  | none => .error .columnNotFound
  | some j =>
    if vCols.length != 1 then .error .domainError
    else
      match replaceColInDynRows j rows vRows with
      | none => .error .domainError
      | some outRows => .ok outRows

def evalDynTableDrop (cols : List PString) (rows : List (List DynExpr)) (k : PString) :
    Except DynErr (List PString × List (List DynExpr)) :=
  match findColIdx cols k with
  | none => .error .columnNotFound
  | some j => .ok (dropIdxList j cols, rows.map (dropIdxList j))

def evalTableRename (cols : List PString) (kOld kNew : PString) : Except DynErr (List PString) :=
  if !(cols.contains kOld) then .error .columnNotFound
  else if cols.contains kNew then .error .domainError
  else .ok (renameColNames kOld kNew cols)

def evalDynTableSelect (cols : List PString) (rows : List (List DynExpr)) (vs : List DynExpr) :
    Except DynErr (List PString × List (List DynExpr)) :=
  match extractDynStrList vs with
  | none => .error .domainError
  | some cs =>
    if cs.isEmpty || !(distinctStrings cs) then .error .domainError
    else
      match evalTableColIdxs cols cs with
      | none => .error .columnNotFound
      | some idxs =>
        match projectDynRows rows idxs with
        | none => .error .domainError
        | some outRows => .ok (cs, outRows)

def isDynAdtMatch (adtId : Nat) (v : DynExpr) : Bool :=
  match v with
  | .adtCtor a _ (some _) _ => a == adtId
  | _ => false

def isDynVariantMatch (adtId varIdx : Nat) (v : DynExpr) : Bool :=
  match v with
  | .adtCtor a c (some _) _ => a == adtId && c == varIdx
  | _ => false

def extractDynGroundVal (tag : GroundTag) (v : DynExpr) : Option DynExpr :=
  match tag with
  | .num => match v with | .lit (.num n) => some (.lit (.num n)) | _ => none
  | .str => match v with | .lit (.str s) => some (.lit (.str s)) | _ => none
  | .bool => match v with | .lit (.bool b) => some (.lit (.bool b)) | _ => none
  | .nothing => match v with | .lit .nothing => some (.lit .nothing) | _ => none
  | .adt0 adtId =>
    match v with
    | .adtCtor a varIdx (some id) vs =>
      if a == adtId then some (.adtCtor a varIdx (some id) vs) else none
    | _ => none

def firstNonEmpty (s1 s2 : PString) : PString :=
  if s1.isEmpty then s2 else s1

def sanitizeDynChildPairs : List (DynExpr × DynExpr) → PString × List DynExpr × List DynExpr
  | [] => ("", [], [])
  | (a, b) :: rest =>
    let (unkRest, lsRest, rsRest) := sanitizeDynChildPairs rest
    if isDynFuncVal a && isDynFuncVal b then
      (firstNonEmpty "Functions cannot be compared for equality" unkRest, lsRest, rsRest)
    else if isDynMethVal a && isDynMethVal b then
      (firstNonEmpty "Methods cannot be compared for equality" unkRest, lsRest, rsRest)
    else if isDynFuncVal a || isDynFuncVal b || isDynMethVal a || isDynMethVal b then
      (unkRest, .lit (.bool true) :: lsRest, .lit (.bool false) :: rsRest)
    else
      (unkRest, a :: lsRest, b :: rsRest)

def alignDynRecordChildPairs (fs2 : List (PString × DynExpr)) :
    List (PString × DynExpr) → Option (List (DynExpr × DynExpr))
  | [] => some []
  | (k, a) :: rest =>
    match lookupExprField fs2 k, alignDynRecordChildPairs fs2 rest with
    | some b, some tail => some ((a, b) :: tail)
    | _, _ => none

def flattenDynTableChildPairs : List (List DynExpr) → List (List DynExpr) → Option (List (DynExpr × DynExpr))
  | [], [] => some []
  | r1 :: rs1, r2 :: rs2 =>
    if r1.length != r2.length then none
    else
      match flattenDynTableChildPairs rs1 rs2 with
      | some tail => some (r1.zip r2 ++ tail)
      | none => none
  | _, _ => none

def eqStepNumLeaf (nk : Int) (tol n1 n2 : NumVal) : Except DynErr (EqAns × PString) :=
  if nk == 0 then
    match equalAlwaysLeaf n1 n2 with
    | .ok ans => .ok (ans, if ans == .eqUnknown then "Roughnums cannot be compared for equality" else "")
    | .error err => .error err
  else
    let cmpRes : Except DynErr Bool :=
      if nk == 1 then numWithinRelCore true tol n1 n2
      else if nk == 2 then numWithinAbs3Fn tol n1 n2
      else numWithinRelCore false tol n1 n2
    match cmpRes with
    | .ok true => .ok (.eqTrue, "")
    | .ok false => .ok (.eqFalse, "")
    | .error .equalityFailure => .ok (.eqUnknown, "Numbers cannot be compared for equality")
    | .error err => .error err

def evalDynEqStepCore (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (sId rId mId : Nat) :
    List DynExpr → Option (Except DynErr (DynStore × Nat × DynExpr))
  | [v1, v2, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)] =>
    if !(isDynVal v1 && isDynVal v2) then none
    else
      let mkDoneEqual : Except DynErr (DynStore × Nat × DynExpr) :=
        .ok (σ, alloc + 1, .adtCtor sId 0 (some alloc) [.adtCtor rId 0 (some 0) []])
      let mkDoneNotEqual (reason : PString) : Except DynErr (DynStore × Nat × DynExpr) :=
        let res := DynExpr.adtCtor rId 1 (some alloc) [.lit (.str reason), v1, v2]
        .ok (σ, alloc + 2, .adtCtor sId 0 (some (alloc + 1)) [res])
      let mkDoneUnknown (reason : PString) : Except DynErr (DynStore × Nat × DynExpr) :=
        let res := DynExpr.adtCtor rId 2 (some alloc) [.lit (.str reason), v1, v2]
        .ok (σ, alloc + 2, .adtCtor sId 0 (some (alloc + 1)) [res])
      let mkChildren (trackCycle : Bool) (pairs : List (DynExpr × DynExpr)) :
          Except DynErr (DynStore × Nat × DynExpr) :=
        let (postUnk, lefts, rights) := sanitizeDynChildPairs pairs
        let locL := σ.length
        let locR := σ.length + 1
        let σ' := σ ++ [.arrCell lefts, .arrCell rights]
        .ok (σ', alloc + 1, .adtCtor sId 1 (some alloc)
          [ .lit (.bool trackCycle)
          , .lit (.str postUnk)
          , .arrVal locL
          , .arrVal locR ])
      match exactInt? nkVal with
      | none => some (.error .nonInteger)
      | some nk =>
        if nk < 0 || nk > 3 then some (.error .domainError)
        else if nk != 0 && numIsNeg tolVal then some (.error .negativeTolerance)
        else
          if isDynFuncVal v1 && isDynFuncVal v2 then
            some (mkDoneUnknown "Functions cannot be compared for equality")
          else if isDynMethVal v1 && isDynMethVal v2 then
            some (mkDoneUnknown "Methods cannot be compared for equality")
          else
            match v1, v2 with
            | .lit (.num n1), .lit (.num n2) =>
              match eqStepNumLeaf nk tolVal n1 n2 with
              | .ok (.eqTrue, _) => some mkDoneEqual
              | .ok (.eqFalse, rsn) => some (mkDoneNotEqual rsn)
              | .ok (.eqUnknown, rsn) => some (mkDoneUnknown rsn)
              | .error err => some (.error err)
            | .lit (.str s1), .lit (.str s2) =>
              some (if s1 == s2 then mkDoneEqual else mkDoneNotEqual "")
            | .lit (.bool b1), .lit (.bool b2) =>
              some (if b1 == b2 then mkDoneEqual else mkDoneNotEqual "")
            | .lit .nothing, .lit .nothing =>
              some mkDoneEqual
            | .refVal l1, .refVal l2 =>
              if l1 == l2 then some mkDoneEqual
              else if !isNow then some (mkDoneNotEqual "")
              else
                match σ[l1]?, σ[l2]? with
                | some (.refCell none), _ => some (.error .uninitialized)
                | _, some (.refCell none) => some (.error .uninitialized)
                | some (.refCell (some a1)), some (.refCell (some a2)) =>
                  some (mkChildren true [(a1, a2)])
                | _, _ => some (mkDoneNotEqual "")
            | .arrVal l1, .arrVal l2 =>
              if l1 == l2 then some mkDoneEqual
              else if !isNow then some (mkDoneNotEqual "")
              else
                match σ[l1]?, σ[l2]? with
                | some (.arrCell es1), some (.arrCell es2) =>
                  if es1.length != es2.length then some (mkDoneNotEqual "")
                  else some (mkChildren true (es1.zip es2))
                | _, _ => some (mkDoneNotEqual "")
            | .tuple (some id1) es1, .tuple (some id2) es2 =>
              if id1 == id2 then some mkDoneEqual
              else if es1.length != es2.length then some (mkDoneNotEqual "")
              else some (mkChildren false (es1.zip es2))
            | .record (some id1) fs1, .record (some id2) fs2 =>
              if id1 == id2 then some mkDoneEqual
              else if !sameRecordKeySet fs1 fs2 then some (mkDoneNotEqual "")
              else
                match alignDynRecordChildPairs fs2 fs1 with
                | some pairs => some (mkChildren false pairs)
                | none => some (mkDoneNotEqual "")
            | .rowLit (some id1) fs1, .rowLit (some id2) fs2 =>
              if id1 == id2 then some mkDoneEqual
              else if fs1.map Prod.fst != fs2.map Prod.fst then some (mkDoneNotEqual "")
              else some (mkChildren false ((fs1.map Prod.snd).zip (fs2.map Prod.snd)))
            | .tableLit (some id1) cols1 rows1, .tableLit (some id2) cols2 rows2 =>
              if id1 == id2 then some mkDoneEqual
              else if cols1 != cols2 || rows1.length != rows2.length then some (mkDoneNotEqual "")
              else
                match flattenDynTableChildPairs rows1 rows2 with
                | some pairs => some (mkChildren false pairs)
                | none => some (mkDoneNotEqual "")
            | .adtCtor a1 c1 (some id1) args1, .adtCtor a2 c2 (some id2) args2 =>
              if a1 != a2 then some (mkDoneNotEqual "")
              else
                let isSing1 := ((Δ[a1]?.bind (fun d => d.variants[c1]?)).map (·.isSingleton)) == some true
                if c1 == c2 && (isSing1 || id1 == id2) then
                  some mkDoneEqual
                else
                  match Δ[a1]? with
                  | some adt =>
                    match adt.equalsHook with
                    | some h =>
                      if h.eqResAdtId == rId && h.eqModeAdtId == mId && (D[h.defIdx]?).isSome then
                        let u1Sh : DynExpr := dynRename Δ (fun i => i + 2) v1
                        let u2Sh : DynExpr := dynRename Δ (fun i => i + 2) v2
                        let invokeLam : DynExpr := .lam 2 (.app (.gvar h.defIdx) [u1Sh, u2Sh, .bvar 0, .bvar 1])
                        some (.ok (σ, alloc + 1, .adtCtor sId 2 (some alloc) [invokeLam]))
                      else
                        if c1 != c2 || args1.length != args2.length then some (mkDoneNotEqual "")
                        else some (mkChildren false (args1.zip args2))
                    | none =>
                      if c1 != c2 || args1.length != args2.length then some (mkDoneNotEqual "")
                      else some (mkChildren false (args1.zip args2))
                  | none =>
                    if c1 != c2 || args1.length != args2.length then some (mkDoneNotEqual "")
                    else some (mkChildren false (args1.zip args2))
            | _, _ => some (mkDoneNotEqual "")
  | _ => none

def evalDynEqStep (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (sId rId mId : Nat) (vs : List DynExpr) :
    Option (DynStore × Nat × Except DynErr DynExpr) :=
  match evalDynEqStepCore Δ D σ alloc sId rId mId vs with
  | none => none
  | some (.ok (σ', alloc', v')) => some (σ', alloc', .ok v')
  | some (.error err) => some (σ, alloc, .error err)

theorem evalDynEqStep_err_state_eq {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' sId rId mId : Nat}
    {vs : List DynExpr} {err : DynErr}
    (h : evalDynEqStep Δ D σ alloc sId rId mId vs = some (σ', alloc', .error err)) :
    σ' = σ ∧ alloc' = alloc := by
  unfold evalDynEqStep at h
  cases hc : evalDynEqStepCore Δ D σ alloc sId rId mId vs with
  | none => simp [hc] at h
  | some r =>
    cases r with
    | ok sav => simp [hc] at h
    | error e =>
      simp [hc] at h
      exact ⟨h.1.symm, h.2.1.symm⟩

inductive DynStepOutcome where
  | step : DynExpr → DynStepOutcome
  | err  : DynErr → Option DynExpr → DynStepOutcome
  deriving Repr, BEq, Inhabited

inductive DynStep (Δ : Adts) (D : DynDefs) :
    DynStore → Nat → DynExpr → DynStore → Nat → DynStepOutcome → Prop where
  | s_gvar {σ alloc i body} :
      D[i]? = some body →
      DynStep Δ D σ alloc (.gvar i) σ alloc (.step body)
  | s_letrec {σ alloc arities bodies body} :
      DynStep Δ D σ alloc (.letrec arities bodies body)
        σ alloc (.step (dynSubstList Δ (mkDynRecLams arities bodies) body))
  | s_tuple_elem_step {σ σ' alloc alloc' optId vs e e' rest} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.tuple optId (vs ++ e :: rest)) σ' alloc' (.step (.tuple optId (vs ++ e' :: rest)))
  | s_tuple_elem_err {σ σ' alloc alloc' optId vs e rest err optV} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tuple optId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tuple_alloc {σ alloc vs} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc (.tuple none vs) σ (alloc + 1) (.step (.tuple (some alloc) vs))
  | s_tupleGet_step {σ σ' alloc alloc' e e' idx} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.tupleGet e idx) σ' alloc' (.step (.tupleGet e' idx))
  | s_tupleGet_err {σ σ' alloc alloc' e idx err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tupleGet e idx) σ' alloc' (.err err optV)
  | s_tupleGet_val {σ alloc id vs idx v} :
      (∀ x ∈ vs, isDynVal x = true) →
      vs[idx]? = some v →
      DynStep Δ D σ alloc (.tupleGet (.tuple (some id) vs) idx) σ alloc (.step v)
  | s_record_field_step {σ σ' alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.record optId (vfs ++ (k, e) :: rest))
        σ' alloc' (.step (.record optId (vfs ++ (k, e') :: rest)))
  | s_record_field_err {σ σ' alloc alloc' optId vfs k e rest err optV} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.record optId (vfs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_record_alloc {σ alloc vfs} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.record none vfs) σ (alloc + 1) (.step (.record (some alloc) vfs))
  | s_recExtend_base_step {σ σ' alloc alloc' base base' updates} :
      DynStep Δ D σ alloc base σ' alloc' (.step base') →
      DynStep Δ D σ alloc (.recExtend base updates) σ' alloc' (.step (.recExtend base' updates))
  | s_recExtend_base_err {σ σ' alloc alloc' base updates err optV} :
      DynStep Δ D σ alloc base σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.recExtend base updates) σ' alloc' (.err err optV)
  | s_recExtend_upd_step {σ σ' alloc alloc' base uvs k e e' rest} :
      isDynVal base = true →
      (∀ p ∈ uvs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.recExtend base (uvs ++ (k, e) :: rest))
        σ' alloc' (.step (.recExtend base (uvs ++ (k, e') :: rest)))
  | s_recExtend_upd_err {σ σ' alloc alloc' base uvs k e rest err optV} :
      isDynVal base = true →
      (∀ p ∈ uvs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.recExtend base (uvs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_recExtend_val {σ alloc id vfs uvs} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      (∀ p ∈ uvs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.recExtend (.record (some id) vfs) uvs)
        σ (alloc + 1) (.step (.record (some alloc) (mergeDynRecExtend vfs uvs)))
  | s_getField_step {σ σ' alloc alloc' e e' k} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.getField e k) σ' alloc' (.step (.getField e' k))
  | s_getField_err {σ σ' alloc alloc' e k err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.getField e k) σ' alloc' (.err err optV)
  | s_getField_meth {σ alloc id vfs k fnBody} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      lookupDynFieldExpr vfs k = some (.methVal fnBody) →
      DynStep Δ D σ alloc (.getField (.record (some id) vfs) k)
        σ alloc (.step (bindDynMethodSelf Δ (.record (some id) vfs) fnBody))
  | s_getField_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      lookupDynFieldExpr vfs k = some fv →
      (∀ fnBody, fv ≠ .methVal fnBody) →
      DynStep Δ D σ alloc (.getField (.record (some id) vfs) k) σ alloc (.step fv)
  | s_getFieldDirect_step {σ σ' alloc alloc' e e' k} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.getFieldDirect e k) σ' alloc' (.step (.getFieldDirect e' k))
  | s_getFieldDirect_err {σ σ' alloc alloc' e k err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.getFieldDirect e k) σ' alloc' (.err err optV)
  | s_getFieldDirect_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      lookupDynFieldExpr vfs k = some fv →
      (∀ fnBody, fv ≠ .methVal fnBody) →
      DynStep Δ D σ alloc (.getFieldDirect (.record (some id) vfs) k) σ alloc (.step fv)
  | s_rowLit_field_step {σ σ' alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.rowLit optId (vfs ++ (k, e) :: rest))
        σ' alloc' (.step (.rowLit optId (vfs ++ (k, e') :: rest)))
  | s_rowLit_field_err {σ σ' alloc alloc' optId vfs k e rest err optV} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowLit optId (vfs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_rowLit_alloc {σ alloc vfs} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.rowLit none vfs) σ (alloc + 1) (.step (.rowLit (some alloc) vfs))
  | s_rowLit1_col_step {σ σ' alloc alloc' col col' val} :
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.rowLit1 col val) σ' alloc' (.step (.rowLit1 col' val))
  | s_rowLit1_col_err {σ σ' alloc alloc' col val err optV} :
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowLit1 col val) σ' alloc' (.err err optV)
  | s_rowLit1_val_step {σ σ' alloc alloc' col val val'} :
      isDynVal col = true →
      DynStep Δ D σ alloc val σ' alloc' (.step val') →
      DynStep Δ D σ alloc (.rowLit1 col val) σ' alloc' (.step (.rowLit1 col val'))
  | s_rowLit1_val_err {σ σ' alloc alloc' col val err optV} :
      isDynVal col = true →
      DynStep Δ D σ alloc val σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowLit1 col val) σ' alloc' (.err err optV)
  | s_rowLit1_alloc {σ alloc s v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.rowLit1 (.lit (.str s)) v) σ (alloc + 1) (.step (.rowLit (some alloc) [(s, v)]))
  | s_rowGet_row_step {σ σ' alloc alloc' row row' col} :
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.rowGet row col) σ' alloc' (.step (.rowGet row' col))
  | s_rowGet_row_err {σ σ' alloc alloc' row col err optV} :
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowGet row col) σ' alloc' (.err err optV)
  | s_rowGet_col_step {σ σ' alloc alloc' row col col'} :
      isDynVal row = true →
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.rowGet row col) σ' alloc' (.step (.rowGet row col'))
  | s_rowGet_col_err {σ σ' alloc alloc' row col err optV} :
      isDynVal row = true →
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowGet row col) σ' alloc' (.err err optV)
  | s_rowGet_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      lookupDynFieldExpr vfs k = some fv →
      DynStep Δ D σ alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) σ alloc (.step fv)
  | s_rowGet_missing {σ alloc id vfs k} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      lookupDynFieldExpr vfs k = none →
      DynStep Δ D σ alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) σ alloc (.err .columnNotFound none)
  | s_rowHas_row_step {σ σ' alloc alloc' row row' col} :
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.rowHas row col) σ' alloc' (.step (.rowHas row' col))
  | s_rowHas_row_err {σ σ' alloc alloc' row col err optV} :
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowHas row col) σ' alloc' (.err err optV)
  | s_rowHas_col_step {σ σ' alloc alloc' row col col'} :
      isDynVal row = true →
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.rowHas row col) σ' alloc' (.step (.rowHas row col'))
  | s_rowHas_col_err {σ σ' alloc alloc' row col err optV} :
      isDynVal row = true →
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowHas row col) σ' alloc' (.err err optV)
  | s_rowHas_val {σ alloc id vfs k} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.rowHas (.rowLit (some id) vfs) (.lit (.str k)))
        σ alloc (.step (.lit (.bool (lookupDynFieldExpr vfs k).isSome)))
  | s_rowColCount_step {σ σ' alloc alloc' row row'} :
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.rowColCount row) σ' alloc' (.step (.rowColCount row'))
  | s_rowColCount_err {σ σ' alloc alloc' row err optV} :
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowColCount row) σ' alloc' (.err err optV)
  | s_rowColCount_val {σ alloc id vfs} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.rowColCount (.rowLit (some id) vfs))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))))
  | s_rowColNameN_row_step {σ σ' alloc alloc' row row' idx} :
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.step (.rowColNameN row' idx))
  | s_rowColNameN_row_err {σ σ' alloc alloc' row idx err optV} :
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.err err optV)
  | s_rowColNameN_idx_step {σ σ' alloc alloc' row idx idx'} :
      isDynVal row = true →
      DynStep Δ D σ alloc idx σ' alloc' (.step idx') →
      DynStep Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.step (.rowColNameN row idx'))
  | s_rowColNameN_idx_err {σ σ' alloc alloc' row idx err optV} :
      isDynVal row = true →
      DynStep Δ D σ alloc idx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.err err optV)
  | s_rowColNameN_ok {σ alloc id vfs nv c} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      evalDynRowColNameN vfs nv = .ok c →
      DynStep Δ D σ alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        σ alloc (.step (.lit (.str c)))
  | s_rowColNameN_err {σ alloc id vfs nv err} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      evalDynRowColNameN vfs nv = .error err →
      DynStep Δ D σ alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableLit_cell_step {σ σ' alloc alloc' optId cols vrows vs e e' restCells restRows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.tableLit optId cols (vrows ++ (vs ++ e :: restCells) :: restRows))
        σ' alloc' (.step (.tableLit optId cols (vrows ++ (vs ++ e' :: restCells) :: restRows)))
  | s_tableLit_cell_err {σ σ' alloc alloc' optId cols vrows vs e restCells restRows err optV} :
      (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableLit optId cols (vrows ++ (vs ++ e :: restCells) :: restRows))
        σ' alloc' (.err err optV)
  | s_tableLit_alloc {σ alloc cols vrows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      DynStep Δ D σ alloc (.tableLit none cols vrows)
        σ (alloc + 1) (.step (.tableLit (some alloc) cols vrows))
  | s_tableEmpty1_step {σ σ' alloc alloc' col col'} :
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.tableEmpty1 col) σ' alloc' (.step (.tableEmpty1 col'))
  | s_tableEmpty1_err {σ σ' alloc alloc' col err optV} :
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableEmpty1 col) σ' alloc' (.err err optV)
  | s_tableEmpty1_val {σ alloc s} :
      DynStep Δ D σ alloc (.tableEmpty1 (.lit (.str s)))
        σ (alloc + 1) (.step (.tableLit (some alloc) [s] []))
  | s_tableEmptyFromRow_step {σ σ' alloc alloc' row row'} :
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.tableEmptyFromRow row) σ' alloc' (.step (.tableEmptyFromRow row'))
  | s_tableEmptyFromRow_err {σ σ' alloc alloc' row err optV} :
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableEmptyFromRow row) σ' alloc' (.err err optV)
  | s_tableEmptyFromRow_val {σ alloc id vfs} :
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      DynStep Δ D σ alloc (.tableEmptyFromRow (.rowLit (some id) vfs))
        σ (alloc + 1) (.step (.tableLit (some alloc) (vfs.map Prod.fst) []))
  | s_tableLen_step {σ σ' alloc alloc' tbl tbl'} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableLen tbl) σ' alloc' (.step (.tableLen tbl'))
  | s_tableLen_err {σ σ' alloc alloc' tbl err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableLen tbl) σ' alloc' (.err err optV)
  | s_tableLen_val {σ alloc id cols rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      DynStep Δ D σ alloc (.tableLen (.tableLit (some id) cols rows))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat rows.length) 1))))
  | s_tableColCount_step {σ σ' alloc alloc' tbl tbl'} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableColCount tbl) σ' alloc' (.step (.tableColCount tbl'))
  | s_tableColCount_err {σ σ' alloc alloc' tbl err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableColCount tbl) σ' alloc' (.err err optV)
  | s_tableColCount_val {σ alloc id cols rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      DynStep Δ D σ alloc (.tableColCount (.tableLit (some id) cols rows))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat cols.length) 1))))
  | s_tableColNameN_tbl_step {σ σ' alloc alloc' tbl tbl' idx} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.step (.tableColNameN tbl' idx))
  | s_tableColNameN_tbl_err {σ σ' alloc alloc' tbl idx err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.err err optV)
  | s_tableColNameN_idx_step {σ σ' alloc alloc' tbl idx idx'} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc idx σ' alloc' (.step idx') →
      DynStep Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.step (.tableColNameN tbl idx'))
  | s_tableColNameN_idx_err {σ σ' alloc alloc' tbl idx err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc idx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.err err optV)
  | s_tableColNameN_ok {σ alloc id cols rows nv c} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalTableColNameN cols nv = .ok c →
      DynStep Δ D σ alloc (.tableColNameN (.tableLit (some id) cols rows) (.lit (.num nv)))
        σ alloc (.step (.lit (.str c)))
  | s_tableColNameN_err {σ alloc id cols rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalTableColNameN cols nv = .error err →
      DynStep Δ D σ alloc (.tableColNameN (.tableLit (some id) cols rows) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableRowN_tbl_step {σ σ' alloc alloc' tbl tbl' idx} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.step (.tableRowN tbl' idx))
  | s_tableRowN_tbl_err {σ σ' alloc alloc' tbl idx err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.err err optV)
  | s_tableRowN_idx_step {σ σ' alloc alloc' tbl idx idx'} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc idx σ' alloc' (.step idx') →
      DynStep Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.step (.tableRowN tbl idx'))
  | s_tableRowN_idx_err {σ σ' alloc alloc' tbl idx err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc idx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.err err optV)
  | s_tableRowN_ok {σ alloc id cols rows nv outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableRowN cols rows nv = .ok outFs →
      DynStep Δ D σ alloc (.tableRowN (.tableLit (some id) cols rows) (.lit (.num nv)))
        σ (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRowN_err {σ alloc id cols rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableRowN cols rows nv = .error err →
      DynStep Δ D σ alloc (.tableRowN (.tableLit (some id) cols rows) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableCell_tbl_step {σ σ' alloc alloc' tbl tbl' rowIdx col} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl' rowIdx col))
  | s_tableCell_tbl_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_ridx_step {σ σ' alloc alloc' tbl rowIdx rowIdx' col} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc rowIdx σ' alloc' (.step rowIdx') →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl rowIdx' col))
  | s_tableCell_ridx_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc rowIdx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_col_step {σ σ' alloc alloc' tbl rowIdx col col'} :
      isDynVal tbl = true →
      isDynVal rowIdx = true →
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl rowIdx col'))
  | s_tableCell_col_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      isDynVal tbl = true →
      isDynVal rowIdx = true →
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_ok {σ alloc id cols rows nv k cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableCell cols rows nv k = .ok cell →
      DynStep Δ D σ alloc (.tableCell (.tableLit (some id) cols rows) (.lit (.num nv)) (.lit (.str k)))
        σ alloc (.step cell)
  | s_tableCell_err {σ alloc id cols rows nv k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableCell cols rows nv k = .error err →
      DynStep Δ D σ alloc (.tableCell (.tableLit (some id) cols rows) (.lit (.num nv)) (.lit (.str k)))
        σ alloc (.err err none)
  | s_tableCellIndex_tbl_step {σ σ' alloc alloc' tbl tbl' rowIdx colIdx} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl' rowIdx colIdx))
  | s_tableCellIndex_tbl_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_ridx_step {σ σ' alloc alloc' tbl rowIdx rowIdx' colIdx} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc rowIdx σ' alloc' (.step rowIdx') →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl rowIdx' colIdx))
  | s_tableCellIndex_ridx_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc rowIdx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_cidx_step {σ σ' alloc alloc' tbl rowIdx colIdx colIdx'} :
      isDynVal tbl = true →
      isDynVal rowIdx = true →
      DynStep Δ D σ alloc colIdx σ' alloc' (.step colIdx') →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl rowIdx colIdx'))
  | s_tableCellIndex_cidx_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      isDynVal tbl = true →
      isDynVal rowIdx = true →
      DynStep Δ D σ alloc colIdx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_ok {σ alloc id cols rows rnv cnv cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableCellIndex cols rows rnv cnv = .ok cell →
      DynStep Δ D σ alloc (.tableCellIndex (.tableLit (some id) cols rows) (.lit (.num rnv)) (.lit (.num cnv)))
        σ alloc (.step cell)
  | s_tableCellIndex_err {σ alloc id cols rows rnv cnv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableCellIndex cols rows rnv cnv = .error err →
      DynStep Δ D σ alloc (.tableCellIndex (.tableLit (some id) cols rows) (.lit (.num rnv)) (.lit (.num cnv)))
        σ alloc (.err err none)
  | s_tableRow_tbl_step {σ σ' alloc alloc' tbl tbl' args} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableRow tbl args) σ' alloc' (.step (.tableRow tbl' args))
  | s_tableRow_tbl_err {σ σ' alloc alloc' tbl args err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRow tbl args) σ' alloc' (.err err optV)
  | s_tableRow_arg_step {σ σ' alloc alloc' tbl vs e e' rest} :
      isDynVal tbl = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.tableRow tbl (vs ++ e :: rest)) σ' alloc' (.step (.tableRow tbl (vs ++ e' :: rest)))
  | s_tableRow_arg_err {σ σ' alloc alloc' tbl vs e rest err optV} :
      isDynVal tbl = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRow tbl (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tableRow_ok {σ alloc id cols rows vs outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynTableRow cols vs = .ok outFs →
      DynStep Δ D σ alloc (.tableRow (.tableLit (some id) cols rows) vs)
        σ (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRow_err {σ alloc id cols rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynTableRow cols vs = .error err →
      DynStep Δ D σ alloc (.tableRow (.tableLit (some id) cols rows) vs)
        σ alloc (.err err none)
  | s_tableEmpty_step {σ σ' alloc alloc' tbl tbl'} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableEmpty tbl) σ' alloc' (.step (.tableEmpty tbl'))
  | s_tableEmpty_err {σ σ' alloc alloc' tbl err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableEmpty tbl) σ' alloc' (.err err optV)
  | s_tableEmpty_val {σ alloc id cols rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      DynStep Δ D σ alloc (.tableEmpty (.tableLit (some id) cols rows))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols []))
  | s_tableAddRow_tbl_step {σ σ' alloc alloc' tbl tbl' row} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.step (.tableAddRow tbl' row))
  | s_tableAddRow_tbl_err {σ σ' alloc alloc' tbl row err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.err err optV)
  | s_tableAddRow_row_step {σ σ' alloc alloc' tbl row row'} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc row σ' alloc' (.step row') →
      DynStep Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.step (.tableAddRow tbl row'))
  | s_tableAddRow_row_err {σ σ' alloc alloc' tbl row err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc row σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.err err optV)
  | s_tableAddRow_ok {σ alloc id1 cols rows id2 vfs outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      evalDynTableAddRow cols rows vfs = .ok outRows →
      DynStep Δ D σ alloc (.tableAddRow (.tableLit (some id1) cols rows) (.rowLit (some id2) vfs))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols outRows))
  | s_tableAddRow_err {σ alloc id1 cols rows id2 vfs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ p ∈ vfs, isDynVal p.2 = true) →
      evalDynTableAddRow cols rows vfs = .error err →
      DynStep Δ D σ alloc (.tableAddRow (.tableLit (some id1) cols rows) (.rowLit (some id2) vfs))
        σ alloc (.err err none)
  | s_tableStack_t1_step {σ σ' alloc alloc' t1 t1' t2} :
      DynStep Δ D σ alloc t1 σ' alloc' (.step t1') →
      DynStep Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.step (.tableStack t1' t2))
  | s_tableStack_t1_err {σ σ' alloc alloc' t1 t2 err optV} :
      DynStep Δ D σ alloc t1 σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.err err optV)
  | s_tableStack_t2_step {σ σ' alloc alloc' t1 t2 t2'} :
      isDynVal t1 = true →
      DynStep Δ D σ alloc t2 σ' alloc' (.step t2') →
      DynStep Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.step (.tableStack t1 t2'))
  | s_tableStack_t2_err {σ σ' alloc alloc' t1 t2 err optV} :
      isDynVal t1 = true →
      DynStep Δ D σ alloc t2 σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.err err optV)
  | s_tableStack_ok {σ alloc id1 cols1 rows1 id2 cols2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableStack cols1 rows1 cols2 rows2 = .ok outRows →
      DynStep Δ D σ alloc (.tableStack (.tableLit (some id1) cols1 rows1) (.tableLit (some id2) cols2 rows2))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols1 outRows))
  | s_tableStack_err {σ alloc id1 cols1 rows1 id2 cols2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableStack cols1 rows1 cols2 rows2 = .error err →
      DynStep Δ D σ alloc (.tableStack (.tableLit (some id1) cols1 rows1) (.tableLit (some id2) cols2 rows2))
        σ alloc (.err err none)
  | s_tableHConcat_t1_step {σ σ' alloc alloc' t1 t1' t2} :
      DynStep Δ D σ alloc t1 σ' alloc' (.step t1') →
      DynStep Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.step (.tableHConcat t1' t2))
  | s_tableHConcat_t1_err {σ σ' alloc alloc' t1 t2 err optV} :
      DynStep Δ D σ alloc t1 σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.err err optV)
  | s_tableHConcat_t2_step {σ σ' alloc alloc' t1 t2 t2'} :
      isDynVal t1 = true →
      DynStep Δ D σ alloc t2 σ' alloc' (.step t2') →
      DynStep Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.step (.tableHConcat t1 t2'))
  | s_tableHConcat_t2_err {σ σ' alloc alloc' t1 t2 err optV} :
      isDynVal t1 = true →
      DynStep Δ D σ alloc t2 σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.err err optV)
  | s_tableHConcat_ok {σ alloc id1 cols1 rows1 id2 cols2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableHConcat cols1 rows1 cols2 rows2 = .ok outRows →
      DynStep Δ D σ alloc (.tableHConcat (.tableLit (some id1) cols1 rows1) (.tableLit (some id2) cols2 rows2))
        σ (alloc + 1) (.step (.tableLit (some alloc) (cols1 ++ cols2) outRows))
  | s_tableHConcat_err {σ alloc id1 cols1 rows1 id2 cols2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableHConcat cols1 rows1 cols2 rows2 = .error err →
      DynStep Δ D σ alloc (.tableHConcat (.tableLit (some id1) cols1 rows1) (.tableLit (some id2) cols2 rows2))
        σ alloc (.err err none)
  | s_tableReplaceCol_tbl_step {σ σ' alloc alloc' tbl tbl' col valsTbl} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl' col valsTbl))
  | s_tableReplaceCol_tbl_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_col_step {σ σ' alloc alloc' tbl col col' valsTbl} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl col' valsTbl))
  | s_tableReplaceCol_col_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_vals_step {σ σ' alloc alloc' tbl col valsTbl valsTbl'} :
      isDynVal tbl = true →
      isDynVal col = true →
      DynStep Δ D σ alloc valsTbl σ' alloc' (.step valsTbl') →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl col valsTbl'))
  | s_tableReplaceCol_vals_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      isDynVal tbl = true →
      isDynVal col = true →
      DynStep Δ D σ alloc valsTbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_ok {σ alloc id1 cols rows k id2 vCols vRows outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableReplaceCol cols rows k vCols vRows = .ok outRows →
      DynStep Δ D σ alloc (.tableReplaceCol (.tableLit (some id1) cols rows) (.lit (.str k)) (.tableLit (some id2) vCols vRows))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols outRows))
  | s_tableReplaceCol_err {σ alloc id1 cols rows k id2 vCols vRows err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableReplaceCol cols rows k vCols vRows = .error err →
      DynStep Δ D σ alloc (.tableReplaceCol (.tableLit (some id1) cols rows) (.lit (.str k)) (.tableLit (some id2) vCols vRows))
        σ alloc (.err err none)
  | s_tableDrop_tbl_step {σ σ' alloc alloc' tbl tbl' col} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.step (.tableDrop tbl' col))
  | s_tableDrop_tbl_err {σ σ' alloc alloc' tbl col err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.err err optV)
  | s_tableDrop_col_step {σ σ' alloc alloc' tbl col col'} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc col σ' alloc' (.step col') →
      DynStep Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.step (.tableDrop tbl col'))
  | s_tableDrop_col_err {σ σ' alloc alloc' tbl col err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc col σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.err err optV)
  | s_tableDrop_ok {σ alloc id cols rows k outCols outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableDrop cols rows k = .ok (outCols, outRows) →
      DynStep Δ D σ alloc (.tableDrop (.tableLit (some id) cols rows) (.lit (.str k)))
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols outRows))
  | s_tableDrop_err {σ alloc id cols rows k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalDynTableDrop cols rows k = .error err →
      DynStep Δ D σ alloc (.tableDrop (.tableLit (some id) cols rows) (.lit (.str k)))
        σ alloc (.err err none)
  | s_tableRename_tbl_step {σ σ' alloc alloc' tbl tbl' oldCol newCol} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl' oldCol newCol))
  | s_tableRename_tbl_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_old_step {σ σ' alloc alloc' tbl oldCol oldCol' newCol} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc oldCol σ' alloc' (.step oldCol') →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl oldCol' newCol))
  | s_tableRename_old_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      isDynVal tbl = true →
      DynStep Δ D σ alloc oldCol σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_new_step {σ σ' alloc alloc' tbl oldCol newCol newCol'} :
      isDynVal tbl = true →
      isDynVal oldCol = true →
      DynStep Δ D σ alloc newCol σ' alloc' (.step newCol') →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl oldCol newCol'))
  | s_tableRename_new_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      isDynVal tbl = true →
      isDynVal oldCol = true →
      DynStep Δ D σ alloc newCol σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_ok {σ alloc id cols rows kOld kNew outCols} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalTableRename cols kOld kNew = .ok outCols →
      DynStep Δ D σ alloc (.tableRename (.tableLit (some id) cols rows) (.lit (.str kOld)) (.lit (.str kNew)))
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols rows))
  | s_tableRename_err {σ alloc id cols rows kOld kNew err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      evalTableRename cols kOld kNew = .error err →
      DynStep Δ D σ alloc (.tableRename (.tableLit (some id) cols rows) (.lit (.str kOld)) (.lit (.str kNew)))
        σ alloc (.err err none)
  | s_tableSelect_tbl_step {σ σ' alloc alloc' tbl tbl' colsExprs} :
      DynStep Δ D σ alloc tbl σ' alloc' (.step tbl') →
      DynStep Δ D σ alloc (.tableSelect tbl colsExprs) σ' alloc' (.step (.tableSelect tbl' colsExprs))
  | s_tableSelect_tbl_err {σ σ' alloc alloc' tbl colsExprs err optV} :
      DynStep Δ D σ alloc tbl σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableSelect tbl colsExprs) σ' alloc' (.err err optV)
  | s_tableSelect_col_step {σ σ' alloc alloc' tbl vs e e' rest} :
      isDynVal tbl = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.tableSelect tbl (vs ++ e :: rest)) σ' alloc' (.step (.tableSelect tbl (vs ++ e' :: rest)))
  | s_tableSelect_col_err {σ σ' alloc alloc' tbl vs e rest err optV} :
      isDynVal tbl = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tableSelect tbl (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tableSelect_ok {σ alloc id cols rows vs outCols outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynTableSelect cols rows vs = .ok (outCols, outRows) →
      DynStep Δ D σ alloc (.tableSelect (.tableLit (some id) cols rows) vs)
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols outRows))
  | s_tableSelect_err {σ alloc id cols rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) →
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynTableSelect cols rows vs = .error err →
      DynStep Δ D σ alloc (.tableSelect (.tableLit (some id) cols rows) vs)
        σ alloc (.err err none)
  | s_allocRef_step {σ σ' alloc alloc' init init'} :
      DynStep Δ D σ alloc init σ' alloc' (.step init') →
      DynStep Δ D σ alloc (.allocRef init) σ' alloc' (.step (.allocRef init'))
  | s_allocRef_err {σ σ' alloc alloc' init err optV} :
      DynStep Δ D σ alloc init σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.allocRef init) σ' alloc' (.err err optV)
  | s_allocRef_val {σ alloc v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.allocRef v) (σ ++ [.refCell (some v)]) alloc (.step (.refVal σ.length))
  | s_allocUninit {σ alloc} :
      DynStep Δ D σ alloc .allocUninit (σ ++ [.refCell none]) alloc (.step (.refVal σ.length))
  | s_deref_step {σ σ' alloc alloc' e e'} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.deref e) σ' alloc' (.step (.deref e'))
  | s_deref_err {σ σ' alloc alloc' e err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.deref e) σ' alloc' (.err err optV)
  | s_deref_some {σ alloc loc v} :
      σ[loc]? = some (.refCell (some v)) →
      DynStep Δ D σ alloc (.deref (.refVal loc)) σ alloc (.step v)
  | s_deref_uninit {σ alloc loc} :
      σ[loc]? = some (.refCell none) →
      DynStep Δ D σ alloc (.deref (.refVal loc)) σ alloc (.err .uninitialized none)
  | s_setRef_ref_step {σ σ' alloc alloc' r r' val} :
      DynStep Δ D σ alloc r σ' alloc' (.step r') →
      DynStep Δ D σ alloc (.setRef r val) σ' alloc' (.step (.setRef r' val))
  | s_setRef_ref_err {σ σ' alloc alloc' r val err optV} :
      DynStep Δ D σ alloc r σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.setRef r val) σ' alloc' (.err err optV)
  | s_setRef_val_step {σ σ' alloc alloc' r val val'} :
      isDynVal r = true →
      DynStep Δ D σ alloc val σ' alloc' (.step val') →
      DynStep Δ D σ alloc (.setRef r val) σ' alloc' (.step (.setRef r val'))
  | s_setRef_val_err {σ σ' alloc alloc' r val err optV} :
      isDynVal r = true →
      DynStep Δ D σ alloc val σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.setRef r val) σ' alloc' (.err err optV)
  | s_setRef_ok {σ alloc loc opt v} :
      σ[loc]? = some (.refCell opt) →
      isDynVal v = true →
      DynStep Δ D σ alloc (.setRef (.refVal loc) v) (σ.set loc (.refCell (some v))) alloc (.step (.lit .nothing))
  | s_rawArrayLit_elem_step {σ σ' alloc alloc' vs e e' rest} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.rawArrayLit (vs ++ e :: rest))
        σ' alloc' (.step (.rawArrayLit (vs ++ e' :: rest)))
  | s_rawArrayLit_elem_err {σ σ' alloc alloc' vs e rest err optV} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayLit (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_rawArrayLit_alloc {σ alloc vs} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc (.rawArrayLit vs) (σ ++ [.arrCell vs]) alloc (.step (.arrVal σ.length))
  | s_rawArrayOf_init_step {σ σ' alloc alloc' init init' count} :
      DynStep Δ D σ alloc init σ' alloc' (.step init') →
      DynStep Δ D σ alloc (.rawArrayOf init count) σ' alloc' (.step (.rawArrayOf init' count))
  | s_rawArrayOf_init_err {σ σ' alloc alloc' init count err optV} :
      DynStep Δ D σ alloc init σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayOf init count) σ' alloc' (.err err optV)
  | s_rawArrayOf_cnt_step {σ σ' alloc alloc' init count count'} :
      isDynVal init = true →
      DynStep Δ D σ alloc count σ' alloc' (.step count') →
      DynStep Δ D σ alloc (.rawArrayOf init count) σ' alloc' (.step (.rawArrayOf init count'))
  | s_rawArrayOf_cnt_err {σ σ' alloc alloc' init count err optV} :
      isDynVal init = true →
      DynStep Δ D σ alloc count σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayOf init count) σ' alloc' (.err err optV)
  | s_rawArrayOf_ok {σ alloc v nv cnt} :
      isDynVal v = true →
      checkExactNonNegCount nv = .ok cnt →
      DynStep Δ D σ alloc (.rawArrayOf v (.lit (.num nv)))
        (σ ++ [.arrCell (List.replicate cnt v)]) alloc (.step (.arrVal σ.length))
  | s_rawArrayOf_err {σ alloc v nv err} :
      isDynVal v = true →
      checkExactNonNegCount nv = .error err →
      DynStep Δ D σ alloc (.rawArrayOf v (.lit (.num nv))) σ alloc (.err err none)
  | s_rawArrayGet_arr_step {σ σ' alloc alloc' arr arr' idx} :
      DynStep Δ D σ alloc arr σ' alloc' (.step arr') →
      DynStep Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.step (.rawArrayGet arr' idx))
  | s_rawArrayGet_arr_err {σ σ' alloc alloc' arr idx err optV} :
      DynStep Δ D σ alloc arr σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.err err optV)
  | s_rawArrayGet_idx_step {σ σ' alloc alloc' arr idx idx'} :
      isDynVal arr = true →
      DynStep Δ D σ alloc idx σ' alloc' (.step idx') →
      DynStep Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.step (.rawArrayGet arr idx'))
  | s_rawArrayGet_idx_err {σ σ' alloc alloc' arr idx err optV} :
      isDynVal arr = true →
      DynStep Δ D σ alloc idx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.err err optV)
  | s_rawArrayGet_ok {σ alloc loc vs nv v} :
      σ[loc]? = some (.arrCell vs) →
      evalDynRawArrayGet vs nv = .ok v →
      DynStep Δ D σ alloc (.rawArrayGet (.arrVal loc) (.lit (.num nv))) σ alloc (.step v)
  | s_rawArrayGet_err {σ alloc loc vs nv err} :
      σ[loc]? = some (.arrCell vs) →
      evalDynRawArrayGet vs nv = .error err →
      DynStep Δ D σ alloc (.rawArrayGet (.arrVal loc) (.lit (.num nv))) σ alloc (.err err none)
  | s_rawArraySet_arr_step {σ σ' alloc alloc' arr arr' idx val} :
      DynStep Δ D σ alloc arr σ' alloc' (.step arr') →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr' idx val))
  | s_rawArraySet_arr_err {σ σ' alloc alloc' arr idx val err optV} :
      DynStep Δ D σ alloc arr σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_idx_step {σ σ' alloc alloc' arr idx idx' val} :
      isDynVal arr = true →
      DynStep Δ D σ alloc idx σ' alloc' (.step idx') →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr idx' val))
  | s_rawArraySet_idx_err {σ σ' alloc alloc' arr idx val err optV} :
      isDynVal arr = true →
      DynStep Δ D σ alloc idx σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_val_step {σ σ' alloc alloc' arr idx val val'} :
      isDynVal arr = true →
      isDynVal idx = true →
      DynStep Δ D σ alloc val σ' alloc' (.step val') →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr idx val'))
  | s_rawArraySet_val_err {σ σ' alloc alloc' arr idx val err optV} :
      isDynVal arr = true →
      isDynVal idx = true →
      DynStep Δ D σ alloc val σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_ok {σ alloc loc vs nv v i} :
      σ[loc]? = some (.arrCell vs) →
      isDynVal v = true →
      checkExactIndex nv vs.length = .ok i →
      DynStep Δ D σ alloc (.rawArraySet (.arrVal loc) (.lit (.num nv)) v)
        (σ.set loc (.arrCell (vs.set i v))) alloc (.step (.arrVal loc))
  | s_rawArraySet_err {σ alloc loc vs nv v err} :
      σ[loc]? = some (.arrCell vs) →
      isDynVal v = true →
      checkExactIndex nv vs.length = .error err →
      DynStep Δ D σ alloc (.rawArraySet (.arrVal loc) (.lit (.num nv)) v) σ alloc (.err err none)
  | s_rawArrayLen_step {σ σ' alloc alloc' arr arr'} :
      DynStep Δ D σ alloc arr σ' alloc' (.step arr') →
      DynStep Δ D σ alloc (.rawArrayLen arr) σ' alloc' (.step (.rawArrayLen arr'))
  | s_rawArrayLen_err {σ σ' alloc alloc' arr err optV} :
      DynStep Δ D σ alloc arr σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.rawArrayLen arr) σ' alloc' (.err err optV)
  | s_rawArrayLen_ok {σ alloc loc vs} :
      σ[loc]? = some (.arrCell vs) →
      DynStep Δ D σ alloc (.rawArrayLen (.arrVal loc))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat vs.length) 1))))
  | s_adtCtor_arg_step {σ σ' alloc alloc' adtId varIdx optId vs e e' rest} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.adtCtor adtId varIdx optId (vs ++ e :: rest))
        σ' alloc' (.step (.adtCtor adtId varIdx optId (vs ++ e' :: rest)))
  | s_adtCtor_arg_err {σ σ' alloc alloc' adtId varIdx optId vs e rest err optV} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.adtCtor adtId varIdx optId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_adtCtor_alloc {σ alloc adtId varIdx vs} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc (.adtCtor adtId varIdx none vs)
        σ (alloc + 1) (.step (.adtCtor adtId varIdx (some alloc) vs))
  | s_cases_step {σ σ' alloc alloc' adtId scrut scrut' branches elseBr} :
      DynStep Δ D σ alloc scrut σ' alloc' (.step scrut') →
      DynStep Δ D σ alloc (.cases_ adtId scrut branches elseBr)
        σ' alloc' (.step (.cases_ adtId scrut' branches elseBr))
  | s_cases_err {σ σ' alloc alloc' adtId scrut branches elseBr err optV} :
      DynStep Δ D σ alloc scrut σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.cases_ adtId scrut branches elseBr) σ' alloc' (.err err optV)
  | s_cases_match {σ alloc adtId cAdtId varIdx id vs branches elseBr body} :
      (∀ v ∈ vs, isDynVal v = true) →
      findDynCasesBranch branches varIdx = some body →
      DynStep Δ D σ alloc
        (.cases_ adtId (.adtCtor cAdtId varIdx (some id) vs) branches elseBr)
        σ alloc (.step (dynSubstList Δ vs body))
  | s_cases_else {σ alloc adtId cAdtId varIdx id vs branches elseE} :
      (∀ v ∈ vs, isDynVal v = true) →
      findDynCasesBranch branches varIdx = none →
      DynStep Δ D σ alloc
        (.cases_ adtId (.adtCtor cAdtId varIdx (some id) vs) branches (some elseE))
        σ alloc (.step elseE)
  | s_isAdt_step {σ σ' alloc alloc' adtId e e'} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.isAdt adtId e) σ' alloc' (.step (.isAdt adtId e'))
  | s_isAdt_err {σ σ' alloc alloc' adtId e err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.isAdt adtId e) σ' alloc' (.err err optV)
  | s_isAdt_val {σ alloc adtId v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.isAdt adtId v) σ alloc (.step (.lit (.bool (isDynAdtMatch adtId v))))
  | s_isVariant_step {σ σ' alloc alloc' adtId varIdx e e'} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.isVariant adtId varIdx e) σ' alloc' (.step (.isVariant adtId varIdx e'))
  | s_isVariant_err {σ σ' alloc alloc' adtId varIdx e err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.isVariant adtId varIdx e) σ' alloc' (.err err optV)
  | s_isVariant_val {σ alloc adtId varIdx v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.isVariant adtId varIdx v) σ alloc (.step (.lit (.bool (isDynVariantMatch adtId varIdx v))))
  | s_asTag_step {σ σ' alloc alloc' tag s s' elseE} :
      DynStep Δ D σ alloc s σ' alloc' (.step s') →
      DynStep Δ D σ alloc (.asTag tag s elseE) σ' alloc' (.step (.asTag tag s' elseE))
  | s_asTag_err {σ σ' alloc alloc' tag s elseE err optV} :
      DynStep Δ D σ alloc s σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.asTag tag s elseE) σ' alloc' (.err err optV)
  | s_asTag_hit {σ alloc tag v elseE w} :
      isDynVal v = true →
      extractDynGroundVal tag v = some w →
      DynStep Δ D σ alloc (.asTag tag v elseE) σ alloc (.step w)
  | s_asTag_miss {σ alloc tag v elseE} :
      isDynVal v = true →
      extractDynGroundVal tag v = none →
      DynStep Δ D σ alloc (.asTag tag v elseE) σ alloc (.step elseE)
  | s_app_fn_step {σ σ' alloc alloc' fn fn' args} :
      DynStep Δ D σ alloc fn σ' alloc' (.step fn') →
      DynStep Δ D σ alloc (.app fn args) σ' alloc' (.step (.app fn' args))
  | s_app_fn_err {σ σ' alloc alloc' fn args err optV} :
      DynStep Δ D σ alloc fn σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.app fn args) σ' alloc' (.err err optV)
  | s_app_arg_step {σ σ' alloc alloc' fn vs e e' rest} :
      isDynVal fn = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.app fn (vs ++ e :: rest)) σ' alloc' (.step (.app fn (vs ++ e' :: rest)))
  | s_app_arg_err {σ σ' alloc alloc' fn vs e rest err optV} :
      isDynVal fn = true →
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.app fn (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_app_lam {σ alloc arity body vs} :
      (∀ v ∈ vs, isDynVal v = true) →
      vs.length = arity →
      DynStep Δ D σ alloc (.app (.lam arity body) vs) σ alloc (.step (dynSubstList Δ vs body))
  | s_app_recLam {σ alloc arities bodies idx arity fbody vs} :
      (∀ v ∈ vs, isDynVal v = true) →
      arities.length = bodies.length →
      arities[idx]? = some arity →
      bodies[idx]? = some fbody →
      vs.length = arity →
      DynStep Δ D σ alloc (.app (.recLam arities bodies idx) vs)
        σ alloc (.step (dynSubstList Δ (vs ++ mkDynRecLams arities bodies) fbody))
  | s_prim_arg_step {σ σ' alloc alloc' p vs e e' rest} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.primApp p (vs ++ e :: rest)) σ' alloc' (.step (.primApp p (vs ++ e' :: rest)))
  | s_prim_arg_err {σ σ' alloc alloc' p vs e rest err optV} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.primApp p (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_prim_ok {σ alloc p vs v'} :
      (∀ v ∈ vs, isDynVal v = true) →
      δ_step Δ σ p vs = some (.ok v') →
      DynStep Δ D σ alloc (.primApp p vs) σ alloc (.step v')
  | s_prim_err {σ alloc p vs err} :
      (∀ v ∈ vs, isDynVal v = true) →
      δ_step Δ σ p vs = some (.error err) →
      DynStep Δ D σ alloc (.primApp p vs) σ alloc (.err err none)
  | s_eqStep_arg_step {σ σ' alloc alloc' sId rId mId vs e e' rest} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.eqStep sId rId mId (vs ++ e :: rest))
        σ' alloc' (.step (.eqStep sId rId mId (vs ++ e' :: rest)))
  | s_eqStep_arg_err {σ σ' alloc alloc' sId rId mId vs e rest err optV} :
      (∀ v ∈ vs, isDynVal v = true) →
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.eqStep sId rId mId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_eqStep_ok {σ σ' alloc alloc' sId rId mId vs v'} :
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynEqStep Δ D σ alloc sId rId mId vs = some (σ', alloc', .ok v') →
      DynStep Δ D σ alloc (.eqStep sId rId mId vs) σ' alloc' (.step v')
  | s_eqStep_err {σ alloc sId rId mId vs err} :
      (∀ v ∈ vs, isDynVal v = true) →
      evalDynEqStep Δ D σ alloc sId rId mId vs = some (σ, alloc, .error err) →
      DynStep Δ D σ alloc (.eqStep sId rId mId vs) σ alloc (.err err none)
  | s_let_step {σ σ' alloc alloc' val val' body} :
      DynStep Δ D σ alloc val σ' alloc' (.step val') →
      DynStep Δ D σ alloc (.let_ val body) σ' alloc' (.step (.let_ val' body))
  | s_let_err {σ σ' alloc alloc' val body err optV} :
      DynStep Δ D σ alloc val σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.let_ val body) σ' alloc' (.err err optV)
  | s_let_val {σ alloc v body} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.let_ v body) σ alloc (.step (dynSubstList Δ [v] body))
  | s_if_step {σ σ' alloc alloc' cond cond' tBr eBr} :
      DynStep Δ D σ alloc cond σ' alloc' (.step cond') →
      DynStep Δ D σ alloc (.if_ cond tBr eBr) σ' alloc' (.step (.if_ cond' tBr eBr))
  | s_if_err {σ σ' alloc alloc' cond tBr eBr err optV} :
      DynStep Δ D σ alloc cond σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.if_ cond tBr eBr) σ' alloc' (.err err optV)
  | s_if_true {σ alloc tBr eBr} :
      DynStep Δ D σ alloc (.if_ (.lit (.bool true)) tBr eBr) σ alloc (.step tBr)
  | s_if_false {σ alloc tBr eBr} :
      DynStep Δ D σ alloc (.if_ (.lit (.bool false)) tBr eBr) σ alloc (.step eBr)
  | s_seq_step {σ σ' alloc alloc' e1 e1' e2} :
      DynStep Δ D σ alloc e1 σ' alloc' (.step e1') →
      DynStep Δ D σ alloc (.seq e1 e2) σ' alloc' (.step (.seq e1' e2))
  | s_seq_err {σ σ' alloc alloc' e1 e2 err optV} :
      DynStep Δ D σ alloc e1 σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.seq e1 e2) σ' alloc' (.err err optV)
  | s_seq_val {σ alloc v e2} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.seq v e2) σ alloc (.step e2)
  | s_tryCatch_val {σ alloc v handler} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.tryCatch v handler) σ alloc (.step v)
  | s_tryCatch_step {σ σ' alloc alloc' body body' handler} :
      DynStep Δ D σ alloc body σ' alloc' (.step body') →
      DynStep Δ D σ alloc (.tryCatch body handler) σ' alloc' (.step (.tryCatch body' handler))
  | s_tryCatch_host {σ σ' alloc alloc' body handler err optV} :
      err.isUncatchable = true →
      DynStep Δ D σ alloc body σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tryCatch body handler) σ' alloc' (.err err optV)
  | s_tryCatch_catch {σ σ' alloc alloc' body handler err optV} :
      err.isUncatchable = false →
      DynStep Δ D σ alloc body σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.tryCatch body handler) σ' alloc'
        (.step (.app handler [.lit (.str err.toWireName),
          match optV with | some v => v | none => .lit (.str err.toWireName)]))
  | s_raise_step {σ σ' alloc alloc' e e'} :
      DynStep Δ D σ alloc e σ' alloc' (.step e') →
      DynStep Δ D σ alloc (.raise e) σ' alloc' (.step (.raise e'))
  | s_raise_err {σ σ' alloc alloc' e err optV} :
      DynStep Δ D σ alloc e σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.raise e) σ' alloc' (.err err optV)
  | s_raise_val {σ alloc v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.raise v) σ alloc (.err .userRaise (some v))
  | s_refineCast_step {σ σ' alloc alloc' lbl val val' cond} :
      DynStep Δ D σ alloc val σ' alloc' (.step val') →
      DynStep Δ D σ alloc (.refineCast lbl val cond) σ' alloc' (.step (.refineCast lbl val' cond))
  | s_refineCast_err {σ σ' alloc alloc' lbl val cond err optV} :
      DynStep Δ D σ alloc val σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.refineCast lbl val cond) σ' alloc' (.err err optV)
  | s_refineCast_val {σ alloc lbl v cond} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.refineCast lbl v cond)
        σ alloc (.step (.refineCheck lbl v (dynSubstList Δ [v] cond)))
  | s_refineCheck_step {σ σ' alloc alloc' lbl v cond cond'} :
      isDynVal v = true →
      DynStep Δ D σ alloc cond σ' alloc' (.step cond') →
      DynStep Δ D σ alloc (.refineCheck lbl v cond) σ' alloc' (.step (.refineCheck lbl v cond'))
  | s_refineCheck_err {σ σ' alloc alloc' lbl v cond err optV} :
      isDynVal v = true →
      DynStep Δ D σ alloc cond σ' alloc' (.err err optV) →
      DynStep Δ D σ alloc (.refineCheck lbl v cond) σ' alloc' (.err err optV)
  | s_refineCheck_true {σ alloc lbl v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.refineCheck lbl v (.lit (.bool true))) σ alloc (.step v)
  | s_refineCheck_false {σ alloc lbl v} :
      isDynVal v = true →
      DynStep Δ D σ alloc (.refineCheck lbl v (.lit (.bool false))) σ alloc
        (.err .predicateFailure (some (.lit (.str (predicateFailureMsg lbl)))))

end StaticPyret
