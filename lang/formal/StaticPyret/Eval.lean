import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Prim
import StaticPyret.Semantics

namespace StaticPyret

inductive ArgStepResult where
  | allVals : ArgStepResult
  | stepped : Nat → List Expr → Expr → List Expr → ArgStepResult
  | errored : Nat → DynErr → ArgStepResult
  | stuck   : ArgStepResult
  deriving Repr, BEq, Inhabited

inductive FieldStepResult where
  | allVals : FieldStepResult
  | stepped : Nat → List (String × Expr) → String → Expr → List (String × Expr) → FieldStepResult
  | errored : Nat → DynErr → FieldStepResult
  | stuck   : FieldStepResult
  deriving Repr, BEq, Inhabited

inductive RowStepResult where
  | allVals : RowStepResult
  | stepped : Nat → List (List Expr) → List Expr → Expr → List Expr → List (List Expr) → RowStepResult
  | errored : Nat → DynErr → RowStepResult
  | stuck   : RowStepResult
  deriving Repr, BEq, Inhabited

mutual
def stepFn (Δ : Adts) (D : Defs) (alloc : Nat) : Expr → Option (Nat × StepOutcome)
  | .bvar _ => none
  | .gvar i =>
    match D[i]? with
    | some d => some (alloc, .step d.body)
    | none => none
  | .lit _ => none
  | .lam _ _ => none
  | .recLam _ _ _ _ => none
  | .methVal _ _ _ => none
  | .tyLam _ => none
  | .keyLam _ _ => none
  | .rowLam _ _ => none
  | .letrec sig bodies body =>
    some (alloc, .step (substList Δ (mkRecLams sig bodies) body))
  | .fold muTy e =>
    if isVal e then none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.fold muTy e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .unfold e =>
    if isVal e then
      match e with
      | .fold _ v =>
        if isVal v then some (alloc, .step v) else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.unfold e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tyApp e argTy =>
    if isVal e then
      match e with
      | .tyLam body => some (alloc, .step (substTyExpr0 argTy body))
      | .recLam sig bodies idx pArgs =>
        match sig[idx]? with
        | some (pbs, _, _) =>
          if pArgs.length < pbs.length then
            some (alloc, .step (.recLam sig bodies idx (pArgs ++ [.ty argTy])))
          else none
        | none => none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.tyApp e' argTy))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .keyApp e k =>
    if isVal e then
      match e with
      | .keyLam _ body => some (alloc, .step (substKeyExpr0 k body))
      | .recLam sig bodies idx pArgs =>
        match sig[idx]? with
        | some (pbs, _, _) =>
          if pArgs.length < pbs.length then
            some (alloc, .step (.recLam sig bodies idx (pArgs ++ [.key k])))
          else none
        | none => none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.keyApp e' k))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowApp e sch =>
    if isVal e then
      match e with
      | .rowLam _ body => some (alloc, .step (substRowExpr0 sch body))
      | .recLam sig bodies idx pArgs =>
        match sig[idx]? with
        | some (pbs, _, _) =>
          if pArgs.length < pbs.length then
            some (alloc, .step (.recLam sig bodies idx (pArgs ++ [.row sch])))
          else none
        | none => none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.rowApp e' sch))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tuple optId es =>
    match stepArgList Δ D alloc es with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.tuple (some alloc) es))
      | some _ => none
    | .stepped alloc' vs e' rest => some (alloc', .step (.tuple optId (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .tupleGet e idx =>
    if isVal e then
      match e with
      | .tuple (some _) vs =>
        if isValList vs then
          match vs[idx]? with
          | some v => some (alloc, .step v)
          | none => none
        else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.tupleGet e' idx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .record optId fs =>
    match stepFieldList Δ D alloc fs with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.record (some alloc) fs))
      | some _ => none
    | .stepped alloc' vfs k e' rest => some (alloc', .step (.record optId (vfs ++ (k, e') :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .recExtend base updates =>
    if isVal base then
      match stepFieldList Δ D alloc updates with
      | .allVals =>
        match base with
        | .record (some id) vfs =>
          if isValFields vfs then
            some (alloc + 1, .step (.record (some alloc) (mergeRecExtend Δ D (.record (some id) vfs) vfs updates)))
          else none
        | _ => none
      | .stepped alloc' uvs k e' rest =>
        some (alloc', .step (.recExtend base (uvs ++ (k, e') :: rest)))
      | .errored alloc' err => some (alloc', .err err)
      | .stuck => none
    else
      match stepFn Δ D alloc base with
      | some (alloc', .step base') => some (alloc', .step (.recExtend base' updates))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .getField e k =>
    if isVal e then
      match e with
      | .record (some id) vfs =>
        if isValFields vfs then
          match lookupFieldExpr vfs k with
          | some (.methVal selfTy ps body) =>
            some (alloc, .step (bindMethodSelf Δ D (.record (some id) vfs) selfTy ps body))
          | some fv => some (alloc, .step fv)
          | none => some (alloc, .err .fieldNotFound)
        else none
      | _ => none
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.getField e' k))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowLit optId fs =>
    match stepFieldList Δ D alloc fs with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.rowLit (some alloc) fs))
      | some _ => none
    | .stepped alloc' vfs k e' rest => some (alloc', .step (.rowLit optId (vfs ++ (k, e') :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .rowLit1 col val =>
    if isVal col then
      if isVal val then
        match col with
        | .lit (.str s) => some (alloc + 1, .step (.rowLit (some alloc) [(s, val)]))
        | _ => none
      else
        match stepFn Δ D alloc val with
        | some (alloc', .step val') => some (alloc', .step (.rowLit1 col val'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc col with
      | some (alloc', .step col') => some (alloc', .step (.rowLit1 col' val))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowGet row col =>
    if isVal row then
      if isVal col then
        match row, col with
        | .rowLit (some _) vfs, .lit (.str k) =>
          if isValFields vfs then
            match lookupFieldExpr vfs k with
            | some fv => some (alloc, .step fv)
            | none => some (alloc, .err .fieldNotFound)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc col with
        | some (alloc', .step col') => some (alloc', .step (.rowGet row col'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc row with
      | some (alloc', .step row') => some (alloc', .step (.rowGet row' col))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowHas row col =>
    if isVal row then
      if isVal col then
        match row, col with
        | .rowLit (some _) vfs, .lit (.str k) =>
          if isValFields vfs then
            some (alloc, .step (.lit (.bool (lookupFieldExpr vfs k).isSome)))
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc col with
        | some (alloc', .step col') => some (alloc', .step (.rowHas row col'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc row with
      | some (alloc', .step row') => some (alloc', .step (.rowHas row' col))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowColCount row =>
    if isVal row then
      match row with
      | .rowLit (some _) vfs =>
        if isValFields vfs then
          some (alloc, .step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))))
        else none
      | _ => none
    else
      match stepFn Δ D alloc row with
      | some (alloc', .step row') => some (alloc', .step (.rowColCount row'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .rowColNameN row idx =>
    if isVal row then
      if isVal idx then
        match row, idx with
        | .rowLit (some _) vfs, .lit (.num nv) =>
          if isValFields vfs then
            match evalRowColNameN vfs nv with
            | .ok c => some (alloc, .step (.lit (.str c)))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc idx with
        | some (alloc', .step idx') => some (alloc', .step (.rowColNameN row idx'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc row with
      | some (alloc', .step row') => some (alloc', .step (.rowColNameN row' idx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableLit optId cols hintTys rows =>
    match stepRowList Δ D alloc rows with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.tableLit (some alloc) cols hintTys rows))
      | some _ => none
    | .stepped alloc' vrows vs e' restCells restRows =>
      some (alloc', .step (.tableLit optId cols hintTys (vrows ++ (vs ++ e' :: restCells) :: restRows)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .tableEmpty1 col valTy =>
    if isVal col then
      match col with
      | .lit (.str s) => some (alloc + 1, .step (.tableLit (some alloc) [s] [valTy] []))
      | _ => none
    else
      match stepFn Δ D alloc col with
      | some (alloc', .step col') => some (alloc', .step (.tableEmpty1 col' valTy))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableEmptyFromRow row =>
    if isVal row then
      match row with
      | .rowLit (some _) vfs =>
        if isValFields vfs then
          some (alloc + 1, .step (.tableLit (some alloc) (vfs.map Prod.fst) (List.replicate vfs.length .top) []))
        else none
      | _ => none
    else
      match stepFn Δ D alloc row with
      | some (alloc', .step row') => some (alloc', .step (.tableEmptyFromRow row'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableLen tbl =>
    if isVal tbl then
      match tbl with
      | .tableLit (some _) _ _ rows =>
        if isValRows rows then
          some (alloc, .step (.lit (.num (mkExact (Int.ofNat rows.length) 1))))
        else none
      | _ => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableLen tbl'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableColCount tbl =>
    if isVal tbl then
      match tbl with
      | .tableLit (some _) cols _ rows =>
        if isValRows rows then
          some (alloc, .step (.lit (.num (mkExact (Int.ofNat cols.length) 1))))
        else none
      | _ => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableColCount tbl'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableColNameN tbl idx =>
    if isVal tbl then
      if isVal idx then
        match tbl, idx with
        | .tableLit (some _) cols _ rows, .lit (.num nv) =>
          if isValRows rows then
            match evalTableColNameN cols nv with
            | .ok c => some (alloc, .step (.lit (.str c)))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc idx with
        | some (alloc', .step idx') => some (alloc', .step (.tableColNameN tbl idx'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableColNameN tbl' idx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableRowN tbl idx =>
    if isVal tbl then
      if isVal idx then
        match tbl, idx with
        | .tableLit (some _) cols _ rows, .lit (.num nv) =>
          if isValRows rows then
            match evalTableRowN cols rows nv with
            | .ok outFs => some (alloc + 1, .step (.rowLit (some alloc) outFs))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc idx with
        | some (alloc', .step idx') => some (alloc', .step (.tableRowN tbl idx'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableRowN tbl' idx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableCell tbl rowIdx col =>
    if isVal tbl then
      if isVal rowIdx then
        if isVal col then
          match tbl, rowIdx, col with
          | .tableLit (some _) cols _ rows, .lit (.num nv), .lit (.str k) =>
            if isValRows rows then
              match evalTableCell cols rows nv k with
              | .ok cell => some (alloc, .step cell)
              | .error err => some (alloc, .err err)
            else none
          | _, _, _ => none
        else
          match stepFn Δ D alloc col with
          | some (alloc', .step col') => some (alloc', .step (.tableCell tbl rowIdx col'))
          | some (alloc', .err err) => some (alloc', .err err)
          | none => none
      else
        match stepFn Δ D alloc rowIdx with
        | some (alloc', .step rowIdx') => some (alloc', .step (.tableCell tbl rowIdx' col))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableCell tbl' rowIdx col))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableCellIndex tbl rowIdx colIdx =>
    if isVal tbl then
      if isVal rowIdx then
        if isVal colIdx then
          match tbl, rowIdx, colIdx with
          | .tableLit (some _) cols _ rows, .lit (.num rnv), .lit (.num cnv) =>
            if isValRows rows then
              match evalTableCellIndex cols rows rnv cnv with
              | .ok cell => some (alloc, .step cell)
              | .error err => some (alloc, .err err)
            else none
          | _, _, _ => none
        else
          match stepFn Δ D alloc colIdx with
          | some (alloc', .step colIdx') => some (alloc', .step (.tableCellIndex tbl rowIdx colIdx'))
          | some (alloc', .err err) => some (alloc', .err err)
          | none => none
      else
        match stepFn Δ D alloc rowIdx with
        | some (alloc', .step rowIdx') => some (alloc', .step (.tableCellIndex tbl rowIdx' colIdx))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableCellIndex tbl' rowIdx colIdx))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableRow tbl args =>
    if isVal tbl then
      match stepArgList Δ D alloc args with
      | .allVals =>
        match tbl with
        | .tableLit (some _) cols _ rows =>
          if isValRows rows then
            match evalTableRow cols args with
            | .ok outFs => some (alloc + 1, .step (.rowLit (some alloc) outFs))
            | .error err => some (alloc, .err err)
          else none
        | _ => none
      | .stepped alloc' vs e' rest => some (alloc', .step (.tableRow tbl (vs ++ e' :: rest)))
      | .errored alloc' err => some (alloc', .err err)
      | .stuck => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableRow tbl' args))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableEmpty tbl =>
    if isVal tbl then
      match tbl with
      | .tableLit (some _) cols hintTys rows =>
        if isValRows rows then
          some (alloc + 1, .step (.tableLit (some alloc) cols hintTys []))
        else none
      | _ => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableEmpty tbl'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableAddRow tbl row =>
    if isVal tbl then
      if isVal row then
        match tbl, row with
        | .tableLit (some _) cols hintTys rows, .rowLit (some _) vfs =>
          if isValRows rows && isValFields vfs then
            match evalTableAddRow cols rows vfs with
            | .ok outRows => some (alloc + 1, .step (.tableLit (some alloc) cols hintTys outRows))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc row with
        | some (alloc', .step row') => some (alloc', .step (.tableAddRow tbl row'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableAddRow tbl' row))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableStack t1 t2 =>
    if isVal t1 then
      if isVal t2 then
        match t1, t2 with
        | .tableLit (some _) cols1 hint1 rows1, .tableLit (some _) cols2 _ rows2 =>
          if isValRows rows1 && isValRows rows2 then
            match evalTableStack cols1 rows1 cols2 rows2 with
            | .ok outRows => some (alloc + 1, .step (.tableLit (some alloc) cols1 hint1 outRows))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc t2 with
        | some (alloc', .step t2') => some (alloc', .step (.tableStack t1 t2'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc t1 with
      | some (alloc', .step t1') => some (alloc', .step (.tableStack t1' t2))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableHConcat t1 t2 =>
    if isVal t1 then
      if isVal t2 then
        match t1, t2 with
        | .tableLit (some _) cols1 hint1 rows1, .tableLit (some _) cols2 hint2 rows2 =>
          if isValRows rows1 && isValRows rows2 then
            match evalTableHConcat cols1 rows1 cols2 rows2 with
            | .ok outRows =>
              some (alloc + 1, .step (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc t2 with
        | some (alloc', .step t2') => some (alloc', .step (.tableHConcat t1 t2'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc t1 with
      | some (alloc', .step t1') => some (alloc', .step (.tableHConcat t1' t2))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableReplaceCol tbl col valsTbl =>
    if isVal tbl then
      if isVal col then
        if isVal valsTbl then
          match tbl, col, valsTbl with
          | .tableLit (some _) cols hintTys rows, .lit (.str k), .tableLit (some _) vCols _ vRows =>
            if isValRows rows && isValRows vRows then
              match evalTableReplaceCol cols rows k vCols vRows with
              | .ok outRows => some (alloc + 1, .step (.tableLit (some alloc) cols hintTys outRows))
              | .error err => some (alloc, .err err)
            else none
          | _, _, _ => none
        else
          match stepFn Δ D alloc valsTbl with
          | some (alloc', .step valsTbl') => some (alloc', .step (.tableReplaceCol tbl col valsTbl'))
          | some (alloc', .err err) => some (alloc', .err err)
          | none => none
      else
        match stepFn Δ D alloc col with
        | some (alloc', .step col') => some (alloc', .step (.tableReplaceCol tbl col' valsTbl))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableReplaceCol tbl' col valsTbl))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableDrop tbl col =>
    if isVal tbl then
      if isVal col then
        match tbl, col with
        | .tableLit (some _) cols hintTys rows, .lit (.str k) =>
          if isValRows rows then
            match evalTableDrop cols hintTys rows k with
            | .ok (outCols, outHints, outRows) =>
              some (alloc + 1, .step (.tableLit (some alloc) outCols outHints outRows))
            | .error err => some (alloc, .err err)
          else none
        | _, _ => none
      else
        match stepFn Δ D alloc col with
        | some (alloc', .step col') => some (alloc', .step (.tableDrop tbl col'))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableDrop tbl' col))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableRename tbl oldCol newCol =>
    if isVal tbl then
      if isVal oldCol then
        if isVal newCol then
          match tbl, oldCol, newCol with
          | .tableLit (some _) cols hintTys rows, .lit (.str kOld), .lit (.str kNew) =>
            if isValRows rows then
              match evalTableRename cols kOld kNew with
              | .ok outCols => some (alloc + 1, .step (.tableLit (some alloc) outCols hintTys rows))
              | .error err => some (alloc, .err err)
            else none
          | _, _, _ => none
        else
          match stepFn Δ D alloc newCol with
          | some (alloc', .step newCol') => some (alloc', .step (.tableRename tbl oldCol newCol'))
          | some (alloc', .err err) => some (alloc', .err err)
          | none => none
      else
        match stepFn Δ D alloc oldCol with
        | some (alloc', .step oldCol') => some (alloc', .step (.tableRename tbl oldCol' newCol))
        | some (alloc', .err err) => some (alloc', .err err)
        | none => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableRename tbl' oldCol newCol))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .tableSelect tbl colsExprs =>
    if isVal tbl then
      match stepArgList Δ D alloc colsExprs with
      | .allVals =>
        match tbl with
        | .tableLit (some _) cols _ rows =>
          if isValRows rows then
            match evalTableSelect cols rows colsExprs with
            | .ok (outCols, outRows) =>
              some (alloc + 1, .step (.tableLit (some alloc) outCols (List.replicate outCols.length .top) outRows))
            | .error err => some (alloc, .err err)
          else none
        | _ => none
      | .stepped alloc' vs e' rest => some (alloc', .step (.tableSelect tbl (vs ++ e' :: rest)))
      | .errored alloc' err => some (alloc', .err err)
      | .stuck => none
    else
      match stepFn Δ D alloc tbl with
      | some (alloc', .step tbl') => some (alloc', .step (.tableSelect tbl' colsExprs))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .adtCtor adtId varIdx tyArgs optId args =>
    match stepArgList Δ D alloc args with
    | .allVals =>
      match optId with
      | none => some (alloc + 1, .step (.adtCtor adtId varIdx tyArgs (some alloc) args))
      | some _ => none
    | .stepped alloc' vs e' rest =>
      some (alloc', .step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    if isVal scrut then
      match scrut with
      | .adtCtor _ varIdx _ (some _) vs =>
        if isValList vs then
          match findCasesBranch branches varIdx with
          | some body => some (alloc, .step (substList Δ vs body))
          | none =>
            match elseBr with
            | some elseE => some (alloc, .step elseE)
            | none => none
        else none
      | _ => none
    else
      match stepFn Δ D alloc scrut with
      | some (alloc', .step scrut') =>
        some (alloc', .step (.cases_ adtId tyArgs retTy scrut' branches elseBr))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .isAdt adtId e =>
    if isVal e then
      some (alloc, .step (.lit (.bool (isAdtMatch adtId e))))
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.isAdt adtId e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .isVariant adtId varIdx e =>
    if isVal e then
      some (alloc, .step (.lit (.bool (isVariantMatch adtId varIdx e))))
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.isVariant adtId varIdx e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .app fn args =>
    if isVal fn then
      match stepArgList Δ D alloc args with
      | .allVals =>
        match fn with
        | .lam ps body =>
          if args.length == ps.length then
            some (alloc, .step (substList Δ args body))
          else none
        | .recLam sig bodies idx pArgs =>
          if sig.length == bodies.length then
            match sig[idx]?, bodies[idx]? with
            | some (pbs, ps, _), some fbody =>
              if pArgs.length == pbs.length && args.length == ps.length then
                some (alloc, .step (substList Δ (args ++ mkRecLams sig bodies) (applyPolyArgsExpr pbs pArgs fbody)))
              else none
            | _, _ => none
          else none
        | _ => none
      | .stepped alloc' vs e' rest => some (alloc', .step (.app fn (vs ++ e' :: rest)))
      | .errored alloc' err => some (alloc', .err err)
      | .stuck => none
    else
      match stepFn Δ D alloc fn with
      | some (alloc', .step fn') => some (alloc', .step (.app fn' args))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .primApp p args =>
    match stepArgList Δ D alloc args with
    | .allVals =>
      match δ_step Δ p args with
      | some (.ok v') => some (alloc, .step v')
      | some (.error err) => some (alloc, .err err)
      | none => none
    | .stepped alloc' vs e' rest => some (alloc', .step (.primApp p (vs ++ e' :: rest)))
    | .errored alloc' err => some (alloc', .err err)
    | .stuck => none
  | .let_ ty val body =>
    if isVal val then
      some (alloc, .step (substList Δ [val] body))
    else
      match stepFn Δ D alloc val with
      | some (alloc', .step val') => some (alloc', .step (.let_ ty val' body))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .if_ cond tBr eBr =>
    if isVal cond then
      match cond with
      | .lit (.bool true) => some (alloc, .step tBr)
      | .lit (.bool false) => some (alloc, .step eBr)
      | _ => none
    else
      match stepFn Δ D alloc cond with
      | some (alloc', .step cond') => some (alloc', .step (.if_ cond' tBr eBr))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .seq e1 e2 =>
    if isVal e1 then
      some (alloc, .step e2)
    else
      match stepFn Δ D alloc e1 with
      | some (alloc', .step e1') => some (alloc', .step (.seq e1' e2))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .sub e T =>
    if isVal e then
      some (alloc, .step e)
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.sub e' T))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none
  | .raise e =>
    if isVal e then
      some (alloc, .err .userRaise)
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => some (alloc', .step (.raise e'))
      | some (alloc', .err err) => some (alloc', .err err)
      | none => none

def stepArgList (Δ : Adts) (D : Defs) (alloc : Nat) : List Expr → ArgStepResult
  | [] => .allVals
  | e :: es =>
    if isVal e then
      match stepArgList Δ D alloc es with
      | .allVals => .allVals
      | .stepped alloc' vs e' rest => .stepped alloc' (e :: vs) e' rest
      | .errored alloc' err => .errored alloc' err
      | .stuck => .stuck
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => .stepped alloc' [] e' es
      | some (alloc', .err err) => .errored alloc' err
      | none => .stuck

def stepFieldList (Δ : Adts) (D : Defs) (alloc : Nat) : List (String × Expr) → FieldStepResult
  | [] => .allVals
  | (k, e) :: fs =>
    if isVal e then
      match stepFieldList Δ D alloc fs with
      | .allVals => .allVals
      | .stepped alloc' vfs fk e' rest => .stepped alloc' ((k, e) :: vfs) fk e' rest
      | .errored alloc' err => .errored alloc' err
      | .stuck => .stuck
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => .stepped alloc' [] k e' fs
      | some (alloc', .err err) => .errored alloc' err
      | none => .stuck

def stepRowList (Δ : Adts) (D : Defs) (alloc : Nat) : List (List Expr) → RowStepResult
  | [] => .allVals
  | r :: rs =>
    match stepArgList Δ D alloc r with
    | .allVals =>
      match stepRowList Δ D alloc rs with
      | .allVals => .allVals
      | .stepped alloc' vrows vs e' restCells restRows =>
        .stepped alloc' (r :: vrows) vs e' restCells restRows
      | .errored alloc' err => .errored alloc' err
      | .stuck => .stuck
    | .stepped alloc' vs e' restCells => .stepped alloc' [] vs e' restCells rs
    | .errored alloc' err => .errored alloc' err
    | .stuck => .stuck
end

theorem isValList_to_forall : ∀ {vs : List Expr}, isValList vs = true → ∀ v ∈ vs, isVal v = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp [isValList] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isValList_to_forall h.2 _ hrest

theorem forall_to_isValList : ∀ {vs : List Expr}, (∀ v ∈ vs, isVal v = true) → isValList vs = true
  | [], _ => rfl
  | v :: vs, hall => by
    simp [isValList, hall v List.mem_cons_self,
      forall_to_isValList (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem isValFields_to_forall :
    ∀ {vfs : List (String × Expr)}, isValFields vfs = true → ∀ p ∈ vfs, isVal p.2 = true
  | [], _, _, hm => by cases hm
  | (_, _) :: _, h, _, hm => by
    simp [isValFields] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isValFields_to_forall h.2 _ hrest

theorem forall_to_isValFields :
    ∀ {vfs : List (String × Expr)}, (∀ p ∈ vfs, isVal p.2 = true) → isValFields vfs = true
  | [], _ => rfl
  | (k, v) :: vfs, hall => by
    simp [isValFields, hall (k, v) List.mem_cons_self,
      forall_to_isValFields (fun p hp => hall p (List.mem_cons_of_mem _ hp))]

theorem isValRows_to_forall :
    ∀ {vrows : List (List Expr)}, isValRows vrows = true → ∀ r ∈ vrows, ∀ v ∈ r, isVal v = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp [isValRows] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact isValList_to_forall h.1
    | inr hrest => exact isValRows_to_forall h.2 _ hrest

theorem forall_to_isValRows :
    ∀ {vrows : List (List Expr)}, (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) → isValRows vrows = true
  | [], _ => rfl
  | r :: rs, hall => by
    simp [isValRows, forall_to_isValList (hall r List.mem_cons_self),
      forall_to_isValRows (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private def ArgStepSpec (Δ : Adts) (D : Defs) (alloc : Nat) (es : List Expr) : ArgStepResult → Prop
  | .allVals => ∀ v ∈ es, isVal v = true
  | .stepped alloc' vs e' rest =>
    ∃ e0, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D alloc e0 alloc' (.step e')
  | .errored alloc' err =>
    ∃ vs e0 rest, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isVal v = true) ∧ Step Δ D alloc e0 alloc' (.err err)
  | .stuck => True

private def FieldStepSpec (Δ : Adts) (D : Defs) (alloc : Nat) (fs : List (String × Expr)) :
    FieldStepResult → Prop
  | .allVals => ∀ p ∈ fs, isVal p.2 = true
  | .stepped alloc' vfs k e' rest =>
    ∃ e0, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D alloc e0 alloc' (.step e')
  | .errored alloc' err =>
    ∃ vfs k e0 rest, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isVal p.2 = true) ∧ Step Δ D alloc e0 alloc' (.err err)
  | .stuck => True

private def RowStepSpec (Δ : Adts) (D : Defs) (alloc : Nat) (rows : List (List Expr)) :
    RowStepResult → Prop
  | .allVals => ∀ r ∈ rows, ∀ v ∈ r, isVal v = true
  | .stepped alloc' vrows vs e' restCells restRows =>
    ∃ e0, rows = vrows ++ (vs ++ e0 :: restCells) :: restRows ∧
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) ∧
      (∀ v ∈ vs, isVal v = true) ∧
      Step Δ D alloc e0 alloc' (.step e')
  | .errored alloc' err =>
    ∃ vrows vs e0 restCells restRows,
      rows = vrows ++ (vs ++ e0 :: restCells) :: restRows ∧
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) ∧
      (∀ v ∈ vs, isVal v = true) ∧
      Step Δ D alloc e0 alloc' (.err err)
  | .stuck => True

mutual
theorem stepFn_sound_main {Δ : Adts} {D : Defs} :
    ∀ {alloc : Nat} {e : Expr} {alloc' : Nat} {out : StepOutcome},
      stepFn Δ D alloc e = some (alloc', out) → Step Δ D alloc e alloc' out
  | _, .bvar _, _, _, h => by simp [stepFn] at h
  | _, .gvar i, _, _, h => by
    unfold stepFn at h
    cases hd : D[i]? with
    | none => simp [hd] at h
    | some d => simp [hd] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_gvar hd
  | _, .lit _, _, _, h => by simp [stepFn] at h
  | _, .lam _ _, _, _, h => by simp [stepFn] at h
  | _, .recLam _ _ _ _, _, _, h => by simp [stepFn] at h
  | _, .methVal _ _ _, _, _, h => by simp [stepFn] at h
  | _, .tyLam _, _, _, h => by simp [stepFn] at h
  | _, .keyLam _ _, _, _, h => by simp [stepFn] at h
  | _, .rowLam _ _, _, _, h => by simp [stepFn] at h
  | _, .letrec _ _ _, _, _, h => by
    unfold stepFn at h; cases h; exact .s_letrec
  | alloc, .fold muTy e, _, _, h => by
    unfold stepFn at h
    split at h
    · cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_fold_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_fold_err (stepFn_sound_main hs)
  | alloc, .unfold e, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | fold muTy v =>
        simp only at h
        split at h
        · rename_i hv
          cases h
          exact .s_unfold_val hv
        · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_unfold_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_unfold_err (stepFn_sound_main hs)
  | alloc, .tyApp e argTy, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | tyLam body =>
        cases h; exact .s_tyApp_tyLam
      | recLam sig bodies idx pArgs =>
        simp only at h
        cases hsig : sig[idx]? with
        | none => simp [hsig] at h
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at h
          split at h
          · rename_i hlt
            cases h
            exact .s_tyApp_recLam hsig hlt
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tyApp_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tyApp_err (stepFn_sound_main hs)
  | alloc, .keyApp e k, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | keyLam avoid body =>
        cases h; exact .s_keyApp_keyLam
      | recLam sig bodies idx pArgs =>
        simp only at h
        cases hsig : sig[idx]? with
        | none => simp [hsig] at h
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at h
          split at h
          · rename_i hlt
            cases h
            exact .s_keyApp_recLam hsig hlt
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_keyApp_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_keyApp_err (stepFn_sound_main hs)
  | alloc, .rowApp e sch, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | rowLam avoid body =>
        cases h; exact .s_rowApp_rowLam
      | recLam sig bodies idx pArgs =>
        simp only at h
        cases hsig : sig[idx]? with
        | none => simp [hsig] at h
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at h
          split at h
          · rename_i hlt
            cases h
            exact .s_rowApp_recLam hsig hlt
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_rowApp_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_rowApp_err (stepFn_sound_main hs)
  | alloc, .tuple optId es, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc es
    cases hres : stepArgList Δ D alloc es with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_tuple_alloc hspec
      | some _ => cases h
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .tupleGet e idx, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | tuple optId vs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvl
            cases hget : vs[idx]? with
            | none => simp [hget] at h
            | some v =>
              simp [hget] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_tupleGet_val (isValList_to_forall hvl) hget
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tupleGet_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_tupleGet_err (stepFn_sound_main hs)
  | alloc, .record optId fs, _, _, h => by
    unfold stepFn at h
    have hspec := stepFieldList_spec Δ D alloc fs
    cases hres : stepFieldList Δ D alloc fs with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_record_alloc hspec
      | some _ => cases h
    | stepped a1 vfs k e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_step hvfs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vfs, k, e0, rest, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_err hvfs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .recExtend base updates, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvBase
      have hspec := stepFieldList_spec Δ D alloc updates
      cases hres : stepFieldList Δ D alloc updates with
      | allVals =>
        rw [hres] at h hspec
        cases base with
        | record optId vfs =>
          cases optId with
          | none => cases h
          | some id =>
            simp only at h
            split at h
            · rename_i hvf
              cases h
              exact .s_recExtend_val (isValFields_to_forall hvf) hspec
            · cases h
        | _ => cases h
      | stepped a1 uvs k e' rest =>
        rw [hres] at h hspec
        cases h
        obtain ⟨e0, rfl, huvs, hs0⟩ := hspec
        exact .s_recExtend_upd_step hvBase huvs hs0
      | errored a1 err =>
        rw [hres] at h hspec
        cases h
        obtain ⟨uvs, k, e0, rest, rfl, huvs, hs0⟩ := hspec
        exact .s_recExtend_upd_err hvBase huvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : stepFn Δ D alloc base with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outB⟩
        cases outB with
        | step base' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_recExtend_base_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_recExtend_base_err (stepFn_sound_main hs)
  | alloc, .getField e k, _, _, h => by
    unfold stepFn at h
    split at h
    · cases e with
      | record optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            have hvfs := isValFields_to_forall hvf
            cases hlk : lookupFieldExpr vfs k with
            | none =>
              simp [hlk] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_getField_missing hvfs hlk
            | some fv =>
              simp only [hlk] at h
              cases fv with
              | methVal selfTy ps body =>
                cases h
                exact .s_getField_meth hvfs hlk
              | _ =>
                cases h
                exact .s_getField_val hvfs hlk (fun _ _ _ hc => by cases hc)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_getField_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_getField_err (stepFn_sound_main hs)
  | alloc, .rowLit optId fs, _, _, h => by
    unfold stepFn at h
    have hspec := stepFieldList_spec Δ D alloc fs
    cases hres : stepFieldList Δ D alloc fs with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_rowLit_alloc hspec
      | some _ => cases h
    | stepped a1 vfs k e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
      exact .s_rowLit_field_step hvfs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vfs, k, e0, rest, rfl, hvfs, hs0⟩ := hspec
      exact .s_rowLit_field_err hvfs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .rowLit1 col val, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvCol
      split at h
      · rename_i hvVal
        cases col with
        | lit l =>
          cases l with
          | str s => cases h; exact .s_rowLit1_alloc hvVal
          | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc val with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outV⟩
          cases outV with
          | step val' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowLit1_val_step hvCol (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowLit1_val_err hvCol (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc col with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outC⟩
        cases outC with
        | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowLit1_col_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowLit1_col_err (stepFn_sound_main hs)
  | alloc, .rowGet row col, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvRow
      split at h
      · cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => cases h
          | some id =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                simp only at h
                split at h
                · rename_i hvf
                  have hvfs := isValFields_to_forall hvf
                  cases hlk : lookupFieldExpr vfs k with
                  | some fv => simp [hlk] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_val hvfs hlk
                  | none => simp [hlk] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_missing hvfs hlk
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_col_step hvRow (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_col_err hvRow (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_row_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowGet_row_err (stepFn_sound_main hs)
  | alloc, .rowHas row col, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvRow
      split at h
      · cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => cases h
          | some id =>
            cases col with
            | lit l =>
              cases l with
              | str k =>
                simp only at h
                split at h
                · rename_i hvf
                  cases h
                  exact .s_rowHas_val (isValFields_to_forall hvf)
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowHas_col_step hvRow (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowHas_col_err hvRow (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowHas_row_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowHas_row_err (stepFn_sound_main hs)
  | alloc, .rowColCount row, _, _, h => by
    unfold stepFn at h
    split at h
    · cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            cases h
            exact .s_rowColCount_val (isValFields_to_forall hvf)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColCount_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColCount_err (stepFn_sound_main hs)
  | alloc, .rowColNameN row idx, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvRow
      split at h
      · cases row with
        | rowLit optId vfs =>
          cases optId with
          | none => cases h
          | some id =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                simp only at h
                split at h
                · rename_i hvf
                  have hvfs := isValFields_to_forall hvf
                  cases hev : evalRowColNameN vfs nv with
                  | ok c => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_ok hvfs hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_err hvfs hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_idx_step hvRow (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_idx_err hvRow (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_row_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_rowColNameN_row_err (stepFn_sound_main hs)
  | alloc, .tableLit optId cols hintTys rows, _, _, h => by
    unfold stepFn at h
    have hspec := stepRowList_spec Δ D alloc rows
    cases hres : stepRowList Δ D alloc rows with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_tableLit_alloc hspec
      | some _ => cases h
    | stepped a1 vrows vs e' restCells restRows =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvrows, hvs, hs0⟩ := hspec
      exact .s_tableLit_cell_step hvrows hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vrows, vs, e0, restCells, restRows, rfl, hvrows, hvs, hs0⟩ := hspec
      exact .s_tableLit_cell_err hvrows hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .tableEmpty1 col valTy, _, _, h => by
    unfold stepFn at h
    split at h
    · cases col with
      | lit l =>
        cases l with
        | str s => cases h; exact .s_tableEmpty1_val
        | _ => cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc col with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outC⟩
        cases outC with
        | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmpty1_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmpty1_err (stepFn_sound_main hs)
  | alloc, .tableEmptyFromRow row, _, _, h => by
    unfold stepFn at h
    split at h
    · cases row with
      | rowLit optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            cases h
            exact .s_tableEmptyFromRow_val (isValFields_to_forall hvf)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmptyFromRow_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmptyFromRow_err (stepFn_sound_main hs)
  | alloc, .tableLen tbl, _, _, h => by
    unfold stepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols hintTys rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableLen_val (isValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableLen_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableLen_err (stepFn_sound_main hs)
  | alloc, .tableColCount tbl, _, _, h => by
    unfold stepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols hintTys rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableColCount_val (isValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColCount_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColCount_err (stepFn_sound_main hs)
  | alloc, .tableColNameN tbl idx, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => cases h
          | some id =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                simp only at h
                split at h
                · rename_i hvr
                  have hvrows := isValRows_to_forall hvr
                  cases hev : evalTableColNameN cols nv with
                  | ok c => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_ok hvrows hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_idx_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_idx_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableColNameN_tbl_err (stepFn_sound_main hs)
  | alloc, .tableRowN tbl idx, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => cases h
          | some id =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                simp only at h
                split at h
                · rename_i hvr
                  have hvrows := isValRows_to_forall hvr
                  cases hev : evalTableRowN cols rows nv with
                  | ok outFs => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_ok hvrows hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_idx_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_idx_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRowN_tbl_err (stepFn_sound_main hs)
  | alloc, .tableCell tbl rowIdx col, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvRIdx
        split at h
        · cases tbl with
          | tableLit optId cols hintTys rows =>
            cases optId with
            | none => cases h
            | some id =>
              cases rowIdx with
              | lit lr =>
                cases lr with
                | num nv =>
                  cases col with
                  | lit lc =>
                    cases lc with
                    | str k =>
                      simp only at h
                      split at h
                      · rename_i hvr
                        have hvrows := isValRows_to_forall hvr
                        cases hev : evalTableCell cols rows nv k with
                        | ok cell => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : stepFn Δ D alloc col with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨a1, outC⟩
            cases outC with
            | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_col_step hvTbl hvRIdx (stepFn_sound_main hs)
            | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_col_err hvTbl hvRIdx (stepFn_sound_main hs)
      · cases hs : stepFn Δ D alloc rowIdx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outR⟩
          cases outR with
          | step rowIdx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_ridx_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_ridx_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCell_tbl_err (stepFn_sound_main hs)
  | alloc, .tableCellIndex tbl rowIdx colIdx, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvRIdx
        split at h
        · cases tbl with
          | tableLit optId cols hintTys rows =>
            cases optId with
            | none => cases h
            | some id =>
              cases rowIdx with
              | lit lr =>
                cases lr with
                | num rnv =>
                  cases colIdx with
                  | lit lc =>
                    cases lc with
                    | num cnv =>
                      simp only at h
                      split at h
                      · rename_i hvr
                        have hvrows := isValRows_to_forall hvr
                        cases hev : evalTableCellIndex cols rows rnv cnv with
                        | ok cell => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : stepFn Δ D alloc colIdx with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨a1, outC⟩
            cases outC with
            | step colIdx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_cidx_step hvTbl hvRIdx (stepFn_sound_main hs)
            | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_cidx_err hvTbl hvRIdx (stepFn_sound_main hs)
      · cases hs : stepFn Δ D alloc rowIdx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outR⟩
          cases outR with
          | step rowIdx' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_ridx_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_ridx_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableCellIndex_tbl_err (stepFn_sound_main hs)
  | alloc, .tableRow tbl args, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      have hspec := stepArgList_spec Δ D alloc args
      cases hres : stepArgList Δ D alloc args with
      | allVals =>
        rw [hres] at h hspec
        cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => cases h
          | some id =>
            simp only at h
            split at h
            · rename_i hvr
              have hvrows := isValRows_to_forall hvr
              cases hev : evalTableRow cols args with
              | ok outFs => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRow_ok hvrows hspec hev
              | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRow_err hvrows hspec hev
            · cases h
        | _ => cases h
      | stepped a1 vs e' rest =>
        rw [hres] at h hspec; cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_tableRow_arg_step hvTbl hvs hs0
      | errored a1 err =>
        rw [hres] at h hspec; cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_tableRow_arg_err hvTbl hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRow_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRow_tbl_err (stepFn_sound_main hs)
  | alloc, .tableEmpty tbl, _, _, h => by
    unfold stepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols hintTys rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableEmpty_val (isValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmpty_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableEmpty_err (stepFn_sound_main hs)
  | alloc, .tableAddRow tbl row, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId1 cols hintTys rows =>
          cases optId1 with
          | none => cases h
          | some id1 =>
            cases row with
            | rowLit optId2 vfs =>
              cases optId2 with
              | none => cases h
              | some id2 =>
                simp only at h
                split at h
                · rename_i hvr
                  simp only [Bool.and_eq_true] at hvr
                  have hvrows := isValRows_to_forall hvr.1
                  have hvfs := isValFields_to_forall hvr.2
                  cases hev : evalTableAddRow cols rows vfs with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_ok hvrows hvfs hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_err hvrows hvfs hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc row with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outR⟩
          cases outR with
          | step row' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_row_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_row_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableAddRow_tbl_err (stepFn_sound_main hs)
  | alloc, .tableStack t1 t2, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv1
      split at h
      · cases t1 with
        | tableLit optId1 cols1 hint1 rows1 =>
          cases optId1 with
          | none => cases h
          | some id1 =>
            cases t2 with
            | tableLit optId2 cols2 hint2 rows2 =>
              cases optId2 with
              | none => cases h
              | some id2 =>
                simp only at h
                split at h
                · rename_i hvr
                  simp only [Bool.and_eq_true] at hvr
                  have hvr1 := isValRows_to_forall hvr.1
                  have hvr2 := isValRows_to_forall hvr.2
                  cases hev : evalTableStack cols1 rows1 cols2 rows2 with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_ok hvr1 hvr2 hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_err hvr1 hvr2 hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc t2 with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, out2⟩
          cases out2 with
          | step t2' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_t2_step hv1 (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_t2_err hv1 (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc t1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out1⟩
        cases out1 with
        | step t1' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_t1_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableStack_t1_err (stepFn_sound_main hs)
  | alloc, .tableHConcat t1 t2, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv1
      split at h
      · cases t1 with
        | tableLit optId1 cols1 hint1 rows1 =>
          cases optId1 with
          | none => cases h
          | some id1 =>
            cases t2 with
            | tableLit optId2 cols2 hint2 rows2 =>
              cases optId2 with
              | none => cases h
              | some id2 =>
                simp only at h
                split at h
                · rename_i hvr
                  simp only [Bool.and_eq_true] at hvr
                  have hvr1 := isValRows_to_forall hvr.1
                  have hvr2 := isValRows_to_forall hvr.2
                  cases hev : evalTableHConcat cols1 rows1 cols2 rows2 with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_ok hvr1 hvr2 hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_err hvr1 hvr2 hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc t2 with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, out2⟩
          cases out2 with
          | step t2' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_t2_step hv1 (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_t2_err hv1 (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc t1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out1⟩
        cases out1 with
        | step t1' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_t1_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableHConcat_t1_err (stepFn_sound_main hs)
  | alloc, .tableReplaceCol tbl col valsTbl, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvCol
        split at h
        · cases tbl with
          | tableLit optId1 cols hintTys rows =>
            cases optId1 with
            | none => cases h
            | some id1 =>
              cases col with
              | lit lc =>
                cases lc with
                | str k =>
                  cases valsTbl with
                  | tableLit optId2 vCols vHints vRows =>
                    cases optId2 with
                    | none => cases h
                    | some id2 =>
                      simp only at h
                      split at h
                      · rename_i hvr
                        simp only [Bool.and_eq_true] at hvr
                        have hvr1 := isValRows_to_forall hvr.1
                        have hvr2 := isValRows_to_forall hvr.2
                        cases hev : evalTableReplaceCol cols rows k vCols vRows with
                        | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_ok hvr1 hvr2 hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_err hvr1 hvr2 hev
                      · cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : stepFn Δ D alloc valsTbl with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨a1, outV⟩
            cases outV with
            | step valsTbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_vals_step hvTbl hvCol (stepFn_sound_main hs)
            | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_vals_err hvTbl hvCol (stepFn_sound_main hs)
      · cases hs : stepFn Δ D alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_col_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_col_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableReplaceCol_tbl_err (stepFn_sound_main hs)
  | alloc, .tableDrop tbl col, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => cases h
          | some id =>
            cases col with
            | lit lc =>
              cases lc with
              | str k =>
                simp only at h
                split at h
                · rename_i hvr
                  have hvrows := isValRows_to_forall hvr
                  cases hev : evalTableDrop cols hintTys rows k with
                  | ok triple =>
                    rcases triple with ⟨outCols, outHints, outRows⟩
                    simp only [hev] at h; cases h
                    exact .s_tableDrop_ok hvrows hev
                  | error err =>
                    simp only [hev] at h; cases h
                    exact .s_tableDrop_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : stepFn Δ D alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableDrop_col_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableDrop_col_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableDrop_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableDrop_tbl_err (stepFn_sound_main hs)
  | alloc, .tableRename tbl oldCol newCol, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvOld
        split at h
        · cases tbl with
          | tableLit optId cols hintTys rows =>
            cases optId with
            | none => cases h
            | some id =>
              cases oldCol with
              | lit lo =>
                cases lo with
                | str kOld =>
                  cases newCol with
                  | lit ln =>
                    cases ln with
                    | str kNew =>
                      simp only at h
                      split at h
                      · rename_i hvr
                        have hvrows := isValRows_to_forall hvr
                        cases hev : evalTableRename cols kOld kNew with
                        | ok outCols => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : stepFn Δ D alloc newCol with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨a1, outN⟩
            cases outN with
            | step newCol' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_new_step hvTbl hvOld (stepFn_sound_main hs)
            | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_new_err hvTbl hvOld (stepFn_sound_main hs)
      · cases hs : stepFn Δ D alloc oldCol with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨a1, outO⟩
          cases outO with
          | step oldCol' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_old_step hvTbl (stepFn_sound_main hs)
          | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_old_err hvTbl (stepFn_sound_main hs)
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableRename_tbl_err (stepFn_sound_main hs)
  | alloc, .tableSelect tbl colsExprs, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvTbl
      have hspec := stepArgList_spec Δ D alloc colsExprs
      cases hres : stepArgList Δ D alloc colsExprs with
      | allVals =>
        rw [hres] at h hspec
        cases tbl with
        | tableLit optId cols hintTys rows =>
          cases optId with
          | none => cases h
          | some id =>
            simp only at h
            split at h
            · rename_i hvr
              have hvrows := isValRows_to_forall hvr
              cases hev : evalTableSelect cols rows colsExprs with
              | ok pair =>
                rcases pair with ⟨outCols, outRows⟩
                simp only [hev] at h; cases h
                exact .s_tableSelect_ok hvrows hspec hev
              | error err =>
                simp only [hev] at h; cases h
                exact .s_tableSelect_err hvrows hspec hev
            · cases h
        | _ => cases h
      | stepped a1 vs e' rest =>
        rw [hres] at h hspec; cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_tableSelect_col_step hvTbl hvs hs0
      | errored a1 err =>
        rw [hres] at h hspec; cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_tableSelect_col_err hvTbl hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : stepFn Δ D alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableSelect_tbl_step (stepFn_sound_main hs)
        | err err => simp [hs] at h; obtain ⟨rfl, rfl⟩ := h; exact .s_tableSelect_tbl_err (stepFn_sound_main hs)
  | alloc, .adtCtor adtId varIdx tyArgs optId args, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc args
    cases hres : stepArgList Δ D alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_adtCtor_alloc hspec
      | some _ => cases h
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .cases_ adtId tyArgs retTy scrut branches elseBr, _, _, h => by
    unfold stepFn at h
    split at h
    · cases scrut with
      | adtCtor cAdtId varIdx cTyArgs optId vs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvl
            have hvs := isValList_to_forall hvl
            cases hbr : findCasesBranch branches varIdx with
            | some body =>
              simp [hbr] at h; obtain ⟨rfl, rfl⟩ := h
              exact .s_cases_match hvs hbr
            | none =>
              simp only [hbr] at h
              cases elseBr with
              | none => cases h
              | some elseE =>
                cases h
                exact .s_cases_else hvs hbr
          · cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc scrut with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outS⟩
        cases outS with
        | step scrut' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_cases_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_cases_err (stepFn_sound_main hs)
  | alloc, .isAdt adtId e, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isAdt_val hv
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isAdt_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isAdt_err (stepFn_sound_main hs)
  | alloc, .isVariant adtId varIdx e, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isVariant_val hv
    · cases hs : stepFn Δ D alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isVariant_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_isVariant_err (stepFn_sound_main hs)
  | alloc, .app fn args, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hvFn
      have hspec := stepArgList_spec Δ D alloc args
      cases hres : stepArgList Δ D alloc args with
      | allVals =>
        rw [hres] at h hspec
        cases fn with
        | lam ps body =>
          simp only at h
          split at h
          · rename_i hlenB
            cases h
            exact .s_app_lam hspec (LawfulBEq.eq_of_beq hlenB)
          · cases h
        | recLam sig bodies idx pArgs =>
          simp only at h
          split at h
          · rename_i hlenSB
            cases hsig : sig[idx]? with
            | none => simp [hsig] at h
            | some entry =>
              rcases entry with ⟨pbs, ps, rt⟩
              cases hbody : bodies[idx]? with
              | none => simp [hsig, hbody] at h
              | some fbody =>
                simp only [hsig, hbody] at h
                split at h
                · rename_i hcond
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  cases h
                  exact .s_app_recLam hspec (LawfulBEq.eq_of_beq hlenSB) hsig hbody hcond.1 hcond.2
                · cases h
          · cases h
        | _ => cases h
      | stepped a1 vs e' rest =>
        rw [hres] at h hspec
        cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_step hvFn hvs hs0
      | errored a1 err =>
        rw [hres] at h hspec
        cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_err hvFn hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : stepFn Δ D alloc fn with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outFn⟩
        cases outFn with
        | step fn' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_app_fn_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_app_fn_err (stepFn_sound_main hs)
  | alloc, .primApp p args, _, _, h => by
    unfold stepFn at h
    have hspec := stepArgList_spec Δ D alloc args
    cases hres : stepArgList Δ D alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases hδ : δ_step Δ p args with
      | none => simp [hδ] at h
      | some r =>
        cases r with
        | ok v' =>
          simp [hδ] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_prim_ok hspec hδ
        | error err =>
          simp [hδ] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_prim_err hspec hδ
    | stepped a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_step hvs hs0
    | errored a1 err =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | alloc, .let_ ty val body, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_let_val hv
    · cases hs : stepFn Δ D alloc val with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outV⟩
        cases outV with
        | step val' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_let_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_let_err (stepFn_sound_main hs)
  | alloc, .if_ cond tBr eBr, _, _, h => by
    unfold stepFn at h
    split at h
    · cases cond with
      | lit l =>
        cases l with
        | bool b =>
          cases b with
          | true => cases h; exact .s_if_true
          | false => cases h; exact .s_if_false
        | _ => cases h
      | _ => cases h
    · cases hs : stepFn Δ D alloc cond with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, outC⟩
        cases outC with
        | step cond' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_if_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_if_err (stepFn_sound_main hs)
  | alloc, .seq e1 e2, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_seq_val hv
    · cases hs : stepFn Δ D alloc e1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out1⟩
        cases out1 with
        | step e1' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_seq_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_seq_err (stepFn_sound_main hs)
  | alloc, .sub e0 T, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_sub_val hv
    · cases hs : stepFn Δ D alloc e0 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out0⟩
        cases out0 with
        | step e0' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_sub_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_sub_err (stepFn_sound_main hs)
  | alloc, .raise e0, _, _, h => by
    unfold stepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_raise_val hv
    · cases hs : stepFn Δ D alloc e0 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨a1, out0⟩
        cases out0 with
        | step e0' =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_raise_step (stepFn_sound_main hs)
        | err err =>
          simp [hs] at h; obtain ⟨rfl, rfl⟩ := h
          exact .s_raise_err (stepFn_sound_main hs)

theorem stepArgList_spec (Δ : Adts) (D : Defs) (alloc : Nat) :
    ∀ (es : List Expr), ArgStepSpec Δ D alloc es (stepArgList Δ D alloc es)
  | [] => fun _ hv => by cases hv
  | e :: rest => by
    unfold stepArgList
    split
    · rename_i hvE
      have hspec := stepArgList_spec Δ D alloc rest
      cases hres : stepArgList Δ D alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec v hmem
      | stepped alloc' vs e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | errored alloc' err =>
        rw [hres] at hspec
        obtain ⟨vs, e0, rest', rfl, hvs, hs0⟩ := hspec
        refine ⟨e :: vs, e0, rest', rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | stuck => trivial
    · cases hs : stepFn Δ D alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hv => by cases hv), stepFn_sound_main hs⟩
        | err err =>
          exact ⟨[], e, rest, rfl, (fun _ hv => by cases hv), stepFn_sound_main hs⟩

theorem stepFieldList_spec (Δ : Adts) (D : Defs) (alloc : Nat) :
    ∀ (fs : List (String × Expr)), FieldStepSpec Δ D alloc fs (stepFieldList Δ D alloc fs)
  | [] => fun _ hp => by cases hp
  | (k, e) :: rest => by
    unfold stepFieldList
    split
    · rename_i hvE
      have hspec := stepFieldList_spec Δ D alloc rest
      cases hres : stepFieldList Δ D alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec p hmem
      | stepped alloc' vfs fk e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | errored alloc' err =>
        rw [hres] at hspec
        obtain ⟨vfs, fk, e0, rest', rfl, hvfs, hs0⟩ := hspec
        refine ⟨(k, e) :: vfs, fk, e0, rest', rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | stuck => trivial
    · cases hs : stepFn Δ D alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hp => by cases hp), stepFn_sound_main hs⟩
        | err err =>
          exact ⟨[], k, e, rest, rfl, (fun _ hp => by cases hp), stepFn_sound_main hs⟩

theorem stepRowList_spec (Δ : Adts) (D : Defs) (alloc : Nat) :
    ∀ (rows : List (List Expr)), RowStepSpec Δ D alloc rows (stepRowList Δ D alloc rows)
  | [] => fun _ hr => by cases hr
  | r :: rs => by
    unfold stepRowList
    have hrspec := stepArgList_spec Δ D alloc r
    cases hrres : stepArgList Δ D alloc r with
    | allVals =>
      rw [hrres] at hrspec
      have hsspec := stepRowList_spec Δ D alloc rs
      cases hsres : stepRowList Δ D alloc rs with
      | allVals =>
        rw [hsres] at hsspec
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hsspec row hmem
      | stepped alloc' vrows vs e' restCells restRows =>
        rw [hsres] at hsspec
        obtain ⟨e0, rfl, hvrows, hvs, hs0⟩ := hsspec
        refine ⟨e0, rfl, ?_, hvs, hs0⟩
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hvrows row hmem
      | errored alloc' err =>
        rw [hsres] at hsspec
        obtain ⟨vrows, vs, e0, restCells, restRows, rfl, hvrows, hvs, hs0⟩ := hsspec
        refine ⟨r :: vrows, vs, e0, restCells, restRows, rfl, ?_, hvs, hs0⟩
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hvrows row hmem
      | stuck => trivial
    | stepped alloc' vs e' restCells =>
      rw [hrres] at hrspec
      obtain ⟨e0, rfl, hvs, hs0⟩ := hrspec
      exact ⟨e0, rfl, (fun _ hr0 => by cases hr0), hvs, hs0⟩
    | errored alloc' err =>
      rw [hrres] at hrspec
      obtain ⟨vs, e0, restCells, rfl, hvs, hs0⟩ := hrspec
      exact ⟨[], vs, e0, restCells, rs, rfl, (fun _ hr0 => by cases hr0), hvs, hs0⟩
    | stuck => trivial
end

theorem stepFn_sound {Δ : Adts} {D : Defs} {alloc alloc' : Nat} {e : Expr} {out : StepOutcome}
    (h : stepFn Δ D alloc e = some (alloc', out)) : Step Δ D alloc e alloc' out :=
  stepFn_sound_main h

inductive EvalResult where
  | val       : Expr → EvalResult
  | dynErr    : DynErr → EvalResult
  | outOfFuel : EvalResult
  | stuck     : EvalResult
  deriving Repr, BEq, Inhabited

def evalSteps : Nat → Adts → Defs → Nat → Expr → EvalResult
  | 0, _, _, _, e =>
    if isVal e then .val e else .outOfFuel
  | fuel + 1, Δ, D, alloc, e =>
    if isVal e then .val e
    else
      match stepFn Δ D alloc e with
      | some (alloc', .step e') => evalSteps fuel Δ D alloc' e'
      | some (_, .err err) => .dynErr err
      | none => .stuck

end StaticPyret
