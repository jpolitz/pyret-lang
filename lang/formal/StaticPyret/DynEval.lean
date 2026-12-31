import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.DynSyntax
import StaticPyret.Prim
import StaticPyret.DynSemantics

namespace StaticPyret

inductive DynArgStepResult where
  | allVals : DynArgStepResult
  | stepped : DynStore → Nat → List DynExpr → DynExpr → List DynExpr → DynArgStepResult
  | errored : DynStore → Nat → DynErr → Option DynExpr → DynArgStepResult
  | stuck   : DynArgStepResult
  deriving Repr, BEq, Inhabited

inductive DynFieldStepResult where
  | allVals : DynFieldStepResult
  | stepped : DynStore → Nat → List (PString × DynExpr) → PString → DynExpr → List (PString × DynExpr) → DynFieldStepResult
  | errored : DynStore → Nat → DynErr → Option DynExpr → DynFieldStepResult
  | stuck   : DynFieldStepResult
  deriving Repr, BEq, Inhabited

inductive DynRowStepResult where
  | allVals : DynRowStepResult
  | stepped : DynStore → Nat → List (List DynExpr) → List DynExpr → DynExpr → List DynExpr → List (List DynExpr) → DynRowStepResult
  | errored : DynStore → Nat → DynErr → Option DynExpr → DynRowStepResult
  | stuck   : DynRowStepResult
  deriving Repr, BEq, Inhabited

mutual
def dynStepFn (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    DynExpr → Option (DynStore × Nat × DynStepOutcome)
  | .bvar _ => none
  | .gvar i =>
    match D[i]? with
    | some body => some (σ, alloc, .step body)
    | none => none
  | .lit _ => none
  | .lam _ _ => none
  | .recLam _ _ _ => none
  | .methVal _ => none
  | .letrec arities bodies body =>
    some (σ, alloc, .step (dynSubstList Δ (mkDynRecLams arities bodies) body))
  | .tuple optId es =>
    match dynStepArgList Δ D σ alloc es with
    | .allVals =>
      match optId with
      | none => some (σ, alloc + 1, .step (.tuple (some alloc) es))
      | some _ => none
    | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.tuple optId (vs ++ e' :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .tupleGet e idx =>
    if isDynVal e then
      match e with
      | .tuple (some _) vs =>
        if isDynValList vs then
          match vs[idx]? with
          | some v => some (σ, alloc, .step v)
          | none => none
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.tupleGet e' idx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .record optId fs =>
    match dynStepFieldList Δ D σ alloc fs with
    | .allVals =>
      match optId with
      | none => some (σ, alloc + 1, .step (.record (some alloc) fs))
      | some _ => none
    | .stepped σ' alloc' vfs k e' rest => some (σ', alloc', .step (.record optId (vfs ++ (k, e') :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .recExtend base updates =>
    if isDynVal base then
      match dynStepFieldList Δ D σ alloc updates with
      | .allVals =>
        match base with
        | .record (some _) vfs =>
          if isDynValFields vfs then
            some (σ, alloc + 1, .step (.record (some alloc) (mergeDynRecExtend vfs updates)))
          else none
        | _ => none
      | .stepped σ' alloc' uvs k e' rest =>
        some (σ', alloc', .step (.recExtend base (uvs ++ (k, e') :: rest)))
      | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
      | .stuck => none
    else
      match dynStepFn Δ D σ alloc base with
      | some (σ', alloc', .step base') => some (σ', alloc', .step (.recExtend base' updates))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .getField e k =>
    if isDynVal e then
      match e with
      | .record (some id) vfs =>
        if isDynValFields vfs then
          match lookupDynFieldExpr vfs k with
          | some (.methVal fnBody) =>
            some (σ, alloc, .step (bindDynMethodSelf Δ (.record (some id) vfs) fnBody))
          | some fv => some (σ, alloc, .step fv)
          | none => none
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.getField e' k))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .getFieldDirect e k =>
    if isDynVal e then
      match e with
      | .record (some _) vfs =>
        if isDynValFields vfs then
          match lookupDynFieldExpr vfs k with
          | some (.methVal _) => none
          | some fv => some (σ, alloc, .step fv)
          | none => none
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.getFieldDirect e' k))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rowLit optId fs =>
    match dynStepFieldList Δ D σ alloc fs with
    | .allVals =>
      match optId with
      | none => some (σ, alloc + 1, .step (.rowLit (some alloc) fs))
      | some _ => none
    | .stepped σ' alloc' vfs k e' rest => some (σ', alloc', .step (.rowLit optId (vfs ++ (k, e') :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .rowLit1 col val =>
    if isDynVal col then
      if isDynVal val then
        match col with
        | .lit (.str s) => some (σ, alloc + 1, .step (.rowLit (some alloc) [(s, val)]))
        | _ => none
      else
        match dynStepFn Δ D σ alloc val with
        | some (σ', alloc', .step val') => some (σ', alloc', .step (.rowLit1 col val'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc col with
      | some (σ', alloc', .step col') => some (σ', alloc', .step (.rowLit1 col' val))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rowGet row col =>
    if isDynVal row then
      if isDynVal col then
        match row, col with
        | .rowLit (some _) vfs, .lit (.str k) =>
          if isDynValFields vfs then
            match lookupDynFieldExpr vfs k with
            | some fv => some (σ, alloc, .step fv)
            | none => some (σ, alloc, .err .columnNotFound none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc col with
        | some (σ', alloc', .step col') => some (σ', alloc', .step (.rowGet row col'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc row with
      | some (σ', alloc', .step row') => some (σ', alloc', .step (.rowGet row' col))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rowHas row col =>
    if isDynVal row then
      if isDynVal col then
        match row, col with
        | .rowLit (some _) vfs, .lit (.str k) =>
          if isDynValFields vfs then
            some (σ, alloc, .step (.lit (.bool (lookupDynFieldExpr vfs k).isSome)))
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc col with
        | some (σ', alloc', .step col') => some (σ', alloc', .step (.rowHas row col'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc row with
      | some (σ', alloc', .step row') => some (σ', alloc', .step (.rowHas row' col))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rowColCount row =>
    if isDynVal row then
      match row with
      | .rowLit (some _) vfs =>
        if isDynValFields vfs then
          some (σ, alloc, .step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))))
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc row with
      | some (σ', alloc', .step row') => some (σ', alloc', .step (.rowColCount row'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rowColNameN row idx =>
    if isDynVal row then
      if isDynVal idx then
        match row, idx with
        | .rowLit (some _) vfs, .lit (.num nv) =>
          if isDynValFields vfs then
            match evalDynRowColNameN vfs nv with
            | .ok c => some (σ, alloc, .step (.lit (.str c)))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc idx with
        | some (σ', alloc', .step idx') => some (σ', alloc', .step (.rowColNameN row idx'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc row with
      | some (σ', alloc', .step row') => some (σ', alloc', .step (.rowColNameN row' idx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableLit optId cols rows =>
    match dynStepRowList Δ D σ alloc rows with
    | .allVals =>
      match optId with
      | none => some (σ, alloc + 1, .step (.tableLit (some alloc) cols rows))
      | some _ => none
    | .stepped σ' alloc' vrows vs e' restCells restRows =>
      some (σ', alloc', .step (.tableLit optId cols (vrows ++ (vs ++ e' :: restCells) :: restRows)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .tableEmpty1 col =>
    if isDynVal col then
      match col with
      | .lit (.str s) => some (σ, alloc + 1, .step (.tableLit (some alloc) [s] []))
      | _ => none
    else
      match dynStepFn Δ D σ alloc col with
      | some (σ', alloc', .step col') => some (σ', alloc', .step (.tableEmpty1 col'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableEmptyFromRow row =>
    if isDynVal row then
      match row with
      | .rowLit (some _) vfs =>
        if isDynValFields vfs then
          some (σ, alloc + 1, .step (.tableLit (some alloc) (vfs.map Prod.fst) []))
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc row with
      | some (σ', alloc', .step row') => some (σ', alloc', .step (.tableEmptyFromRow row'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableLen tbl =>
    if isDynVal tbl then
      match tbl with
      | .tableLit (some _) _ rows =>
        if isDynValRows rows then
          some (σ, alloc, .step (.lit (.num (mkExact (Int.ofNat rows.length) 1))))
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableLen tbl'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableColCount tbl =>
    if isDynVal tbl then
      match tbl with
      | .tableLit (some _) cols rows =>
        if isDynValRows rows then
          some (σ, alloc, .step (.lit (.num (mkExact (Int.ofNat cols.length) 1))))
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableColCount tbl'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableColNameN tbl idx =>
    if isDynVal tbl then
      if isDynVal idx then
        match tbl, idx with
        | .tableLit (some _) cols rows, .lit (.num nv) =>
          if isDynValRows rows then
            match evalTableColNameN cols nv with
            | .ok c => some (σ, alloc, .step (.lit (.str c)))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc idx with
        | some (σ', alloc', .step idx') => some (σ', alloc', .step (.tableColNameN tbl idx'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableColNameN tbl' idx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableRowN tbl idx =>
    if isDynVal tbl then
      if isDynVal idx then
        match tbl, idx with
        | .tableLit (some _) cols rows, .lit (.num nv) =>
          if isDynValRows rows then
            match evalDynTableRowN cols rows nv with
            | .ok outFs => some (σ, alloc + 1, .step (.rowLit (some alloc) outFs))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc idx with
        | some (σ', alloc', .step idx') => some (σ', alloc', .step (.tableRowN tbl idx'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableRowN tbl' idx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableCell tbl rowIdx col =>
    if isDynVal tbl then
      if isDynVal rowIdx then
        if isDynVal col then
          match tbl, rowIdx, col with
          | .tableLit (some _) cols rows, .lit (.num nv), .lit (.str k) =>
            if isDynValRows rows then
              match evalDynTableCell cols rows nv k with
              | .ok cell => some (σ, alloc, .step cell)
              | .error err => some (σ, alloc, .err err none)
            else none
          | _, _, _ => none
        else
          match dynStepFn Δ D σ alloc col with
          | some (σ', alloc', .step col') => some (σ', alloc', .step (.tableCell tbl rowIdx col'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
          | none => none
      else
        match dynStepFn Δ D σ alloc rowIdx with
        | some (σ', alloc', .step rowIdx') => some (σ', alloc', .step (.tableCell tbl rowIdx' col))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableCell tbl' rowIdx col))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableCellIndex tbl rowIdx colIdx =>
    if isDynVal tbl then
      if isDynVal rowIdx then
        if isDynVal colIdx then
          match tbl, rowIdx, colIdx with
          | .tableLit (some _) cols rows, .lit (.num rnv), .lit (.num cnv) =>
            if isDynValRows rows then
              match evalDynTableCellIndex cols rows rnv cnv with
              | .ok cell => some (σ, alloc, .step cell)
              | .error err => some (σ, alloc, .err err none)
            else none
          | _, _, _ => none
        else
          match dynStepFn Δ D σ alloc colIdx with
          | some (σ', alloc', .step colIdx') => some (σ', alloc', .step (.tableCellIndex tbl rowIdx colIdx'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
          | none => none
      else
        match dynStepFn Δ D σ alloc rowIdx with
        | some (σ', alloc', .step rowIdx') => some (σ', alloc', .step (.tableCellIndex tbl rowIdx' colIdx))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableCellIndex tbl' rowIdx colIdx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableRow tbl args =>
    if isDynVal tbl then
      match dynStepArgList Δ D σ alloc args with
      | .allVals =>
        match tbl with
        | .tableLit (some _) cols rows =>
          if isDynValRows rows then
            match evalDynTableRow cols args with
            | .ok outFs => some (σ, alloc + 1, .step (.rowLit (some alloc) outFs))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _ => none
      | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.tableRow tbl (vs ++ e' :: rest)))
      | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
      | .stuck => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableRow tbl' args))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableEmpty tbl =>
    if isDynVal tbl then
      match tbl with
      | .tableLit (some _) cols rows =>
        if isDynValRows rows then
          some (σ, alloc + 1, .step (.tableLit (some alloc) cols []))
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableEmpty tbl'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableAddRow tbl row =>
    if isDynVal tbl then
      if isDynVal row then
        match tbl, row with
        | .tableLit (some _) cols rows, .rowLit (some _) vfs =>
          if isDynValRows rows && isDynValFields vfs then
            match evalDynTableAddRow cols rows vfs with
            | .ok outRows => some (σ, alloc + 1, .step (.tableLit (some alloc) cols outRows))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc row with
        | some (σ', alloc', .step row') => some (σ', alloc', .step (.tableAddRow tbl row'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableAddRow tbl' row))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableStack t1 t2 =>
    if isDynVal t1 then
      if isDynVal t2 then
        match t1, t2 with
        | .tableLit (some _) cols1 rows1, .tableLit (some _) cols2 rows2 =>
          if isDynValRows rows1 && isDynValRows rows2 then
            match evalDynTableStack cols1 rows1 cols2 rows2 with
            | .ok outRows => some (σ, alloc + 1, .step (.tableLit (some alloc) cols1 outRows))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc t2 with
        | some (σ', alloc', .step t2') => some (σ', alloc', .step (.tableStack t1 t2'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc t1 with
      | some (σ', alloc', .step t1') => some (σ', alloc', .step (.tableStack t1' t2))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableHConcat t1 t2 =>
    if isDynVal t1 then
      if isDynVal t2 then
        match t1, t2 with
        | .tableLit (some _) cols1 rows1, .tableLit (some _) cols2 rows2 =>
          if isDynValRows rows1 && isDynValRows rows2 then
            match evalDynTableHConcat cols1 rows1 cols2 rows2 with
            | .ok outRows =>
              some (σ, alloc + 1, .step (.tableLit (some alloc) (cols1 ++ cols2) outRows))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc t2 with
        | some (σ', alloc', .step t2') => some (σ', alloc', .step (.tableHConcat t1 t2'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc t1 with
      | some (σ', alloc', .step t1') => some (σ', alloc', .step (.tableHConcat t1' t2))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableReplaceCol tbl col valsTbl =>
    if isDynVal tbl then
      if isDynVal col then
        if isDynVal valsTbl then
          match tbl, col, valsTbl with
          | .tableLit (some _) cols rows, .lit (.str k), .tableLit (some _) vCols vRows =>
            if isDynValRows rows && isDynValRows vRows then
              match evalDynTableReplaceCol cols rows k vCols vRows with
              | .ok outRows => some (σ, alloc + 1, .step (.tableLit (some alloc) cols outRows))
              | .error err => some (σ, alloc, .err err none)
            else none
          | _, _, _ => none
        else
          match dynStepFn Δ D σ alloc valsTbl with
          | some (σ', alloc', .step valsTbl') => some (σ', alloc', .step (.tableReplaceCol tbl col valsTbl'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
          | none => none
      else
        match dynStepFn Δ D σ alloc col with
        | some (σ', alloc', .step col') => some (σ', alloc', .step (.tableReplaceCol tbl col' valsTbl))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableReplaceCol tbl' col valsTbl))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableDrop tbl col =>
    if isDynVal tbl then
      if isDynVal col then
        match tbl, col with
        | .tableLit (some _) cols rows, .lit (.str k) =>
          if isDynValRows rows then
            match evalDynTableDrop cols rows k with
            | .ok (outCols, outRows) =>
              some (σ, alloc + 1, .step (.tableLit (some alloc) outCols outRows))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc col with
        | some (σ', alloc', .step col') => some (σ', alloc', .step (.tableDrop tbl col'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableDrop tbl' col))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableRename tbl oldCol newCol =>
    if isDynVal tbl then
      if isDynVal oldCol then
        if isDynVal newCol then
          match tbl, oldCol, newCol with
          | .tableLit (some _) cols rows, .lit (.str kOld), .lit (.str kNew) =>
            if isDynValRows rows then
              match evalTableRename cols kOld kNew with
              | .ok outCols => some (σ, alloc + 1, .step (.tableLit (some alloc) outCols rows))
              | .error err => some (σ, alloc, .err err none)
            else none
          | _, _, _ => none
        else
          match dynStepFn Δ D σ alloc newCol with
          | some (σ', alloc', .step newCol') => some (σ', alloc', .step (.tableRename tbl oldCol newCol'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
          | none => none
      else
        match dynStepFn Δ D σ alloc oldCol with
        | some (σ', alloc', .step oldCol') => some (σ', alloc', .step (.tableRename tbl oldCol' newCol))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableRename tbl' oldCol newCol))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tableSelect tbl colsExprs =>
    if isDynVal tbl then
      match dynStepArgList Δ D σ alloc colsExprs with
      | .allVals =>
        match tbl with
        | .tableLit (some _) cols rows =>
          if isDynValRows rows then
            match evalDynTableSelect cols rows colsExprs with
            | .ok (outCols, outRows) =>
              some (σ, alloc + 1, .step (.tableLit (some alloc) outCols outRows))
            | .error err => some (σ, alloc, .err err none)
          else none
        | _ => none
      | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.tableSelect tbl (vs ++ e' :: rest)))
      | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
      | .stuck => none
    else
      match dynStepFn Δ D σ alloc tbl with
      | some (σ', alloc', .step tbl') => some (σ', alloc', .step (.tableSelect tbl' colsExprs))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .refVal _ => none
  | .allocRef init =>
    if isDynVal init then
      some (σ ++ [.refCell (some init)], alloc, .step (.refVal σ.length))
    else
      match dynStepFn Δ D σ alloc init with
      | some (σ', alloc', .step init') => some (σ', alloc', .step (.allocRef init'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .allocUninit =>
    some (σ ++ [.refCell none], alloc, .step (.refVal σ.length))
  | .deref e =>
    if isDynVal e then
      match e with
      | .refVal loc =>
        match σ[loc]? with
        | some (.refCell (some v)) => some (σ, alloc, .step v)
        | some (.refCell none) => some (σ, alloc, .err .uninitialized none)
        | _ => none
      | _ => none
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.deref e'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .setRef r val =>
    if isDynVal r then
      if isDynVal val then
        match r with
        | .refVal loc =>
          match σ[loc]? with
          | some (.refCell _) =>
            some (σ.set loc (.refCell (some val)), alloc, .step (.lit .nothing))
          | _ => none
        | _ => none
      else
        match dynStepFn Δ D σ alloc val with
        | some (σ', alloc', .step val') => some (σ', alloc', .step (.setRef r val'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc r with
      | some (σ', alloc', .step r') => some (σ', alloc', .step (.setRef r' val))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .arrVal _ => none
  | .rawArrayLit elems =>
    match dynStepArgList Δ D σ alloc elems with
    | .allVals => some (σ ++ [.arrCell elems], alloc, .step (.arrVal σ.length))
    | .stepped σ' alloc' vs e' rest =>
      some (σ', alloc', .step (.rawArrayLit (vs ++ e' :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .rawArrayOf init count =>
    if isDynVal init then
      if isDynVal count then
        match count with
        | .lit (.num nv) =>
          match checkExactNonNegCount nv with
          | .ok cnt =>
            some (σ ++ [.arrCell (List.replicate cnt init)], alloc, .step (.arrVal σ.length))
          | .error err => some (σ, alloc, .err err none)
        | _ => none
      else
        match dynStepFn Δ D σ alloc count with
        | some (σ', alloc', .step count') => some (σ', alloc', .step (.rawArrayOf init count'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc init with
      | some (σ', alloc', .step init') => some (σ', alloc', .step (.rawArrayOf init' count))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rawArrayGet arr idx =>
    if isDynVal arr then
      if isDynVal idx then
        match arr, idx with
        | .arrVal loc, .lit (.num nv) =>
          match σ[loc]? with
          | some (.arrCell vs) =>
            match evalDynRawArrayGet vs nv with
            | .ok v => some (σ, alloc, .step v)
            | .error err => some (σ, alloc, .err err none)
          | _ => none
        | _, _ => none
      else
        match dynStepFn Δ D σ alloc idx with
        | some (σ', alloc', .step idx') => some (σ', alloc', .step (.rawArrayGet arr idx'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc arr with
      | some (σ', alloc', .step arr') => some (σ', alloc', .step (.rawArrayGet arr' idx))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rawArraySet arr idx val =>
    if isDynVal arr then
      if isDynVal idx then
        if isDynVal val then
          match arr, idx with
          | .arrVal loc, .lit (.num nv) =>
            match σ[loc]? with
            | some (.arrCell vs) =>
              match checkExactIndex nv vs.length with
              | .ok i =>
                some (σ.set loc (.arrCell (vs.set i val)), alloc, .step (.arrVal loc))
              | .error err => some (σ, alloc, .err err none)
            | _ => none
          | _, _ => none
        else
          match dynStepFn Δ D σ alloc val with
          | some (σ', alloc', .step val') => some (σ', alloc', .step (.rawArraySet arr idx val'))
          | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
          | none => none
      else
        match dynStepFn Δ D σ alloc idx with
        | some (σ', alloc', .step idx') => some (σ', alloc', .step (.rawArraySet arr idx' val))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else
      match dynStepFn Δ D σ alloc arr with
      | some (σ', alloc', .step arr') => some (σ', alloc', .step (.rawArraySet arr' idx val))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .rawArrayLen arr =>
    if isDynVal arr then
      match arr with
      | .arrVal loc =>
        match σ[loc]? with
        | some (.arrCell vs) =>
          some (σ, alloc, .step (.lit (.num (mkExact (Int.ofNat vs.length) 1))))
        | _ => none
      | _ => none
    else
      match dynStepFn Δ D σ alloc arr with
      | some (σ', alloc', .step arr') => some (σ', alloc', .step (.rawArrayLen arr'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .adtCtor adtId varIdx optId args =>
    match dynStepArgList Δ D σ alloc args with
    | .allVals =>
      match optId with
      | none => some (σ, alloc + 1, .step (.adtCtor adtId varIdx (some alloc) args))
      | some _ => none
    | .stepped σ' alloc' vs e' rest =>
      some (σ', alloc', .step (.adtCtor adtId varIdx optId (vs ++ e' :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .cases_ adtId scrut branches elseBr =>
    if isDynVal scrut then
      match scrut with
      | .adtCtor _ varIdx (some _) vs =>
        if isDynValList vs then
          match findDynCasesBranch branches varIdx with
          | some body => some (σ, alloc, .step (dynSubstList Δ vs body))
          | none =>
            match elseBr with
            | some elseE => some (σ, alloc, .step elseE)
            | none => none
        else none
      | _ => none
    else
      match dynStepFn Δ D σ alloc scrut with
      | some (σ', alloc', .step scrut') =>
        some (σ', alloc', .step (.cases_ adtId scrut' branches elseBr))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .isAdt adtId e =>
    if isDynVal e then
      some (σ, alloc, .step (.lit (.bool (isDynAdtMatch adtId e))))
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.isAdt adtId e'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .isVariant adtId varIdx e =>
    if isDynVal e then
      some (σ, alloc, .step (.lit (.bool (isDynVariantMatch adtId varIdx e))))
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.isVariant adtId varIdx e'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .asTag tag s elseE =>
    if isDynVal s then
      match extractDynGroundVal tag s with
      | some w => some (σ, alloc, .step w)
      | none => some (σ, alloc, .step elseE)
    else
      match dynStepFn Δ D σ alloc s with
      | some (σ', alloc', .step s') => some (σ', alloc', .step (.asTag tag s' elseE))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .app fn args =>
    if isDynVal fn then
      match dynStepArgList Δ D σ alloc args with
      | .allVals =>
        match fn with
        | .lam arity body =>
          if args.length == arity then
            some (σ, alloc, .step (dynSubstList Δ args body))
          else none
        | .recLam arities bodies idx =>
          if arities.length == bodies.length then
            match arities[idx]?, bodies[idx]? with
            | some arity, some fbody =>
              if args.length == arity then
                some (σ, alloc, .step (dynSubstList Δ (args ++ mkDynRecLams arities bodies) fbody))
              else none
            | _, _ => none
          else none
        | _ => none
      | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.app fn (vs ++ e' :: rest)))
      | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
      | .stuck => none
    else
      match dynStepFn Δ D σ alloc fn with
      | some (σ', alloc', .step fn') => some (σ', alloc', .step (.app fn' args))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .primApp p args =>
    match dynStepArgList Δ D σ alloc args with
    | .allVals =>
      match δ_step Δ σ p args with
      | some (.ok v') => some (σ, alloc, .step v')
      | some (.error err) => some (σ, alloc, .err err none)
      | none => none
    | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.primApp p (vs ++ e' :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .eqStep sId rId mId args =>
    match dynStepArgList Δ D σ alloc args with
    | .allVals =>
      match evalDynEqStep Δ D σ alloc sId rId mId args with
      | some (σ', alloc', .ok v') => some (σ', alloc', .step v')
      | some (σ', alloc', .error err) => some (σ', alloc', .err err none)
      | none => none
    | .stepped σ' alloc' vs e' rest => some (σ', alloc', .step (.eqStep sId rId mId (vs ++ e' :: rest)))
    | .errored σ' alloc' err optV => some (σ', alloc', .err err optV)
    | .stuck => none
  | .let_ val body =>
    if isDynVal val then
      some (σ, alloc, .step (dynSubstList Δ [val] body))
    else
      match dynStepFn Δ D σ alloc val with
      | some (σ', alloc', .step val') => some (σ', alloc', .step (.let_ val' body))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .if_ cond tBr eBr =>
    if isDynVal cond then
      match cond with
      | .lit (.bool true) => some (σ, alloc, .step tBr)
      | .lit (.bool false) => some (σ, alloc, .step eBr)
      | _ => none
    else
      match dynStepFn Δ D σ alloc cond with
      | some (σ', alloc', .step cond') => some (σ', alloc', .step (.if_ cond' tBr eBr))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .seq e1 e2 =>
    if isDynVal e1 then
      some (σ, alloc, .step e2)
    else
      match dynStepFn Δ D σ alloc e1 with
      | some (σ', alloc', .step e1') => some (σ', alloc', .step (.seq e1' e2))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .tryCatch body handler =>
    if isDynVal body then
      some (σ, alloc, .step body)
    else
      match dynStepFn Δ D σ alloc body with
      | some (σ', alloc', .step body') => some (σ', alloc', .step (.tryCatch body' handler))
      | some (σ', alloc', .err err optV) =>
        if err.isUncatchable then
          some (σ', alloc', .err err optV)
        else
          let payload := match optV with | some v => v | none => .lit (.str err.toWireName)
          some (σ', alloc', .step (.app handler [.lit (.str err.toWireName), payload]))
      | none => none
  | .raise e =>
    if isDynVal e then
      some (σ, alloc, .err .userRaise (some e))
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => some (σ', alloc', .step (.raise e'))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .refineCast lbl val cond =>
    if isDynVal val then
      some (σ, alloc, .step (.refineCheck lbl val (dynSubstList Δ [val] cond)))
    else
      match dynStepFn Δ D σ alloc val with
      | some (σ', alloc', .step val') => some (σ', alloc', .step (.refineCast lbl val' cond))
      | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
      | none => none
  | .refineCheck lbl v cond =>
    if isDynVal v then
      if isDynVal cond then
        match cond with
        | .lit (.bool true) => some (σ, alloc, .step v)
        | .lit (.bool false) =>
          some (σ, alloc, .err .predicateFailure (some (.lit (.str (predicateFailureMsg lbl)))))
        | _ => none
      else
        match dynStepFn Δ D σ alloc cond with
        | some (σ', alloc', .step cond') => some (σ', alloc', .step (.refineCheck lbl v cond'))
        | some (σ', alloc', .err err optV) => some (σ', alloc', .err err optV)
        | none => none
    else none

def dynStepArgList (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) : List DynExpr → DynArgStepResult
  | [] => .allVals
  | e :: es =>
    if isDynVal e then
      match dynStepArgList Δ D σ alloc es with
      | .allVals => .allVals
      | .stepped σ' alloc' vs e' rest => .stepped σ' alloc' (e :: vs) e' rest
      | .errored σ' alloc' err optV => .errored σ' alloc' err optV
      | .stuck => .stuck
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => .stepped σ' alloc' [] e' es
      | some (σ', alloc', .err err optV) => .errored σ' alloc' err optV
      | none => .stuck

def dynStepFieldList (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    List (PString × DynExpr) → DynFieldStepResult
  | [] => .allVals
  | (k, e) :: fs =>
    if isDynVal e then
      match dynStepFieldList Δ D σ alloc fs with
      | .allVals => .allVals
      | .stepped σ' alloc' vfs fk e' rest => .stepped σ' alloc' ((k, e) :: vfs) fk e' rest
      | .errored σ' alloc' err optV => .errored σ' alloc' err optV
      | .stuck => .stuck
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => .stepped σ' alloc' [] k e' fs
      | some (σ', alloc', .err err optV) => .errored σ' alloc' err optV
      | none => .stuck

def dynStepRowList (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    List (List DynExpr) → DynRowStepResult
  | [] => .allVals
  | r :: rs =>
    match dynStepArgList Δ D σ alloc r with
    | .allVals =>
      match dynStepRowList Δ D σ alloc rs with
      | .allVals => .allVals
      | .stepped σ' alloc' vrows vs e' restCells restRows =>
        .stepped σ' alloc' (r :: vrows) vs e' restCells restRows
      | .errored σ' alloc' err optV => .errored σ' alloc' err optV
      | .stuck => .stuck
    | .stepped σ' alloc' vs e' restCells => .stepped σ' alloc' [] vs e' restCells rs
    | .errored σ' alloc' err optV => .errored σ' alloc' err optV
    | .stuck => .stuck
end

theorem isDynValList_to_forall : ∀ {vs : List DynExpr}, isDynValList vs = true → ∀ v ∈ vs, isDynVal v = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp [isDynValList] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isDynValList_to_forall h.2 _ hrest

theorem forall_to_isDynValList : ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → isDynValList vs = true
  | [], _ => rfl
  | v :: vs, hall => by
    simp [isDynValList, hall v List.mem_cons_self,
      forall_to_isDynValList (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

theorem isDynValFields_to_forall :
    ∀ {vfs : List (PString × DynExpr)}, isDynValFields vfs = true → ∀ p ∈ vfs, isDynVal p.2 = true
  | [], _, _, hm => by cases hm
  | (_, _) :: _, h, _, hm => by
    simp [isDynValFields] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact h.1
    | inr hrest => exact isDynValFields_to_forall h.2 _ hrest

theorem forall_to_isDynValFields :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) → isDynValFields vfs = true
  | [], _ => rfl
  | (k, v) :: vfs, hall => by
    simp [isDynValFields, hall (k, v) List.mem_cons_self,
      forall_to_isDynValFields (fun p hp => hall p (List.mem_cons_of_mem _ hp))]

theorem isDynValRows_to_forall :
    ∀ {vrows : List (List DynExpr)}, isDynValRows vrows = true → ∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true
  | [], _, _, hm => by cases hm
  | _ :: _, h, _, hm => by
    simp [isDynValRows] at h
    cases List.mem_cons.mp hm with
    | inl heq => subst heq; exact isDynValList_to_forall h.1
    | inr hrest => exact isDynValRows_to_forall h.2 _ hrest

theorem forall_to_isDynValRows :
    ∀ {vrows : List (List DynExpr)}, (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) → isDynValRows vrows = true
  | [], _ => rfl
  | r :: rs, hall => by
    simp [isDynValRows, forall_to_isDynValList (hall r List.mem_cons_self),
      forall_to_isDynValRows (fun x hx => hall x (List.mem_cons_of_mem _ hx))]

private theorem isDynValList_append_false :
    ∀ (vs : List DynExpr) {e : DynExpr} (rest : List DynExpr),
      isDynVal e = false → isDynValList (vs ++ e :: rest) = false
  | [], _, _, he => by simp [isDynValList, he]
  | v :: vs, _, rest, he => by simp [isDynValList, isDynValList_append_false vs rest he]

private theorem isDynValFields_append_false :
    ∀ (vfs : List (PString × DynExpr)) (k : PString) {e : DynExpr} (rest : List (PString × DynExpr)),
      isDynVal e = false → isDynValFields (vfs ++ (k, e) :: rest) = false
  | [], _, _, _, he => by simp [isDynValFields, he]
  | (_, _) :: vfs, k, _, rest, he => by simp [isDynValFields, isDynValFields_append_false vfs k rest he]

private theorem isDynValRows_append_false :
    ∀ (vrows : List (List DynExpr)) (vs : List DynExpr) {e : DynExpr}
      (restCells : List DynExpr) (restRows : List (List DynExpr)),
      isDynVal e = false → isDynValRows (vrows ++ (vs ++ e :: restCells) :: restRows) = false
  | [], vs, _, restCells, _, he => by simp [isDynValRows, isDynValList_append_false vs restCells he]
  | _ :: vrows, vs, _, restCells, restRows, he => by
    simp [isDynValRows, isDynValRows_append_false vrows vs restCells restRows he]

private theorem isDynVal_tuple_false {optId : Option Nat} {es : List DynExpr}
    (h : isDynValList es = false) : isDynVal (.tuple optId es) = false := by
  cases optId <;> simp [isDynVal, h]

private theorem isDynVal_record_false {optId : Option Nat} {fs : List (PString × DynExpr)}
    (h : isDynValFields fs = false) : isDynVal (.record optId fs) = false := by
  cases optId <;> simp [isDynVal, h]

private theorem isDynVal_rowLit_false {optId : Option Nat} {fs : List (PString × DynExpr)}
    (h : isDynValFields fs = false) : isDynVal (.rowLit optId fs) = false := by
  cases optId <;> simp [isDynVal, h]

private theorem isDynVal_tableLit_false {optId : Option Nat} {cols : List PString} {rows : List (List DynExpr)}
    (h : isDynValRows rows = false) : isDynVal (.tableLit optId cols rows) = false := by
  cases optId <;> simp [isDynVal, h]

private theorem isDynVal_adtCtor_false {adtId varIdx : Nat} {optId : Option Nat} {args : List DynExpr}
    (h : isDynValList args = false) : isDynVal (.adtCtor adtId varIdx optId args) = false := by
  cases optId <;> simp [isDynVal, h]

theorem dynStep_not_val {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat}
    {e : DynExpr} {out : DynStepOutcome}
    (hs : DynStep Δ D σ alloc e σ' alloc' out) : isDynVal e = false := by
  induction hs with
  | s_tuple_elem_step _ _ ih | s_tuple_elem_err _ _ ih =>
    exact isDynVal_tuple_false (isDynValList_append_false _ _ ih)
  | s_record_field_step _ _ ih | s_record_field_err _ _ ih =>
    exact isDynVal_record_false (isDynValFields_append_false _ _ _ ih)
  | s_rowLit_field_step _ _ ih | s_rowLit_field_err _ _ ih =>
    exact isDynVal_rowLit_false (isDynValFields_append_false _ _ _ ih)
  | s_tableLit_cell_step _ _ _ ih | s_tableLit_cell_err _ _ _ ih =>
    exact isDynVal_tableLit_false (isDynValRows_append_false _ _ _ _ ih)
  | s_adtCtor_arg_step _ _ ih | s_adtCtor_arg_err _ _ ih =>
    exact isDynVal_adtCtor_false (isDynValList_append_false _ _ ih)
  | _ => rfl

private def DynArgStepSpec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (es : List DynExpr) : DynArgStepResult → Prop
  | .allVals => ∀ v ∈ es, isDynVal v = true
  | .stepped σ' alloc' vs e' rest =>
    ∃ e0, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isDynVal v = true) ∧ DynStep Δ D σ alloc e0 σ' alloc' (.step e')
  | .errored σ' alloc' err optV =>
    ∃ vs e0 rest, es = vs ++ e0 :: rest ∧ (∀ v ∈ vs, isDynVal v = true) ∧ DynStep Δ D σ alloc e0 σ' alloc' (.err err optV)
  | .stuck => True

private def DynFieldStepSpec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (fs : List (PString × DynExpr)) :
    DynFieldStepResult → Prop
  | .allVals => ∀ p ∈ fs, isDynVal p.2 = true
  | .stepped σ' alloc' vfs k e' rest =>
    ∃ e0, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isDynVal p.2 = true) ∧ DynStep Δ D σ alloc e0 σ' alloc' (.step e')
  | .errored σ' alloc' err optV =>
    ∃ vfs k e0 rest, fs = vfs ++ (k, e0) :: rest ∧ (∀ p ∈ vfs, isDynVal p.2 = true) ∧ DynStep Δ D σ alloc e0 σ' alloc' (.err err optV)
  | .stuck => True

private def DynRowStepSpec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (rows : List (List DynExpr)) :
    DynRowStepResult → Prop
  | .allVals => ∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true
  | .stepped σ' alloc' vrows vs e' restCells restRows =>
    ∃ e0, rows = vrows ++ (vs ++ e0 :: restCells) :: restRows ∧
      (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) ∧
      (∀ v ∈ vs, isDynVal v = true) ∧
      DynStep Δ D σ alloc e0 σ' alloc' (.step e')
  | .errored σ' alloc' err optV =>
    ∃ vrows vs e0 restCells restRows,
      rows = vrows ++ (vs ++ e0 :: restCells) :: restRows ∧
      (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) ∧
      (∀ v ∈ vs, isDynVal v = true) ∧
      DynStep Δ D σ alloc e0 σ' alloc' (.err err optV)
  | .stuck => True

mutual
theorem dynStepFn_sound_main {Δ : Adts} {D : DynDefs} :
    ∀ {σ : DynStore} {alloc : Nat} {e : DynExpr} {σ' : DynStore} {alloc' : Nat} {out : DynStepOutcome},
      dynStepFn Δ D σ alloc e = some (σ', alloc', out) → DynStep Δ D σ alloc e σ' alloc' out
  | _, _, .bvar _, _, _, _, h => by simp [dynStepFn] at h
  | _, _, .gvar i, _, _, _, h => by
    unfold dynStepFn at h
    cases hd : D[i]? with
    | none => simp [hd] at h
    | some d => simp [hd] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_gvar hd
  | _, _, .lit _, _, _, _, h => by simp [dynStepFn] at h
  | _, _, .lam _ _, _, _, _, h => by simp [dynStepFn] at h
  | _, _, .recLam _ _ _, _, _, _, h => by simp [dynStepFn] at h
  | _, _, .methVal _, _, _, _, h => by simp [dynStepFn] at h
  | _, _, .letrec _ _ _, _, _, _, h => by
    unfold dynStepFn at h; cases h; exact .s_letrec
  | σ, alloc, .tuple optId es, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepArgList_spec Δ D σ alloc es
    cases hres : dynStepArgList Δ D σ alloc es with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_tuple_alloc hspec
      | some _ => cases h
    | stepped σ1 a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_step hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_tuple_elem_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .tupleGet e idx, _, _, _, h => by
    unfold dynStepFn at h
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
              simp [hget] at h; obtain ⟨rfl, rfl, rfl⟩ := h
              exact .s_tupleGet_val (isDynValList_to_forall hvl) hget
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_tupleGet_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_tupleGet_err (dynStepFn_sound_main hs)
  | σ, alloc, .record optId fs, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepFieldList_spec Δ D σ alloc fs
    cases hres : dynStepFieldList Δ D σ alloc fs with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_record_alloc hspec
      | some _ => cases h
    | stepped σ1 a1 vfs k e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_step hvfs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vfs, k, e0, rest, rfl, hvfs, hs0⟩ := hspec
      exact .s_record_field_err hvfs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .recExtend base updates, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvBase
      have hspec := dynStepFieldList_spec Δ D σ alloc updates
      cases hres : dynStepFieldList Δ D σ alloc updates with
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
              exact .s_recExtend_val (isDynValFields_to_forall hvf) hspec
            · cases h
        | _ => cases h
      | stepped σ1 a1 uvs k e' rest =>
        rw [hres] at h hspec
        cases h
        obtain ⟨e0, rfl, huvs, hs0⟩ := hspec
        exact .s_recExtend_upd_step hvBase huvs hs0
      | errored σ1 a1 err _ =>
        rw [hres] at h hspec
        cases h
        obtain ⟨uvs, k, e0, rest, rfl, huvs, hs0⟩ := hspec
        exact .s_recExtend_upd_err hvBase huvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : dynStepFn Δ D σ alloc base with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outB⟩
        cases outB with
        | step base' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_recExtend_base_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_recExtend_base_err (dynStepFn_sound_main hs)
  | σ, alloc, .getField e k, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases e with
      | record optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            have hvfs := isDynValFields_to_forall hvf
            cases hlk : lookupDynFieldExpr vfs k with
            | none => simp [hlk] at h
            | some fv =>
              simp only [hlk] at h
              cases fv with
              | methVal fnBody =>
                cases h
                exact .s_getField_meth hvfs hlk
              | _ =>
                cases h
                exact .s_getField_val hvfs hlk (fun _ hc => by cases hc)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_getField_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_getField_err (dynStepFn_sound_main hs)
  | σ, alloc, .getFieldDirect e k, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases e with
      | record optId vfs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvf
            have hvfs := isDynValFields_to_forall hvf
            cases hlk : lookupDynFieldExpr vfs k with
            | none => simp [hlk] at h
            | some fv =>
              simp only [hlk] at h
              cases fv with
              | methVal _ => cases h
              | _ =>
                cases h
                exact .s_getFieldDirect_val hvfs hlk (fun _ hc => by cases hc)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_getFieldDirect_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_getFieldDirect_err (dynStepFn_sound_main hs)
  | σ, alloc, .rowLit optId fs, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepFieldList_spec Δ D σ alloc fs
    cases hres : dynStepFieldList Δ D σ alloc fs with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_rowLit_alloc hspec
      | some _ => cases h
    | stepped σ1 a1 vfs k e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
      exact .s_rowLit_field_step hvfs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vfs, k, e0, rest, rfl, hvfs, hs0⟩ := hspec
      exact .s_rowLit_field_err hvfs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .rowLit1 col val, _, _, _, h => by
    unfold dynStepFn at h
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
      · cases hs : dynStepFn Δ D σ alloc val with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outV⟩
          cases outV with
          | step val' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowLit1_val_step hvCol (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowLit1_val_err hvCol (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc col with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outC⟩
        cases outC with
        | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowLit1_col_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowLit1_col_err (dynStepFn_sound_main hs)
  | σ, alloc, .rowGet row col, _, _, _, h => by
    unfold dynStepFn at h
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
                  have hvfs := isDynValFields_to_forall hvf
                  cases hlk : lookupDynFieldExpr vfs k with
                  | some fv => simp [hlk] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_val hvfs hlk
                  | none => simp [hlk] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_missing hvfs hlk
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_col_step hvRow (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_col_err hvRow (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_row_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowGet_row_err (dynStepFn_sound_main hs)
  | σ, alloc, .rowHas row col, _, _, _, h => by
    unfold dynStepFn at h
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
                  exact .s_rowHas_val (isDynValFields_to_forall hvf)
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowHas_col_step hvRow (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowHas_col_err hvRow (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowHas_row_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowHas_row_err (dynStepFn_sound_main hs)
  | σ, alloc, .rowColCount row, _, _, _, h => by
    unfold dynStepFn at h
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
            exact .s_rowColCount_val (isDynValFields_to_forall hvf)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColCount_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColCount_err (dynStepFn_sound_main hs)
  | σ, alloc, .rowColNameN row idx, _, _, _, h => by
    unfold dynStepFn at h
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
                  have hvfs := isDynValFields_to_forall hvf
                  cases hev : evalDynRowColNameN vfs nv with
                  | ok c => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_ok hvfs hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_err hvfs hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_idx_step hvRow (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_idx_err hvRow (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_row_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rowColNameN_row_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableLit optId cols rows, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepRowList_spec Δ D σ alloc rows
    cases hres : dynStepRowList Δ D σ alloc rows with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_tableLit_alloc hspec
      | some _ => cases h
    | stepped σ1 a1 vrows vs e' restCells restRows =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvrows, hvs, hs0⟩ := hspec
      exact .s_tableLit_cell_step hvrows hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vrows, vs, e0, restCells, restRows, rfl, hvrows, hvs, hs0⟩ := hspec
      exact .s_tableLit_cell_err hvrows hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .tableEmpty1 col, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases col with
      | lit l =>
        cases l with
        | str s => cases h; exact .s_tableEmpty1_val
        | _ => cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc col with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outC⟩
        cases outC with
        | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmpty1_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmpty1_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableEmptyFromRow row, _, _, _, h => by
    unfold dynStepFn at h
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
            exact .s_tableEmptyFromRow_val (isDynValFields_to_forall hvf)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc row with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmptyFromRow_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmptyFromRow_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableLen tbl, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableLen_val (isDynValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableLen_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableLen_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableColCount tbl, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableColCount_val (isDynValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColCount_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColCount_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableColNameN tbl idx, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols rows =>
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
                  have hvrows := isDynValRows_to_forall hvr
                  cases hev : evalTableColNameN cols nv with
                  | ok c => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_ok hvrows hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_idx_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_idx_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableColNameN_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableRowN tbl idx, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols rows =>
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
                  have hvrows := isDynValRows_to_forall hvr
                  cases hev : evalDynTableRowN cols rows nv with
                  | ok outFs => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_ok hvrows hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_idx_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_idx_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRowN_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableCell tbl rowIdx col, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvRIdx
        split at h
        · cases tbl with
          | tableLit optId cols rows =>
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
                        have hvrows := isDynValRows_to_forall hvr
                        cases hev : evalDynTableCell cols rows nv k with
                        | ok cell => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : dynStepFn Δ D σ alloc col with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨σ1, a1, outC⟩
            cases outC with
            | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_col_step hvTbl hvRIdx (dynStepFn_sound_main hs)
            | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_col_err hvTbl hvRIdx (dynStepFn_sound_main hs)
      · cases hs : dynStepFn Δ D σ alloc rowIdx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outR⟩
          cases outR with
          | step rowIdx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_ridx_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_ridx_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCell_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableCellIndex tbl rowIdx colIdx, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvRIdx
        split at h
        · cases tbl with
          | tableLit optId cols rows =>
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
                        have hvrows := isDynValRows_to_forall hvr
                        cases hev : evalDynTableCellIndex cols rows rnv cnv with
                        | ok cell => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : dynStepFn Δ D σ alloc colIdx with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨σ1, a1, outC⟩
            cases outC with
            | step colIdx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_cidx_step hvTbl hvRIdx (dynStepFn_sound_main hs)
            | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_cidx_err hvTbl hvRIdx (dynStepFn_sound_main hs)
      · cases hs : dynStepFn Δ D σ alloc rowIdx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outR⟩
          cases outR with
          | step rowIdx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_ridx_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_ridx_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableCellIndex_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableRow tbl args, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      have hspec := dynStepArgList_spec Δ D σ alloc args
      cases hres : dynStepArgList Δ D σ alloc args with
      | allVals =>
        rw [hres] at h hspec
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => cases h
          | some id =>
            simp only at h
            split at h
            · rename_i hvr
              have hvrows := isDynValRows_to_forall hvr
              cases hev : evalDynTableRow cols args with
              | ok outFs => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRow_ok hvrows hspec hev
              | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRow_err hvrows hspec hev
            · cases h
        | _ => cases h
      | stepped σ1 a1 vs e' rest =>
        rw [hres] at h hspec; cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_tableRow_arg_step hvTbl hvs hs0
      | errored σ1 a1 err _ =>
        rw [hres] at h hspec; cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_tableRow_arg_err hvTbl hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRow_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRow_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableEmpty tbl, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases tbl with
      | tableLit optId cols rows =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvr
            cases h
            exact .s_tableEmpty_val (isDynValRows_to_forall hvr)
          · cases h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmpty_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableEmpty_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableAddRow tbl row, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId1 cols rows =>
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
                  have hvrows := isDynValRows_to_forall hvr.1
                  have hvfs := isDynValFields_to_forall hvr.2
                  cases hev : evalDynTableAddRow cols rows vfs with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_ok hvrows hvfs hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_err hvrows hvfs hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc row with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outR⟩
          cases outR with
          | step row' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_row_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_row_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableAddRow_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableStack t1 t2, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv1
      split at h
      · cases t1 with
        | tableLit optId1 cols1 rows1 =>
          cases optId1 with
          | none => cases h
          | some id1 =>
            cases t2 with
            | tableLit optId2 cols2 rows2 =>
              cases optId2 with
              | none => cases h
              | some id2 =>
                simp only at h
                split at h
                · rename_i hvr
                  simp only [Bool.and_eq_true] at hvr
                  have hvr1 := isDynValRows_to_forall hvr.1
                  have hvr2 := isDynValRows_to_forall hvr.2
                  cases hev : evalDynTableStack cols1 rows1 cols2 rows2 with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_ok hvr1 hvr2 hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_err hvr1 hvr2 hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc t2 with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, out2⟩
          cases out2 with
          | step t2' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_t2_step hv1 (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_t2_err hv1 (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc t1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, out1⟩
        cases out1 with
        | step t1' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_t1_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableStack_t1_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableHConcat t1 t2, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv1
      split at h
      · cases t1 with
        | tableLit optId1 cols1 rows1 =>
          cases optId1 with
          | none => cases h
          | some id1 =>
            cases t2 with
            | tableLit optId2 cols2 rows2 =>
              cases optId2 with
              | none => cases h
              | some id2 =>
                simp only at h
                split at h
                · rename_i hvr
                  simp only [Bool.and_eq_true] at hvr
                  have hvr1 := isDynValRows_to_forall hvr.1
                  have hvr2 := isDynValRows_to_forall hvr.2
                  cases hev : evalDynTableHConcat cols1 rows1 cols2 rows2 with
                  | ok outRows => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_ok hvr1 hvr2 hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_err hvr1 hvr2 hev
                · cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc t2 with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, out2⟩
          cases out2 with
          | step t2' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_t2_step hv1 (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_t2_err hv1 (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc t1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, out1⟩
        cases out1 with
        | step t1' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_t1_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableHConcat_t1_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableReplaceCol tbl col valsTbl, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvCol
        split at h
        · cases tbl with
          | tableLit optId1 cols rows =>
            cases optId1 with
            | none => cases h
            | some id1 =>
              cases col with
              | lit lc =>
                cases lc with
                | str k =>
                  cases valsTbl with
                  | tableLit optId2 vCols vRows =>
                    cases optId2 with
                    | none => cases h
                    | some id2 =>
                      simp only at h
                      split at h
                      · rename_i hvr
                        simp only [Bool.and_eq_true] at hvr
                        have hvr1 := isDynValRows_to_forall hvr.1
                        have hvr2 := isDynValRows_to_forall hvr.2
                        cases hev : evalDynTableReplaceCol cols rows k vCols vRows with
                        | ok outRows =>
                          simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_ok hvr1 hvr2 hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_err hvr1 hvr2 hev
                      · cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : dynStepFn Δ D σ alloc valsTbl with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨σ1, a1, outV⟩
            cases outV with
            | step valsTbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_vals_step hvTbl hvCol (dynStepFn_sound_main hs)
            | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_vals_err hvTbl hvCol (dynStepFn_sound_main hs)
      · cases hs : dynStepFn Δ D σ alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_col_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_col_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableReplaceCol_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableDrop tbl col, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · cases tbl with
        | tableLit optId cols rows =>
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
                  have hvrows := isDynValRows_to_forall hvr
                  cases hev : evalDynTableDrop cols rows k with
                  | ok pair =>
                    rcases pair with ⟨outCols, outRows⟩
                    simp only [hev] at h; cases h
                    exact .s_tableDrop_ok hvrows hev
                  | error err =>
                    simp only [hev] at h; cases h
                    exact .s_tableDrop_err hvrows hev
                · cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc col with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step col' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableDrop_col_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableDrop_col_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableDrop_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableDrop_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableRename tbl oldCol newCol, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      split at h
      · rename_i hvOld
        split at h
        · cases tbl with
          | tableLit optId cols rows =>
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
                        have hvrows := isDynValRows_to_forall hvr
                        cases hev : evalTableRename cols kOld kNew with
                        | ok outCols => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_ok hvrows hev
                        | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_err hvrows hev
                      · cases h
                    | _ => cases h
                  | _ => cases h
                | _ => cases h
              | _ => cases h
          | _ => cases h
        · cases hs : dynStepFn Δ D σ alloc newCol with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨σ1, a1, outN⟩
            cases outN with
            | step newCol' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_new_step hvTbl hvOld (dynStepFn_sound_main hs)
            | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_new_err hvTbl hvOld (dynStepFn_sound_main hs)
      · cases hs : dynStepFn Δ D σ alloc oldCol with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outO⟩
          cases outO with
          | step oldCol' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_old_step hvTbl (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_old_err hvTbl (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableRename_tbl_err (dynStepFn_sound_main hs)
  | σ, alloc, .tableSelect tbl colsExprs, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvTbl
      have hspec := dynStepArgList_spec Δ D σ alloc colsExprs
      cases hres : dynStepArgList Δ D σ alloc colsExprs with
      | allVals =>
        rw [hres] at h hspec
        cases tbl with
        | tableLit optId cols rows =>
          cases optId with
          | none => cases h
          | some id =>
            simp only at h
            split at h
            · rename_i hvr
              have hvrows := isDynValRows_to_forall hvr
              cases hev : evalDynTableSelect cols rows colsExprs with
              | ok pair =>
                rcases pair with ⟨outCols, outRows⟩
                simp only [hev] at h; cases h
                exact .s_tableSelect_ok hvrows hspec hev
              | error err =>
                simp only [hev] at h; cases h
                exact .s_tableSelect_err hvrows hspec hev
            · cases h
        | _ => cases h
      | stepped σ1 a1 vs e' rest =>
        rw [hres] at h hspec; cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_tableSelect_col_step hvTbl hvs hs0
      | errored σ1 a1 err _ =>
        rw [hres] at h hspec; cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_tableSelect_col_err hvTbl hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : dynStepFn Δ D σ alloc tbl with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outT⟩
        cases outT with
        | step tbl' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableSelect_tbl_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_tableSelect_tbl_err (dynStepFn_sound_main hs)
  | _, _, .refVal _, _, _, _, h => by simp [dynStepFn] at h
  | σ, alloc, .allocRef init, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_allocRef_val hv
    · cases hs : dynStepFn Δ D σ alloc init with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outI⟩
        cases outI with
        | step init' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_allocRef_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_allocRef_err (dynStepFn_sound_main hs)
  | _, _, .allocUninit, _, _, _, h => by
    unfold dynStepFn at h; cases h; exact .s_allocUninit
  | σ, alloc, .deref e, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases e with
      | refVal loc =>
        simp only at h
        cases hcell : σ[loc]? with
        | none => simp [hcell] at h
        | some cell =>
        cases cell with
        | refCell opt =>
          cases opt with
          | some v => simp [hcell] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_deref_some hcell
          | none => simp [hcell] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_deref_uninit hcell
        | arrCell _ => simp [hcell] at h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_deref_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_deref_err (dynStepFn_sound_main hs)
  | σ, alloc, .setRef r val, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvR
      split at h
      · rename_i hvV
        cases r with
        | refVal loc =>
          simp only at h
          cases hcell : σ[loc]? with
          | none => simp [hcell] at h
          | some cell =>
            cases cell with
            | refCell opt => simp [hcell] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_setRef_ok hcell hvV
            | arrCell _ => simp [hcell] at h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc val with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outV⟩
          cases outV with
          | step val' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_setRef_val_step hvR (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_setRef_val_err hvR (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc r with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outR⟩
        cases outR with
        | step r' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_setRef_ref_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_setRef_ref_err (dynStepFn_sound_main hs)
  | _, _, .arrVal _, _, _, _, h => by simp [dynStepFn] at h
  | σ, alloc, .rawArrayLit elems, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepArgList_spec Δ D σ alloc elems
    cases hres : dynStepArgList Δ D σ alloc elems with
    | allVals =>
      rw [hres] at h hspec
      cases h
      exact .s_rawArrayLit_alloc hspec
    | stepped σ1 a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_rawArrayLit_elem_step hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_rawArrayLit_elem_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .rawArrayOf init count, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvI
      split at h
      · cases count with
        | lit l =>
          cases l with
          | num nv =>
            simp only at h
            cases hcnt : checkExactNonNegCount nv with
            | ok cnt => simp [hcnt] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_ok hvI hcnt
            | error err => simp [hcnt] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_err hvI hcnt
          | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc count with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step count' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_cnt_step hvI (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_cnt_err hvI (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc init with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outI⟩
        cases outI with
        | step init' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_init_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayOf_init_err (dynStepFn_sound_main hs)
  | σ, alloc, .rawArrayGet arr idx, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvA
      split at h
      · cases arr with
        | arrVal loc =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              simp only at h
              cases hcell : σ[loc]? with
              | none => simp [hcell] at h
              | some cell =>
                cases cell with
                | arrCell vs =>
                  simp only [hcell] at h
                  cases hev : evalDynRawArrayGet vs nv with
                  | ok v => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_ok hcell hev
                  | error err => simp [hev] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_err hcell hev
                | refCell _ => simp [hcell] at h
            | _ => cases h
          | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_idx_step hvA (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_idx_err hvA (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc arr with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outA⟩
        cases outA with
        | step arr' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_arr_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayGet_arr_err (dynStepFn_sound_main hs)
  | σ, alloc, .rawArraySet arr idx val, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvA
      split at h
      · rename_i hvI
        split at h
        · rename_i hvV
          cases arr with
          | arrVal loc =>
            cases idx with
            | lit l =>
              cases l with
              | num nv =>
                simp only at h
                cases hcell : σ[loc]? with
                | none => simp [hcell] at h
                | some cell =>
                  cases cell with
                  | arrCell vs =>
                    simp only [hcell] at h
                    cases hidx : checkExactIndex nv vs.length with
                    | ok i => simp [hidx] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_ok hcell hvV hidx
                    | error err => simp [hidx] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_err hcell hvV hidx
                  | refCell _ => simp [hcell] at h
              | _ => cases h
            | _ => cases h
          | _ => cases h
        · cases hs : dynStepFn Δ D σ alloc val with
          | none => simp [hs] at h
          | some pair =>
            rcases pair with ⟨σ1, a1, outV⟩
            cases outV with
            | step val' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_val_step hvA hvI (dynStepFn_sound_main hs)
            | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_val_err hvA hvI (dynStepFn_sound_main hs)
      · cases hs : dynStepFn Δ D σ alloc idx with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outI⟩
          cases outI with
          | step idx' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_idx_step hvA (dynStepFn_sound_main hs)
          | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_idx_err hvA (dynStepFn_sound_main hs)
    · cases hs : dynStepFn Δ D σ alloc arr with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outA⟩
        cases outA with
        | step arr' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_arr_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArraySet_arr_err (dynStepFn_sound_main hs)
  | σ, alloc, .rawArrayLen arr, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases arr with
      | arrVal loc =>
        simp only at h
        cases hcell : σ[loc]? with
        | none => simp [hcell] at h
        | some cell =>
          cases cell with
          | arrCell vs => simp [hcell] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayLen_ok hcell
          | refCell _ => simp [hcell] at h
      | _ => cases h
    · cases hs : dynStepFn Δ D σ alloc arr with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outA⟩
        cases outA with
        | step arr' => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayLen_step (dynStepFn_sound_main hs)
        | err err _ => simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact .s_rawArrayLen_err (dynStepFn_sound_main hs)
  | σ, alloc, .adtCtor adtId varIdx optId args, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepArgList_spec Δ D σ alloc args
    cases hres : dynStepArgList Δ D σ alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases optId with
      | none => cases h; exact .s_adtCtor_alloc hspec
      | some _ => cases h
    | stepped σ1 a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_step hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_adtCtor_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .cases_ adtId scrut branches elseBr, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · cases scrut with
      | adtCtor cAdtId varIdx optId vs =>
        cases optId with
        | none => cases h
        | some id =>
          simp only at h
          split at h
          · rename_i hvl
            have hvs := isDynValList_to_forall hvl
            cases hbr : findDynCasesBranch branches varIdx with
            | some body =>
              simp [hbr] at h; obtain ⟨rfl, rfl, rfl⟩ := h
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
    · cases hs : dynStepFn Δ D σ alloc scrut with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outS⟩
        cases outS with
        | step scrut' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_cases_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_cases_err (dynStepFn_sound_main hs)
  | σ, alloc, .isAdt adtId e, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isAdt_val hv
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_isAdt_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_isAdt_err (dynStepFn_sound_main hs)
  | σ, alloc, .isVariant adtId varIdx e, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_isVariant_val hv
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outE⟩
        cases outE with
        | step e' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_isVariant_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_isVariant_err (dynStepFn_sound_main hs)
  | σ, alloc, .asTag tag s elseE, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases hex : extractDynGroundVal tag s with
      | some w =>
        simp [hex] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .s_asTag_hit hv hex
      | none =>
        simp [hex] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        exact .s_asTag_miss hv hex
    · cases hs : dynStepFn Δ D σ alloc s with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outS⟩
        cases outS with
        | step s' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_asTag_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_asTag_err (dynStepFn_sound_main hs)
  | σ, alloc, .app fn args, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvFn
      have hspec := dynStepArgList_spec Δ D σ alloc args
      cases hres : dynStepArgList Δ D σ alloc args with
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
        | recLam arities bodies idx =>
          simp only at h
          split at h
          · rename_i hlenSB
            cases har : arities[idx]? with
            | none => simp [har] at h
            | some arity =>
              cases hbody : bodies[idx]? with
              | none => simp [har, hbody] at h
              | some fbody =>
                simp only [har, hbody] at h
                split at h
                · rename_i hcond
                  cases h
                  exact .s_app_recLam hspec (LawfulBEq.eq_of_beq hlenSB) har hbody (LawfulBEq.eq_of_beq hcond)
                · cases h
          · cases h
        | _ => cases h
      | stepped σ1 a1 vs e' rest =>
        rw [hres] at h hspec
        cases h
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_step hvFn hvs hs0
      | errored σ1 a1 err _ =>
        rw [hres] at h hspec
        cases h
        obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
        exact .s_app_arg_err hvFn hvs hs0
      | stuck => rw [hres] at h; cases h
    · cases hs : dynStepFn Δ D σ alloc fn with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outFn⟩
        cases outFn with
        | step fn' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_app_fn_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_app_fn_err (dynStepFn_sound_main hs)
  | σ, alloc, .primApp p args, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepArgList_spec Δ D σ alloc args
    cases hres : dynStepArgList Δ D σ alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases hδ : δ_step Δ σ p args with
      | none => simp [hδ] at h
      | some r =>
        cases r with
        | ok v' =>
          simp [hδ] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_prim_ok hspec hδ
        | error err =>
          simp [hδ] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_prim_err hspec hδ
    | stepped σ1 a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_step hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_prim_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .eqStep sId rId mId args, _, _, _, h => by
    unfold dynStepFn at h
    have hspec := dynStepArgList_spec Δ D σ alloc args
    cases hres : dynStepArgList Δ D σ alloc args with
    | allVals =>
      rw [hres] at h hspec
      cases heq : evalDynEqStep Δ D σ alloc sId rId mId args with
      | none => simp [heq] at h
      | some triple =>
        rcases triple with ⟨σ1, a1, r⟩
        cases r with
        | ok v' =>
          simp [heq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_eqStep_ok hspec heq
        | error err =>
          obtain ⟨rfl, rfl⟩ := evalDynEqStep_err_state_eq heq
          simp [heq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_eqStep_err hspec heq
    | stepped σ1 a1 vs e' rest =>
      rw [hres] at h hspec
      cases h
      obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
      exact .s_eqStep_arg_step hvs hs0
    | errored σ1 a1 err _ =>
      rw [hres] at h hspec
      cases h
      obtain ⟨vs, e0, rest, rfl, hvs, hs0⟩ := hspec
      exact .s_eqStep_arg_err hvs hs0
    | stuck => rw [hres] at h; cases h
  | σ, alloc, .let_ val body, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_let_val hv
    · cases hs : dynStepFn Δ D σ alloc val with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outV⟩
        cases outV with
        | step val' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_let_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_let_err (dynStepFn_sound_main hs)
  | σ, alloc, .if_ cond tBr eBr, _, _, _, h => by
    unfold dynStepFn at h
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
    · cases hs : dynStepFn Δ D σ alloc cond with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outC⟩
        cases outC with
        | step cond' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_if_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_if_err (dynStepFn_sound_main hs)
  | σ, alloc, .seq e1 e2, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_seq_val hv
    · cases hs : dynStepFn Δ D σ alloc e1 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, out1⟩
        cases out1 with
        | step e1' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_seq_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_seq_err (dynStepFn_sound_main hs)
  | σ, alloc, .tryCatch body handler, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_tryCatch_val hv
    · cases hs : dynStepFn Δ D σ alloc body with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outB⟩
        cases outB with
        | step body' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_tryCatch_step (dynStepFn_sound_main hs)
        | err err optV =>
          simp only [hs] at h
          cases hunc : err.isUncatchable with
          | true =>
            simp [hunc] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .s_tryCatch_host hunc (dynStepFn_sound_main hs)
          | false =>
            simp [hunc] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .s_tryCatch_catch hunc (dynStepFn_sound_main hs)
  | σ, alloc, .raise e0, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_raise_val hv
    · cases hs : dynStepFn Δ D σ alloc e0 with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, out0⟩
        cases out0 with
        | step e0' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_raise_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_raise_err (dynStepFn_sound_main hs)
  | σ, alloc, .refineCast lbl val cond, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hv
      cases h
      exact .s_refineCast_val hv
    · cases hs : dynStepFn Δ D σ alloc val with
      | none => simp [hs] at h
      | some pair =>
        rcases pair with ⟨σ1, a1, outV⟩
        cases outV with
        | step val' =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_refineCast_step (dynStepFn_sound_main hs)
        | err err _ =>
          simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
          exact .s_refineCast_err (dynStepFn_sound_main hs)
  | σ, alloc, .refineCheck lbl v cond, _, _, _, h => by
    unfold dynStepFn at h
    split at h
    · rename_i hvV
      split at h
      · cases cond with
        | lit l =>
          cases l with
          | bool b =>
            cases b with
            | true => cases h; exact .s_refineCheck_true hvV
            | false => cases h; exact .s_refineCheck_false hvV
          | _ => cases h
        | _ => cases h
      · cases hs : dynStepFn Δ D σ alloc cond with
        | none => simp [hs] at h
        | some pair =>
          rcases pair with ⟨σ1, a1, outC⟩
          cases outC with
          | step cond' =>
            simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .s_refineCheck_step hvV (dynStepFn_sound_main hs)
          | err err _ =>
            simp [hs] at h; obtain ⟨rfl, rfl, rfl⟩ := h
            exact .s_refineCheck_err hvV (dynStepFn_sound_main hs)
    · cases h

theorem dynStepArgList_spec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ (es : List DynExpr), DynArgStepSpec Δ D σ alloc es (dynStepArgList Δ D σ alloc es)
  | [] => fun _ hv => by cases hv
  | e :: rest => by
    unfold dynStepArgList
    split
    · rename_i hvE
      have hspec := dynStepArgList_spec Δ D σ alloc rest
      cases hres : dynStepArgList Δ D σ alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec v hmem
      | stepped σ' alloc' vs e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | errored σ' alloc' err optV =>
        rw [hres] at hspec
        obtain ⟨vs, e0, rest', rfl, hvs, hs0⟩ := hspec
        refine ⟨e :: vs, e0, rest', rfl, ?_, hs0⟩
        intro v hv
        cases List.mem_cons.mp hv with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvs v hmem
      | stuck => trivial
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨σ', alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hv => by cases hv), dynStepFn_sound_main hs⟩
        | err err _ =>
          exact ⟨[], e, rest, rfl, (fun _ hv => by cases hv), dynStepFn_sound_main hs⟩

theorem dynStepFieldList_spec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ (fs : List (PString × DynExpr)), DynFieldStepSpec Δ D σ alloc fs (dynStepFieldList Δ D σ alloc fs)
  | [] => fun _ hp => by cases hp
  | (k, e) :: rest => by
    unfold dynStepFieldList
    split
    · rename_i hvE
      have hspec := dynStepFieldList_spec Δ D σ alloc rest
      cases hres : dynStepFieldList Δ D σ alloc rest with
      | allVals =>
        rw [hres] at hspec
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hspec p hmem
      | stepped σ' alloc' vfs fk e' rest' =>
        rw [hres] at hspec
        obtain ⟨e0, rfl, hvfs, hs0⟩ := hspec
        refine ⟨e0, rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | errored σ' alloc' err optV =>
        rw [hres] at hspec
        obtain ⟨vfs, fk, e0, rest', rfl, hvfs, hs0⟩ := hspec
        refine ⟨(k, e) :: vfs, fk, e0, rest', rfl, ?_, hs0⟩
        intro p hp
        cases List.mem_cons.mp hp with
        | inl heq => subst heq; exact hvE
        | inr hmem => exact hvfs p hmem
      | stuck => trivial
    · cases hs : dynStepFn Δ D σ alloc e with
      | none => trivial
      | some pair =>
        rcases pair with ⟨σ', alloc', outE⟩
        cases outE with
        | step e' =>
          exact ⟨e, rfl, (fun _ hp => by cases hp), dynStepFn_sound_main hs⟩
        | err err _ =>
          exact ⟨[], k, e, rest, rfl, (fun _ hp => by cases hp), dynStepFn_sound_main hs⟩

theorem dynStepRowList_spec (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ (rows : List (List DynExpr)), DynRowStepSpec Δ D σ alloc rows (dynStepRowList Δ D σ alloc rows)
  | [] => fun _ hr => by cases hr
  | r :: rs => by
    unfold dynStepRowList
    have hrspec := dynStepArgList_spec Δ D σ alloc r
    cases hrres : dynStepArgList Δ D σ alloc r with
    | allVals =>
      rw [hrres] at hrspec
      have hsspec := dynStepRowList_spec Δ D σ alloc rs
      cases hsres : dynStepRowList Δ D σ alloc rs with
      | allVals =>
        rw [hsres] at hsspec
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hsspec row hmem
      | stepped σ' alloc' vrows vs e' restCells restRows =>
        rw [hsres] at hsspec
        obtain ⟨e0, rfl, hvrows, hvs, hs0⟩ := hsspec
        refine ⟨e0, rfl, ?_, hvs, hs0⟩
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hvrows row hmem
      | errored σ' alloc' err optV =>
        rw [hsres] at hsspec
        obtain ⟨vrows, vs, e0, restCells, restRows, rfl, hvrows, hvs, hs0⟩ := hsspec
        refine ⟨r :: vrows, vs, e0, restCells, restRows, rfl, ?_, hvs, hs0⟩
        intro row hrow
        cases List.mem_cons.mp hrow with
        | inl heq => subst heq; exact hrspec
        | inr hmem => exact hvrows row hmem
      | stuck => trivial
    | stepped σ' alloc' vs e' restCells =>
      rw [hrres] at hrspec
      obtain ⟨e0, rfl, hvs, hs0⟩ := hrspec
      exact ⟨e0, rfl, (fun _ hr0 => by cases hr0), hvs, hs0⟩
    | errored σ' alloc' err optV =>
      rw [hrres] at hrspec
      obtain ⟨vs, e0, restCells, rfl, hvs, hs0⟩ := hrspec
      exact ⟨[], vs, e0, restCells, rs, rfl, (fun _ hr0 => by cases hr0), hvs, hs0⟩
    | stuck => trivial
end

theorem dynStepFn_sound {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat} {e : DynExpr} {out : DynStepOutcome}
    (h : dynStepFn Δ D σ alloc e = some (σ', alloc', out)) : DynStep Δ D σ alloc e σ' alloc' out :=
  dynStepFn_sound_main h

private theorem dynStepArgList_allVals (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) → dynStepArgList Δ D σ alloc vs = .allVals
  | [], _ => rfl
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := dynStepArgList_allVals Δ D σ alloc (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepArgList, hv, hrest]

private theorem dynStepArgList_step (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    {e e' : DynExpr} (rest : List DynExpr)
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ alloc (vs ++ e :: rest) = .stepped σ' alloc' vs e' rest
  | [], _ => by simp [dynStepArgList, he, hs]
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := dynStepArgList_step Δ D σ σ' alloc alloc' rest he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepArgList, hv, hrest]

private theorem dynStepArgList_err (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    {e : DynExpr} {err : DynErr} {optV : Option DynExpr} (rest : List DynExpr)
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vs : List DynExpr}, (∀ v ∈ vs, isDynVal v = true) →
      dynStepArgList Δ D σ alloc (vs ++ e :: rest) = .errored σ' alloc' err optV
  | [], _ => by simp [dynStepArgList, he, hs]
  | v :: vs, hall => by
    have hv := hall v List.mem_cons_self
    have hrest := dynStepArgList_err Δ D σ σ' alloc alloc' rest he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepArgList, hv, hrest]

private theorem dynStepFieldList_allVals (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) → dynStepFieldList Δ D σ alloc vfs = .allVals
  | [], _ => rfl
  | (k, v) :: vfs, hall => by
    have hv := hall (k, v) List.mem_cons_self
    have hrest := dynStepFieldList_allVals Δ D σ alloc (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [dynStepFieldList, hv, hrest]

private theorem dynStepFieldList_step (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    (k : PString) {e e' : DynExpr} (rest : List (PString × DynExpr))
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) →
      dynStepFieldList Δ D σ alloc (vfs ++ (k, e) :: rest) = .stepped σ' alloc' vfs k e' rest
  | [], _ => by simp [dynStepFieldList, he, hs]
  | (k0, v0) :: vfs, hall => by
    have hv := hall (k0, v0) List.mem_cons_self
    have hrest := dynStepFieldList_step Δ D σ σ' alloc alloc' k rest he hs
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [dynStepFieldList, hv, hrest]

private theorem dynStepFieldList_err (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    (k : PString) {e : DynExpr} {err : DynErr} {optV : Option DynExpr} (rest : List (PString × DynExpr))
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vfs : List (PString × DynExpr)}, (∀ p ∈ vfs, isDynVal p.2 = true) →
      dynStepFieldList Δ D σ alloc (vfs ++ (k, e) :: rest) = .errored σ' alloc' err optV
  | [], _ => by simp [dynStepFieldList, he, hs]
  | (k0, v0) :: vfs, hall => by
    have hv := hall (k0, v0) List.mem_cons_self
    have hrest := dynStepFieldList_err Δ D σ σ' alloc alloc' k rest he hs
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    simp [dynStepFieldList, hv, hrest]

private theorem dynStepRowList_allVals (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) :
    ∀ {rows : List (List DynExpr)}, (∀ r ∈ rows, ∀ v ∈ r, isDynVal v = true) → dynStepRowList Δ D σ alloc rows = .allVals
  | [], _ => rfl
  | r :: rs, hall => by
    have hr := dynStepArgList_allVals Δ D σ alloc (hall r List.mem_cons_self)
    have hrs := dynStepRowList_allVals Δ D σ alloc (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepRowList, hr, hrs]

private theorem dynStepRowList_step (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    {vs : List DynExpr} {e e' : DynExpr} (restCells : List DynExpr) (restRows : List (List DynExpr))
    (hvs : ∀ v ∈ vs, isDynVal v = true)
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .step e')) :
    ∀ {vrows : List (List DynExpr)}, (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      dynStepRowList Δ D σ alloc (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .stepped σ' alloc' vrows vs e' restCells restRows
  | [], _ => by simp [dynStepRowList, dynStepArgList_step Δ D σ σ' alloc alloc' restCells he hs hvs]
  | r0 :: vrows, hall => by
    have hr0 := dynStepArgList_allVals Δ D σ alloc (hall r0 List.mem_cons_self)
    have hrest := dynStepRowList_step Δ D σ σ' alloc alloc' restCells restRows hvs he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepRowList, hr0, hrest]

private theorem dynStepRowList_err (Δ : Adts) (D : DynDefs) (σ σ' : DynStore) (alloc alloc' : Nat)
    {vs : List DynExpr} {e : DynExpr} {err : DynErr} {optV : Option DynExpr}
    (restCells : List DynExpr) (restRows : List (List DynExpr))
    (hvs : ∀ v ∈ vs, isDynVal v = true)
    (he : isDynVal e = false) (hs : dynStepFn Δ D σ alloc e = some (σ', alloc', .err err optV)) :
    ∀ {vrows : List (List DynExpr)}, (∀ r ∈ vrows, ∀ v ∈ r, isDynVal v = true) →
      dynStepRowList Δ D σ alloc (vrows ++ (vs ++ e :: restCells) :: restRows) =
        .errored σ' alloc' err optV
  | [], _ => by simp [dynStepRowList, dynStepArgList_err Δ D σ σ' alloc alloc' restCells he hs hvs]
  | r0 :: vrows, hall => by
    have hr0 := dynStepArgList_allVals Δ D σ alloc (hall r0 List.mem_cons_self)
    have hrest := dynStepRowList_err Δ D σ σ' alloc alloc' restCells restRows hvs he hs
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp [dynStepRowList, hr0, hrest]

private theorem dynStepFn_getField_nonMeth {Δ : Adts} {D : DynDefs} {σ : DynStore} {alloc id : Nat}
    {vfs : List (PString × DynExpr)} {k : PString} {fv : DynExpr}
    (hvfs : ∀ p ∈ vfs, isDynVal p.2 = true)
    (hlk : lookupDynFieldExpr vfs k = some fv)
    (hnm : ∀ fnBody, fv ≠ .methVal fnBody) :
    dynStepFn Δ D σ alloc (.getField (.record (some id) vfs) k) = some (σ, alloc, .step fv) := by
  cases fv <;> simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hlk]
  case methVal b => exact False.elim (hnm b rfl)

private theorem dynStepFn_getFieldDirect_nonMeth {Δ : Adts} {D : DynDefs} {σ : DynStore} {alloc id : Nat}
    {vfs : List (PString × DynExpr)} {k : PString} {fv : DynExpr}
    (hvfs : ∀ p ∈ vfs, isDynVal p.2 = true)
    (hlk : lookupDynFieldExpr vfs k = some fv)
    (hnm : ∀ fnBody, fv ≠ .methVal fnBody) :
    dynStepFn Δ D σ alloc (.getFieldDirect (.record (some id) vfs) k) = some (σ, alloc, .step fv) := by
  cases fv <;> simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hlk]
  case methVal b => exact False.elim (hnm b rfl)

set_option maxHeartbeats 1600000 in
theorem dynStepFn_complete {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat}
    {e : DynExpr} {out : DynStepOutcome}
    (hs : DynStep Δ D σ alloc e σ' alloc' out) :
    dynStepFn Δ D σ alloc e = some (σ', alloc', out) := by
  induction hs with
  | s_gvar hd => simp [dynStepFn, hd]
  | s_letrec => rfl
  | s_tuple_elem_step hvs hs ih =>
    simp [dynStepFn, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tuple_elem_err hvs hs ih =>
    simp [dynStepFn, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tuple_alloc hvs => simp [dynStepFn, dynStepArgList_allVals _ _ _ _ hvs]
  | s_tupleGet_step hs ih | s_tupleGet_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tupleGet_val hvs hget => simp [dynStepFn, isDynVal, forall_to_isDynValList hvs, hget]
  | s_record_field_step hvfs hs ih =>
    simp [dynStepFn, dynStepFieldList_step _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvfs]
  | s_record_field_err hvfs hs ih =>
    simp [dynStepFn, dynStepFieldList_err _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvfs]
  | s_record_alloc hvfs => simp [dynStepFn, dynStepFieldList_allVals _ _ _ _ hvfs]
  | s_recExtend_base_step hs ih | s_recExtend_base_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_recExtend_upd_step hvb huvs hs ih =>
    simp [dynStepFn, hvb, dynStepFieldList_step _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih huvs]
  | s_recExtend_upd_err hvb huvs hs ih =>
    simp [dynStepFn, hvb, dynStepFieldList_err _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih huvs]
  | s_recExtend_val hvfs huvs =>
    simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, dynStepFieldList_allVals _ _ _ _ huvs]
  | s_getField_step hs ih | s_getField_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_getField_meth hvfs hlk => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hlk]
  | s_getField_val hvfs hlk hnm => exact dynStepFn_getField_nonMeth hvfs hlk hnm
  | s_getFieldDirect_step hs ih | s_getFieldDirect_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_getFieldDirect_val hvfs hlk hnm => exact dynStepFn_getFieldDirect_nonMeth hvfs hlk hnm
  | s_rowLit_field_step hvfs hs ih =>
    simp [dynStepFn, dynStepFieldList_step _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvfs]
  | s_rowLit_field_err hvfs hs ih =>
    simp [dynStepFn, dynStepFieldList_err _ _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvfs]
  | s_rowLit_alloc hvfs => simp [dynStepFn, dynStepFieldList_allVals _ _ _ _ hvfs]
  | s_rowLit1_col_step hs ih | s_rowLit1_col_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rowLit1_val_step hvc hs ih | s_rowLit1_val_err hvc hs ih =>
    simp [dynStepFn, hvc, dynStep_not_val hs, ih]
  | s_rowLit1_alloc hvv => simp [dynStepFn, isDynVal, hvv]
  | s_rowGet_row_step hs ih | s_rowGet_row_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rowGet_col_step hvr hs ih | s_rowGet_col_err hvr hs ih =>
    simp [dynStepFn, hvr, dynStep_not_val hs, ih]
  | s_rowGet_val hvfs hlk => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hlk]
  | s_rowGet_missing hvfs hlk => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hlk]
  | s_rowHas_row_step hs ih | s_rowHas_row_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rowHas_col_step hvr hs ih | s_rowHas_col_err hvr hs ih =>
    simp [dynStepFn, hvr, dynStep_not_val hs, ih]
  | s_rowHas_val hvfs => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs]
  | s_rowColCount_step hs ih | s_rowColCount_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rowColCount_val hvfs => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs]
  | s_rowColNameN_row_step hs ih | s_rowColNameN_row_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rowColNameN_idx_step hvr hs ih | s_rowColNameN_idx_err hvr hs ih =>
    simp [dynStepFn, hvr, dynStep_not_val hs, ih]
  | s_rowColNameN_ok hvfs hev | s_rowColNameN_err hvfs hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs, hev]
  | s_tableLit_cell_step hvr hvs hs ih =>
    simp [dynStepFn, dynStepRowList_step _ _ _ _ _ _ _ _ hvs (dynStep_not_val hs) ih hvr]
  | s_tableLit_cell_err hvr hvs hs ih =>
    simp [dynStepFn, dynStepRowList_err _ _ _ _ _ _ _ _ hvs (dynStep_not_val hs) ih hvr]
  | s_tableLit_alloc hvr => simp [dynStepFn, dynStepRowList_allVals _ _ _ _ hvr]
  | s_tableEmpty1_step hs ih | s_tableEmpty1_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableEmpty1_val => simp [dynStepFn, isDynVal]
  | s_tableEmptyFromRow_step hs ih | s_tableEmptyFromRow_err hs ih =>
    simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableEmptyFromRow_val hvfs => simp [dynStepFn, isDynVal, forall_to_isDynValFields hvfs]
  | s_tableLen_step hs ih | s_tableLen_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableLen_val hvr => simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr]
  | s_tableColCount_step hs ih | s_tableColCount_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableColCount_val hvr => simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr]
  | s_tableColNameN_tbl_step hs ih | s_tableColNameN_tbl_err hs ih =>
    simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableColNameN_idx_step hvt hs ih | s_tableColNameN_idx_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableColNameN_ok hvr hev | s_tableColNameN_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableRowN_tbl_step hs ih | s_tableRowN_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableRowN_idx_step hvt hs ih | s_tableRowN_idx_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableRowN_ok hvr hev | s_tableRowN_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableCell_tbl_step hs ih | s_tableCell_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableCell_ridx_step hvt hs ih | s_tableCell_ridx_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableCell_col_step hvt hvr hs ih | s_tableCell_col_err hvt hvr hs ih =>
    simp [dynStepFn, hvt, hvr, dynStep_not_val hs, ih]
  | s_tableCell_ok hvr hev | s_tableCell_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableCellIndex_tbl_step hs ih | s_tableCellIndex_tbl_err hs ih =>
    simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableCellIndex_ridx_step hvt hs ih | s_tableCellIndex_ridx_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableCellIndex_cidx_step hvt hvr hs ih | s_tableCellIndex_cidx_err hvt hvr hs ih =>
    simp [dynStepFn, hvt, hvr, dynStep_not_val hs, ih]
  | s_tableCellIndex_ok hvr hev | s_tableCellIndex_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableRow_tbl_step hs ih | s_tableRow_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableRow_arg_step hvt hvs hs ih =>
    simp [dynStepFn, hvt, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tableRow_arg_err hvt hvs hs ih =>
    simp [dynStepFn, hvt, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tableRow_ok hvr hvs hev | s_tableRow_err hvr hvs hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, dynStepArgList_allVals _ _ _ _ hvs, hev]
  | s_tableEmpty_step hs ih | s_tableEmpty_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableEmpty_val hvr => simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr]
  | s_tableAddRow_tbl_step hs ih | s_tableAddRow_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableAddRow_row_step hvt hs ih | s_tableAddRow_row_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableAddRow_ok hvr hvfs hev | s_tableAddRow_err hvr hvfs hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, forall_to_isDynValFields hvfs, hev]
  | s_tableStack_t1_step hs ih | s_tableStack_t1_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableStack_t2_step hvt hs ih | s_tableStack_t2_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableStack_ok hvr1 hvr2 hev | s_tableStack_err hvr1 hvr2 hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr1, forall_to_isDynValRows hvr2, hev]
  | s_tableHConcat_t1_step hs ih | s_tableHConcat_t1_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableHConcat_t2_step hvt hs ih | s_tableHConcat_t2_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableHConcat_ok hvr1 hvr2 hev | s_tableHConcat_err hvr1 hvr2 hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr1, forall_to_isDynValRows hvr2, hev]
  | s_tableReplaceCol_tbl_step hs ih | s_tableReplaceCol_tbl_err hs ih =>
    simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableReplaceCol_col_step hvt hs ih | s_tableReplaceCol_col_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableReplaceCol_vals_step hvt hvc hs ih | s_tableReplaceCol_vals_err hvt hvc hs ih =>
    simp [dynStepFn, hvt, hvc, dynStep_not_val hs, ih]
  | s_tableReplaceCol_ok hvr1 hvr2 hev | s_tableReplaceCol_err hvr1 hvr2 hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr1, forall_to_isDynValRows hvr2, hev]
  | s_tableDrop_tbl_step hs ih | s_tableDrop_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableDrop_col_step hvt hs ih | s_tableDrop_col_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableDrop_ok hvr hev | s_tableDrop_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableRename_tbl_step hs ih | s_tableRename_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableRename_old_step hvt hs ih | s_tableRename_old_err hvt hs ih =>
    simp [dynStepFn, hvt, dynStep_not_val hs, ih]
  | s_tableRename_new_step hvt hvo hs ih | s_tableRename_new_err hvt hvo hs ih =>
    simp [dynStepFn, hvt, hvo, dynStep_not_val hs, ih]
  | s_tableRename_ok hvr hev | s_tableRename_err hvr hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, hev]
  | s_tableSelect_tbl_step hs ih | s_tableSelect_tbl_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tableSelect_col_step hvt hvs hs ih =>
    simp [dynStepFn, hvt, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tableSelect_col_err hvt hvs hs ih =>
    simp [dynStepFn, hvt, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_tableSelect_ok hvr hvs hev | s_tableSelect_err hvr hvs hev =>
    simp [dynStepFn, isDynVal, forall_to_isDynValRows hvr, dynStepArgList_allVals _ _ _ _ hvs, hev]
  | s_allocRef_step hs ih | s_allocRef_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_allocRef_val hv => simp [dynStepFn, hv]
  | s_allocUninit => rfl
  | s_deref_step hs ih | s_deref_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_deref_some hloc => simp [dynStepFn, isDynVal, hloc]
  | s_deref_uninit hloc => simp [dynStepFn, isDynVal, hloc]
  | s_setRef_ref_step hs ih | s_setRef_ref_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_setRef_val_step hvr hs ih | s_setRef_val_err hvr hs ih =>
    simp [dynStepFn, hvr, dynStep_not_val hs, ih]
  | s_setRef_ok hloc hv => simp [dynStepFn, isDynVal, hv, hloc]
  | s_rawArrayLit_elem_step hvs hs ih =>
    simp [dynStepFn, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_rawArrayLit_elem_err hvs hs ih =>
    simp [dynStepFn, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_rawArrayLit_alloc hvs => simp [dynStepFn, dynStepArgList_allVals _ _ _ _ hvs]
  | s_rawArrayOf_init_step hs ih | s_rawArrayOf_init_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rawArrayOf_cnt_step hvi hs ih | s_rawArrayOf_cnt_err hvi hs ih =>
    simp [dynStepFn, hvi, dynStep_not_val hs, ih]
  | s_rawArrayOf_ok hvv hev | s_rawArrayOf_err hvv hev => simp [dynStepFn, isDynVal, hvv, hev]
  | s_rawArrayGet_arr_step hs ih | s_rawArrayGet_arr_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rawArrayGet_idx_step hva hs ih | s_rawArrayGet_idx_err hva hs ih =>
    simp [dynStepFn, hva, dynStep_not_val hs, ih]
  | s_rawArrayGet_ok hloc hev | s_rawArrayGet_err hloc hev => simp [dynStepFn, isDynVal, hloc, hev]
  | s_rawArraySet_arr_step hs ih | s_rawArraySet_arr_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rawArraySet_idx_step hva hs ih | s_rawArraySet_idx_err hva hs ih =>
    simp [dynStepFn, hva, dynStep_not_val hs, ih]
  | s_rawArraySet_val_step hva hvi hs ih | s_rawArraySet_val_err hva hvi hs ih =>
    simp [dynStepFn, hva, hvi, dynStep_not_val hs, ih]
  | s_rawArraySet_ok hloc hvv hev | s_rawArraySet_err hloc hvv hev =>
    simp [dynStepFn, isDynVal, hloc, hvv, hev]
  | s_rawArrayLen_step hs ih | s_rawArrayLen_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_rawArrayLen_ok hloc => simp [dynStepFn, isDynVal, hloc]
  | s_adtCtor_arg_step hvs hs ih =>
    simp [dynStepFn, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_adtCtor_arg_err hvs hs ih =>
    simp [dynStepFn, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_adtCtor_alloc hvs => simp [dynStepFn, dynStepArgList_allVals _ _ _ _ hvs]
  | s_cases_step hs ih | s_cases_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_cases_match hvs hbr => simp [dynStepFn, isDynVal, forall_to_isDynValList hvs, hbr]
  | s_cases_else hvs hbr => simp [dynStepFn, isDynVal, forall_to_isDynValList hvs, hbr]
  | s_isAdt_step hs ih | s_isAdt_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_isAdt_val hv => simp [dynStepFn, hv]
  | s_isVariant_step hs ih | s_isVariant_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_isVariant_val hv => simp [dynStepFn, hv]
  | s_asTag_step hs ih | s_asTag_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_asTag_hit hv hex | s_asTag_miss hv hex => simp [dynStepFn, hv, hex]
  | s_app_fn_step hs ih | s_app_fn_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_app_arg_step hvf hvs hs ih =>
    simp [dynStepFn, hvf, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_app_arg_err hvf hvs hs ih =>
    simp [dynStepFn, hvf, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_app_lam hvs hlen => simp [dynStepFn, isDynVal, dynStepArgList_allVals _ _ _ _ hvs, hlen]
  | s_app_recLam hvs hslen har hbody halen =>
    simp [dynStepFn, isDynVal, dynStepArgList_allVals _ _ _ _ hvs, hslen, har, hbody, halen]
  | s_prim_arg_step hvs hs ih =>
    simp [dynStepFn, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_prim_arg_err hvs hs ih =>
    simp [dynStepFn, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_prim_ok hvs hδ | s_prim_err hvs hδ =>
    simp [dynStepFn, dynStepArgList_allVals _ _ _ _ hvs, hδ]
  | s_eqStep_arg_step hvs hs ih =>
    simp [dynStepFn, dynStepArgList_step _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_eqStep_arg_err hvs hs ih =>
    simp [dynStepFn, dynStepArgList_err _ _ _ _ _ _ _ (dynStep_not_val hs) ih hvs]
  | s_eqStep_ok hvs hev | s_eqStep_err hvs hev =>
    simp [dynStepFn, dynStepArgList_allVals _ _ _ _ hvs, hev]
  | s_let_step hs ih | s_let_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_let_val hv => simp [dynStepFn, hv]
  | s_if_step hs ih | s_if_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_if_true | s_if_false => simp [dynStepFn, isDynVal]
  | s_seq_step hs ih | s_seq_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_seq_val hv => simp [dynStepFn, hv]
  | s_tryCatch_val hv => simp [dynStepFn, hv]
  | s_tryCatch_step hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_tryCatch_host hunc hs ih => simp [dynStepFn, dynStep_not_val hs, ih, hunc]
  | s_tryCatch_catch hunc hs ih => simp [dynStepFn, dynStep_not_val hs, ih, hunc] <;> rfl
  | s_raise_step hs ih | s_raise_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_raise_val hv => simp [dynStepFn, hv]
  | s_refineCast_step hs ih | s_refineCast_err hs ih => simp [dynStepFn, dynStep_not_val hs, ih]
  | s_refineCast_val hv => simp [dynStepFn, hv]
  | s_refineCheck_step hv hs ih | s_refineCheck_err hv hs ih => simp [dynStepFn, hv, dynStep_not_val hs, ih]
  | s_refineCheck_true hv | s_refineCheck_false hv => simp [dynStepFn, hv, isDynVal]

theorem dynStepFn_iff {Δ : Adts} {D : DynDefs} {σ σ' : DynStore} {alloc alloc' : Nat}
    {e : DynExpr} {out : DynStepOutcome} :
    dynStepFn Δ D σ alloc e = some (σ', alloc', out) ↔ DynStep Δ D σ alloc e σ' alloc' out :=
  ⟨dynStepFn_sound, dynStepFn_complete⟩

theorem DynStep.det {Δ : Adts} {D : DynDefs} {σ σ₁ σ₂ : DynStore} {alloc a₁ a₂ : Nat}
    {e : DynExpr} {out₁ out₂ : DynStepOutcome}
    (h1 : DynStep Δ D σ alloc e σ₁ a₁ out₁)
    (h2 : DynStep Δ D σ alloc e σ₂ a₂ out₂) :
    σ₁ = σ₂ ∧ a₁ = a₂ ∧ out₁ = out₂ := by
  have e1 := dynStepFn_complete h1
  have e2 := dynStepFn_complete h2
  rw [e1] at e2
  injection e2 with hpair
  injection hpair with hσ hrest
  injection hrest with ha hout
  exact ⟨hσ, ha, hout⟩


inductive DynEvalResult where
  | val       : DynStore → DynExpr → DynEvalResult
  | dynErr    : DynErr → DynEvalResult
  | outOfFuel : DynEvalResult
  | stuck     : DynEvalResult
  deriving Repr, BEq, Inhabited

def evalDynSteps : Nat → Adts → DynDefs → DynStore → Nat → DynExpr → DynEvalResult
  | 0, _, _, σ, _, e =>
    if isDynVal e then .val σ e else .outOfFuel
  | fuel + 1, Δ, D, σ, alloc, e =>
    if isDynVal e then .val σ e
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => evalDynSteps fuel Δ D σ' alloc' e'
      | some (_, _, .err err _) => .dynErr err
      | none => .stuck

def evalDynStepsRem : Nat → Adts → DynDefs → DynStore → Nat → DynExpr → DynEvalResult × Nat × Nat
  | 0, _, _, σ, alloc, e =>
    if isDynVal e then (.val σ e, 0, alloc) else (.outOfFuel, 0, alloc)
  | fuel + 1, Δ, D, σ, alloc, e =>
    if isDynVal e then (.val σ e, fuel + 1, alloc)
    else
      match dynStepFn Δ D σ alloc e with
      | some (σ', alloc', .step e') => evalDynStepsRem fuel Δ D σ' alloc' e'
      | some (_, alloc', .err err _) => (.dynErr err, fuel, alloc')
      | none => (.stuck, fuel, alloc)

theorem evalDynStepsRem_fst (fuel : Nat) (Δ : Adts) (D : DynDefs) (σ : DynStore) (alloc : Nat) (e : DynExpr) :
    (evalDynStepsRem fuel Δ D σ alloc e).1 = evalDynSteps fuel Δ D σ alloc e := by
  induction fuel generalizing σ alloc e with
  | zero =>
    unfold evalDynStepsRem evalDynSteps
    cases isDynVal e <;> rfl
  | succ f ih =>
    unfold evalDynStepsRem evalDynSteps
    cases hval : isDynVal e with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h : dynStepFn Δ D σ alloc e with
      | none => rfl
      | some tr =>
        rcases tr with ⟨σ', alloc', out⟩
        cases out with
        | step e' => exact ih σ' alloc' e'
        | err _ _ => rfl

def evalDynTopDecls : Nat → Adts → DynDefs → DynStore → Nat → List DynTopDecl →
    Except DynEvalResult (DynDefs × DynStore × Nat × Nat)
  | fuel, _, D_rt, σ, alloc, [] => .ok (D_rt, σ, fuel, alloc)
  | fuel, Δ, D_rt, σ, alloc, .funGroup fg :: rest =>
    evalDynTopDecls fuel Δ (D_rt ++ fg) σ alloc rest
  | fuel, Δ, D_rt, σ, alloc, .valDecl init :: rest =>
    match evalDynStepsRem fuel Δ D_rt σ alloc init with
    | (.val σ' v, remFuel, alloc') =>
      evalDynTopDecls remFuel Δ (D_rt ++ [v]) σ' alloc' rest
    | (other, _, _) => .error other

def evalDynProgram (fuel : Nat) (prog : Program) : DynEvalResult :=
  evalDynSteps fuel prog.adts (eraseDefs prog.defs) [] 1 (eraseExpr prog.main)

def evalDynDAG (fuel : Nat) (mods : List ModuleUnit) (leaf : ModuleUnit) : DynEvalResult :=
  let allMods := mods ++ [leaf]
  let Δ_all := allMods.foldl (fun acc m => acc ++ m.adts) []
  let allDecls := allMods.foldl (fun acc m => acc ++ eraseTopDecls m.decls) []
  match evalDynTopDecls fuel Δ_all [] [] 1 allDecls with
  | .error r => r
  | .ok (D_rt, σ', remFuel, alloc') =>
    match leaf.main with
    | some (mainE, _) => evalDynSteps remFuel Δ_all D_rt σ' alloc' (eraseExpr mainE)
    | none => .val σ' (.lit .nothing)

end StaticPyret
