import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax

namespace StaticPyret

inductive DynExpr where
  | bvar              : Nat → DynExpr
  | gvar              : Nat → DynExpr
  | lit               : Lit → DynExpr
  | lam               : Nat → DynExpr → DynExpr
  | recLam            : List Nat → List DynExpr → Nat → DynExpr
  | letrec            : List Nat → List DynExpr → DynExpr → DynExpr
  | methVal           : DynExpr → DynExpr
  | tuple             : Option Nat → List DynExpr → DynExpr
  | tupleGet          : DynExpr → Nat → DynExpr
  | record            : Option Nat → List (PString × DynExpr) → DynExpr
  | recExtend         : DynExpr → List (PString × DynExpr) → DynExpr
  | getField          : DynExpr → PString → DynExpr
  | getFieldDirect    : DynExpr → PString → DynExpr
  | rowLit            : Option Nat → List (PString × DynExpr) → DynExpr
  | rowLit1           : DynExpr → DynExpr → DynExpr
  | rowGet            : DynExpr → DynExpr → DynExpr
  | rowHas            : DynExpr → DynExpr → DynExpr
  | rowColCount       : DynExpr → DynExpr
  | rowColNameN       : DynExpr → DynExpr → DynExpr
  | tableLit          : Option Nat → List PString → List (List DynExpr) → DynExpr
  | tableEmpty1       : DynExpr → DynExpr
  | tableEmptyFromRow : DynExpr → DynExpr
  | tableLen          : DynExpr → DynExpr
  | tableColCount     : DynExpr → DynExpr
  | tableColNameN     : DynExpr → DynExpr → DynExpr
  | tableRowN         : DynExpr → DynExpr → DynExpr
  | tableCell         : DynExpr → DynExpr → DynExpr → DynExpr
  | tableCellIndex    : DynExpr → DynExpr → DynExpr → DynExpr
  | tableRow          : DynExpr → List DynExpr → DynExpr
  | tableEmpty        : DynExpr → DynExpr
  | tableAddRow       : DynExpr → DynExpr → DynExpr
  | tableStack        : DynExpr → DynExpr → DynExpr
  | tableHConcat      : DynExpr → DynExpr → DynExpr
  | tableReplaceCol   : DynExpr → DynExpr → DynExpr → DynExpr
  | tableDrop         : DynExpr → DynExpr → DynExpr
  | tableRename       : DynExpr → DynExpr → DynExpr → DynExpr
  | tableSelect       : DynExpr → List DynExpr → DynExpr
  | refVal            : Nat → DynExpr
  | allocRef          : DynExpr → DynExpr
  | allocUninit       : DynExpr
  | deref             : DynExpr → DynExpr
  | setRef            : DynExpr → DynExpr → DynExpr
  | arrVal            : Nat → DynExpr
  | rawArrayLit       : List DynExpr → DynExpr
  | rawArrayOf        : DynExpr → DynExpr → DynExpr
  | rawArrayGet       : DynExpr → DynExpr → DynExpr
  | rawArraySet       : DynExpr → DynExpr → DynExpr → DynExpr
  | rawArrayLen       : DynExpr → DynExpr
  | adtCtor           : Nat → Nat → Option Nat → List DynExpr → DynExpr
  | cases_            : Nat → DynExpr → List (Nat × DynExpr) → Option DynExpr → DynExpr
  | isAdt             : Nat → DynExpr → DynExpr
  | isVariant         : Nat → Nat → DynExpr → DynExpr
  | asTag             : GroundTag → DynExpr → DynExpr → DynExpr
  | app               : DynExpr → List DynExpr → DynExpr
  | primApp           : Prim → List DynExpr → DynExpr
  | eqStep            : Nat → Nat → Nat → List DynExpr → DynExpr
  | let_              : DynExpr → DynExpr → DynExpr
  | if_               : DynExpr → DynExpr → DynExpr → DynExpr
  | seq               : DynExpr → DynExpr → DynExpr
  | tryCatch          : DynExpr → DynExpr → DynExpr
  | raise             : DynExpr → DynExpr
  | refineCast        : PString → DynExpr → DynExpr → DynExpr
  | refineCheck       : PString → DynExpr → DynExpr → DynExpr
  deriving Repr, BEq, Inhabited

mutual
def isDynVal : DynExpr → Bool
  | .lit _                   => true
  | .lam _ _                 => true
  | .recLam _ _ _            => true
  | .methVal _               => true
  | .tuple (some _) es       => isDynValList es
  | .record (some _) fs      => isDynValFields fs
  | .rowLit (some _) fs      => isDynValFields fs
  | .tableLit (some _) _ rs  => isDynValRows rs
  | .refVal _                => true
  | .arrVal _                => true
  | .adtCtor _ _ (some _) es => isDynValList es
  | _                        => false

def isDynValList : List DynExpr → Bool
  | [] => true
  | e :: es => isDynVal e && isDynValList es

def isDynValFields : List (PString × DynExpr) → Bool
  | [] => true
  | (_, e) :: fs => isDynVal e && isDynValFields fs

def isDynValRows : List (List DynExpr) → Bool
  | [] => true
  | r :: rs => isDynValList r && isDynValRows rs
end

def lookupDynFieldExpr : List (PString × DynExpr) → PString → Option DynExpr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupDynFieldExpr rest k

def isDynFuncVal : DynExpr → Bool
  | .lam _ _ => true
  | .recLam _ _ _ => true
  | _ => false

def isDynMethVal : DynExpr → Bool
  | .methVal _ => true
  | _ => false

abbrev DynDefs := List DynExpr

inductive DynStoreCell where
  | refCell : Option DynExpr → DynStoreCell
  | arrCell : List DynExpr → DynStoreCell
  deriving Repr, BEq, Inhabited

abbrev DynStore := List DynStoreCell

inductive DynTopDecl where
  | funGroup (defs : List DynExpr)
  | valDecl  (init : DynExpr)
  deriving Repr, BEq, Inhabited

def recSigArities : List RecSig → List Nat
  | [] => []
  | (_, ps, _) :: rest => ps.length :: recSigArities rest

@[simp] theorem recSigArities_length (sig : List RecSig) :
    (recSigArities sig).length = sig.length := by
  induction sig with
  | nil => rfl
  | cons s rest ih => simp [recSigArities, ih]

mutual
def eraseExpr : Expr → DynExpr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps.length (eraseExpr body)
  | .recLam sig bodies idx _ => .recLam (recSigArities sig) (eraseExprList bodies) idx
  | .letrec sig bodies body => .letrec (recSigArities sig) (eraseExprList bodies) (eraseExpr body)
  | .methVal _ fnBody => .methVal (eraseExpr fnBody)
  | .tyLam body => eraseExpr body
  | .tyApp e _ => eraseExpr e
  | .keyLam _ body => eraseExpr body
  | .keyApp e _ => eraseExpr e
  | .rowLam _ body => eraseExpr body
  | .rowApp e _ => eraseExpr e
  | .fold _ e => eraseExpr e
  | .unfold e => eraseExpr e
  | .tuple alloc es => .tuple alloc (eraseExprList es)
  | .tupleGet e idx => .tupleGet (eraseExpr e) idx
  | .record alloc fs => .record alloc (eraseExprFields fs)
  | .recExtend base updates => .recExtend (eraseExpr base) (eraseExprFields updates)
  | .instFields e _ => eraseExpr e
  | .getField e k => .getField (eraseExpr e) k
  | .getFieldDirect e k => .getFieldDirect (eraseExpr e) k
  | .rowLit alloc fs => .rowLit alloc (eraseExprFields fs)
  | .rowLit1 col val => .rowLit1 (eraseExpr col) (eraseExpr val)
  | .rowGet row col => .rowGet (eraseExpr row) (eraseExpr col)
  | .rowHas row col => .rowHas (eraseExpr row) (eraseExpr col)
  | .rowColCount row => .rowColCount (eraseExpr row)
  | .rowColNameN row idx => .rowColNameN (eraseExpr row) (eraseExpr idx)
  | .tableLit alloc cols _ rows => .tableLit alloc cols (eraseExprRows rows)
  | .tableEmpty1 col _ => .tableEmpty1 (eraseExpr col)
  | .tableEmptyFromRow row => .tableEmptyFromRow (eraseExpr row)
  | .tableLen tbl => .tableLen (eraseExpr tbl)
  | .tableColCount tbl => .tableColCount (eraseExpr tbl)
  | .tableColNameN tbl idx => .tableColNameN (eraseExpr tbl) (eraseExpr idx)
  | .tableRowN tbl idx => .tableRowN (eraseExpr tbl) (eraseExpr idx)
  | .tableCell tbl rowIdx col => .tableCell (eraseExpr tbl) (eraseExpr rowIdx) (eraseExpr col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (eraseExpr tbl) (eraseExpr rowIdx) (eraseExpr colIdx)
  | .tableRow tbl args => .tableRow (eraseExpr tbl) (eraseExprList args)
  | .tableEmpty tbl => .tableEmpty (eraseExpr tbl)
  | .tableAddRow tbl row => .tableAddRow (eraseExpr tbl) (eraseExpr row)
  | .tableStack t1 t2 => .tableStack (eraseExpr t1) (eraseExpr t2)
  | .tableHConcat t1 t2 => .tableHConcat (eraseExpr t1) (eraseExpr t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (eraseExpr tbl) (eraseExpr col) (eraseExpr valsTbl)
  | .tableDrop tbl col => .tableDrop (eraseExpr tbl) (eraseExpr col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (eraseExpr tbl) (eraseExpr oldCol) (eraseExpr newCol)
  | .tableSelect tbl colsExprs => .tableSelect (eraseExpr tbl) (eraseExprList colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef _ init => .allocRef (eraseExpr init)
  | .allocUninit _ => .allocUninit
  | .deref e => .deref (eraseExpr e)
  | .setRef r v => .setRef (eraseExpr r) (eraseExpr v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit _ elems => .rawArrayLit (eraseExprList elems)
  | .rawArrayOf _ init count => .rawArrayOf (eraseExpr init) (eraseExpr count)
  | .rawArrayGet arr idx => .rawArrayGet (eraseExpr arr) (eraseExpr idx)
  | .rawArraySet arr idx val => .rawArraySet (eraseExpr arr) (eraseExpr idx) (eraseExpr val)
  | .rawArrayLen arr => .rawArrayLen (eraseExpr arr)
  | .adtCtor adtId varIdx _ alloc args => .adtCtor adtId varIdx alloc (eraseExprList args)
  | .cases_ adtId _ _ scrut branches elseBr =>
    .cases_ adtId (eraseExpr scrut) (eraseExprBranches branches) (eraseExprOpt elseBr)
  | .isAdt adtId e => .isAdt adtId (eraseExpr e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (eraseExpr e)
  | .asTag tag s e => .asTag tag (eraseExpr s) (eraseExpr e)
  | .app fn args => .app (eraseExpr fn) (eraseExprList args)
  | .primApp p args => .primApp p (eraseExprList args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (eraseExprList args)
  | .let_ _ val body => .let_ (eraseExpr val) (eraseExpr body)
  | .if_ c t e => .if_ (eraseExpr c) (eraseExpr t) (eraseExpr e)
  | .seq e1 e2 => .seq (eraseExpr e1) (eraseExpr e2)
  | .sub e _ => eraseExpr e
  | .tryCatch b h => .tryCatch (eraseExpr b) (eraseExpr h)
  | .raise e => .raise (eraseExpr e)
  | .unverifiedCast _ lbl val cond => .refineCast lbl (eraseExpr val) (eraseExpr cond)
  | .verifiedCast _ _ val _ => eraseExpr val

def eraseExprList : List Expr → List DynExpr
  | [] => []
  | e :: es => eraseExpr e :: eraseExprList es

def eraseExprFields : List (PString × Expr) → List (PString × DynExpr)
  | [] => []
  | (k, e) :: fs => (k, eraseExpr e) :: eraseExprFields fs

def eraseExprRows : List (List Expr) → List (List DynExpr)
  | [] => []
  | r :: rs => eraseExprList r :: eraseExprRows rs

def eraseExprBranches : List (Nat × Expr) → List (Nat × DynExpr)
  | [] => []
  | (vi, b) :: bs => (vi, eraseExpr b) :: eraseExprBranches bs

def eraseExprOpt : Option Expr → Option DynExpr
  | none => none
  | some e => some (eraseExpr e)
end

@[simp] theorem eraseExprList_length (es : List Expr) :
    (eraseExprList es).length = es.length := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [eraseExprList, ih]

@[simp] theorem eraseExprFields_map_fst (fs : List (PString × Expr)) :
    (eraseExprFields fs).map Prod.fst = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p rest ih => simp [eraseExprFields, ih]

def eraseDefs (ds : Defs) : DynDefs :=
  ds.map (fun d => eraseExpr d.body)

def eraseTopDecl : TopDecl → DynTopDecl
  | .funGroup ds => .funGroup (eraseDefs ds)
  | .valDecl _ init => .valDecl (eraseExpr init)

def eraseTopDecls (decls : List TopDecl) : List DynTopDecl :=
  decls.map eraseTopDecl

theorem isPolySafe_erase_isDynVal :
    ∀ {e : Expr}, isPolySafe e = true → isDynVal (eraseExpr e) = true
  | .lit _, _ => rfl
  | .lam _ _, _ => rfl
  | .recLam _ _ _ _, _ => rfl
  | .methVal _ _, _ => rfl
  | .tyLam e, h => isPolySafe_erase_isDynVal (e := e) h
  | .keyLam _ e, h => isPolySafe_erase_isDynVal (e := e) h
  | .rowLam _ e, h => isPolySafe_erase_isDynVal (e := e) h
  | .fold _ e, h => isPolySafe_erase_isDynVal (e := e) h
  | .sub e _, h => isPolySafe_erase_isDynVal (e := e) h
  | .adtCtor _ _ _ (some _) [], _ => rfl
  | .adtCtor _ _ _ none _, h => by simp [isPolySafe] at h
  | .adtCtor _ _ _ (some _) (_ :: _), h => by simp [isPolySafe] at h
  | .bvar _, h | .gvar _, h | .letrec _ _ _, h | .tyApp _ _, h
  | .keyApp _ _, h | .rowApp _ _, h | .unfold _, h | .tuple _ _, h
  | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h | .instFields _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h | .rowLit1 _ _, h
  | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h
  | .tableLen _, h | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h
  | .tableCell _ _ _, h | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h
  | .tableAddRow _ _, h | .tableStack _ _, h | .tableHConcat _ _, h
  | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h | .allocUninit _, h
  | .deref _, h | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h
  | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h | .isVariant _ _ _, h
  | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h | .eqStep _ _ _ _, h
  | .let_ _ _ _, h | .if_ _ _ _, h | .seq _ _, h | .tryCatch _ _, h
  | .raise _, h | .unverifiedCast _ _ _ _, h | .verifiedCast _ _ _ _, h => by
    simp [isPolySafe] at h

theorem eraseExpr_isMethFnLam :
    ∀ {e : Expr}, isMethFnLam e = true → ∃ ar b, eraseExpr e = .lam ar b
  | .lam ps body, _ => ⟨ps.length, eraseExpr body, rfl⟩
  | .sub e _, h | .instFields e _, h | .tyApp e _, h | .keyApp e _, h | .rowApp e _, h
  | .fold _ e, h | .unfold e, h | .tyLam e, h | .keyLam _ e, h | .rowLam _ e, h =>
    eraseExpr_isMethFnLam (e := e) h
  | .bvar _, h | .gvar _, h | .lit _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tuple _ _, h | .tupleGet _ _, h | .record _ _, h | .recExtend _ _, h
  | .getField _ _, h | .getFieldDirect _ _, h | .rowLit _ _, h | .rowLit1 _ _, h
  | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h
  | .tableLen _, h | .tableColCount _, h | .tableColNameN _ _, h | .tableRowN _ _, h
  | .tableCell _ _ _, h | .tableCellIndex _ _ _, h | .tableRow _ _, h | .tableEmpty _, h
  | .tableAddRow _ _, h | .tableStack _ _, h | .tableHConcat _ _, h
  | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h
  | .tableSelect _ _, h | .refVal _, h | .allocRef _ _, h | .allocUninit _, h
  | .deref _, h | .setRef _ _, h | .arrVal _, h | .rawArrayLit _ _, h
  | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h | .rawArraySet _ _ _, h
  | .rawArrayLen _, h | .adtCtor _ _ _ _ _, h | .cases_ _ _ _ _ _ _, h | .isAdt _ _, h
  | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h
  | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h | .seq _ _, h | .tryCatch _ _, h
  | .raise _, h | .unverifiedCast _ _ _ _, h | .verifiedCast _ _ _ _, h => by
    simp [isMethFnLam] at h

end StaticPyret
