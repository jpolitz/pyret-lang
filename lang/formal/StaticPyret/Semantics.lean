import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Prim

namespace StaticPyret

def renamePolyBinders (ρK : Nat → Nat) : List PolyBinder → List PolyBinder
  | [] => []
  | .ty :: bs => .ty :: renamePolyBinders ρK bs
  | .key avoid :: bs => .key (renameColKeyList ρK avoid) :: renamePolyBinders (liftTyRen 1 ρK) bs
  | .row avoid :: bs => .row (renameColKeyList ρK avoid) :: renamePolyBinders ρK bs

def liftAllRenBinders (ρT ρK ρR : Nat → Nat) : List PolyBinder → (Nat → Nat) × (Nat → Nat) × (Nat → Nat)
  | [] => (ρT, ρK, ρR)
  | .ty :: bs => liftAllRenBinders (liftTyRen 1 ρT) ρK ρR bs
  | .key _ :: bs => liftAllRenBinders ρT (liftTyRen 1 ρK) ρR bs
  | .row _ :: bs => liftAllRenBinders ρT ρK (liftTyRen 1 ρR) bs

def renamePolyArgs (ρT ρK ρR : Nat → Nat) : List PolyArg → List PolyArg
  | [] => []
  | .ty t :: rest => .ty (renameAll ρT ρK ρR t) :: renamePolyArgs ρT ρK ρR rest
  | .key k :: rest => .key (renameColKey ρK k) :: renamePolyArgs ρT ρK ρR rest
  | .row s :: rest => .row (renameAllSchema ρT ρK ρR s) :: renamePolyArgs ρT ρK ρR rest

def renameFieldInsts (ρT ρK ρR : Nat → Nat) : List FieldPolyInst → List FieldPolyInst
  | [] => []
  | (k, pArgs, ps) :: rest =>
    (k, renamePolyArgs ρT ρK ρR pArgs, renameAllList ρT ρK ρR ps) :: renameFieldInsts ρT ρK ρR rest

def renameAllSig (ρT ρK ρR : Nat → Nat) : List RecSig → List RecSig
  | [] => []
  | (pbs, ps, rt) :: ss =>
    let (ρT', ρK', ρR') := liftAllRenBinders ρT ρK ρR pbs
    (renamePolyBinders ρK pbs, renameAllList ρT' ρK' ρR' ps, renameAll ρT' ρK' ρR' rt) ::
      renameAllSig ρT ρK ρR ss

mutual
def renameAllExpr (ρT ρK ρR : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (renameAllList ρT ρK ρR ps) (renameAllExpr ρT ρK ρR body)
  | .recLam sig bodies idx pArgs =>
    .recLam (renameAllSig ρT ρK ρR sig) (renameAllBodies sig ρT ρK ρR bodies) idx
      (renamePolyArgs ρT ρK ρR pArgs)
  | .letrec sig bodies body =>
    .letrec (renameAllSig ρT ρK ρR sig) (renameAllBodies sig ρT ρK ρR bodies)
      (renameAllExpr ρT ρK ρR body)
  | .methVal selfTy fnBody =>
    .methVal (renameAll ρT ρK ρR selfTy) (renameAllExpr ρT ρK ρR fnBody)
  | .tyLam body => .tyLam (renameAllExpr (liftTyRen 1 ρT) ρK ρR body)
  | .tyApp e argTy => .tyApp (renameAllExpr ρT ρK ρR e) (renameAll ρT ρK ρR argTy)
  | .keyLam avoid body =>
    .keyLam (renameColKeyList ρK avoid) (renameAllExpr ρT (liftTyRen 1 ρK) ρR body)
  | .keyApp e k => .keyApp (renameAllExpr ρT ρK ρR e) (renameColKey ρK k)
  | .rowLam avoid body =>
    .rowLam (renameColKeyList ρK avoid) (renameAllExpr ρT ρK (liftTyRen 1 ρR) body)
  | .rowApp e sch => .rowApp (renameAllExpr ρT ρK ρR e) (renameAllSchema ρT ρK ρR sch)
  | .fold muTy e => .fold (renameAll ρT ρK ρR muTy) (renameAllExpr ρT ρK ρR e)
  | .unfold e => .unfold (renameAllExpr ρT ρK ρR e)
  | .tuple alloc es => .tuple alloc (renameAllExprList ρT ρK ρR es)
  | .tupleGet e idx => .tupleGet (renameAllExpr ρT ρK ρR e) idx
  | .record alloc fs => .record alloc (renameAllExprFields ρT ρK ρR fs)
  | .recExtend base updates =>
    .recExtend (renameAllExpr ρT ρK ρR base) (renameAllExprFields ρT ρK ρR updates)
  | .instFields e insts =>
    .instFields (renameAllExpr ρT ρK ρR e) (renameFieldInsts ρT ρK ρR insts)
  | .getField e k => .getField (renameAllExpr ρT ρK ρR e) k
  | .getFieldDirect e k => .getFieldDirect (renameAllExpr ρT ρK ρR e) k
  | .rowLit alloc fs => .rowLit alloc (renameAllExprFields ρT ρK ρR fs)
  | .rowLit1 col val =>
    .rowLit1 (renameAllExpr ρT ρK ρR col) (renameAllExpr ρT ρK ρR val)
  | .rowGet row col =>
    .rowGet (renameAllExpr ρT ρK ρR row) (renameAllExpr ρT ρK ρR col)
  | .rowHas row col =>
    .rowHas (renameAllExpr ρT ρK ρR row) (renameAllExpr ρT ρK ρR col)
  | .rowColCount row => .rowColCount (renameAllExpr ρT ρK ρR row)
  | .rowColNameN row idx =>
    .rowColNameN (renameAllExpr ρT ρK ρR row) (renameAllExpr ρT ρK ρR idx)
  | .tableLit alloc cols hintTys rows =>
    .tableLit alloc cols (renameAllList ρT ρK ρR hintTys) (renameAllExprRows ρT ρK ρR rows)
  | .tableEmpty1 col valTy =>
    .tableEmpty1 (renameAllExpr ρT ρK ρR col) (renameAll ρT ρK ρR valTy)
  | .tableEmptyFromRow row => .tableEmptyFromRow (renameAllExpr ρT ρK ρR row)
  | .tableLen tbl => .tableLen (renameAllExpr ρT ρK ρR tbl)
  | .tableColCount tbl => .tableColCount (renameAllExpr ρT ρK ρR tbl)
  | .tableColNameN tbl idx =>
    .tableColNameN (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR idx)
  | .tableRowN tbl idx =>
    .tableRowN (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR rowIdx)
      (renameAllExpr ρT ρK ρR col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR rowIdx)
      (renameAllExpr ρT ρK ρR colIdx)
  | .tableRow tbl args =>
    .tableRow (renameAllExpr ρT ρK ρR tbl) (renameAllExprList ρT ρK ρR args)
  | .tableEmpty tbl => .tableEmpty (renameAllExpr ρT ρK ρR tbl)
  | .tableAddRow tbl row =>
    .tableAddRow (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR row)
  | .tableStack t1 t2 =>
    .tableStack (renameAllExpr ρT ρK ρR t1) (renameAllExpr ρT ρK ρR t2)
  | .tableHConcat t1 t2 =>
    .tableHConcat (renameAllExpr ρT ρK ρR t1) (renameAllExpr ρT ρK ρR t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR col)
      (renameAllExpr ρT ρK ρR valsTbl)
  | .tableDrop tbl col =>
    .tableDrop (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (renameAllExpr ρT ρK ρR tbl) (renameAllExpr ρT ρK ρR oldCol)
      (renameAllExpr ρT ρK ρR newCol)
  | .tableSelect tbl colsExprs =>
    .tableSelect (renameAllExpr ρT ρK ρR tbl) (renameAllExprList ρT ρK ρR colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef (renameAll ρT ρK ρR ty) (renameAllExpr ρT ρK ρR init)
  | .allocUninit ty => .allocUninit (renameAll ρT ρK ρR ty)
  | .deref e => .deref (renameAllExpr ρT ρK ρR e)
  | .setRef r v => .setRef (renameAllExpr ρT ρK ρR r) (renameAllExpr ρT ρK ρR v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems =>
    .rawArrayLit (renameAll ρT ρK ρR elemTy) (renameAllExprList ρT ρK ρR elems)
  | .rawArrayOf elemTy init count =>
    .rawArrayOf (renameAll ρT ρK ρR elemTy) (renameAllExpr ρT ρK ρR init) (renameAllExpr ρT ρK ρR count)
  | .rawArrayGet arr idx =>
    .rawArrayGet (renameAllExpr ρT ρK ρR arr) (renameAllExpr ρT ρK ρR idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (renameAllExpr ρT ρK ρR arr) (renameAllExpr ρT ρK ρR idx) (renameAllExpr ρT ρK ρR val)
  | .rawArrayLen arr => .rawArrayLen (renameAllExpr ρT ρK ρR arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (renameAllList ρT ρK ρR tyArgs) alloc (renameAllExprList ρT ρK ρR args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (renameAllList ρT ρK ρR tyArgs) (renameAll ρT ρK ρR retTy)
      (renameAllExpr ρT ρK ρR scrut) (renameAllExprBranches ρT ρK ρR branches)
      (renameAllExprOpt ρT ρK ρR elseBr)
  | .isAdt adtId e => .isAdt adtId (renameAllExpr ρT ρK ρR e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (renameAllExpr ρT ρK ρR e)
  | .asTag tag s e => .asTag tag (renameAllExpr ρT ρK ρR s) (renameAllExpr ρT ρK ρR e)
  | .app fn args => .app (renameAllExpr ρT ρK ρR fn) (renameAllExprList ρT ρK ρR args)
  | .primApp p args => .primApp p (renameAllExprList ρT ρK ρR args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (renameAllExprList ρT ρK ρR args)
  | .let_ ty val body =>
    .let_ (renameAll ρT ρK ρR ty) (renameAllExpr ρT ρK ρR val) (renameAllExpr ρT ρK ρR body)
  | .if_ c t e =>
    .if_ (renameAllExpr ρT ρK ρR c) (renameAllExpr ρT ρK ρR t) (renameAllExpr ρT ρK ρR e)
  | .seq e1 e2 => .seq (renameAllExpr ρT ρK ρR e1) (renameAllExpr ρT ρK ρR e2)
  | .sub e ty => .sub (renameAllExpr ρT ρK ρR e) (renameAll ρT ρK ρR ty)
  | .tryCatch b h => .tryCatch (renameAllExpr ρT ρK ρR b) (renameAllExpr ρT ρK ρR h)
  | .raise e => .raise (renameAllExpr ρT ρK ρR e)
  | .refineCast ty lbl val cond =>
    .refineCast (renameAll ρT ρK ρR ty) lbl (renameAllExpr ρT ρK ρR val) (renameAllExpr ρT ρK ρR cond)
  | .refineCheck ty lbl val cond =>
    .refineCheck (renameAll ρT ρK ρR ty) lbl (renameAllExpr ρT ρK ρR val) (renameAllExpr ρT ρK ρR cond)

def renameAllExprList (ρT ρK ρR : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => renameAllExpr ρT ρK ρR e :: renameAllExprList ρT ρK ρR es

def renameAllExprFields (ρT ρK ρR : Nat → Nat) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, renameAllExpr ρT ρK ρR e) :: renameAllExprFields ρT ρK ρR fs

def renameAllExprRows (ρT ρK ρR : Nat → Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => renameAllExprList ρT ρK ρR r :: renameAllExprRows ρT ρK ρR rs

def renameAllExprBranches (ρT ρK ρR : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs => (vIdx, renameAllExpr ρT ρK ρR b) :: renameAllExprBranches ρT ρK ρR bs

def renameAllExprOpt (ρT ρK ρR : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (renameAllExpr ρT ρK ρR e)

def renameAllBodies (sig : List RecSig) (ρT ρK ρR : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => renameAllExpr ρT ρK ρR b :: renameAllBodies [] ρT ρK ρR bs
    | (pbs, _, _) :: ss =>
      let (ρT', ρK', ρR') := liftAllRenBinders ρT ρK ρR pbs
      renameAllExpr ρT' ρK' ρR' b :: renameAllBodies ss ρT ρK ρR bs
end

def shiftAllExpr (dt dk dr : Nat) (e : Expr) : Expr :=
  renameAllExpr (fun i => i + dt) (fun i => i + dk) (fun i => i + dr) e

def substPolyBinders (σK : Nat → ColKey) : List PolyBinder → List PolyBinder
  | [] => []
  | .ty :: bs => .ty :: substPolyBinders σK bs
  | .key avoid :: bs => .key (substColKeyList σK avoid) :: substPolyBinders (liftKeySubstAll 1 σK) bs
  | .row avoid :: bs => .row (substColKeyList σK avoid) :: substPolyBinders σK bs

def liftAllSubstBinders (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List PolyBinder → (Nat → Ty) × (Nat → ColKey) × (Nat → Schema)
  | [] => (σT, σK, σR)
  | .ty :: bs => liftAllSubstBinders (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) bs
  | .key _ :: bs => liftAllSubstBinders (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) bs
  | .row _ :: bs => liftAllSubstBinders (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) bs

def substPolyArgs (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : List PolyArg → List PolyArg
  | [] => []
  | .ty t :: rest => .ty (substAll σT σK σR t) :: substPolyArgs σT σK σR rest
  | .key k :: rest => .key (substColKey σK k) :: substPolyArgs σT σK σR rest
  | .row s :: rest => .row (substAllSchema σT σK σR s) :: substPolyArgs σT σK σR rest

def substFieldInsts (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List FieldPolyInst → List FieldPolyInst
  | [] => []
  | (k, pArgs, ps) :: rest =>
    (k, substPolyArgs σT σK σR pArgs, substAllList σT σK σR ps) :: substFieldInsts σT σK σR rest

def substAllSig (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : List RecSig → List RecSig
  | [] => []
  | (pbs, ps, rt) :: ss =>
    let (σT', σK', σR') := liftAllSubstBinders σT σK σR pbs
    (substPolyBinders σK pbs, substAllList σT' σK' σR' ps, substAll σT' σK' σR' rt) ::
      substAllSig σT σK σR ss

mutual
def substAllExpr (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (substAllList σT σK σR ps) (substAllExpr σT σK σR body)
  | .recLam sig bodies idx pArgs =>
    .recLam (substAllSig σT σK σR sig) (substAllBodies sig σT σK σR bodies) idx
      (substPolyArgs σT σK σR pArgs)
  | .letrec sig bodies body =>
    .letrec (substAllSig σT σK σR sig) (substAllBodies sig σT σK σR bodies)
      (substAllExpr σT σK σR body)
  | .methVal selfTy fnBody =>
    .methVal (substAll σT σK σR selfTy) (substAllExpr σT σK σR fnBody)
  | .tyLam body =>
    .tyLam (substAllExpr (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) body)
  | .tyApp e argTy => .tyApp (substAllExpr σT σK σR e) (substAll σT σK σR argTy)
  | .keyLam avoid body =>
    .keyLam (substColKeyList σK avoid)
      (substAllExpr (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) body)
  | .keyApp e k => .keyApp (substAllExpr σT σK σR e) (substColKey σK k)
  | .rowLam avoid body =>
    .rowLam (substColKeyList σK avoid)
      (substAllExpr (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) body)
  | .rowApp e sch => .rowApp (substAllExpr σT σK σR e) (substAllSchema σT σK σR sch)
  | .fold muTy e => .fold (substAll σT σK σR muTy) (substAllExpr σT σK σR e)
  | .unfold e => .unfold (substAllExpr σT σK σR e)
  | .tuple alloc es => .tuple alloc (substAllExprList σT σK σR es)
  | .tupleGet e idx => .tupleGet (substAllExpr σT σK σR e) idx
  | .record alloc fs => .record alloc (substAllExprFields σT σK σR fs)
  | .recExtend base updates =>
    .recExtend (substAllExpr σT σK σR base) (substAllExprFields σT σK σR updates)
  | .instFields e insts =>
    .instFields (substAllExpr σT σK σR e) (substFieldInsts σT σK σR insts)
  | .getField e k => .getField (substAllExpr σT σK σR e) k
  | .getFieldDirect e k => .getFieldDirect (substAllExpr σT σK σR e) k
  | .rowLit alloc fs => .rowLit alloc (substAllExprFields σT σK σR fs)
  | .rowLit1 col val =>
    .rowLit1 (substAllExpr σT σK σR col) (substAllExpr σT σK σR val)
  | .rowGet row col =>
    .rowGet (substAllExpr σT σK σR row) (substAllExpr σT σK σR col)
  | .rowHas row col =>
    .rowHas (substAllExpr σT σK σR row) (substAllExpr σT σK σR col)
  | .rowColCount row => .rowColCount (substAllExpr σT σK σR row)
  | .rowColNameN row idx =>
    .rowColNameN (substAllExpr σT σK σR row) (substAllExpr σT σK σR idx)
  | .tableLit alloc cols hintTys rows =>
    .tableLit alloc cols (substAllList σT σK σR hintTys) (substAllExprRows σT σK σR rows)
  | .tableEmpty1 col valTy =>
    .tableEmpty1 (substAllExpr σT σK σR col) (substAll σT σK σR valTy)
  | .tableEmptyFromRow row => .tableEmptyFromRow (substAllExpr σT σK σR row)
  | .tableLen tbl => .tableLen (substAllExpr σT σK σR tbl)
  | .tableColCount tbl => .tableColCount (substAllExpr σT σK σR tbl)
  | .tableColNameN tbl idx =>
    .tableColNameN (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR idx)
  | .tableRowN tbl idx =>
    .tableRowN (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR rowIdx)
      (substAllExpr σT σK σR col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR rowIdx)
      (substAllExpr σT σK σR colIdx)
  | .tableRow tbl args =>
    .tableRow (substAllExpr σT σK σR tbl) (substAllExprList σT σK σR args)
  | .tableEmpty tbl => .tableEmpty (substAllExpr σT σK σR tbl)
  | .tableAddRow tbl row =>
    .tableAddRow (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR row)
  | .tableStack t1 t2 =>
    .tableStack (substAllExpr σT σK σR t1) (substAllExpr σT σK σR t2)
  | .tableHConcat t1 t2 =>
    .tableHConcat (substAllExpr σT σK σR t1) (substAllExpr σT σK σR t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR col)
      (substAllExpr σT σK σR valsTbl)
  | .tableDrop tbl col =>
    .tableDrop (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (substAllExpr σT σK σR tbl) (substAllExpr σT σK σR oldCol)
      (substAllExpr σT σK σR newCol)
  | .tableSelect tbl colsExprs =>
    .tableSelect (substAllExpr σT σK σR tbl) (substAllExprList σT σK σR colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef (substAll σT σK σR ty) (substAllExpr σT σK σR init)
  | .allocUninit ty => .allocUninit (substAll σT σK σR ty)
  | .deref e => .deref (substAllExpr σT σK σR e)
  | .setRef r v => .setRef (substAllExpr σT σK σR r) (substAllExpr σT σK σR v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems =>
    .rawArrayLit (substAll σT σK σR elemTy) (substAllExprList σT σK σR elems)
  | .rawArrayOf elemTy init count =>
    .rawArrayOf (substAll σT σK σR elemTy) (substAllExpr σT σK σR init) (substAllExpr σT σK σR count)
  | .rawArrayGet arr idx =>
    .rawArrayGet (substAllExpr σT σK σR arr) (substAllExpr σT σK σR idx)
  | .rawArraySet arr idx val =>
    .rawArraySet (substAllExpr σT σK σR arr) (substAllExpr σT σK σR idx) (substAllExpr σT σK σR val)
  | .rawArrayLen arr => .rawArrayLen (substAllExpr σT σK σR arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (substAllList σT σK σR tyArgs) alloc (substAllExprList σT σK σR args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (substAllList σT σK σR tyArgs) (substAll σT σK σR retTy)
      (substAllExpr σT σK σR scrut) (substAllExprBranches σT σK σR branches)
      (substAllExprOpt σT σK σR elseBr)
  | .isAdt adtId e => .isAdt adtId (substAllExpr σT σK σR e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (substAllExpr σT σK σR e)
  | .asTag tag s e => .asTag tag (substAllExpr σT σK σR s) (substAllExpr σT σK σR e)
  | .app fn args => .app (substAllExpr σT σK σR fn) (substAllExprList σT σK σR args)
  | .primApp p args => .primApp p (substAllExprList σT σK σR args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (substAllExprList σT σK σR args)
  | .let_ ty val body =>
    .let_ (substAll σT σK σR ty) (substAllExpr σT σK σR val) (substAllExpr σT σK σR body)
  | .if_ c t e =>
    .if_ (substAllExpr σT σK σR c) (substAllExpr σT σK σR t) (substAllExpr σT σK σR e)
  | .seq e1 e2 => .seq (substAllExpr σT σK σR e1) (substAllExpr σT σK σR e2)
  | .sub e ty => .sub (substAllExpr σT σK σR e) (substAll σT σK σR ty)
  | .tryCatch b h => .tryCatch (substAllExpr σT σK σR b) (substAllExpr σT σK σR h)
  | .raise e => .raise (substAllExpr σT σK σR e)
  | .refineCast ty lbl val cond =>
    .refineCast (substAll σT σK σR ty) lbl (substAllExpr σT σK σR val) (substAllExpr σT σK σR cond)
  | .refineCheck ty lbl val cond =>
    .refineCheck (substAll σT σK σR ty) lbl (substAllExpr σT σK σR val) (substAllExpr σT σK σR cond)

def substAllExprList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : List Expr → List Expr
  | [] => []
  | e :: es => substAllExpr σT σK σR e :: substAllExprList σT σK σR es

def substAllExprFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, substAllExpr σT σK σR e) :: substAllExprFields σT σK σR fs

def substAllExprRows (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => substAllExprList σT σK σR r :: substAllExprRows σT σK σR rs

def substAllExprBranches (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs => (vIdx, substAllExpr σT σK σR b) :: substAllExprBranches σT σK σR bs

def substAllExprOpt (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : Option Expr → Option Expr
  | none => none
  | some e => some (substAllExpr σT σK σR e)

def substAllBodies (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => substAllExpr σT σK σR b :: substAllBodies [] σT σK σR bs
    | (pbs, _, _) :: ss =>
      let (σT', σK', σR') := liftAllSubstBinders σT σK σR pbs
      substAllExpr σT' σK' σR' b :: substAllBodies ss σT σK σR bs
end

def substTyEnv0 (u : Ty) : Nat → Ty :=
  fun i => match [u][i]? with | some v => v | none => .tvar (i - [u].length)

def substTyExpr0 (u : Ty) (e : Expr) : Expr :=
  substAllExpr (substTyEnv0 u) ColKey.kvar idRowSubst e

def substKeyExpr0 (k : ColKey) (e : Expr) : Expr :=
  substAllExpr Ty.tvar (substKeyEnv0 k) idRowSubst e

def substRowExpr0 (s : Schema) (e : Expr) : Expr :=
  substAllExpr Ty.tvar ColKey.kvar (substRowEnv0 s) e

def applyPolyArgsExpr : List PolyBinder → List PolyArg → Expr → Expr
  | .ty :: bs, .ty a0 :: args, e =>
    let (σT', σK', σR') := liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs
    applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args (substAllExpr σT' σK' σR' e)
  | .key _ :: bs, .key k0 :: args, e =>
    let (σT', σK', σR') := liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs
    applyPolyArgsExpr (substPolyBinders (substKeyEnv0 k0) bs) args (substAllExpr σT' σK' σR' e)
  | .row _ :: bs, .row s0 :: args, e =>
    let (σT', σK', σR') := liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs
    applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args (substAllExpr σT' σK' σR' e)
  | _, _, e => e
termination_by _ args _ => args.length

def branchArity (Δ : Adts) (adtId varIdx : Nat) : Nat :=
  match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
  | some vd => vd.fields.length
  | none => 0

def liftRen (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else k + ρ (i - k)

mutual
def rename (Δ : Adts) (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (rename Δ (liftRen ps.length ρ) body)
  | .recLam sig bodies idx pArgs =>
    .recLam sig (renameBodies Δ sig sig.length ρ bodies) idx pArgs
  | .letrec sig bodies body =>
    .letrec sig (renameBodies Δ sig sig.length ρ bodies) (rename Δ (liftRen sig.length ρ) body)
  | .methVal selfTy fnBody =>
    .methVal selfTy (rename Δ (liftRen 1 ρ) fnBody)
  | .tyLam body => .tyLam (rename Δ ρ body)
  | .tyApp e argTy => .tyApp (rename Δ ρ e) argTy
  | .keyLam avoid body => .keyLam avoid (rename Δ ρ body)
  | .keyApp e k => .keyApp (rename Δ ρ e) k
  | .rowLam avoid body => .rowLam avoid (rename Δ ρ body)
  | .rowApp e sch => .rowApp (rename Δ ρ e) sch
  | .fold muTy e => .fold muTy (rename Δ ρ e)
  | .unfold e => .unfold (rename Δ ρ e)
  | .tuple alloc es => .tuple alloc (renameExprs Δ ρ es)
  | .tupleGet e idx => .tupleGet (rename Δ ρ e) idx
  | .record alloc fs => .record alloc (renameFields Δ ρ fs)
  | .recExtend base updates => .recExtend (rename Δ ρ base) (renameFields Δ ρ updates)
  | .instFields e insts => .instFields (rename Δ ρ e) insts
  | .getField e k => .getField (rename Δ ρ e) k
  | .getFieldDirect e k => .getFieldDirect (rename Δ ρ e) k
  | .rowLit alloc fs => .rowLit alloc (renameFields Δ ρ fs)
  | .rowLit1 col val => .rowLit1 (rename Δ ρ col) (rename Δ ρ val)
  | .rowGet row col => .rowGet (rename Δ ρ row) (rename Δ ρ col)
  | .rowHas row col => .rowHas (rename Δ ρ row) (rename Δ ρ col)
  | .rowColCount row => .rowColCount (rename Δ ρ row)
  | .rowColNameN row idx => .rowColNameN (rename Δ ρ row) (rename Δ ρ idx)
  | .tableLit alloc cols hintTys rows => .tableLit alloc cols hintTys (renameRows Δ ρ rows)
  | .tableEmpty1 col valTy => .tableEmpty1 (rename Δ ρ col) valTy
  | .tableEmptyFromRow row => .tableEmptyFromRow (rename Δ ρ row)
  | .tableLen tbl => .tableLen (rename Δ ρ tbl)
  | .tableColCount tbl => .tableColCount (rename Δ ρ tbl)
  | .tableColNameN tbl idx => .tableColNameN (rename Δ ρ tbl) (rename Δ ρ idx)
  | .tableRowN tbl idx => .tableRowN (rename Δ ρ tbl) (rename Δ ρ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (rename Δ ρ tbl) (rename Δ ρ rowIdx) (rename Δ ρ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (rename Δ ρ tbl) (rename Δ ρ rowIdx) (rename Δ ρ colIdx)
  | .tableRow tbl args => .tableRow (rename Δ ρ tbl) (renameExprs Δ ρ args)
  | .tableEmpty tbl => .tableEmpty (rename Δ ρ tbl)
  | .tableAddRow tbl row => .tableAddRow (rename Δ ρ tbl) (rename Δ ρ row)
  | .tableStack t1 t2 => .tableStack (rename Δ ρ t1) (rename Δ ρ t2)
  | .tableHConcat t1 t2 => .tableHConcat (rename Δ ρ t1) (rename Δ ρ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (rename Δ ρ tbl) (rename Δ ρ col) (rename Δ ρ valsTbl)
  | .tableDrop tbl col => .tableDrop (rename Δ ρ tbl) (rename Δ ρ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (rename Δ ρ tbl) (rename Δ ρ oldCol) (rename Δ ρ newCol)
  | .tableSelect tbl colsExprs => .tableSelect (rename Δ ρ tbl) (renameExprs Δ ρ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef ty (rename Δ ρ init)
  | .allocUninit ty => .allocUninit ty
  | .deref e => .deref (rename Δ ρ e)
  | .setRef r v => .setRef (rename Δ ρ r) (rename Δ ρ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems => .rawArrayLit elemTy (renameExprs Δ ρ elems)
  | .rawArrayOf elemTy init count => .rawArrayOf elemTy (rename Δ ρ init) (rename Δ ρ count)
  | .rawArrayGet arr idx => .rawArrayGet (rename Δ ρ arr) (rename Δ ρ idx)
  | .rawArraySet arr idx val => .rawArraySet (rename Δ ρ arr) (rename Δ ρ idx) (rename Δ ρ val)
  | .rawArrayLen arr => .rawArrayLen (rename Δ ρ arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (renameExprs Δ ρ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (rename Δ ρ scrut)
      (renameBranches Δ adtId ρ branches) (renameOpt Δ ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (rename Δ ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (rename Δ ρ e)
  | .asTag tag s e => .asTag tag (rename Δ ρ s) (rename Δ ρ e)
  | .app fn args => .app (rename Δ ρ fn) (renameExprs Δ ρ args)
  | .primApp p args => .primApp p (renameExprs Δ ρ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (renameExprs Δ ρ args)
  | .let_ ty val body => .let_ ty (rename Δ ρ val) (rename Δ (liftRen 1 ρ) body)
  | .if_ c t e => .if_ (rename Δ ρ c) (rename Δ ρ t) (rename Δ ρ e)
  | .seq e1 e2 => .seq (rename Δ ρ e1) (rename Δ ρ e2)
  | .sub e ty => .sub (rename Δ ρ e) ty
  | .tryCatch b h => .tryCatch (rename Δ ρ b) (rename Δ ρ h)
  | .raise e => .raise (rename Δ ρ e)
  | .refineCast ty lbl val cond => .refineCast ty lbl (rename Δ ρ val) (rename Δ (liftRen 1 ρ) cond)
  | .refineCheck ty lbl val cond => .refineCheck ty lbl (rename Δ ρ val) (rename Δ ρ cond)

def renameExprs (Δ : Adts) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => rename Δ ρ e :: renameExprs Δ ρ es

def renameFields (Δ : Adts) (ρ : Nat → Nat) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, rename Δ ρ e) :: renameFields Δ ρ fs

def renameRows (Δ : Adts) (ρ : Nat → Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => renameExprs Δ ρ r :: renameRows Δ ρ rs

def renameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, rename Δ (liftRen (branchArity Δ adtId vIdx) ρ) b) :: renameBranches Δ adtId ρ bs

def renameOpt (Δ : Adts) (ρ : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (rename Δ ρ e)

def renameBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => rename Δ (liftRen nRec ρ) b :: renameBodies Δ [] nRec ρ bs
    | (_, ps, _) :: ss => rename Δ (liftRen (ps.length + nRec) ρ) b :: renameBodies Δ ss nRec ρ bs
end

def liftN (Δ : Adts) (k : Nat) (σ : Nat → Expr) (i : Nat) : Expr :=
  if i < k then .bvar i else rename Δ (fun j => j + k) (σ (i - k))

def shiftAllSubstEnv (dt dk dr : Nat) (σ : Nat → Expr) (i : Nat) : Expr :=
  shiftAllExpr dt dk dr (σ i)

def shiftEnvByBinders : List PolyBinder → (Nat → Expr) → (Nat → Expr)
  | [], σ => σ
  | .ty :: bs, σ => shiftEnvByBinders bs (shiftAllSubstEnv 1 0 0 σ)
  | .key _ :: bs, σ => shiftEnvByBinders bs (shiftAllSubstEnv 0 1 0 σ)
  | .row _ :: bs, σ => shiftEnvByBinders bs (shiftAllSubstEnv 0 0 1 σ)

mutual
def subst (Δ : Adts) (σ : Nat → Expr) : Expr → Expr
  | .bvar i => σ i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (subst Δ (liftN Δ ps.length σ) body)
  | .recLam sig bodies idx pArgs =>
    .recLam sig (substBodies Δ sig sig.length σ bodies) idx pArgs
  | .letrec sig bodies body =>
    .letrec sig (substBodies Δ sig sig.length σ bodies) (subst Δ (liftN Δ sig.length σ) body)
  | .methVal selfTy fnBody =>
    .methVal selfTy (subst Δ (liftN Δ 1 σ) fnBody)
  | .tyLam body => .tyLam (subst Δ (shiftAllSubstEnv 1 0 0 σ) body)
  | .tyApp e argTy => .tyApp (subst Δ σ e) argTy
  | .keyLam avoid body => .keyLam avoid (subst Δ (shiftAllSubstEnv 0 1 0 σ) body)
  | .keyApp e k => .keyApp (subst Δ σ e) k
  | .rowLam avoid body => .rowLam avoid (subst Δ (shiftAllSubstEnv 0 0 1 σ) body)
  | .rowApp e sch => .rowApp (subst Δ σ e) sch
  | .fold muTy e => .fold muTy (subst Δ σ e)
  | .unfold e => .unfold (subst Δ σ e)
  | .tuple alloc es => .tuple alloc (substExprs Δ σ es)
  | .tupleGet e idx => .tupleGet (subst Δ σ e) idx
  | .record alloc fs => .record alloc (substFields Δ σ fs)
  | .recExtend base updates => .recExtend (subst Δ σ base) (substFields Δ σ updates)
  | .instFields e insts => .instFields (subst Δ σ e) insts
  | .getField e k => .getField (subst Δ σ e) k
  | .getFieldDirect e k => .getFieldDirect (subst Δ σ e) k
  | .rowLit alloc fs => .rowLit alloc (substFields Δ σ fs)
  | .rowLit1 col val => .rowLit1 (subst Δ σ col) (subst Δ σ val)
  | .rowGet row col => .rowGet (subst Δ σ row) (subst Δ σ col)
  | .rowHas row col => .rowHas (subst Δ σ row) (subst Δ σ col)
  | .rowColCount row => .rowColCount (subst Δ σ row)
  | .rowColNameN row idx => .rowColNameN (subst Δ σ row) (subst Δ σ idx)
  | .tableLit alloc cols hintTys rows => .tableLit alloc cols hintTys (substRows Δ σ rows)
  | .tableEmpty1 col valTy => .tableEmpty1 (subst Δ σ col) valTy
  | .tableEmptyFromRow row => .tableEmptyFromRow (subst Δ σ row)
  | .tableLen tbl => .tableLen (subst Δ σ tbl)
  | .tableColCount tbl => .tableColCount (subst Δ σ tbl)
  | .tableColNameN tbl idx => .tableColNameN (subst Δ σ tbl) (subst Δ σ idx)
  | .tableRowN tbl idx => .tableRowN (subst Δ σ tbl) (subst Δ σ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (subst Δ σ tbl) (subst Δ σ rowIdx) (subst Δ σ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (subst Δ σ tbl) (subst Δ σ rowIdx) (subst Δ σ colIdx)
  | .tableRow tbl args => .tableRow (subst Δ σ tbl) (substExprs Δ σ args)
  | .tableEmpty tbl => .tableEmpty (subst Δ σ tbl)
  | .tableAddRow tbl row => .tableAddRow (subst Δ σ tbl) (subst Δ σ row)
  | .tableStack t1 t2 => .tableStack (subst Δ σ t1) (subst Δ σ t2)
  | .tableHConcat t1 t2 => .tableHConcat (subst Δ σ t1) (subst Δ σ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (subst Δ σ tbl) (subst Δ σ col) (subst Δ σ valsTbl)
  | .tableDrop tbl col => .tableDrop (subst Δ σ tbl) (subst Δ σ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (subst Δ σ tbl) (subst Δ σ oldCol) (subst Δ σ newCol)
  | .tableSelect tbl colsExprs => .tableSelect (subst Δ σ tbl) (substExprs Δ σ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef ty (subst Δ σ init)
  | .allocUninit ty => .allocUninit ty
  | .deref e => .deref (subst Δ σ e)
  | .setRef r v => .setRef (subst Δ σ r) (subst Δ σ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems => .rawArrayLit elemTy (substExprs Δ σ elems)
  | .rawArrayOf elemTy init count => .rawArrayOf elemTy (subst Δ σ init) (subst Δ σ count)
  | .rawArrayGet arr idx => .rawArrayGet (subst Δ σ arr) (subst Δ σ idx)
  | .rawArraySet arr idx val => .rawArraySet (subst Δ σ arr) (subst Δ σ idx) (subst Δ σ val)
  | .rawArrayLen arr => .rawArrayLen (subst Δ σ arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (substExprs Δ σ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (subst Δ σ scrut)
      (substBranches Δ adtId σ branches) (substOpt Δ σ elseBr)
  | .isAdt adtId e => .isAdt adtId (subst Δ σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (subst Δ σ e)
  | .asTag tag s e => .asTag tag (subst Δ σ s) (subst Δ σ e)
  | .app fn args => .app (subst Δ σ fn) (substExprs Δ σ args)
  | .primApp p args => .primApp p (substExprs Δ σ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (substExprs Δ σ args)
  | .let_ ty val body => .let_ ty (subst Δ σ val) (subst Δ (liftN Δ 1 σ) body)
  | .if_ c t e => .if_ (subst Δ σ c) (subst Δ σ t) (subst Δ σ e)
  | .seq e1 e2 => .seq (subst Δ σ e1) (subst Δ σ e2)
  | .sub e ty => .sub (subst Δ σ e) ty
  | .tryCatch b h => .tryCatch (subst Δ σ b) (subst Δ σ h)
  | .raise e => .raise (subst Δ σ e)
  | .refineCast ty lbl val cond => .refineCast ty lbl (subst Δ σ val) (subst Δ (liftN Δ 1 σ) cond)
  | .refineCheck ty lbl val cond => .refineCheck ty lbl (subst Δ σ val) (subst Δ σ cond)

def substExprs (Δ : Adts) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => subst Δ σ e :: substExprs Δ σ es

def substFields (Δ : Adts) (σ : Nat → Expr) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, subst Δ σ e) :: substFields Δ σ fs

def substRows (Δ : Adts) (σ : Nat → Expr) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => substExprs Δ σ r :: substRows Δ σ rs

def substBranches (Δ : Adts) (adtId : Nat) (σ : Nat → Expr) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, subst Δ (liftN Δ (branchArity Δ adtId vIdx) σ) b) :: substBranches Δ adtId σ bs

def substOpt (Δ : Adts) (σ : Nat → Expr) : Option Expr → Option Expr
  | none => none
  | some e => some (subst Δ σ e)

def substBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => subst Δ (liftN Δ nRec σ) b :: substBodies Δ [] nRec σ bs
    | (pbs, ps, _) :: ss =>
      subst Δ (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ)) b :: substBodies Δ ss nRec σ bs
end

def substEnv (vs : List Expr) (i : Nat) : Expr :=
  if h : i < vs.length then vs[i] else .bvar (i - vs.length)

def substList (Δ : Adts) (vs : List Expr) (e : Expr) : Expr :=
  subst Δ (substEnv vs) e

def mkRecLams (sig : List RecSig) (bodies : List Expr) : List Expr :=
  (List.range sig.length).map (fun idx => .recLam sig bodies idx [])

def findCasesBranch : List (Nat × Expr) → Nat → Option Expr
  | [], _ => none
  | (vIdx, body) :: rest, target =>
    if vIdx == target then some body else findCasesBranch rest target

def substSelf (Δ : Adts) (selfVal : Expr) (arity : Nat) (body : Expr) : Expr :=
  subst Δ (liftN Δ arity (substEnv [selfVal])) body

def bindMethodSelf (Δ : Adts) (recVal : Expr) (selfTy : Ty) (fnBody : Expr) : Expr :=
  match selfTy with
  | .mu b => substList Δ [.fold (.mu b) recVal] fnBody
  | _     => substList Δ [recVal] fnBody

def wrapPolyApps : Expr → List PolyArg → Expr
  | e, [] => e
  | e, .ty t :: rest => wrapPolyApps (.tyApp e t) rest
  | e, .key k :: rest => wrapPolyApps (.keyApp e k) rest
  | e, .row s :: rest => wrapPolyApps (.rowApp e s) rest

def applyInstFieldVal (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty) (fv : Expr) : Expr :=
  match fv with
  | .methVal selfTy fnBody => .methVal selfTy (wrapPolyApps fnBody pArgs)
  | _ =>
    let shifted := rename Δ (fun i => i + ps.length) fv
    let args := (List.range ps.length).map Expr.bvar
    .lam ps (.app (wrapPolyApps shifted pArgs) args)

def applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, fv) :: rest =>
    let fv' :=
      match lookupFieldInst insts k with
      | some (pArgs, ps) => applyInstFieldVal Δ pArgs ps fv
      | none => fv
    (k, fv') :: applyInstFields Δ insts rest

def replaceRecExtendFields (uvs : List (PString × Expr)) :
    List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, fv) :: rest =>
    let fv' :=
      match lookupFieldExpr uvs k with
      | some uv => uv
      | none => fv
    (k, fv') :: replaceRecExtendFields uvs rest

def appendRecExtendFields (vfs : List (PString × Expr)) :
    List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, uv) :: rest =>
    match lookupFieldExpr vfs k with
    | some _ => appendRecExtendFields vfs rest
    | none => (k, uv) :: appendRecExtendFields vfs rest

def mergeRecExtend (vfs uvs : List (PString × Expr)) :
    List (PString × Expr) :=
  replaceRecExtendFields uvs vfs ++ appendRecExtendFields vfs uvs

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

def evalRawArrayGet (vs : List Expr) (nv : NumVal) : Except DynErr Expr :=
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

def projectRow (row : List Expr) : List Nat → Option (List Expr)
  | [] => some []
  | j :: js =>
    match row[j]?, projectRow row js with
    | some cell, some cells => some (cell :: cells)
    | _, _ => none

def projectRows : List (List Expr) → List Nat → Option (List (List Expr))
  | [], _ => some []
  | r :: rs, js =>
    match projectRow r js, projectRows rs js with
    | some r', some rs' => some (r' :: rs')
    | _, _ => none

def replaceColInRow : Nat → Expr → List Expr → Option (List Expr)
  | _, _, [] => none
  | 0, v, _ :: cs => some (v :: cs)
  | j + 1, v, c :: cs =>
    match replaceColInRow j v cs with
    | some cs' => some (c :: cs')
    | none => none

def replaceColInRows (j : Nat) : List (List Expr) → List (List Expr) → Option (List (List Expr))
  | [], [] => some []
  | r :: rs, [v] :: vrs =>
    match replaceColInRow j v r, replaceColInRows j rs vrs with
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

def extractStrList : List Expr → Option (List PString)
  | [] => some []
  | .lit (.str s) :: es =>
    match extractStrList es with
    | some ss => some (s :: ss)
    | none => none
  | _ :: _ => none

def hconcatRows : List (List Expr) → List (List Expr) → Option (List (List Expr))
  | [], [] => some []
  | r1 :: rs1, r2 :: rs2 =>
    match hconcatRows rs1 rs2 with
    | some rest => some ((r1 ++ r2) :: rest)
    | none => none
  | _, _ => none

def evalRowColNameN (vfs : List (PString × Expr)) (nv : NumVal) : Except DynErr PString :=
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

def evalTableRowN (cols : List PString) (rows : List (List Expr)) (nv : NumVal) :
    Except DynErr (List (PString × Expr)) :=
  match checkExactIndex nv rows.length with
  | .error err => .error err
  | .ok i =>
    match rows[i]? with
    | some r => .ok (cols.zip r)
    | none => .error .indexOutOfBounds

def evalTableCell (cols : List PString) (rows : List (List Expr)) (nv : NumVal) (k : PString) :
    Except DynErr Expr :=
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

def evalTableCellIndex (cols : List PString) (rows : List (List Expr)) (rnv cnv : NumVal) :
    Except DynErr Expr :=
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

def evalTableRow (cols : List PString) (vs : List Expr) : Except DynErr (List (PString × Expr)) :=
  if cols.length == vs.length then .ok (cols.zip vs)
  else .error .domainError

def evalTableAddRow (cols : List PString) (rows : List (List Expr)) (vfs : List (PString × Expr)) :
    Except DynErr (List (List Expr)) :=
  if vfs.map Prod.fst == cols then .ok (rows ++ [vfs.map Prod.snd])
  else .error .domainError

def evalTableStack (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) : Except DynErr (List (List Expr)) :=
  if cols1.length != cols2.length then .error .domainError
  else
    match evalTableColIdxs cols2 cols1 with
    | none => .error .columnNotFound
    | some perm =>
      match projectRows rows2 perm with
      | none => .error .domainError
      | some rows2' => .ok (rows1 ++ rows2')

def evalTableHConcat (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) : Except DynErr (List (List Expr)) :=
  if !(cols2.all (fun c => !(cols1.contains c))) then .error .domainError
  else
    match hconcatRows rows1 rows2 with
    | none => .error .domainError
    | some outRows => .ok outRows

def evalTableReplaceCol (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString)
    (vCols : List PString) (vHints : List Ty) (vRows : List (List Expr)) : Except DynErr (List Ty × List (List Expr)) :=
  match findColIdx cols k with
  | none => .error .columnNotFound
  | some j =>
    if vCols.length != 1 then .error .domainError
    else
      match replaceColInRows j rows vRows with
      | none => .error .domainError
      | some outRows =>
        let newHint := match vHints with | [vh] => vh | _ => .top
        .ok (hintTys.set j newHint, outRows)

def evalTableDrop (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString) :
    Except DynErr (List PString × List Ty × List (List Expr)) :=
  match findColIdx cols k with
  | none => .error .columnNotFound
  | some j => .ok (dropIdxList j cols, dropIdxList j hintTys, rows.map (dropIdxList j))

def evalTableRename (cols : List PString) (kOld kNew : PString) : Except DynErr (List PString) :=
  if !(cols.contains kOld) then .error .columnNotFound
  else if cols.contains kNew then .error .domainError
  else .ok (renameColNames kOld kNew cols)

def evalTableSelect (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (vs : List Expr) :
    Except DynErr (List PString × List Ty × List (List Expr)) :=
  match extractStrList vs with
  | none => .error .domainError
  | some cs =>
    if cs.isEmpty || !(distinctStrings cs) then .error .domainError
    else
      match evalTableColIdxs cols cs with
      | none => .error .columnNotFound
      | some idxs =>
        match projectRows rows idxs with
        | none => .error .domainError
        | some outRows => .ok (cs, idxs.map (fun j => hintTys[j]?.getD .top), outRows)

def isAdtMatch (adtId : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a _ _ (some _) _ => a == adtId
  | _ => false

def isVariantMatch (adtId varIdx : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a c _ (some _) _ => a == adtId && c == varIdx
  | _ => false

def peelFold : Expr → Expr
  | .fold _ e => peelFold e
  | e => e

def extractGroundVal (tag : GroundTag) (v : Expr) : Option Expr :=
  match tag with
  | .num => match peelWrappers v with | .lit (.num n) => some (.lit (.num n)) | _ => none
  | .str => match peelWrappers v with | .lit (.str s) => some (.lit (.str s)) | _ => none
  | .bool => match peelWrappers v with | .lit (.bool b) => some (.lit (.bool b)) | _ => none
  | .nothing => match peelWrappers v with | .lit .nothing => some (.lit .nothing) | _ => none
  | .adt0 adtId =>
    match peelFold v with
    | .adtCtor a varIdx tyArgs (some id) vs =>
      if a == adtId then some (.adtCtor a varIdx tyArgs (some id) vs) else none
    | _ => none

def maxAvoidLitLen : List ColKey → Nat
  | [] => 0
  | .lit s :: rest => Nat.max s.length (maxAvoidLitLen rest)
  | .kvar _ :: rest => maxAvoidLitLen rest

def freshLitKey (avoid : List ColKey) : ColKey :=
  .lit (PString.repeatUnit (maxAvoidLitLen avoid + 1) 107)

def wrapperDepth : Expr → Nat
  | .fold _ e => wrapperDepth e + 1
  | .tyLam e => wrapperDepth e + 1
  | .keyLam _ e => wrapperDepth e + 1
  | .rowLam _ e => wrapperDepth e + 1
  | _ => 0

def peelValFuel : Nat → Expr → Expr
  | 0, e => e
  | fuel + 1, .fold _ e => peelValFuel fuel e
  | fuel + 1, .tyLam e => peelValFuel fuel (substTyExpr0 .bot e)
  | fuel + 1, .keyLam avoid e => peelValFuel fuel (substKeyExpr0 (freshLitKey avoid) e)
  | fuel + 1, .rowLam _ e => peelValFuel fuel (substRowExpr0 (.mk [] .closed false) e)
  | _, e => e

def peelValToClosed (e : Expr) : Expr :=
  peelValFuel (wrapperDepth e) e

def applyTyArgs : Expr → List Ty → Expr
  | fn, [] => fn
  | fn, t :: ts => applyTyArgs (.tyApp fn t) ts

def firstNonEmpty (s1 s2 : PString) : PString :=
  if s1.isEmpty then s2 else s1

def sanitizeChildPairs : List (Expr × Expr) → PString × List Expr × List Expr
  | [] => ("", [], [])
  | (a, b) :: rest =>
    let (unkRest, lsRest, rsRest) := sanitizeChildPairs rest
    if isFuncVal a && isFuncVal b then
      (firstNonEmpty "Functions cannot be compared for equality" unkRest, lsRest, rsRest)
    else if isMethVal a && isMethVal b then
      (firstNonEmpty "Methods cannot be compared for equality" unkRest, lsRest, rsRest)
    else if isFuncVal a || isFuncVal b || isMethVal a || isMethVal b then
      (unkRest, .lit (.bool true) :: lsRest, .lit (.bool false) :: rsRest)
    else
      (unkRest, a :: lsRest, b :: rsRest)

def alignRecordChildPairs (fs2 : List (PString × Expr)) : List (PString × Expr) → Option (List (Expr × Expr))
  | [] => some []
  | (k, a) :: rest =>
    match lookupExprField fs2 k, alignRecordChildPairs fs2 rest with
    | some b, some tail => some ((a, b) :: tail)
    | _, _ => none

def flattenTableChildPairs : List (List Expr) → List (List Expr) → Option (List (Expr × Expr))
  | [], [] => some []
  | r1 :: rs1, r2 :: rs2 =>
    if r1.length != r2.length then none
    else
      match flattenTableChildPairs rs1 rs2 with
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

def evalEqStepCore (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) (sId rId mId : Nat) :
    List Expr → Option (Except DynErr (Store × Nat × Expr))
  | [v1, v2, .lit (.bool isNow), .lit (.num nkVal), .lit (.num tolVal)] =>
    if !(isVal v1 && isVal v2) then none
    else
      let mkDoneEqual : Except DynErr (Store × Nat × Expr) :=
        .ok (σ, alloc + 1, .adtCtor sId 0 [] (some alloc) [.adtCtor rId 0 [] (some 0) []])
      let mkDoneNotEqual (reason : PString) : Except DynErr (Store × Nat × Expr) :=
        let res := Expr.adtCtor rId 1 [] (some alloc) [.lit (.str reason), v1, v2]
        .ok (σ, alloc + 2, .adtCtor sId 0 [] (some (alloc + 1)) [res])
      let mkDoneUnknown (reason : PString) : Except DynErr (Store × Nat × Expr) :=
        let res := Expr.adtCtor rId 2 [] (some alloc) [.lit (.str reason), v1, v2]
        .ok (σ, alloc + 2, .adtCtor sId 0 [] (some (alloc + 1)) [res])
      let mkChildren (trackCycle : Bool) (pairs : List (Expr × Expr)) : Except DynErr (Store × Nat × Expr) :=
        let (postUnk, lefts, rights) := sanitizeChildPairs pairs
        let locL := σ.length
        let locR := σ.length + 1
        let σ' := σ ++ [.arrCell .top lefts, .arrCell .top rights]
        .ok (σ', alloc + 1, .adtCtor sId 1 [] (some alloc)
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
          let u1 := peelValToClosed v1
          let u2 := peelValToClosed v2
          if isFuncVal u1 && isFuncVal u2 then
            some (mkDoneUnknown "Functions cannot be compared for equality")
          else if isMethVal u1 && isMethVal u2 then
            some (mkDoneUnknown "Methods cannot be compared for equality")
          else
            match u1, u2 with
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
              if !isNow then
                some (if l1 == l2 then mkDoneEqual else mkDoneNotEqual "")
              else if l1 == l2 then
                some mkDoneEqual
              else
                match σ[l1]?, σ[l2]? with
                | some (.refCell _ none), _ => some (.error .uninitialized)
                | _, some (.refCell _ none) => some (.error .uninitialized)
                | some (.refCell _ (some a1)), some (.refCell _ (some a2)) =>
                  some (mkChildren true [(a1, a2)])
                | _, _ => some (mkDoneNotEqual "")
            | .arrVal l1, .arrVal l2 =>
              if !isNow then
                some (if l1 == l2 then mkDoneEqual else mkDoneNotEqual "")
              else if l1 == l2 then
                some mkDoneEqual
              else
                match σ[l1]?, σ[l2]? with
                | some (.arrCell _ es1), some (.arrCell _ es2) =>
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
                match alignRecordChildPairs fs2 fs1 with
                | some pairs => some (mkChildren false pairs)
                | none => some (mkDoneNotEqual "")
            | .rowLit (some id1) fs1, .rowLit (some id2) fs2 =>
              if id1 == id2 then some mkDoneEqual
              else if fs1.map Prod.fst != fs2.map Prod.fst then some (mkDoneNotEqual "")
              else some (mkChildren false ((fs1.map Prod.snd).zip (fs2.map Prod.snd)))
            | .tableLit (some id1) cols1 _ rows1, .tableLit (some id2) cols2 _ rows2 =>
              if id1 == id2 then some mkDoneEqual
              else if cols1 != cols2 || rows1.length != rows2.length then some (mkDoneNotEqual "")
              else
                match flattenTableChildPairs rows1 rows2 with
                | some pairs => some (mkChildren false pairs)
                | none => some (mkDoneNotEqual "")
            | .adtCtor a1 c1 tyArgs1 (some id1) args1, .adtCtor a2 c2 tyArgs2 (some id2) args2 =>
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
                      if h.eqResAdtId == rId && h.eqModeAdtId == mId &&
                         tyArgs1.length == adt.variances.length &&
                         tyArgs2.length == adt.variances.length &&
                         (D[h.defIdx]?).isSome then
                        let eqCbTy : Ty := .arrow [.top, .top] (.data rId [])
                        let eqModeTy : Ty := .data mId []
                        let fnInst : Expr := applyTyArgs (.gvar h.defIdx) (tyArgs1 ++ tyArgs2)
                        let u1Sh : Expr := rename Δ (fun i => i + 2) u1
                        let u2Sh : Expr := rename Δ (fun i => i + 2) u2
                        let invokeLam : Expr := .lam [eqCbTy, eqModeTy] (.app fnInst [u1Sh, u2Sh, .bvar 0, .bvar 1])
                        some (.ok (σ, alloc + 1, .adtCtor sId 2 [] (some alloc) [invokeLam]))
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

def evalEqStep (Δ : Adts) (D : Defs) (σ : Store) (alloc : Nat) (sId rId mId : Nat) (vs : List Expr) :
    Option (Store × Nat × Except DynErr Expr) :=
  match evalEqStepCore Δ D σ alloc sId rId mId vs with
  | none => none
  | some (.ok (σ', alloc', v')) => some (σ', alloc', .ok v')
  | some (.error err) => some (σ, alloc, .error err)

theorem evalEqStep_err_state_eq {Δ : Adts} {D : Defs} {σ σ' : Store} {alloc alloc' sId rId mId : Nat}
    {vs : List Expr} {err : DynErr}
    (h : evalEqStep Δ D σ alloc sId rId mId vs = some (σ', alloc', .error err)) :
    σ' = σ ∧ alloc' = alloc := by
  unfold evalEqStep at h
  cases hc : evalEqStepCore Δ D σ alloc sId rId mId vs with
  | none => simp [hc] at h
  | some r =>
    cases r with
    | ok sav => simp [hc] at h
    | error e =>
      simp [hc] at h
      exact ⟨h.1.symm, h.2.1.symm⟩

inductive StepOutcome where
  | step : Expr → StepOutcome
  | err  : DynErr → Option Expr → StepOutcome
  deriving Repr, BEq, Inhabited

inductive Step (Δ : Adts) (D : Defs) : Store → Nat → Expr → Store → Nat → StepOutcome → Prop where
  | s_gvar {σ alloc i d} :
      D[i]? = some d →
      Step Δ D σ alloc (.gvar i) σ alloc (.step d.body)
  | s_letrec {σ alloc sig bodies body} :
      Step Δ D σ alloc (.letrec sig bodies body) σ alloc (.step (substList Δ (mkRecLams sig bodies) body))
  | s_fold_step {σ σ' alloc alloc' muTy e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.fold muTy e) σ' alloc' (.step (.fold muTy e'))
  | s_fold_err {σ σ' alloc alloc' muTy e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.fold muTy e) σ' alloc' (.err err optV)
  | s_unfold_step {σ σ' alloc alloc' e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.unfold e) σ' alloc' (.step (.unfold e'))
  | s_unfold_err {σ σ' alloc alloc' e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.unfold e) σ' alloc' (.err err optV)
  | s_unfold_val {σ alloc muTy v} :
      isVal v = true →
      Step Δ D σ alloc (.unfold (.fold muTy v)) σ alloc (.step v)
  | s_tyApp_step {σ σ' alloc alloc' e e' argTy} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tyApp e argTy) σ' alloc' (.step (.tyApp e' argTy))
  | s_tyApp_err {σ σ' alloc alloc' e argTy err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tyApp e argTy) σ' alloc' (.err err optV)
  | s_tyApp_tyLam {σ alloc body argTy} :
      Step Δ D σ alloc (.tyApp (.tyLam body) argTy) σ alloc (.step (substTyExpr0 argTy body))
  | s_tyApp_recLam {σ alloc sig bodies idx pArgs argTy pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D σ alloc (.tyApp (.recLam sig bodies idx pArgs) argTy)
        σ alloc (.step (.recLam sig bodies idx (pArgs ++ [.ty argTy])))
  | s_keyApp_step {σ σ' alloc alloc' e e' k} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.keyApp e k) σ' alloc' (.step (.keyApp e' k))
  | s_keyApp_err {σ σ' alloc alloc' e k err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.keyApp e k) σ' alloc' (.err err optV)
  | s_keyApp_keyLam {σ alloc avoid body k} :
      Step Δ D σ alloc (.keyApp (.keyLam avoid body) k) σ alloc (.step (substKeyExpr0 k body))
  | s_keyApp_recLam {σ alloc sig bodies idx pArgs k pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D σ alloc (.keyApp (.recLam sig bodies idx pArgs) k)
        σ alloc (.step (.recLam sig bodies idx (pArgs ++ [.key k])))
  | s_rowApp_step {σ σ' alloc alloc' e e' sch} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.rowApp e sch) σ' alloc' (.step (.rowApp e' sch))
  | s_rowApp_err {σ σ' alloc alloc' e sch err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowApp e sch) σ' alloc' (.err err optV)
  | s_rowApp_rowLam {σ alloc avoid body sch} :
      Step Δ D σ alloc (.rowApp (.rowLam avoid body) sch) σ alloc (.step (substRowExpr0 sch body))
  | s_rowApp_recLam {σ alloc sig bodies idx pArgs sch pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D σ alloc (.rowApp (.recLam sig bodies idx pArgs) sch)
        σ alloc (.step (.recLam sig bodies idx (pArgs ++ [.row sch])))
  | s_tuple_elem_step {σ σ' alloc alloc' optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tuple optId (vs ++ e :: rest)) σ' alloc' (.step (.tuple optId (vs ++ e' :: rest)))
  | s_tuple_elem_err {σ σ' alloc alloc' optId vs e rest err optV} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tuple optId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tuple_alloc {σ alloc vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc (.tuple none vs) σ (alloc + 1) (.step (.tuple (some alloc) vs))
  | s_tupleGet_step {σ σ' alloc alloc' e e' idx} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tupleGet e idx) σ' alloc' (.step (.tupleGet e' idx))
  | s_tupleGet_err {σ σ' alloc alloc' e idx err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tupleGet e idx) σ' alloc' (.err err optV)
  | s_tupleGet_val {σ alloc id vs idx v} :
      (∀ x ∈ vs, isVal x = true) →
      vs[idx]? = some v →
      Step Δ D σ alloc (.tupleGet (.tuple (some id) vs) idx) σ alloc (.step v)
  | s_record_field_step {σ σ' alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.record optId (vfs ++ (k, e) :: rest))
        σ' alloc' (.step (.record optId (vfs ++ (k, e') :: rest)))
  | s_record_field_err {σ σ' alloc alloc' optId vfs k e rest err optV} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.record optId (vfs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_record_alloc {σ alloc vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.record none vfs) σ (alloc + 1) (.step (.record (some alloc) vfs))
  | s_recExtend_base_step {σ σ' alloc alloc' base base' updates} :
      Step Δ D σ alloc base σ' alloc' (.step base') →
      Step Δ D σ alloc (.recExtend base updates) σ' alloc' (.step (.recExtend base' updates))
  | s_recExtend_base_err {σ σ' alloc alloc' base updates err optV} :
      Step Δ D σ alloc base σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.recExtend base updates) σ' alloc' (.err err optV)
  | s_recExtend_upd_step {σ σ' alloc alloc' base uvs k e e' rest} :
      isVal base = true →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.recExtend base (uvs ++ (k, e) :: rest))
        σ' alloc' (.step (.recExtend base (uvs ++ (k, e') :: rest)))
  | s_recExtend_upd_err {σ σ' alloc alloc' base uvs k e rest err optV} :
      isVal base = true →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.recExtend base (uvs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_recExtend_val {σ alloc id vfs uvs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D σ alloc (.recExtend (.record (some id) vfs) uvs)
        σ (alloc + 1) (.step (.record (some alloc) (mergeRecExtend vfs uvs)))
  | s_instFields_step {σ σ' alloc alloc' e e' insts} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.instFields e insts) σ' alloc' (.step (.instFields e' insts))
  | s_instFields_err {σ σ' alloc alloc' e insts err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.instFields e insts) σ' alloc' (.err err optV)
  | s_instFields_val {σ alloc id vfs insts} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.instFields (.record (some id) vfs) insts)
        σ alloc (.step (.record (some id) (applyInstFields Δ insts vfs)))
  | s_getField_step {σ σ' alloc alloc' e e' k} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.getField e k) σ' alloc' (.step (.getField e' k))
  | s_getField_err {σ σ' alloc alloc' e k err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.getField e k) σ' alloc' (.err err optV)
  | s_getField_meth {σ alloc id vfs k selfTy fnBody} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some (.methVal selfTy fnBody) →
      Step Δ D σ alloc (.getField (.record (some id) vfs) k)
        σ alloc (.step (bindMethodSelf Δ (.record (some id) vfs) selfTy fnBody))
  | s_getField_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      (∀ selfTy fnBody, fv ≠ .methVal selfTy fnBody) →
      Step Δ D σ alloc (.getField (.record (some id) vfs) k) σ alloc (.step fv)
  | s_getFieldDirect_step {σ σ' alloc alloc' e e' k} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.getFieldDirect e k) σ' alloc' (.step (.getFieldDirect e' k))
  | s_getFieldDirect_err {σ σ' alloc alloc' e k err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.getFieldDirect e k) σ' alloc' (.err err optV)
  | s_getFieldDirect_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      (∀ selfTy fnBody, fv ≠ .methVal selfTy fnBody) →
      Step Δ D σ alloc (.getFieldDirect (.record (some id) vfs) k) σ alloc (.step fv)
  | s_rowLit_field_step {σ σ' alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.rowLit optId (vfs ++ (k, e) :: rest))
        σ' alloc' (.step (.rowLit optId (vfs ++ (k, e') :: rest)))
  | s_rowLit_field_err {σ σ' alloc alloc' optId vfs k e rest err optV} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowLit optId (vfs ++ (k, e) :: rest)) σ' alloc' (.err err optV)
  | s_rowLit_alloc {σ alloc vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.rowLit none vfs) σ (alloc + 1) (.step (.rowLit (some alloc) vfs))
  | s_rowLit1_col_step {σ σ' alloc alloc' col col' val} :
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.rowLit1 col val) σ' alloc' (.step (.rowLit1 col' val))
  | s_rowLit1_col_err {σ σ' alloc alloc' col val err optV} :
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowLit1 col val) σ' alloc' (.err err optV)
  | s_rowLit1_val_step {σ σ' alloc alloc' col val val'} :
      isVal col = true →
      Step Δ D σ alloc val σ' alloc' (.step val') →
      Step Δ D σ alloc (.rowLit1 col val) σ' alloc' (.step (.rowLit1 col val'))
  | s_rowLit1_val_err {σ σ' alloc alloc' col val err optV} :
      isVal col = true →
      Step Δ D σ alloc val σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowLit1 col val) σ' alloc' (.err err optV)
  | s_rowLit1_alloc {σ alloc s v} :
      isVal v = true →
      Step Δ D σ alloc (.rowLit1 (.lit (.str s)) v) σ (alloc + 1) (.step (.rowLit (some alloc) [(s, v)]))
  | s_rowGet_row_step {σ σ' alloc alloc' row row' col} :
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.rowGet row col) σ' alloc' (.step (.rowGet row' col))
  | s_rowGet_row_err {σ σ' alloc alloc' row col err optV} :
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowGet row col) σ' alloc' (.err err optV)
  | s_rowGet_col_step {σ σ' alloc alloc' row col col'} :
      isVal row = true →
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.rowGet row col) σ' alloc' (.step (.rowGet row col'))
  | s_rowGet_col_err {σ σ' alloc alloc' row col err optV} :
      isVal row = true →
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowGet row col) σ' alloc' (.err err optV)
  | s_rowGet_val {σ alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      Step Δ D σ alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) σ alloc (.step fv)
  | s_rowGet_missing {σ alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = none →
      Step Δ D σ alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) σ alloc (.err .columnNotFound none)
  | s_rowHas_row_step {σ σ' alloc alloc' row row' col} :
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.rowHas row col) σ' alloc' (.step (.rowHas row' col))
  | s_rowHas_row_err {σ σ' alloc alloc' row col err optV} :
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowHas row col) σ' alloc' (.err err optV)
  | s_rowHas_col_step {σ σ' alloc alloc' row col col'} :
      isVal row = true →
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.rowHas row col) σ' alloc' (.step (.rowHas row col'))
  | s_rowHas_col_err {σ σ' alloc alloc' row col err optV} :
      isVal row = true →
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowHas row col) σ' alloc' (.err err optV)
  | s_rowHas_val {σ alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.rowHas (.rowLit (some id) vfs) (.lit (.str k)))
        σ alloc (.step (.lit (.bool (lookupFieldExpr vfs k).isSome)))
  | s_rowColCount_step {σ σ' alloc alloc' row row'} :
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.rowColCount row) σ' alloc' (.step (.rowColCount row'))
  | s_rowColCount_err {σ σ' alloc alloc' row err optV} :
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowColCount row) σ' alloc' (.err err optV)
  | s_rowColCount_val {σ alloc id vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.rowColCount (.rowLit (some id) vfs))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))))
  | s_rowColNameN_row_step {σ σ' alloc alloc' row row' idx} :
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.step (.rowColNameN row' idx))
  | s_rowColNameN_row_err {σ σ' alloc alloc' row idx err optV} :
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.err err optV)
  | s_rowColNameN_idx_step {σ σ' alloc alloc' row idx idx'} :
      isVal row = true →
      Step Δ D σ alloc idx σ' alloc' (.step idx') →
      Step Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.step (.rowColNameN row idx'))
  | s_rowColNameN_idx_err {σ σ' alloc alloc' row idx err optV} :
      isVal row = true →
      Step Δ D σ alloc idx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rowColNameN row idx) σ' alloc' (.err err optV)
  | s_rowColNameN_ok {σ alloc id vfs nv c} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalRowColNameN vfs nv = .ok c →
      Step Δ D σ alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        σ alloc (.step (.lit (.str c)))
  | s_rowColNameN_err {σ alloc id vfs nv err} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalRowColNameN vfs nv = .error err →
      Step Δ D σ alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableLit_cell_step {σ σ' alloc alloc' optId cols hintTys vrows vs e e' restCells restRows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tableLit optId cols hintTys (vrows ++ (vs ++ e :: restCells) :: restRows))
        σ' alloc' (.step (.tableLit optId cols hintTys (vrows ++ (vs ++ e' :: restCells) :: restRows)))
  | s_tableLit_cell_err {σ σ' alloc alloc' optId cols hintTys vrows vs e restCells restRows err optV} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableLit optId cols hintTys (vrows ++ (vs ++ e :: restCells) :: restRows))
        σ' alloc' (.err err optV)
  | s_tableLit_alloc {σ alloc cols hintTys vrows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      Step Δ D σ alloc (.tableLit none cols hintTys vrows)
        σ (alloc + 1) (.step (.tableLit (some alloc) cols hintTys vrows))
  | s_tableEmpty1_step {σ σ' alloc alloc' col col' valTy} :
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.tableEmpty1 col valTy) σ' alloc' (.step (.tableEmpty1 col' valTy))
  | s_tableEmpty1_err {σ σ' alloc alloc' col valTy err optV} :
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableEmpty1 col valTy) σ' alloc' (.err err optV)
  | s_tableEmpty1_val {σ alloc s valTy} :
      Step Δ D σ alloc (.tableEmpty1 (.lit (.str s)) valTy)
        σ (alloc + 1) (.step (.tableLit (some alloc) [s] [valTy] []))
  | s_tableEmptyFromRow_step {σ σ' alloc alloc' row row'} :
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.tableEmptyFromRow row) σ' alloc' (.step (.tableEmptyFromRow row'))
  | s_tableEmptyFromRow_err {σ σ' alloc alloc' row err optV} :
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableEmptyFromRow row) σ' alloc' (.err err optV)
  | s_tableEmptyFromRow_val {σ alloc id vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D σ alloc (.tableEmptyFromRow (.rowLit (some id) vfs))
        σ (alloc + 1) (.step (.tableLit (some alloc) (vfs.map Prod.fst) (List.replicate vfs.length .bot) []))
  | s_tableLen_step {σ σ' alloc alloc' tbl tbl'} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableLen tbl) σ' alloc' (.step (.tableLen tbl'))
  | s_tableLen_err {σ σ' alloc alloc' tbl err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableLen tbl) σ' alloc' (.err err optV)
  | s_tableLen_val {σ alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D σ alloc (.tableLen (.tableLit (some id) cols hintTys rows))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat rows.length) 1))))
  | s_tableColCount_step {σ σ' alloc alloc' tbl tbl'} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableColCount tbl) σ' alloc' (.step (.tableColCount tbl'))
  | s_tableColCount_err {σ σ' alloc alloc' tbl err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableColCount tbl) σ' alloc' (.err err optV)
  | s_tableColCount_val {σ alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D σ alloc (.tableColCount (.tableLit (some id) cols hintTys rows))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat cols.length) 1))))
  | s_tableColNameN_tbl_step {σ σ' alloc alloc' tbl tbl' idx} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.step (.tableColNameN tbl' idx))
  | s_tableColNameN_tbl_err {σ σ' alloc alloc' tbl idx err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.err err optV)
  | s_tableColNameN_idx_step {σ σ' alloc alloc' tbl idx idx'} :
      isVal tbl = true →
      Step Δ D σ alloc idx σ' alloc' (.step idx') →
      Step Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.step (.tableColNameN tbl idx'))
  | s_tableColNameN_idx_err {σ σ' alloc alloc' tbl idx err optV} :
      isVal tbl = true →
      Step Δ D σ alloc idx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableColNameN tbl idx) σ' alloc' (.err err optV)
  | s_tableColNameN_ok {σ alloc id cols hintTys rows nv c} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableColNameN cols nv = .ok c →
      Step Δ D σ alloc (.tableColNameN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        σ alloc (.step (.lit (.str c)))
  | s_tableColNameN_err {σ alloc id cols hintTys rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableColNameN cols nv = .error err →
      Step Δ D σ alloc (.tableColNameN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableRowN_tbl_step {σ σ' alloc alloc' tbl tbl' idx} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.step (.tableRowN tbl' idx))
  | s_tableRowN_tbl_err {σ σ' alloc alloc' tbl idx err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.err err optV)
  | s_tableRowN_idx_step {σ σ' alloc alloc' tbl idx idx'} :
      isVal tbl = true →
      Step Δ D σ alloc idx σ' alloc' (.step idx') →
      Step Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.step (.tableRowN tbl idx'))
  | s_tableRowN_idx_err {σ σ' alloc alloc' tbl idx err optV} :
      isVal tbl = true →
      Step Δ D σ alloc idx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRowN tbl idx) σ' alloc' (.err err optV)
  | s_tableRowN_ok {σ alloc id cols hintTys rows nv outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRowN cols rows nv = .ok outFs →
      Step Δ D σ alloc (.tableRowN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        σ (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRowN_err {σ alloc id cols hintTys rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRowN cols rows nv = .error err →
      Step Δ D σ alloc (.tableRowN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        σ alloc (.err err none)
  | s_tableCell_tbl_step {σ σ' alloc alloc' tbl tbl' rowIdx col} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl' rowIdx col))
  | s_tableCell_tbl_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_ridx_step {σ σ' alloc alloc' tbl rowIdx rowIdx' col} :
      isVal tbl = true →
      Step Δ D σ alloc rowIdx σ' alloc' (.step rowIdx') →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl rowIdx' col))
  | s_tableCell_ridx_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      isVal tbl = true →
      Step Δ D σ alloc rowIdx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_col_step {σ σ' alloc alloc' tbl rowIdx col col'} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.step (.tableCell tbl rowIdx col'))
  | s_tableCell_col_err {σ σ' alloc alloc' tbl rowIdx col err optV} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCell tbl rowIdx col) σ' alloc' (.err err optV)
  | s_tableCell_ok {σ alloc id cols hintTys rows nv k cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCell cols rows nv k = .ok cell →
      Step Δ D σ alloc (.tableCell (.tableLit (some id) cols hintTys rows) (.lit (.num nv)) (.lit (.str k)))
        σ alloc (.step cell)
  | s_tableCell_err {σ alloc id cols hintTys rows nv k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCell cols rows nv k = .error err →
      Step Δ D σ alloc (.tableCell (.tableLit (some id) cols hintTys rows) (.lit (.num nv)) (.lit (.str k)))
        σ alloc (.err err none)
  | s_tableCellIndex_tbl_step {σ σ' alloc alloc' tbl tbl' rowIdx colIdx} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl' rowIdx colIdx))
  | s_tableCellIndex_tbl_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_ridx_step {σ σ' alloc alloc' tbl rowIdx rowIdx' colIdx} :
      isVal tbl = true →
      Step Δ D σ alloc rowIdx σ' alloc' (.step rowIdx') →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl rowIdx' colIdx))
  | s_tableCellIndex_ridx_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      isVal tbl = true →
      Step Δ D σ alloc rowIdx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_cidx_step {σ σ' alloc alloc' tbl rowIdx colIdx colIdx'} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D σ alloc colIdx σ' alloc' (.step colIdx') →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.step (.tableCellIndex tbl rowIdx colIdx'))
  | s_tableCellIndex_cidx_err {σ σ' alloc alloc' tbl rowIdx colIdx err optV} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D σ alloc colIdx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableCellIndex tbl rowIdx colIdx) σ' alloc' (.err err optV)
  | s_tableCellIndex_ok {σ alloc id cols hintTys rows rnv cnv cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCellIndex cols rows rnv cnv = .ok cell →
      Step Δ D σ alloc (.tableCellIndex (.tableLit (some id) cols hintTys rows) (.lit (.num rnv)) (.lit (.num cnv)))
        σ alloc (.step cell)
  | s_tableCellIndex_err {σ alloc id cols hintTys rows rnv cnv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCellIndex cols rows rnv cnv = .error err →
      Step Δ D σ alloc (.tableCellIndex (.tableLit (some id) cols hintTys rows) (.lit (.num rnv)) (.lit (.num cnv)))
        σ alloc (.err err none)
  | s_tableRow_tbl_step {σ σ' alloc alloc' tbl tbl' args} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableRow tbl args) σ' alloc' (.step (.tableRow tbl' args))
  | s_tableRow_tbl_err {σ σ' alloc alloc' tbl args err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRow tbl args) σ' alloc' (.err err optV)
  | s_tableRow_arg_step {σ σ' alloc alloc' tbl vs e e' rest} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tableRow tbl (vs ++ e :: rest)) σ' alloc' (.step (.tableRow tbl (vs ++ e' :: rest)))
  | s_tableRow_arg_err {σ σ' alloc alloc' tbl vs e rest err optV} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRow tbl (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tableRow_ok {σ alloc id cols hintTys rows vs outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableRow cols vs = .ok outFs →
      Step Δ D σ alloc (.tableRow (.tableLit (some id) cols hintTys rows) vs)
        σ (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRow_err {σ alloc id cols hintTys rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableRow cols vs = .error err →
      Step Δ D σ alloc (.tableRow (.tableLit (some id) cols hintTys rows) vs)
        σ alloc (.err err none)
  | s_tableEmpty_step {σ σ' alloc alloc' tbl tbl'} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableEmpty tbl) σ' alloc' (.step (.tableEmpty tbl'))
  | s_tableEmpty_err {σ σ' alloc alloc' tbl err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableEmpty tbl) σ' alloc' (.err err optV)
  | s_tableEmpty_val {σ alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D σ alloc (.tableEmpty (.tableLit (some id) cols hintTys rows))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols hintTys []))
  | s_tableAddRow_tbl_step {σ σ' alloc alloc' tbl tbl' row} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.step (.tableAddRow tbl' row))
  | s_tableAddRow_tbl_err {σ σ' alloc alloc' tbl row err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.err err optV)
  | s_tableAddRow_row_step {σ σ' alloc alloc' tbl row row'} :
      isVal tbl = true →
      Step Δ D σ alloc row σ' alloc' (.step row') →
      Step Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.step (.tableAddRow tbl row'))
  | s_tableAddRow_row_err {σ σ' alloc alloc' tbl row err optV} :
      isVal tbl = true →
      Step Δ D σ alloc row σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableAddRow tbl row) σ' alloc' (.err err optV)
  | s_tableAddRow_ok {σ alloc id1 cols hintTys rows id2 vfs outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalTableAddRow cols rows vfs = .ok outRows →
      Step Δ D σ alloc (.tableAddRow (.tableLit (some id1) cols hintTys rows) (.rowLit (some id2) vfs))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols hintTys outRows))
  | s_tableAddRow_err {σ alloc id1 cols hintTys rows id2 vfs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalTableAddRow cols rows vfs = .error err →
      Step Δ D σ alloc (.tableAddRow (.tableLit (some id1) cols hintTys rows) (.rowLit (some id2) vfs))
        σ alloc (.err err none)
  | s_tableStack_t1_step {σ σ' alloc alloc' t1 t1' t2} :
      Step Δ D σ alloc t1 σ' alloc' (.step t1') →
      Step Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.step (.tableStack t1' t2))
  | s_tableStack_t1_err {σ σ' alloc alloc' t1 t2 err optV} :
      Step Δ D σ alloc t1 σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.err err optV)
  | s_tableStack_t2_step {σ σ' alloc alloc' t1 t2 t2'} :
      isVal t1 = true →
      Step Δ D σ alloc t2 σ' alloc' (.step t2') →
      Step Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.step (.tableStack t1 t2'))
  | s_tableStack_t2_err {σ σ' alloc alloc' t1 t2 err optV} :
      isVal t1 = true →
      Step Δ D σ alloc t2 σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableStack t1 t2) σ' alloc' (.err err optV)
  | s_tableStack_ok {σ alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableStack cols1 rows1 cols2 rows2 = .ok outRows →
      Step Δ D σ alloc (.tableStack (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols1 hint1 outRows))
  | s_tableStack_err {σ alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableStack cols1 rows1 cols2 rows2 = .error err →
      Step Δ D σ alloc (.tableStack (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        σ alloc (.err err none)
  | s_tableHConcat_t1_step {σ σ' alloc alloc' t1 t1' t2} :
      Step Δ D σ alloc t1 σ' alloc' (.step t1') →
      Step Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.step (.tableHConcat t1' t2))
  | s_tableHConcat_t1_err {σ σ' alloc alloc' t1 t2 err optV} :
      Step Δ D σ alloc t1 σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.err err optV)
  | s_tableHConcat_t2_step {σ σ' alloc alloc' t1 t2 t2'} :
      isVal t1 = true →
      Step Δ D σ alloc t2 σ' alloc' (.step t2') →
      Step Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.step (.tableHConcat t1 t2'))
  | s_tableHConcat_t2_err {σ σ' alloc alloc' t1 t2 err optV} :
      isVal t1 = true →
      Step Δ D σ alloc t2 σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableHConcat t1 t2) σ' alloc' (.err err optV)
  | s_tableHConcat_ok {σ alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows →
      Step Δ D σ alloc (.tableHConcat (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        σ (alloc + 1) (.step (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows))
  | s_tableHConcat_err {σ alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableHConcat cols1 rows1 cols2 rows2 = .error err →
      Step Δ D σ alloc (.tableHConcat (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        σ alloc (.err err none)
  | s_tableReplaceCol_tbl_step {σ σ' alloc alloc' tbl tbl' col valsTbl} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl' col valsTbl))
  | s_tableReplaceCol_tbl_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_col_step {σ σ' alloc alloc' tbl col col' valsTbl} :
      isVal tbl = true →
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl col' valsTbl))
  | s_tableReplaceCol_col_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      isVal tbl = true →
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_vals_step {σ σ' alloc alloc' tbl col valsTbl valsTbl'} :
      isVal tbl = true →
      isVal col = true →
      Step Δ D σ alloc valsTbl σ' alloc' (.step valsTbl') →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.step (.tableReplaceCol tbl col valsTbl'))
  | s_tableReplaceCol_vals_err {σ σ' alloc alloc' tbl col valsTbl err optV} :
      isVal tbl = true →
      isVal col = true →
      Step Δ D σ alloc valsTbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableReplaceCol tbl col valsTbl) σ' alloc' (.err err optV)
  | s_tableReplaceCol_ok {σ alloc id1 cols hintTys rows k id2 vCols vHints vRows outHints outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isVal v = true) →
      evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outHints, outRows) →
      Step Δ D σ alloc (.tableReplaceCol (.tableLit (some id1) cols hintTys rows) (.lit (.str k)) (.tableLit (some id2) vCols vHints vRows))
        σ (alloc + 1) (.step (.tableLit (some alloc) cols outHints outRows))
  | s_tableReplaceCol_err {σ alloc id1 cols hintTys rows k id2 vCols vHints vRows err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isVal v = true) →
      evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .error err →
      Step Δ D σ alloc (.tableReplaceCol (.tableLit (some id1) cols hintTys rows) (.lit (.str k)) (.tableLit (some id2) vCols vHints vRows))
        σ alloc (.err err none)
  | s_tableDrop_tbl_step {σ σ' alloc alloc' tbl tbl' col} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.step (.tableDrop tbl' col))
  | s_tableDrop_tbl_err {σ σ' alloc alloc' tbl col err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.err err optV)
  | s_tableDrop_col_step {σ σ' alloc alloc' tbl col col'} :
      isVal tbl = true →
      Step Δ D σ alloc col σ' alloc' (.step col') →
      Step Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.step (.tableDrop tbl col'))
  | s_tableDrop_col_err {σ σ' alloc alloc' tbl col err optV} :
      isVal tbl = true →
      Step Δ D σ alloc col σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableDrop tbl col) σ' alloc' (.err err optV)
  | s_tableDrop_ok {σ alloc id cols hintTys rows k outCols outHints outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableDrop cols hintTys rows k = .ok (outCols, outHints, outRows) →
      Step Δ D σ alloc (.tableDrop (.tableLit (some id) cols hintTys rows) (.lit (.str k)))
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols outHints outRows))
  | s_tableDrop_err {σ alloc id cols hintTys rows k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableDrop cols hintTys rows k = .error err →
      Step Δ D σ alloc (.tableDrop (.tableLit (some id) cols hintTys rows) (.lit (.str k)))
        σ alloc (.err err none)
  | s_tableRename_tbl_step {σ σ' alloc alloc' tbl tbl' oldCol newCol} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl' oldCol newCol))
  | s_tableRename_tbl_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_old_step {σ σ' alloc alloc' tbl oldCol oldCol' newCol} :
      isVal tbl = true →
      Step Δ D σ alloc oldCol σ' alloc' (.step oldCol') →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl oldCol' newCol))
  | s_tableRename_old_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      isVal tbl = true →
      Step Δ D σ alloc oldCol σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_new_step {σ σ' alloc alloc' tbl oldCol newCol newCol'} :
      isVal tbl = true →
      isVal oldCol = true →
      Step Δ D σ alloc newCol σ' alloc' (.step newCol') →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.step (.tableRename tbl oldCol newCol'))
  | s_tableRename_new_err {σ σ' alloc alloc' tbl oldCol newCol err optV} :
      isVal tbl = true →
      isVal oldCol = true →
      Step Δ D σ alloc newCol σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableRename tbl oldCol newCol) σ' alloc' (.err err optV)
  | s_tableRename_ok {σ alloc id cols hintTys rows kOld kNew outCols} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRename cols kOld kNew = .ok outCols →
      Step Δ D σ alloc (.tableRename (.tableLit (some id) cols hintTys rows) (.lit (.str kOld)) (.lit (.str kNew)))
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols hintTys rows))
  | s_tableRename_err {σ alloc id cols hintTys rows kOld kNew err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRename cols kOld kNew = .error err →
      Step Δ D σ alloc (.tableRename (.tableLit (some id) cols hintTys rows) (.lit (.str kOld)) (.lit (.str kNew)))
        σ alloc (.err err none)
  | s_tableSelect_tbl_step {σ σ' alloc alloc' tbl tbl' colsExprs} :
      Step Δ D σ alloc tbl σ' alloc' (.step tbl') →
      Step Δ D σ alloc (.tableSelect tbl colsExprs) σ' alloc' (.step (.tableSelect tbl' colsExprs))
  | s_tableSelect_tbl_err {σ σ' alloc alloc' tbl colsExprs err optV} :
      Step Δ D σ alloc tbl σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableSelect tbl colsExprs) σ' alloc' (.err err optV)
  | s_tableSelect_col_step {σ σ' alloc alloc' tbl vs e e' rest} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.tableSelect tbl (vs ++ e :: rest)) σ' alloc' (.step (.tableSelect tbl (vs ++ e' :: rest)))
  | s_tableSelect_col_err {σ σ' alloc alloc' tbl vs e rest err optV} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tableSelect tbl (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_tableSelect_ok {σ alloc id cols hintTys rows vs outCols outHints outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableSelect cols hintTys rows vs = .ok (outCols, outHints, outRows) →
      Step Δ D σ alloc (.tableSelect (.tableLit (some id) cols hintTys rows) vs)
        σ (alloc + 1) (.step (.tableLit (some alloc) outCols outHints outRows))
  | s_tableSelect_err {σ alloc id cols hintTys rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableSelect cols hintTys rows vs = .error err →
      Step Δ D σ alloc (.tableSelect (.tableLit (some id) cols hintTys rows) vs)
        σ alloc (.err err none)
  | s_allocRef_step {σ σ' alloc alloc' ty init init'} :
      Step Δ D σ alloc init σ' alloc' (.step init') →
      Step Δ D σ alloc (.allocRef ty init) σ' alloc' (.step (.allocRef ty init'))
  | s_allocRef_err {σ σ' alloc alloc' ty init err optV} :
      Step Δ D σ alloc init σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.allocRef ty init) σ' alloc' (.err err optV)
  | s_allocRef_val {σ alloc ty v} :
      isVal v = true →
      Step Δ D σ alloc (.allocRef ty v) (σ ++ [.refCell ty (some v)]) alloc (.step (.refVal σ.length))
  | s_allocUninit {σ alloc ty} :
      Step Δ D σ alloc (.allocUninit ty) (σ ++ [.refCell ty none]) alloc (.step (.refVal σ.length))
  | s_deref_step {σ σ' alloc alloc' e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.deref e) σ' alloc' (.step (.deref e'))
  | s_deref_err {σ σ' alloc alloc' e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.deref e) σ' alloc' (.err err optV)
  | s_deref_some {σ alloc loc cellTy v} :
      σ[loc]? = some (.refCell cellTy (some v)) →
      Step Δ D σ alloc (.deref (.refVal loc)) σ alloc (.step v)
  | s_deref_uninit {σ alloc loc cellTy} :
      σ[loc]? = some (.refCell cellTy none) →
      Step Δ D σ alloc (.deref (.refVal loc)) σ alloc (.err .uninitialized none)
  | s_setRef_ref_step {σ σ' alloc alloc' r r' val} :
      Step Δ D σ alloc r σ' alloc' (.step r') →
      Step Δ D σ alloc (.setRef r val) σ' alloc' (.step (.setRef r' val))
  | s_setRef_ref_err {σ σ' alloc alloc' r val err optV} :
      Step Δ D σ alloc r σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.setRef r val) σ' alloc' (.err err optV)
  | s_setRef_val_step {σ σ' alloc alloc' r val val'} :
      isVal r = true →
      Step Δ D σ alloc val σ' alloc' (.step val') →
      Step Δ D σ alloc (.setRef r val) σ' alloc' (.step (.setRef r val'))
  | s_setRef_val_err {σ σ' alloc alloc' r val err optV} :
      isVal r = true →
      Step Δ D σ alloc val σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.setRef r val) σ' alloc' (.err err optV)
  | s_setRef_ok {σ alloc loc cellTy opt v} :
      σ[loc]? = some (.refCell cellTy opt) →
      isVal v = true →
      Step Δ D σ alloc (.setRef (.refVal loc) v) (σ.set loc (.refCell cellTy (some v))) alloc (.step (.lit .nothing))
  | s_rawArrayLit_elem_step {σ σ' alloc alloc' elemTy vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.rawArrayLit elemTy (vs ++ e :: rest))
        σ' alloc' (.step (.rawArrayLit elemTy (vs ++ e' :: rest)))
  | s_rawArrayLit_elem_err {σ σ' alloc alloc' elemTy vs e rest err optV} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayLit elemTy (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_rawArrayLit_alloc {σ alloc elemTy vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc (.rawArrayLit elemTy vs) (σ ++ [.arrCell elemTy vs]) alloc (.step (.arrVal σ.length))
  | s_rawArrayOf_init_step {σ σ' alloc alloc' elemTy init init' count} :
      Step Δ D σ alloc init σ' alloc' (.step init') →
      Step Δ D σ alloc (.rawArrayOf elemTy init count) σ' alloc' (.step (.rawArrayOf elemTy init' count))
  | s_rawArrayOf_init_err {σ σ' alloc alloc' elemTy init count err optV} :
      Step Δ D σ alloc init σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayOf elemTy init count) σ' alloc' (.err err optV)
  | s_rawArrayOf_cnt_step {σ σ' alloc alloc' elemTy init count count'} :
      isVal init = true →
      Step Δ D σ alloc count σ' alloc' (.step count') →
      Step Δ D σ alloc (.rawArrayOf elemTy init count) σ' alloc' (.step (.rawArrayOf elemTy init count'))
  | s_rawArrayOf_cnt_err {σ σ' alloc alloc' elemTy init count err optV} :
      isVal init = true →
      Step Δ D σ alloc count σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayOf elemTy init count) σ' alloc' (.err err optV)
  | s_rawArrayOf_ok {σ alloc elemTy v nv cnt} :
      isVal v = true →
      checkExactNonNegCount nv = .ok cnt →
      Step Δ D σ alloc (.rawArrayOf elemTy v (.lit (.num nv)))
        (σ ++ [.arrCell elemTy (List.replicate cnt v)]) alloc (.step (.arrVal σ.length))
  | s_rawArrayOf_err {σ alloc elemTy v nv err} :
      isVal v = true →
      checkExactNonNegCount nv = .error err →
      Step Δ D σ alloc (.rawArrayOf elemTy v (.lit (.num nv))) σ alloc (.err err none)
  | s_rawArrayGet_arr_step {σ σ' alloc alloc' arr arr' idx} :
      Step Δ D σ alloc arr σ' alloc' (.step arr') →
      Step Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.step (.rawArrayGet arr' idx))
  | s_rawArrayGet_arr_err {σ σ' alloc alloc' arr idx err optV} :
      Step Δ D σ alloc arr σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.err err optV)
  | s_rawArrayGet_idx_step {σ σ' alloc alloc' arr idx idx'} :
      isVal arr = true →
      Step Δ D σ alloc idx σ' alloc' (.step idx') →
      Step Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.step (.rawArrayGet arr idx'))
  | s_rawArrayGet_idx_err {σ σ' alloc alloc' arr idx err optV} :
      isVal arr = true →
      Step Δ D σ alloc idx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayGet arr idx) σ' alloc' (.err err optV)
  | s_rawArrayGet_ok {σ alloc loc cellTy vs nv v} :
      σ[loc]? = some (.arrCell cellTy vs) →
      evalRawArrayGet vs nv = .ok v →
      Step Δ D σ alloc (.rawArrayGet (.arrVal loc) (.lit (.num nv))) σ alloc (.step v)
  | s_rawArrayGet_err {σ alloc loc cellTy vs nv err} :
      σ[loc]? = some (.arrCell cellTy vs) →
      evalRawArrayGet vs nv = .error err →
      Step Δ D σ alloc (.rawArrayGet (.arrVal loc) (.lit (.num nv))) σ alloc (.err err none)
  | s_rawArraySet_arr_step {σ σ' alloc alloc' arr arr' idx val} :
      Step Δ D σ alloc arr σ' alloc' (.step arr') →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr' idx val))
  | s_rawArraySet_arr_err {σ σ' alloc alloc' arr idx val err optV} :
      Step Δ D σ alloc arr σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_idx_step {σ σ' alloc alloc' arr idx idx' val} :
      isVal arr = true →
      Step Δ D σ alloc idx σ' alloc' (.step idx') →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr idx' val))
  | s_rawArraySet_idx_err {σ σ' alloc alloc' arr idx val err optV} :
      isVal arr = true →
      Step Δ D σ alloc idx σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_val_step {σ σ' alloc alloc' arr idx val val'} :
      isVal arr = true →
      isVal idx = true →
      Step Δ D σ alloc val σ' alloc' (.step val') →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.step (.rawArraySet arr idx val'))
  | s_rawArraySet_val_err {σ σ' alloc alloc' arr idx val err optV} :
      isVal arr = true →
      isVal idx = true →
      Step Δ D σ alloc val σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArraySet arr idx val) σ' alloc' (.err err optV)
  | s_rawArraySet_ok {σ alloc loc cellTy vs nv v i} :
      σ[loc]? = some (.arrCell cellTy vs) →
      isVal v = true →
      checkExactIndex nv vs.length = .ok i →
      Step Δ D σ alloc (.rawArraySet (.arrVal loc) (.lit (.num nv)) v)
        (σ.set loc (.arrCell cellTy (vs.set i v))) alloc (.step (.arrVal loc))
  | s_rawArraySet_err {σ alloc loc cellTy vs nv v err} :
      σ[loc]? = some (.arrCell cellTy vs) →
      isVal v = true →
      checkExactIndex nv vs.length = .error err →
      Step Δ D σ alloc (.rawArraySet (.arrVal loc) (.lit (.num nv)) v) σ alloc (.err err none)
  | s_rawArrayLen_step {σ σ' alloc alloc' arr arr'} :
      Step Δ D σ alloc arr σ' alloc' (.step arr') →
      Step Δ D σ alloc (.rawArrayLen arr) σ' alloc' (.step (.rawArrayLen arr'))
  | s_rawArrayLen_err {σ σ' alloc alloc' arr err optV} :
      Step Δ D σ alloc arr σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.rawArrayLen arr) σ' alloc' (.err err optV)
  | s_rawArrayLen_ok {σ alloc loc cellTy vs} :
      σ[loc]? = some (.arrCell cellTy vs) →
      Step Δ D σ alloc (.rawArrayLen (.arrVal loc))
        σ alloc (.step (.lit (.num (mkExact (Int.ofNat vs.length) 1))))
  | s_adtCtor_arg_step {σ σ' alloc alloc' adtId varIdx tyArgs optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest))
        σ' alloc' (.step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)))
  | s_adtCtor_arg_err {σ σ' alloc alloc' adtId varIdx tyArgs optId vs e rest err optV} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_adtCtor_alloc {σ alloc adtId varIdx tyArgs vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc (.adtCtor adtId varIdx tyArgs none vs)
        σ (alloc + 1) (.step (.adtCtor adtId varIdx tyArgs (some alloc) vs))
  | s_cases_step {σ σ' alloc alloc' adtId tyArgs retTy scrut scrut' branches elseBr} :
      Step Δ D σ alloc scrut σ' alloc' (.step scrut') →
      Step Δ D σ alloc (.cases_ adtId tyArgs retTy scrut branches elseBr)
        σ' alloc' (.step (.cases_ adtId tyArgs retTy scrut' branches elseBr))
  | s_cases_err {σ σ' alloc alloc' adtId tyArgs retTy scrut branches elseBr err optV} :
      Step Δ D σ alloc scrut σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.cases_ adtId tyArgs retTy scrut branches elseBr) σ' alloc' (.err err optV)
  | s_cases_match {σ alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseBr body} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = some body →
      Step Δ D σ alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr)
        σ alloc (.step (substList Δ vs body))
  | s_cases_else {σ alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseE} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = none →
      Step Δ D σ alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches (some elseE))
        σ alloc (.step elseE)
  | s_isAdt_step {σ σ' alloc alloc' adtId e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.isAdt adtId e) σ' alloc' (.step (.isAdt adtId e'))
  | s_isAdt_err {σ σ' alloc alloc' adtId e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.isAdt adtId e) σ' alloc' (.err err optV)
  | s_isAdt_val {σ alloc adtId v} :
      isVal v = true →
      Step Δ D σ alloc (.isAdt adtId v) σ alloc (.step (.lit (.bool (isAdtMatch adtId v))))
  | s_isVariant_step {σ σ' alloc alloc' adtId varIdx e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.isVariant adtId varIdx e) σ' alloc' (.step (.isVariant adtId varIdx e'))
  | s_isVariant_err {σ σ' alloc alloc' adtId varIdx e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.isVariant adtId varIdx e) σ' alloc' (.err err optV)
  | s_isVariant_val {σ alloc adtId varIdx v} :
      isVal v = true →
      Step Δ D σ alloc (.isVariant adtId varIdx v) σ alloc (.step (.lit (.bool (isVariantMatch adtId varIdx v))))
  | s_asTag_step {σ σ' alloc alloc' tag s s' elseE} :
      Step Δ D σ alloc s σ' alloc' (.step s') →
      Step Δ D σ alloc (.asTag tag s elseE) σ' alloc' (.step (.asTag tag s' elseE))
  | s_asTag_err {σ σ' alloc alloc' tag s elseE err optV} :
      Step Δ D σ alloc s σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.asTag tag s elseE) σ' alloc' (.err err optV)
  | s_asTag_hit {σ alloc tag v elseE w} :
      isVal v = true →
      extractGroundVal tag v = some w →
      Step Δ D σ alloc (.asTag tag v elseE) σ alloc (.step w)
  | s_asTag_miss {σ alloc tag v elseE} :
      isVal v = true →
      extractGroundVal tag v = none →
      Step Δ D σ alloc (.asTag tag v elseE) σ alloc (.step elseE)
  | s_app_fn_step {σ σ' alloc alloc' fn fn' args} :
      Step Δ D σ alloc fn σ' alloc' (.step fn') →
      Step Δ D σ alloc (.app fn args) σ' alloc' (.step (.app fn' args))
  | s_app_fn_err {σ σ' alloc alloc' fn args err optV} :
      Step Δ D σ alloc fn σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.app fn args) σ' alloc' (.err err optV)
  | s_app_arg_step {σ σ' alloc alloc' fn vs e e' rest} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.app fn (vs ++ e :: rest)) σ' alloc' (.step (.app fn (vs ++ e' :: rest)))
  | s_app_arg_err {σ σ' alloc alloc' fn vs e rest err optV} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.app fn (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_app_lam {σ alloc ps body vs} :
      (∀ v ∈ vs, isVal v = true) →
      vs.length = ps.length →
      Step Δ D σ alloc (.app (.lam ps body) vs) σ alloc (.step (substList Δ vs body))
  | s_app_recLam {σ alloc sig bodies idx pArgs pbs ps rt fbody vs} :
      (∀ v ∈ vs, isVal v = true) →
      sig.length = bodies.length →
      sig[idx]? = some (pbs, ps, rt) →
      bodies[idx]? = some fbody →
      pArgs.length = pbs.length →
      vs.length = ps.length →
      Step Δ D σ alloc (.app (.recLam sig bodies idx pArgs) vs)
        σ alloc (.step (substList Δ (vs ++ mkRecLams sig bodies) (applyPolyArgsExpr pbs pArgs fbody)))
  | s_prim_arg_step {σ σ' alloc alloc' p vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.primApp p (vs ++ e :: rest)) σ' alloc' (.step (.primApp p (vs ++ e' :: rest)))
  | s_prim_arg_err {σ σ' alloc alloc' p vs e rest err optV} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.primApp p (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_prim_ok {σ alloc p vs v'} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ σ p vs = some (.ok v') →
      Step Δ D σ alloc (.primApp p vs) σ alloc (.step v')
  | s_prim_err {σ alloc p vs err} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ σ p vs = some (.error err) →
      Step Δ D σ alloc (.primApp p vs) σ alloc (.err err none)
  | s_eqStep_arg_step {σ σ' alloc alloc' sId rId mId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.eqStep sId rId mId (vs ++ e :: rest))
        σ' alloc' (.step (.eqStep sId rId mId (vs ++ e' :: rest)))
  | s_eqStep_arg_err {σ σ' alloc alloc' sId rId mId vs e rest err optV} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.eqStep sId rId mId (vs ++ e :: rest)) σ' alloc' (.err err optV)
  | s_eqStep_ok {σ σ' alloc alloc' sId rId mId vs v'} :
      (∀ v ∈ vs, isVal v = true) →
      evalEqStep Δ D σ alloc sId rId mId vs = some (σ', alloc', .ok v') →
      Step Δ D σ alloc (.eqStep sId rId mId vs) σ' alloc' (.step v')
  | s_eqStep_err {σ alloc sId rId mId vs err} :
      (∀ v ∈ vs, isVal v = true) →
      evalEqStep Δ D σ alloc sId rId mId vs = some (σ, alloc, .error err) →
      Step Δ D σ alloc (.eqStep sId rId mId vs) σ alloc (.err err none)
  | s_let_step {σ σ' alloc alloc' ty val val' body} :
      Step Δ D σ alloc val σ' alloc' (.step val') →
      Step Δ D σ alloc (.let_ ty val body) σ' alloc' (.step (.let_ ty val' body))
  | s_let_err {σ σ' alloc alloc' ty val body err optV} :
      Step Δ D σ alloc val σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.let_ ty val body) σ' alloc' (.err err optV)
  | s_let_val {σ alloc ty v body} :
      isVal v = true →
      Step Δ D σ alloc (.let_ ty v body) σ alloc (.step (substList Δ [v] body))
  | s_if_step {σ σ' alloc alloc' cond cond' tBr eBr} :
      Step Δ D σ alloc cond σ' alloc' (.step cond') →
      Step Δ D σ alloc (.if_ cond tBr eBr) σ' alloc' (.step (.if_ cond' tBr eBr))
  | s_if_err {σ σ' alloc alloc' cond tBr eBr err optV} :
      Step Δ D σ alloc cond σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.if_ cond tBr eBr) σ' alloc' (.err err optV)
  | s_if_true {σ alloc tBr eBr} :
      Step Δ D σ alloc (.if_ (.lit (.bool true)) tBr eBr) σ alloc (.step tBr)
  | s_if_false {σ alloc tBr eBr} :
      Step Δ D σ alloc (.if_ (.lit (.bool false)) tBr eBr) σ alloc (.step eBr)
  | s_seq_step {σ σ' alloc alloc' e1 e1' e2} :
      Step Δ D σ alloc e1 σ' alloc' (.step e1') →
      Step Δ D σ alloc (.seq e1 e2) σ' alloc' (.step (.seq e1' e2))
  | s_seq_err {σ σ' alloc alloc' e1 e2 err optV} :
      Step Δ D σ alloc e1 σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.seq e1 e2) σ' alloc' (.err err optV)
  | s_seq_val {σ alloc v e2} :
      isVal v = true →
      Step Δ D σ alloc (.seq v e2) σ alloc (.step e2)
  | s_sub_step {σ σ' alloc alloc' e e' T} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.sub e T) σ' alloc' (.step (.sub e' T))
  | s_sub_err {σ σ' alloc alloc' e T err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.sub e T) σ' alloc' (.err err optV)
  | s_sub_val {σ alloc v T} :
      isVal v = true →
      Step Δ D σ alloc (.sub v T) σ alloc (.step v)
  | s_tryCatch_val {σ alloc v handler} :
      isVal v = true →
      Step Δ D σ alloc (.tryCatch v handler) σ alloc (.step v)
  | s_tryCatch_step {σ σ' alloc alloc' body body' handler} :
      Step Δ D σ alloc body σ' alloc' (.step body') →
      Step Δ D σ alloc (.tryCatch body handler) σ' alloc' (.step (.tryCatch body' handler))
  | s_tryCatch_host {σ σ' alloc alloc' body handler err optV} :
      err.isUncatchable = true →
      Step Δ D σ alloc body σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tryCatch body handler) σ' alloc' (.err err optV)
  | s_tryCatch_catch {σ σ' alloc alloc' body handler err optV} :
      err.isUncatchable = false →
      Step Δ D σ alloc body σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.tryCatch body handler) σ' alloc'
        (.step (.app handler [.lit (.str err.toWireName),
          match optV with | some v => v | none => .lit (.str err.toWireName)]))
  | s_raise_step {σ σ' alloc alloc' e e'} :
      Step Δ D σ alloc e σ' alloc' (.step e') →
      Step Δ D σ alloc (.raise e) σ' alloc' (.step (.raise e'))
  | s_raise_err {σ σ' alloc alloc' e err optV} :
      Step Δ D σ alloc e σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.raise e) σ' alloc' (.err err optV)
  | s_raise_val {σ alloc v} :
      isVal v = true →
      Step Δ D σ alloc (.raise v) σ alloc (.err .userRaise (some v))
  | s_refineCast_step {σ σ' alloc alloc' ty lbl val val' cond} :
      Step Δ D σ alloc val σ' alloc' (.step val') →
      Step Δ D σ alloc (.refineCast ty lbl val cond) σ' alloc' (.step (.refineCast ty lbl val' cond))
  | s_refineCast_err {σ σ' alloc alloc' ty lbl val cond err optV} :
      Step Δ D σ alloc val σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.refineCast ty lbl val cond) σ' alloc' (.err err optV)
  | s_refineCast_val {σ alloc ty lbl v cond} :
      isVal v = true →
      Step Δ D σ alloc (.refineCast ty lbl v cond) σ alloc (.step (.refineCheck ty lbl v (substList Δ [v] cond)))
  | s_refineCheck_step {σ σ' alloc alloc' ty lbl v cond cond'} :
      isVal v = true →
      Step Δ D σ alloc cond σ' alloc' (.step cond') →
      Step Δ D σ alloc (.refineCheck ty lbl v cond) σ' alloc' (.step (.refineCheck ty lbl v cond'))
  | s_refineCheck_err {σ σ' alloc alloc' ty lbl v cond err optV} :
      isVal v = true →
      Step Δ D σ alloc cond σ' alloc' (.err err optV) →
      Step Δ D σ alloc (.refineCheck ty lbl v cond) σ' alloc' (.err err optV)
  | s_refineCheck_true {σ alloc ty lbl v} :
      isVal v = true →
      Step Δ D σ alloc (.refineCheck ty lbl v (.lit (.bool true))) σ alloc (.step v)
  | s_refineCheck_false {σ alloc ty lbl v} :
      isVal v = true →
      Step Δ D σ alloc (.refineCheck ty lbl v (.lit (.bool false))) σ alloc
        (.err .predicateFailure (some (.lit (.str (predicateFailureMsg lbl)))))

end StaticPyret
