import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing
import StaticPyret.Checker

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
  | .methVal selfTy ps body =>
    .methVal (renameAll ρT ρK ρR selfTy) (renameAllList ρT ρK ρR ps) (renameAllExpr ρT ρK ρR body)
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
  | .getField e k => .getField (renameAllExpr ρT ρK ρR e) k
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
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (renameAllList ρT ρK ρR tyArgs) alloc (renameAllExprList ρT ρK ρR args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (renameAllList ρT ρK ρR tyArgs) (renameAll ρT ρK ρR retTy)
      (renameAllExpr ρT ρK ρR scrut) (renameAllExprBranches ρT ρK ρR branches)
      (renameAllExprOpt ρT ρK ρR elseBr)
  | .isAdt adtId e => .isAdt adtId (renameAllExpr ρT ρK ρR e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (renameAllExpr ρT ρK ρR e)
  | .app fn args => .app (renameAllExpr ρT ρK ρR fn) (renameAllExprList ρT ρK ρR args)
  | .primApp p args => .primApp p (renameAllExprList ρT ρK ρR args)
  | .let_ ty val body =>
    .let_ (renameAll ρT ρK ρR ty) (renameAllExpr ρT ρK ρR val) (renameAllExpr ρT ρK ρR body)
  | .if_ c t e =>
    .if_ (renameAllExpr ρT ρK ρR c) (renameAllExpr ρT ρK ρR t) (renameAllExpr ρT ρK ρR e)
  | .seq e1 e2 => .seq (renameAllExpr ρT ρK ρR e1) (renameAllExpr ρT ρK ρR e2)
  | .sub e ty => .sub (renameAllExpr ρT ρK ρR e) (renameAll ρT ρK ρR ty)
  | .raise e => .raise (renameAllExpr ρT ρK ρR e)

def renameAllExprList (ρT ρK ρR : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => renameAllExpr ρT ρK ρR e :: renameAllExprList ρT ρK ρR es

def renameAllExprFields (ρT ρK ρR : Nat → Nat) : List (String × Expr) → List (String × Expr)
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
  | .methVal selfTy ps body =>
    .methVal (substAll σT σK σR selfTy) (substAllList σT σK σR ps) (substAllExpr σT σK σR body)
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
  | .getField e k => .getField (substAllExpr σT σK σR e) k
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
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (substAllList σT σK σR tyArgs) alloc (substAllExprList σT σK σR args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (substAllList σT σK σR tyArgs) (substAll σT σK σR retTy)
      (substAllExpr σT σK σR scrut) (substAllExprBranches σT σK σR branches)
      (substAllExprOpt σT σK σR elseBr)
  | .isAdt adtId e => .isAdt adtId (substAllExpr σT σK σR e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (substAllExpr σT σK σR e)
  | .app fn args => .app (substAllExpr σT σK σR fn) (substAllExprList σT σK σR args)
  | .primApp p args => .primApp p (substAllExprList σT σK σR args)
  | .let_ ty val body =>
    .let_ (substAll σT σK σR ty) (substAllExpr σT σK σR val) (substAllExpr σT σK σR body)
  | .if_ c t e =>
    .if_ (substAllExpr σT σK σR c) (substAllExpr σT σK σR t) (substAllExpr σT σK σR e)
  | .seq e1 e2 => .seq (substAllExpr σT σK σR e1) (substAllExpr σT σK σR e2)
  | .sub e ty => .sub (substAllExpr σT σK σR e) (substAll σT σK σR ty)
  | .raise e => .raise (substAllExpr σT σK σR e)

def substAllExprList (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) : List Expr → List Expr
  | [] => []
  | e :: es => substAllExpr σT σK σR e :: substAllExprList σT σK σR es

def substAllExprFields (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    List (String × Expr) → List (String × Expr)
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
  | .methVal selfTy ps body =>
    .methVal selfTy ps (rename Δ (liftRen (ps.length + 1) ρ) body)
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
  | .getField e k => .getField (rename Δ ρ e) k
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
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (renameExprs Δ ρ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (rename Δ ρ scrut)
      (renameBranches Δ adtId ρ branches) (renameOpt Δ ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (rename Δ ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (rename Δ ρ e)
  | .app fn args => .app (rename Δ ρ fn) (renameExprs Δ ρ args)
  | .primApp p args => .primApp p (renameExprs Δ ρ args)
  | .let_ ty val body => .let_ ty (rename Δ ρ val) (rename Δ (liftRen 1 ρ) body)
  | .if_ c t e => .if_ (rename Δ ρ c) (rename Δ ρ t) (rename Δ ρ e)
  | .seq e1 e2 => .seq (rename Δ ρ e1) (rename Δ ρ e2)
  | .sub e ty => .sub (rename Δ ρ e) ty
  | .raise e => .raise (rename Δ ρ e)

def renameExprs (Δ : Adts) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => rename Δ ρ e :: renameExprs Δ ρ es

def renameFields (Δ : Adts) (ρ : Nat → Nat) : List (String × Expr) → List (String × Expr)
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
  | .methVal selfTy ps body =>
    .methVal selfTy ps (subst Δ (liftN Δ (ps.length + 1) σ) body)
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
  | .getField e k => .getField (subst Δ σ e) k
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
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (substExprs Δ σ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (subst Δ σ scrut)
      (substBranches Δ adtId σ branches) (substOpt Δ σ elseBr)
  | .isAdt adtId e => .isAdt adtId (subst Δ σ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (subst Δ σ e)
  | .app fn args => .app (subst Δ σ fn) (substExprs Δ σ args)
  | .primApp p args => .primApp p (substExprs Δ σ args)
  | .let_ ty val body => .let_ ty (subst Δ σ val) (subst Δ (liftN Δ 1 σ) body)
  | .if_ c t e => .if_ (subst Δ σ c) (subst Δ σ t) (subst Δ σ e)
  | .seq e1 e2 => .seq (subst Δ σ e1) (subst Δ σ e2)
  | .sub e ty => .sub (subst Δ σ e) ty
  | .raise e => .raise (subst Δ σ e)

def substExprs (Δ : Adts) (σ : Nat → Expr) : List Expr → List Expr
  | [] => []
  | e :: es => subst Δ σ e :: substExprs Δ σ es

def substFields (Δ : Adts) (σ : Nat → Expr) : List (String × Expr) → List (String × Expr)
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

def lookupFieldExpr : List (String × Expr) → String → Option Expr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupFieldExpr rest k

def findCasesBranch : List (Nat × Expr) → Nat → Option Expr
  | [], _ => none
  | (vIdx, body) :: rest, target =>
    if vIdx == target then some body else findCasesBranch rest target

def findMuBody (Δ : Adts) (recTy selfTy : Ty) : List Ty → Option Ty
  | [] => none
  | b :: rest =>
    if WfTy Δ 0 [] [] (.mu b) &&
       subCheck subCheckFuel (.mu b) selfTy &&
       subCheck subCheckFuel recTy (substTy0 (.mu b) b) then
      some (.mu b)
    else
      findMuBody Δ recTy selfTy rest

def substSelf (Δ : Adts) (selfVal : Expr) (arity : Nat) (body : Expr) : Expr :=
  subst Δ (liftN Δ arity (substEnv [selfVal])) body

def bindMethodSelf (Δ : Adts) (D : Defs) (recVal : Expr) (selfTy : Ty) (ps : List Ty) (body : Expr) : Expr :=
  match synthExpr Δ D 0 [] [] [] recVal with
  | .ok recTy =>
    if subCheck subCheckFuel recTy selfTy then
      .lam ps (substSelf Δ recVal ps.length body)
    else
      match findMuBody Δ recTy selfTy (extractMuBodies selfTy) with
      | some muTy => .lam ps (substSelf Δ (.fold muTy recVal) ps.length body)
      | none => .lam ps (.raise (.lit (.str "incompatible-self")))
  | .error _ =>
    .lam ps (.raise (.lit (.str "incompatible-self")))

def replaceRecExtendFields (Δ : Adts) (D : Defs) (baseRec : Expr) (uvs : List (String × Expr)) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, fv) :: rest =>
    let fv' :=
      match lookupFieldExpr uvs k with
      | some uv => uv
      | none =>
        match fv with
        | .methVal selfTy ps body => bindMethodSelf Δ D baseRec selfTy ps body
        | _ => fv
    (k, fv') :: replaceRecExtendFields Δ D baseRec uvs rest

def appendRecExtendFields (vfs : List (String × Expr)) :
    List (String × Expr) → List (String × Expr)
  | [] => []
  | (k, uv) :: rest =>
    match lookupFieldExpr vfs k with
    | some _ => appendRecExtendFields vfs rest
    | none => (k, uv) :: appendRecExtendFields vfs rest

def mergeRecExtend (Δ : Adts) (D : Defs) (baseRec : Expr) (vfs uvs : List (String × Expr)) :
    List (String × Expr) :=
  replaceRecExtendFields Δ D baseRec uvs vfs ++ appendRecExtendFields vfs uvs

def checkExactIndex (nv : NumVal) (len : Nat) : Except DynErr Nat :=
  match nv with
  | .rough _ => .error .domainError
  | .exact n d =>
    if d != 1 then .error .domainError
    else if n < 0 then .error .indexOutOfBounds
    else
      let idx := n.toNat
      if idx < len then .ok idx
      else .error .indexOutOfBounds

def findColIdx : List String → String → Option Nat
  | [], _ => none
  | c :: cs, target =>
    if c == target then some 0
    else
      match findColIdx cs target with
      | some j => some (j + 1)
      | none => none

def evalTableColIdxs (cols : List String) : List String → Option (List Nat)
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

def renameColNames (kOld kNew : String) : List String → List String
  | [] => []
  | c :: cs => (if c == kOld then kNew else c) :: renameColNames kOld kNew cs

def extractStrList : List Expr → Option (List String)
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

def evalRowColNameN (vfs : List (String × Expr)) (nv : NumVal) : Except DynErr String :=
  match checkExactIndex nv vfs.length with
  | .error err => .error err
  | .ok i =>
    match vfs[i]? with
    | some (c, _) => .ok c
    | none => .error .indexOutOfBounds

def evalTableColNameN (cols : List String) (nv : NumVal) : Except DynErr String :=
  match checkExactIndex nv cols.length with
  | .error err => .error err
  | .ok i =>
    match cols[i]? with
    | some c => .ok c
    | none => .error .indexOutOfBounds

def evalTableRowN (cols : List String) (rows : List (List Expr)) (nv : NumVal) :
    Except DynErr (List (String × Expr)) :=
  match checkExactIndex nv rows.length with
  | .error err => .error err
  | .ok i =>
    match rows[i]? with
    | some r => .ok (cols.zip r)
    | none => .error .indexOutOfBounds

def evalTableCell (cols : List String) (rows : List (List Expr)) (nv : NumVal) (k : String) :
    Except DynErr Expr :=
  match checkExactIndex nv rows.length with
  | .error err => .error err
  | .ok i =>
    match rows[i]?, findColIdx cols k with
    | some r, some j =>
      match r[j]? with
      | some cell => .ok cell
      | none => .error .indexOutOfBounds
    | _, none => .error .fieldNotFound
    | none, _ => .error .indexOutOfBounds

def evalTableCellIndex (cols : List String) (rows : List (List Expr)) (rnv cnv : NumVal) :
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

def evalTableRow (cols : List String) (vs : List Expr) : Except DynErr (List (String × Expr)) :=
  if cols.length == vs.length then .ok (cols.zip vs)
  else .error .domainError

def evalTableAddRow (cols : List String) (rows : List (List Expr)) (vfs : List (String × Expr)) :
    Except DynErr (List (List Expr)) :=
  if vfs.map Prod.fst == cols then .ok (rows ++ [vfs.map Prod.snd])
  else .error .domainError

def evalTableStack (cols1 : List String) (rows1 : List (List Expr))
    (cols2 : List String) (rows2 : List (List Expr)) : Except DynErr (List (List Expr)) :=
  if cols1.length != cols2.length then .error .domainError
  else
    match evalTableColIdxs cols2 cols1 with
    | none => .error .domainError
    | some perm =>
      match projectRows rows2 perm with
      | none => .error .domainError
      | some rows2' => .ok (rows1 ++ rows2')

def evalTableHConcat (cols1 : List String) (rows1 : List (List Expr))
    (cols2 : List String) (rows2 : List (List Expr)) : Except DynErr (List (List Expr)) :=
  if !(cols2.all (fun c => !(cols1.contains c))) then .error .domainError
  else
    match hconcatRows rows1 rows2 with
    | none => .error .domainError
    | some outRows => .ok outRows

def evalTableReplaceCol (cols : List String) (rows : List (List Expr)) (k : String)
    (vCols : List String) (vRows : List (List Expr)) : Except DynErr (List (List Expr)) :=
  match findColIdx cols k with
  | none => .error .fieldNotFound
  | some j =>
    if vCols.length != 1 then .error .domainError
    else
      match replaceColInRows j rows vRows with
      | none => .error .domainError
      | some outRows => .ok outRows

def evalTableDrop (cols : List String) (hintTys : List Ty) (rows : List (List Expr)) (k : String) :
    Except DynErr (List String × List Ty × List (List Expr)) :=
  match findColIdx cols k with
  | none => .error .fieldNotFound
  | some j => .ok (dropIdxList j cols, dropIdxList j hintTys, rows.map (dropIdxList j))

def evalTableRename (cols : List String) (kOld kNew : String) : Except DynErr (List String) :=
  if !(cols.contains kOld) then .error .fieldNotFound
  else if cols.contains kNew then .error .domainError
  else .ok (renameColNames kOld kNew cols)

def evalTableSelect (cols : List String) (rows : List (List Expr)) (vs : List Expr) :
    Except DynErr (List String × List (List Expr)) :=
  match extractStrList vs with
  | none => .error .domainError
  | some cs =>
    if cs.isEmpty || !(distinctStrings cs) then .error .domainError
    else
      match evalTableColIdxs cols cs with
      | none => .error .fieldNotFound
      | some idxs =>
        match projectRows rows idxs with
        | none => .error .domainError
        | some outRows => .ok (cs, outRows)

def isAdtMatch (adtId : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a _ _ (some _) _ => a == adtId
  | _ => false

def isVariantMatch (adtId varIdx : Nat) (v : Expr) : Bool :=
  match peelWrappers v with
  | .adtCtor a c _ (some _) _ => a == adtId && c == varIdx
  | _ => false

inductive StepOutcome where
  | step : Expr → StepOutcome
  | err  : DynErr → StepOutcome
  deriving Repr, BEq, Inhabited

inductive Step (Δ : Adts) (D : Defs) : Nat → Expr → Nat → StepOutcome → Prop where
  | s_gvar {alloc i d} :
      D[i]? = some d →
      Step Δ D alloc (.gvar i) alloc (.step d.body)
  | s_letrec {alloc sig bodies body} :
      Step Δ D alloc (.letrec sig bodies body) alloc (.step (substList Δ (mkRecLams sig bodies) body))
  | s_fold_step {alloc alloc' muTy e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.fold muTy e) alloc' (.step (.fold muTy e'))
  | s_fold_err {alloc alloc' muTy e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.fold muTy e) alloc' (.err err)
  | s_unfold_step {alloc alloc' e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.unfold e) alloc' (.step (.unfold e'))
  | s_unfold_err {alloc alloc' e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.unfold e) alloc' (.err err)
  | s_unfold_val {alloc muTy v} :
      isVal v = true →
      Step Δ D alloc (.unfold (.fold muTy v)) alloc (.step v)
  | s_tyApp_step {alloc alloc' e e' argTy} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tyApp e argTy) alloc' (.step (.tyApp e' argTy))
  | s_tyApp_err {alloc alloc' e argTy err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tyApp e argTy) alloc' (.err err)
  | s_tyApp_tyLam {alloc body argTy} :
      Step Δ D alloc (.tyApp (.tyLam body) argTy) alloc (.step (substTyExpr0 argTy body))
  | s_tyApp_recLam {alloc sig bodies idx pArgs argTy pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D alloc (.tyApp (.recLam sig bodies idx pArgs) argTy)
        alloc (.step (.recLam sig bodies idx (pArgs ++ [.ty argTy])))
  | s_keyApp_step {alloc alloc' e e' k} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.keyApp e k) alloc' (.step (.keyApp e' k))
  | s_keyApp_err {alloc alloc' e k err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.keyApp e k) alloc' (.err err)
  | s_keyApp_keyLam {alloc avoid body k} :
      Step Δ D alloc (.keyApp (.keyLam avoid body) k) alloc (.step (substKeyExpr0 k body))
  | s_keyApp_recLam {alloc sig bodies idx pArgs k pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D alloc (.keyApp (.recLam sig bodies idx pArgs) k)
        alloc (.step (.recLam sig bodies idx (pArgs ++ [.key k])))
  | s_rowApp_step {alloc alloc' e e' sch} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.rowApp e sch) alloc' (.step (.rowApp e' sch))
  | s_rowApp_err {alloc alloc' e sch err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.rowApp e sch) alloc' (.err err)
  | s_rowApp_rowLam {alloc avoid body sch} :
      Step Δ D alloc (.rowApp (.rowLam avoid body) sch) alloc (.step (substRowExpr0 sch body))
  | s_rowApp_recLam {alloc sig bodies idx pArgs sch pbs ps rt} :
      sig[idx]? = some (pbs, ps, rt) →
      pArgs.length < pbs.length →
      Step Δ D alloc (.rowApp (.recLam sig bodies idx pArgs) sch)
        alloc (.step (.recLam sig bodies idx (pArgs ++ [.row sch])))
  | s_tuple_elem_step {alloc alloc' optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tuple optId (vs ++ e :: rest)) alloc' (.step (.tuple optId (vs ++ e' :: rest)))
  | s_tuple_elem_err {alloc alloc' optId vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tuple optId (vs ++ e :: rest)) alloc' (.err err)
  | s_tuple_alloc {alloc vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc (.tuple none vs) (alloc + 1) (.step (.tuple (some alloc) vs))
  | s_tupleGet_step {alloc alloc' e e' idx} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tupleGet e idx) alloc' (.step (.tupleGet e' idx))
  | s_tupleGet_err {alloc alloc' e idx err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tupleGet e idx) alloc' (.err err)
  | s_tupleGet_val {alloc id vs idx v} :
      (∀ x ∈ vs, isVal x = true) →
      vs[idx]? = some v →
      Step Δ D alloc (.tupleGet (.tuple (some id) vs) idx) alloc (.step v)
  | s_record_field_step {alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.record optId (vfs ++ (k, e) :: rest))
        alloc' (.step (.record optId (vfs ++ (k, e') :: rest)))
  | s_record_field_err {alloc alloc' optId vfs k e rest err} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.record optId (vfs ++ (k, e) :: rest)) alloc' (.err err)
  | s_record_alloc {alloc vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.record none vfs) (alloc + 1) (.step (.record (some alloc) vfs))
  | s_recExtend_base_step {alloc alloc' base base' updates} :
      Step Δ D alloc base alloc' (.step base') →
      Step Δ D alloc (.recExtend base updates) alloc' (.step (.recExtend base' updates))
  | s_recExtend_base_err {alloc alloc' base updates err} :
      Step Δ D alloc base alloc' (.err err) →
      Step Δ D alloc (.recExtend base updates) alloc' (.err err)
  | s_recExtend_upd_step {alloc alloc' base uvs k e e' rest} :
      isVal base = true →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.recExtend base (uvs ++ (k, e) :: rest))
        alloc' (.step (.recExtend base (uvs ++ (k, e') :: rest)))
  | s_recExtend_upd_err {alloc alloc' base uvs k e rest err} :
      isVal base = true →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.recExtend base (uvs ++ (k, e) :: rest)) alloc' (.err err)
  | s_recExtend_val {alloc id vfs uvs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      (∀ p ∈ uvs, isVal p.2 = true) →
      Step Δ D alloc (.recExtend (.record (some id) vfs) uvs)
        (alloc + 1) (.step (.record (some alloc) (mergeRecExtend Δ D (.record (some id) vfs) vfs uvs)))
  | s_getField_step {alloc alloc' e e' k} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.getField e k) alloc' (.step (.getField e' k))
  | s_getField_err {alloc alloc' e k err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.getField e k) alloc' (.err err)
  | s_getField_meth {alloc id vfs k selfTy ps body} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some (.methVal selfTy ps body) →
      Step Δ D alloc (.getField (.record (some id) vfs) k)
        alloc (.step (bindMethodSelf Δ D (.record (some id) vfs) selfTy ps body))
  | s_getField_val {alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      (∀ selfTy ps body, fv ≠ .methVal selfTy ps body) →
      Step Δ D alloc (.getField (.record (some id) vfs) k) alloc (.step fv)
  | s_getField_missing {alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = none →
      Step Δ D alloc (.getField (.record (some id) vfs) k) alloc (.err .fieldNotFound)
  | s_rowLit_field_step {alloc alloc' optId vfs k e e' rest} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.rowLit optId (vfs ++ (k, e) :: rest))
        alloc' (.step (.rowLit optId (vfs ++ (k, e') :: rest)))
  | s_rowLit_field_err {alloc alloc' optId vfs k e rest err} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.rowLit optId (vfs ++ (k, e) :: rest)) alloc' (.err err)
  | s_rowLit_alloc {alloc vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.rowLit none vfs) (alloc + 1) (.step (.rowLit (some alloc) vfs))
  | s_rowLit1_col_step {alloc alloc' col col' val} :
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.rowLit1 col val) alloc' (.step (.rowLit1 col' val))
  | s_rowLit1_col_err {alloc alloc' col val err} :
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.rowLit1 col val) alloc' (.err err)
  | s_rowLit1_val_step {alloc alloc' col val val'} :
      isVal col = true →
      Step Δ D alloc val alloc' (.step val') →
      Step Δ D alloc (.rowLit1 col val) alloc' (.step (.rowLit1 col val'))
  | s_rowLit1_val_err {alloc alloc' col val err} :
      isVal col = true →
      Step Δ D alloc val alloc' (.err err) →
      Step Δ D alloc (.rowLit1 col val) alloc' (.err err)
  | s_rowLit1_alloc {alloc s v} :
      isVal v = true →
      Step Δ D alloc (.rowLit1 (.lit (.str s)) v) (alloc + 1) (.step (.rowLit (some alloc) [(s, v)]))
  | s_rowGet_row_step {alloc alloc' row row' col} :
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.rowGet row col) alloc' (.step (.rowGet row' col))
  | s_rowGet_row_err {alloc alloc' row col err} :
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.rowGet row col) alloc' (.err err)
  | s_rowGet_col_step {alloc alloc' row col col'} :
      isVal row = true →
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.rowGet row col) alloc' (.step (.rowGet row col'))
  | s_rowGet_col_err {alloc alloc' row col err} :
      isVal row = true →
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.rowGet row col) alloc' (.err err)
  | s_rowGet_val {alloc id vfs k fv} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = some fv →
      Step Δ D alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) alloc (.step fv)
  | s_rowGet_missing {alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      lookupFieldExpr vfs k = none →
      Step Δ D alloc (.rowGet (.rowLit (some id) vfs) (.lit (.str k))) alloc (.err .fieldNotFound)
  | s_rowHas_row_step {alloc alloc' row row' col} :
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.rowHas row col) alloc' (.step (.rowHas row' col))
  | s_rowHas_row_err {alloc alloc' row col err} :
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.rowHas row col) alloc' (.err err)
  | s_rowHas_col_step {alloc alloc' row col col'} :
      isVal row = true →
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.rowHas row col) alloc' (.step (.rowHas row col'))
  | s_rowHas_col_err {alloc alloc' row col err} :
      isVal row = true →
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.rowHas row col) alloc' (.err err)
  | s_rowHas_val {alloc id vfs k} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.rowHas (.rowLit (some id) vfs) (.lit (.str k)))
        alloc (.step (.lit (.bool (lookupFieldExpr vfs k).isSome)))
  | s_rowColCount_step {alloc alloc' row row'} :
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.rowColCount row) alloc' (.step (.rowColCount row'))
  | s_rowColCount_err {alloc alloc' row err} :
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.rowColCount row) alloc' (.err err)
  | s_rowColCount_val {alloc id vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.rowColCount (.rowLit (some id) vfs))
        alloc (.step (.lit (.num (mkExact (Int.ofNat vfs.length) 1))))
  | s_rowColNameN_row_step {alloc alloc' row row' idx} :
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.rowColNameN row idx) alloc' (.step (.rowColNameN row' idx))
  | s_rowColNameN_row_err {alloc alloc' row idx err} :
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.rowColNameN row idx) alloc' (.err err)
  | s_rowColNameN_idx_step {alloc alloc' row idx idx'} :
      isVal row = true →
      Step Δ D alloc idx alloc' (.step idx') →
      Step Δ D alloc (.rowColNameN row idx) alloc' (.step (.rowColNameN row idx'))
  | s_rowColNameN_idx_err {alloc alloc' row idx err} :
      isVal row = true →
      Step Δ D alloc idx alloc' (.err err) →
      Step Δ D alloc (.rowColNameN row idx) alloc' (.err err)
  | s_rowColNameN_ok {alloc id vfs nv c} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalRowColNameN vfs nv = .ok c →
      Step Δ D alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        alloc (.step (.lit (.str c)))
  | s_rowColNameN_err {alloc id vfs nv err} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalRowColNameN vfs nv = .error err →
      Step Δ D alloc (.rowColNameN (.rowLit (some id) vfs) (.lit (.num nv)))
        alloc (.err err)
  | s_tableLit_cell_step {alloc alloc' optId cols hintTys vrows vs e e' restCells restRows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tableLit optId cols hintTys (vrows ++ (vs ++ e :: restCells) :: restRows))
        alloc' (.step (.tableLit optId cols hintTys (vrows ++ (vs ++ e' :: restCells) :: restRows)))
  | s_tableLit_cell_err {alloc alloc' optId cols hintTys vrows vs e restCells restRows err} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tableLit optId cols hintTys (vrows ++ (vs ++ e :: restCells) :: restRows))
        alloc' (.err err)
  | s_tableLit_alloc {alloc cols hintTys vrows} :
      (∀ r ∈ vrows, ∀ v ∈ r, isVal v = true) →
      Step Δ D alloc (.tableLit none cols hintTys vrows)
        (alloc + 1) (.step (.tableLit (some alloc) cols hintTys vrows))
  | s_tableEmpty1_step {alloc alloc' col col' valTy} :
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.tableEmpty1 col valTy) alloc' (.step (.tableEmpty1 col' valTy))
  | s_tableEmpty1_err {alloc alloc' col valTy err} :
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.tableEmpty1 col valTy) alloc' (.err err)
  | s_tableEmpty1_val {alloc s valTy} :
      Step Δ D alloc (.tableEmpty1 (.lit (.str s)) valTy)
        (alloc + 1) (.step (.tableLit (some alloc) [s] [valTy] []))
  | s_tableEmptyFromRow_step {alloc alloc' row row'} :
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.tableEmptyFromRow row) alloc' (.step (.tableEmptyFromRow row'))
  | s_tableEmptyFromRow_err {alloc alloc' row err} :
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.tableEmptyFromRow row) alloc' (.err err)
  | s_tableEmptyFromRow_val {alloc id vfs} :
      (∀ p ∈ vfs, isVal p.2 = true) →
      Step Δ D alloc (.tableEmptyFromRow (.rowLit (some id) vfs))
        (alloc + 1) (.step (.tableLit (some alloc) (vfs.map Prod.fst) (List.replicate vfs.length .top) []))
  | s_tableLen_step {alloc alloc' tbl tbl'} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableLen tbl) alloc' (.step (.tableLen tbl'))
  | s_tableLen_err {alloc alloc' tbl err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableLen tbl) alloc' (.err err)
  | s_tableLen_val {alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D alloc (.tableLen (.tableLit (some id) cols hintTys rows))
        alloc (.step (.lit (.num (mkExact (Int.ofNat rows.length) 1))))
  | s_tableColCount_step {alloc alloc' tbl tbl'} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableColCount tbl) alloc' (.step (.tableColCount tbl'))
  | s_tableColCount_err {alloc alloc' tbl err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableColCount tbl) alloc' (.err err)
  | s_tableColCount_val {alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D alloc (.tableColCount (.tableLit (some id) cols hintTys rows))
        alloc (.step (.lit (.num (mkExact (Int.ofNat cols.length) 1))))
  | s_tableColNameN_tbl_step {alloc alloc' tbl tbl' idx} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableColNameN tbl idx) alloc' (.step (.tableColNameN tbl' idx))
  | s_tableColNameN_tbl_err {alloc alloc' tbl idx err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableColNameN tbl idx) alloc' (.err err)
  | s_tableColNameN_idx_step {alloc alloc' tbl idx idx'} :
      isVal tbl = true →
      Step Δ D alloc idx alloc' (.step idx') →
      Step Δ D alloc (.tableColNameN tbl idx) alloc' (.step (.tableColNameN tbl idx'))
  | s_tableColNameN_idx_err {alloc alloc' tbl idx err} :
      isVal tbl = true →
      Step Δ D alloc idx alloc' (.err err) →
      Step Δ D alloc (.tableColNameN tbl idx) alloc' (.err err)
  | s_tableColNameN_ok {alloc id cols hintTys rows nv c} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableColNameN cols nv = .ok c →
      Step Δ D alloc (.tableColNameN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        alloc (.step (.lit (.str c)))
  | s_tableColNameN_err {alloc id cols hintTys rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableColNameN cols nv = .error err →
      Step Δ D alloc (.tableColNameN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        alloc (.err err)
  | s_tableRowN_tbl_step {alloc alloc' tbl tbl' idx} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableRowN tbl idx) alloc' (.step (.tableRowN tbl' idx))
  | s_tableRowN_tbl_err {alloc alloc' tbl idx err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableRowN tbl idx) alloc' (.err err)
  | s_tableRowN_idx_step {alloc alloc' tbl idx idx'} :
      isVal tbl = true →
      Step Δ D alloc idx alloc' (.step idx') →
      Step Δ D alloc (.tableRowN tbl idx) alloc' (.step (.tableRowN tbl idx'))
  | s_tableRowN_idx_err {alloc alloc' tbl idx err} :
      isVal tbl = true →
      Step Δ D alloc idx alloc' (.err err) →
      Step Δ D alloc (.tableRowN tbl idx) alloc' (.err err)
  | s_tableRowN_ok {alloc id cols hintTys rows nv outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRowN cols rows nv = .ok outFs →
      Step Δ D alloc (.tableRowN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRowN_err {alloc id cols hintTys rows nv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRowN cols rows nv = .error err →
      Step Δ D alloc (.tableRowN (.tableLit (some id) cols hintTys rows) (.lit (.num nv)))
        alloc (.err err)
  | s_tableCell_tbl_step {alloc alloc' tbl tbl' rowIdx col} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.step (.tableCell tbl' rowIdx col))
  | s_tableCell_tbl_err {alloc alloc' tbl rowIdx col err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.err err)
  | s_tableCell_ridx_step {alloc alloc' tbl rowIdx rowIdx' col} :
      isVal tbl = true →
      Step Δ D alloc rowIdx alloc' (.step rowIdx') →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.step (.tableCell tbl rowIdx' col))
  | s_tableCell_ridx_err {alloc alloc' tbl rowIdx col err} :
      isVal tbl = true →
      Step Δ D alloc rowIdx alloc' (.err err) →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.err err)
  | s_tableCell_col_step {alloc alloc' tbl rowIdx col col'} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.step (.tableCell tbl rowIdx col'))
  | s_tableCell_col_err {alloc alloc' tbl rowIdx col err} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.tableCell tbl rowIdx col) alloc' (.err err)
  | s_tableCell_ok {alloc id cols hintTys rows nv k cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCell cols rows nv k = .ok cell →
      Step Δ D alloc (.tableCell (.tableLit (some id) cols hintTys rows) (.lit (.num nv)) (.lit (.str k)))
        alloc (.step cell)
  | s_tableCell_err {alloc id cols hintTys rows nv k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCell cols rows nv k = .error err →
      Step Δ D alloc (.tableCell (.tableLit (some id) cols hintTys rows) (.lit (.num nv)) (.lit (.str k)))
        alloc (.err err)
  | s_tableCellIndex_tbl_step {alloc alloc' tbl tbl' rowIdx colIdx} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.step (.tableCellIndex tbl' rowIdx colIdx))
  | s_tableCellIndex_tbl_err {alloc alloc' tbl rowIdx colIdx err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.err err)
  | s_tableCellIndex_ridx_step {alloc alloc' tbl rowIdx rowIdx' colIdx} :
      isVal tbl = true →
      Step Δ D alloc rowIdx alloc' (.step rowIdx') →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.step (.tableCellIndex tbl rowIdx' colIdx))
  | s_tableCellIndex_ridx_err {alloc alloc' tbl rowIdx colIdx err} :
      isVal tbl = true →
      Step Δ D alloc rowIdx alloc' (.err err) →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.err err)
  | s_tableCellIndex_cidx_step {alloc alloc' tbl rowIdx colIdx colIdx'} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D alloc colIdx alloc' (.step colIdx') →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.step (.tableCellIndex tbl rowIdx colIdx'))
  | s_tableCellIndex_cidx_err {alloc alloc' tbl rowIdx colIdx err} :
      isVal tbl = true →
      isVal rowIdx = true →
      Step Δ D alloc colIdx alloc' (.err err) →
      Step Δ D alloc (.tableCellIndex tbl rowIdx colIdx) alloc' (.err err)
  | s_tableCellIndex_ok {alloc id cols hintTys rows rnv cnv cell} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCellIndex cols rows rnv cnv = .ok cell →
      Step Δ D alloc (.tableCellIndex (.tableLit (some id) cols hintTys rows) (.lit (.num rnv)) (.lit (.num cnv)))
        alloc (.step cell)
  | s_tableCellIndex_err {alloc id cols hintTys rows rnv cnv err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableCellIndex cols rows rnv cnv = .error err →
      Step Δ D alloc (.tableCellIndex (.tableLit (some id) cols hintTys rows) (.lit (.num rnv)) (.lit (.num cnv)))
        alloc (.err err)
  | s_tableRow_tbl_step {alloc alloc' tbl tbl' args} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableRow tbl args) alloc' (.step (.tableRow tbl' args))
  | s_tableRow_tbl_err {alloc alloc' tbl args err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableRow tbl args) alloc' (.err err)
  | s_tableRow_arg_step {alloc alloc' tbl vs e e' rest} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tableRow tbl (vs ++ e :: rest)) alloc' (.step (.tableRow tbl (vs ++ e' :: rest)))
  | s_tableRow_arg_err {alloc alloc' tbl vs e rest err} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tableRow tbl (vs ++ e :: rest)) alloc' (.err err)
  | s_tableRow_ok {alloc id cols hintTys rows vs outFs} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableRow cols vs = .ok outFs →
      Step Δ D alloc (.tableRow (.tableLit (some id) cols hintTys rows) vs)
        (alloc + 1) (.step (.rowLit (some alloc) outFs))
  | s_tableRow_err {alloc id cols hintTys rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableRow cols vs = .error err →
      Step Δ D alloc (.tableRow (.tableLit (some id) cols hintTys rows) vs)
        alloc (.err err)
  | s_tableEmpty_step {alloc alloc' tbl tbl'} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableEmpty tbl) alloc' (.step (.tableEmpty tbl'))
  | s_tableEmpty_err {alloc alloc' tbl err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableEmpty tbl) alloc' (.err err)
  | s_tableEmpty_val {alloc id cols hintTys rows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      Step Δ D alloc (.tableEmpty (.tableLit (some id) cols hintTys rows))
        (alloc + 1) (.step (.tableLit (some alloc) cols hintTys []))
  | s_tableAddRow_tbl_step {alloc alloc' tbl tbl' row} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableAddRow tbl row) alloc' (.step (.tableAddRow tbl' row))
  | s_tableAddRow_tbl_err {alloc alloc' tbl row err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableAddRow tbl row) alloc' (.err err)
  | s_tableAddRow_row_step {alloc alloc' tbl row row'} :
      isVal tbl = true →
      Step Δ D alloc row alloc' (.step row') →
      Step Δ D alloc (.tableAddRow tbl row) alloc' (.step (.tableAddRow tbl row'))
  | s_tableAddRow_row_err {alloc alloc' tbl row err} :
      isVal tbl = true →
      Step Δ D alloc row alloc' (.err err) →
      Step Δ D alloc (.tableAddRow tbl row) alloc' (.err err)
  | s_tableAddRow_ok {alloc id1 cols hintTys rows id2 vfs outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalTableAddRow cols rows vfs = .ok outRows →
      Step Δ D alloc (.tableAddRow (.tableLit (some id1) cols hintTys rows) (.rowLit (some id2) vfs))
        (alloc + 1) (.step (.tableLit (some alloc) cols hintTys outRows))
  | s_tableAddRow_err {alloc id1 cols hintTys rows id2 vfs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ p ∈ vfs, isVal p.2 = true) →
      evalTableAddRow cols rows vfs = .error err →
      Step Δ D alloc (.tableAddRow (.tableLit (some id1) cols hintTys rows) (.rowLit (some id2) vfs))
        alloc (.err err)
  | s_tableStack_t1_step {alloc alloc' t1 t1' t2} :
      Step Δ D alloc t1 alloc' (.step t1') →
      Step Δ D alloc (.tableStack t1 t2) alloc' (.step (.tableStack t1' t2))
  | s_tableStack_t1_err {alloc alloc' t1 t2 err} :
      Step Δ D alloc t1 alloc' (.err err) →
      Step Δ D alloc (.tableStack t1 t2) alloc' (.err err)
  | s_tableStack_t2_step {alloc alloc' t1 t2 t2'} :
      isVal t1 = true →
      Step Δ D alloc t2 alloc' (.step t2') →
      Step Δ D alloc (.tableStack t1 t2) alloc' (.step (.tableStack t1 t2'))
  | s_tableStack_t2_err {alloc alloc' t1 t2 err} :
      isVal t1 = true →
      Step Δ D alloc t2 alloc' (.err err) →
      Step Δ D alloc (.tableStack t1 t2) alloc' (.err err)
  | s_tableStack_ok {alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableStack cols1 rows1 cols2 rows2 = .ok outRows →
      Step Δ D alloc (.tableStack (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        (alloc + 1) (.step (.tableLit (some alloc) cols1 hint1 outRows))
  | s_tableStack_err {alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableStack cols1 rows1 cols2 rows2 = .error err →
      Step Δ D alloc (.tableStack (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        alloc (.err err)
  | s_tableHConcat_t1_step {alloc alloc' t1 t1' t2} :
      Step Δ D alloc t1 alloc' (.step t1') →
      Step Δ D alloc (.tableHConcat t1 t2) alloc' (.step (.tableHConcat t1' t2))
  | s_tableHConcat_t1_err {alloc alloc' t1 t2 err} :
      Step Δ D alloc t1 alloc' (.err err) →
      Step Δ D alloc (.tableHConcat t1 t2) alloc' (.err err)
  | s_tableHConcat_t2_step {alloc alloc' t1 t2 t2'} :
      isVal t1 = true →
      Step Δ D alloc t2 alloc' (.step t2') →
      Step Δ D alloc (.tableHConcat t1 t2) alloc' (.step (.tableHConcat t1 t2'))
  | s_tableHConcat_t2_err {alloc alloc' t1 t2 err} :
      isVal t1 = true →
      Step Δ D alloc t2 alloc' (.err err) →
      Step Δ D alloc (.tableHConcat t1 t2) alloc' (.err err)
  | s_tableHConcat_ok {alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 outRows} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows →
      Step Δ D alloc (.tableHConcat (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        (alloc + 1) (.step (.tableLit (some alloc) (cols1 ++ cols2) (hint1 ++ hint2) outRows))
  | s_tableHConcat_err {alloc id1 cols1 hint1 rows1 id2 cols2 hint2 rows2 err} :
      (∀ r ∈ rows1, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ rows2, ∀ v ∈ r, isVal v = true) →
      evalTableHConcat cols1 rows1 cols2 rows2 = .error err →
      Step Δ D alloc (.tableHConcat (.tableLit (some id1) cols1 hint1 rows1) (.tableLit (some id2) cols2 hint2 rows2))
        alloc (.err err)
  | s_tableReplaceCol_tbl_step {alloc alloc' tbl tbl' col valsTbl} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.step (.tableReplaceCol tbl' col valsTbl))
  | s_tableReplaceCol_tbl_err {alloc alloc' tbl col valsTbl err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.err err)
  | s_tableReplaceCol_col_step {alloc alloc' tbl col col' valsTbl} :
      isVal tbl = true →
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.step (.tableReplaceCol tbl col' valsTbl))
  | s_tableReplaceCol_col_err {alloc alloc' tbl col valsTbl err} :
      isVal tbl = true →
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.err err)
  | s_tableReplaceCol_vals_step {alloc alloc' tbl col valsTbl valsTbl'} :
      isVal tbl = true →
      isVal col = true →
      Step Δ D alloc valsTbl alloc' (.step valsTbl') →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.step (.tableReplaceCol tbl col valsTbl'))
  | s_tableReplaceCol_vals_err {alloc alloc' tbl col valsTbl err} :
      isVal tbl = true →
      isVal col = true →
      Step Δ D alloc valsTbl alloc' (.err err) →
      Step Δ D alloc (.tableReplaceCol tbl col valsTbl) alloc' (.err err)
  | s_tableReplaceCol_ok {alloc id1 cols hintTys rows k id2 vCols vHints vRows outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isVal v = true) →
      evalTableReplaceCol cols rows k vCols vRows = .ok outRows →
      Step Δ D alloc (.tableReplaceCol (.tableLit (some id1) cols hintTys rows) (.lit (.str k)) (.tableLit (some id2) vCols vHints vRows))
        (alloc + 1) (.step (.tableLit (some alloc) cols hintTys outRows))
  | s_tableReplaceCol_err {alloc id1 cols hintTys rows k id2 vCols vHints vRows err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ r ∈ vRows, ∀ v ∈ r, isVal v = true) →
      evalTableReplaceCol cols rows k vCols vRows = .error err →
      Step Δ D alloc (.tableReplaceCol (.tableLit (some id1) cols hintTys rows) (.lit (.str k)) (.tableLit (some id2) vCols vHints vRows))
        alloc (.err err)
  | s_tableDrop_tbl_step {alloc alloc' tbl tbl' col} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableDrop tbl col) alloc' (.step (.tableDrop tbl' col))
  | s_tableDrop_tbl_err {alloc alloc' tbl col err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableDrop tbl col) alloc' (.err err)
  | s_tableDrop_col_step {alloc alloc' tbl col col'} :
      isVal tbl = true →
      Step Δ D alloc col alloc' (.step col') →
      Step Δ D alloc (.tableDrop tbl col) alloc' (.step (.tableDrop tbl col'))
  | s_tableDrop_col_err {alloc alloc' tbl col err} :
      isVal tbl = true →
      Step Δ D alloc col alloc' (.err err) →
      Step Δ D alloc (.tableDrop tbl col) alloc' (.err err)
  | s_tableDrop_ok {alloc id cols hintTys rows k outCols outHints outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableDrop cols hintTys rows k = .ok (outCols, outHints, outRows) →
      Step Δ D alloc (.tableDrop (.tableLit (some id) cols hintTys rows) (.lit (.str k)))
        (alloc + 1) (.step (.tableLit (some alloc) outCols outHints outRows))
  | s_tableDrop_err {alloc id cols hintTys rows k err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableDrop cols hintTys rows k = .error err →
      Step Δ D alloc (.tableDrop (.tableLit (some id) cols hintTys rows) (.lit (.str k)))
        alloc (.err err)
  | s_tableRename_tbl_step {alloc alloc' tbl tbl' oldCol newCol} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.step (.tableRename tbl' oldCol newCol))
  | s_tableRename_tbl_err {alloc alloc' tbl oldCol newCol err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.err err)
  | s_tableRename_old_step {alloc alloc' tbl oldCol oldCol' newCol} :
      isVal tbl = true →
      Step Δ D alloc oldCol alloc' (.step oldCol') →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.step (.tableRename tbl oldCol' newCol))
  | s_tableRename_old_err {alloc alloc' tbl oldCol newCol err} :
      isVal tbl = true →
      Step Δ D alloc oldCol alloc' (.err err) →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.err err)
  | s_tableRename_new_step {alloc alloc' tbl oldCol newCol newCol'} :
      isVal tbl = true →
      isVal oldCol = true →
      Step Δ D alloc newCol alloc' (.step newCol') →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.step (.tableRename tbl oldCol newCol'))
  | s_tableRename_new_err {alloc alloc' tbl oldCol newCol err} :
      isVal tbl = true →
      isVal oldCol = true →
      Step Δ D alloc newCol alloc' (.err err) →
      Step Δ D alloc (.tableRename tbl oldCol newCol) alloc' (.err err)
  | s_tableRename_ok {alloc id cols hintTys rows kOld kNew outCols} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRename cols kOld kNew = .ok outCols →
      Step Δ D alloc (.tableRename (.tableLit (some id) cols hintTys rows) (.lit (.str kOld)) (.lit (.str kNew)))
        (alloc + 1) (.step (.tableLit (some alloc) outCols hintTys rows))
  | s_tableRename_err {alloc id cols hintTys rows kOld kNew err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      evalTableRename cols kOld kNew = .error err →
      Step Δ D alloc (.tableRename (.tableLit (some id) cols hintTys rows) (.lit (.str kOld)) (.lit (.str kNew)))
        alloc (.err err)
  | s_tableSelect_tbl_step {alloc alloc' tbl tbl' colsExprs} :
      Step Δ D alloc tbl alloc' (.step tbl') →
      Step Δ D alloc (.tableSelect tbl colsExprs) alloc' (.step (.tableSelect tbl' colsExprs))
  | s_tableSelect_tbl_err {alloc alloc' tbl colsExprs err} :
      Step Δ D alloc tbl alloc' (.err err) →
      Step Δ D alloc (.tableSelect tbl colsExprs) alloc' (.err err)
  | s_tableSelect_col_step {alloc alloc' tbl vs e e' rest} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.tableSelect tbl (vs ++ e :: rest)) alloc' (.step (.tableSelect tbl (vs ++ e' :: rest)))
  | s_tableSelect_col_err {alloc alloc' tbl vs e rest err} :
      isVal tbl = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.tableSelect tbl (vs ++ e :: rest)) alloc' (.err err)
  | s_tableSelect_ok {alloc id cols hintTys rows vs outCols outRows} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableSelect cols rows vs = .ok (outCols, outRows) →
      Step Δ D alloc (.tableSelect (.tableLit (some id) cols hintTys rows) vs)
        (alloc + 1) (.step (.tableLit (some alloc) outCols (List.replicate outCols.length .top) outRows))
  | s_tableSelect_err {alloc id cols hintTys rows vs err} :
      (∀ r ∈ rows, ∀ v ∈ r, isVal v = true) →
      (∀ v ∈ vs, isVal v = true) →
      evalTableSelect cols rows vs = .error err →
      Step Δ D alloc (.tableSelect (.tableLit (some id) cols hintTys rows) vs)
        alloc (.err err)
  | s_adtCtor_arg_step {alloc alloc' adtId varIdx tyArgs optId vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest))
        alloc' (.step (.adtCtor adtId varIdx tyArgs optId (vs ++ e' :: rest)))
  | s_adtCtor_arg_err {alloc alloc' adtId varIdx tyArgs optId vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs optId (vs ++ e :: rest)) alloc' (.err err)
  | s_adtCtor_alloc {alloc adtId varIdx tyArgs vs} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc (.adtCtor adtId varIdx tyArgs none vs)
        (alloc + 1) (.step (.adtCtor adtId varIdx tyArgs (some alloc) vs))
  | s_cases_step {alloc alloc' adtId tyArgs retTy scrut scrut' branches elseBr} :
      Step Δ D alloc scrut alloc' (.step scrut') →
      Step Δ D alloc (.cases_ adtId tyArgs retTy scrut branches elseBr)
        alloc' (.step (.cases_ adtId tyArgs retTy scrut' branches elseBr))
  | s_cases_err {alloc alloc' adtId tyArgs retTy scrut branches elseBr err} :
      Step Δ D alloc scrut alloc' (.err err) →
      Step Δ D alloc (.cases_ adtId tyArgs retTy scrut branches elseBr) alloc' (.err err)
  | s_cases_match {alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseBr body} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = some body →
      Step Δ D alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches elseBr)
        alloc (.step (substList Δ vs body))
  | s_cases_else {alloc adtId tyArgs retTy cAdtId varIdx cTyArgs id vs branches elseE} :
      (∀ v ∈ vs, isVal v = true) →
      findCasesBranch branches varIdx = none →
      Step Δ D alloc
        (.cases_ adtId tyArgs retTy (.adtCtor cAdtId varIdx cTyArgs (some id) vs) branches (some elseE))
        alloc (.step elseE)
  | s_isAdt_step {alloc alloc' adtId e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.isAdt adtId e) alloc' (.step (.isAdt adtId e'))
  | s_isAdt_err {alloc alloc' adtId e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.isAdt adtId e) alloc' (.err err)
  | s_isAdt_val {alloc adtId v} :
      isVal v = true →
      Step Δ D alloc (.isAdt adtId v) alloc (.step (.lit (.bool (isAdtMatch adtId v))))
  | s_isVariant_step {alloc alloc' adtId varIdx e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.isVariant adtId varIdx e) alloc' (.step (.isVariant adtId varIdx e'))
  | s_isVariant_err {alloc alloc' adtId varIdx e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.isVariant adtId varIdx e) alloc' (.err err)
  | s_isVariant_val {alloc adtId varIdx v} :
      isVal v = true →
      Step Δ D alloc (.isVariant adtId varIdx v) alloc (.step (.lit (.bool (isVariantMatch adtId varIdx v))))
  | s_app_fn_step {alloc alloc' fn fn' args} :
      Step Δ D alloc fn alloc' (.step fn') →
      Step Δ D alloc (.app fn args) alloc' (.step (.app fn' args))
  | s_app_fn_err {alloc alloc' fn args err} :
      Step Δ D alloc fn alloc' (.err err) →
      Step Δ D alloc (.app fn args) alloc' (.err err)
  | s_app_arg_step {alloc alloc' fn vs e e' rest} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.app fn (vs ++ e :: rest)) alloc' (.step (.app fn (vs ++ e' :: rest)))
  | s_app_arg_err {alloc alloc' fn vs e rest err} :
      isVal fn = true →
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.app fn (vs ++ e :: rest)) alloc' (.err err)
  | s_app_lam {alloc ps body vs} :
      (∀ v ∈ vs, isVal v = true) →
      vs.length = ps.length →
      Step Δ D alloc (.app (.lam ps body) vs) alloc (.step (substList Δ vs body))
  | s_app_recLam {alloc sig bodies idx pArgs pbs ps rt fbody vs} :
      (∀ v ∈ vs, isVal v = true) →
      sig.length = bodies.length →
      sig[idx]? = some (pbs, ps, rt) →
      bodies[idx]? = some fbody →
      pArgs.length = pbs.length →
      vs.length = ps.length →
      Step Δ D alloc (.app (.recLam sig bodies idx pArgs) vs)
        alloc (.step (substList Δ (vs ++ mkRecLams sig bodies) (applyPolyArgsExpr pbs pArgs fbody)))
  | s_prim_arg_step {alloc alloc' p vs e e' rest} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.primApp p (vs ++ e :: rest)) alloc' (.step (.primApp p (vs ++ e' :: rest)))
  | s_prim_arg_err {alloc alloc' p vs e rest err} :
      (∀ v ∈ vs, isVal v = true) →
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.primApp p (vs ++ e :: rest)) alloc' (.err err)
  | s_prim_ok {alloc p vs v'} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ p vs = some (.ok v') →
      Step Δ D alloc (.primApp p vs) alloc (.step v')
  | s_prim_err {alloc p vs err} :
      (∀ v ∈ vs, isVal v = true) →
      δ_step Δ p vs = some (.error err) →
      Step Δ D alloc (.primApp p vs) alloc (.err err)
  | s_let_step {alloc alloc' ty val val' body} :
      Step Δ D alloc val alloc' (.step val') →
      Step Δ D alloc (.let_ ty val body) alloc' (.step (.let_ ty val' body))
  | s_let_err {alloc alloc' ty val body err} :
      Step Δ D alloc val alloc' (.err err) →
      Step Δ D alloc (.let_ ty val body) alloc' (.err err)
  | s_let_val {alloc ty v body} :
      isVal v = true →
      Step Δ D alloc (.let_ ty v body) alloc (.step (substList Δ [v] body))
  | s_if_step {alloc alloc' cond cond' tBr eBr} :
      Step Δ D alloc cond alloc' (.step cond') →
      Step Δ D alloc (.if_ cond tBr eBr) alloc' (.step (.if_ cond' tBr eBr))
  | s_if_err {alloc alloc' cond tBr eBr err} :
      Step Δ D alloc cond alloc' (.err err) →
      Step Δ D alloc (.if_ cond tBr eBr) alloc' (.err err)
  | s_if_true {alloc tBr eBr} :
      Step Δ D alloc (.if_ (.lit (.bool true)) tBr eBr) alloc (.step tBr)
  | s_if_false {alloc tBr eBr} :
      Step Δ D alloc (.if_ (.lit (.bool false)) tBr eBr) alloc (.step eBr)
  | s_seq_step {alloc alloc' e1 e1' e2} :
      Step Δ D alloc e1 alloc' (.step e1') →
      Step Δ D alloc (.seq e1 e2) alloc' (.step (.seq e1' e2))
  | s_seq_err {alloc alloc' e1 e2 err} :
      Step Δ D alloc e1 alloc' (.err err) →
      Step Δ D alloc (.seq e1 e2) alloc' (.err err)
  | s_seq_val {alloc v e2} :
      isVal v = true →
      Step Δ D alloc (.seq v e2) alloc (.step e2)
  | s_sub_step {alloc alloc' e e' T} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.sub e T) alloc' (.step (.sub e' T))
  | s_sub_err {alloc alloc' e T err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.sub e T) alloc' (.err err)
  | s_sub_val {alloc v T} :
      isVal v = true →
      Step Δ D alloc (.sub v T) alloc (.step v)
  | s_raise_step {alloc alloc' e e'} :
      Step Δ D alloc e alloc' (.step e') →
      Step Δ D alloc (.raise e) alloc' (.step (.raise e'))
  | s_raise_err {alloc alloc' e err} :
      Step Δ D alloc e alloc' (.err err) →
      Step Δ D alloc (.raise e) alloc' (.err err)
  | s_raise_val {alloc v} :
      isVal v = true →
      Step Δ D alloc (.raise v) alloc (.err .userRaise)

end StaticPyret
