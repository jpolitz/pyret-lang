import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Wire
import StaticPyret.Checker
import StaticPyret.ModuleCheck

namespace StaticPyret

abbrev AstPath := List Nat

inductive ValPredArg where
  | localBvar    : Nat → ValPredArg
  | globalDef    : Nat → ValPredArg
  | unresolvable : ValPredArg
  deriving Repr, BEq, Inhabited

inductive ValPredSpec where
  | anyVal         : ValPredSpec
  | num            : ValPredSpec
  | str            : ValPredSpec
  | bool           : ValPredSpec
  | nothing        : ValPredSpec
  | list           : Nat → Ty → ValPredSpec → ValPredSpec
  | adtOther       : Nat → Ty → List ValPredSpec → ValPredSpec
  | record         : List (PString × ValPredSpec) → ValPredSpec
  | recordSeedOnly : List ValPredSpec → ValPredSpec
  | refine         : ValPredSpec → Option Nat → List Ty → List ValPredArg → ValPredSpec
  deriving Repr, BEq, Inhabited

inductive VcPathFact where
  | ifCond     : Bool → Expr → VcPathFact
  | casesMatch : Expr → Nat → Nat → List Ty → List Nat → VcPathFact
  deriving Repr, BEq, Inhabited

structure VcBinderEntry where
  isUserBinder : Bool
  rawName      : Option PString
  isPolyOrRef  : Bool
  predSpec     : ValPredSpec
  letRhs?      : Option Expr
  deriving Repr, BEq, Inhabited

structure ReachableCone where
  adtOldToNew : Array (Option Nat)
  adtList     : List AdtDecl
  defOldToNew : Array (Option Nat)
  defList     : List DefEntry
  deriving Repr, BEq, Inhabited

structure RawVc where
  siteId               : Nat
  castPath             : AstPath
  isPredicateStoreFree : Bool
  isValStoreFree       : Bool
  tyVarCount           : Nat
  rawEnv               : List VcBinderEntry
  rawPathFacts         : List VcPathFact
  baseTy               : Ty
  valExpr              : Expr
  condOnBvar0Expr      : Expr
  rawActualPred        : ValPredSpec
  deriving Repr, BEq, Inhabited

structure GeneratedVcItem where
  siteId               : Nat
  castPath             : AstPath
  vcHash               : String
  leanModuleName       : String
  leanVcSource         : String
  isPredicateStoreFree : Bool
  isValStoreFree       : Bool
  tyVarCount           : Nat
  baseTy               : Ty
  actualPred           : ValPredSpec
  cone                 : ReachableCone
  binders              : List VcBinderEntry
  pathFacts            : List VcPathFact
  valExpr              : Expr
  condOnBvar0Expr      : Expr
  deriving Repr, BEq, Inhabited

structure VcGenOutput where
  vcs             : List GeneratedVcItem
  elidedUnit      : ModuleUnit
  elidedSiteIds   : List Nat
  elidedCastPaths : List AstPath
  deriving Repr, BEq

def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def hexLowerDigit (d : UInt32) : Char :=
  let v := (d &&& 0xF).toNat
  if v < 10 then Char.ofNat (48 + v) else Char.ofNat (87 + v)

private def uint32ToHex8 (w : UInt32) : String := Id.run do
  let mut s := ""
  s := s.push (hexLowerDigit (w >>> 28))
  s := s.push (hexLowerDigit (w >>> 24))
  s := s.push (hexLowerDigit (w >>> 20))
  s := s.push (hexLowerDigit (w >>> 16))
  s := s.push (hexLowerDigit (w >>> 12))
  s := s.push (hexLowerDigit (w >>> 8))
  s := s.push (hexLowerDigit (w >>> 4))
  s := s.push (hexLowerDigit w)
  return s

def pureSha256Hex (input : String) : String := Id.run do
  let utf8 := input.toUTF8
  let bitLen : UInt64 := utf8.size.toUInt64 * 8
  let rem := (utf8.size + 9) % 64
  let padZeros := if rem == 0 then 0 else 64 - rem
  let mut buf := utf8.push 0x80
  for _ in [0:padZeros] do
    buf := buf.push 0x00
  buf := buf.push (bitLen >>> 56).toUInt8
  buf := buf.push (bitLen >>> 48).toUInt8
  buf := buf.push (bitLen >>> 40).toUInt8
  buf := buf.push (bitLen >>> 32).toUInt8
  buf := buf.push (bitLen >>> 24).toUInt8
  buf := buf.push (bitLen >>> 16).toUInt8
  buf := buf.push (bitLen >>> 8).toUInt8
  buf := buf.push bitLen.toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := buf.size / 64
  for blk in [0:numBlocks] do
    let off := blk * 64
    let mut w : Array UInt32 := Array.mkEmpty 64
    for i in [0:16] do
      let b0 := buf[off + i * 4]!.toUInt32
      let b1 := buf[off + i * 4 + 1]!.toUInt32
      let b2 := buf[off + i * 4 + 2]!.toUInt32
      let b3 := buf[off + i * 4 + 3]!.toUInt32
      w := w.push ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [0:64] do
      let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((e ^^^ 0xFFFFFFFF) &&& g)
      let temp1 := h + bigS1 + ch + sha256K[i]! + w[i]!
      let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := bigS0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  return uint32ToHex8 h0 ++ uint32ToHex8 h1 ++ uint32ToHex8 h2 ++ uint32ToHex8 h3 ++
         uint32ToHex8 h4 ++ uint32ToHex8 h5 ++ uint32ToHex8 h6 ++ uint32ToHex8 h7

def vcBranchArity (Δ : Adts) (adtId varIdx : Nat) : Nat :=
  match Δ[adtId]?.bind (fun d => d.variants[varIdx]?) with
  | some vd => vd.fields.length
  | none => 0

def vcLiftRen (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat :=
  if i < k then i else k + ρ (i - k)

mutual
def vcRenameExpr (Δ : Adts) (ρ : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar (ρ i)
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam ps (vcRenameExpr Δ (vcLiftRen ps.length ρ) body)
  | .recLam sig bodies idx pArgs =>
    .recLam sig (vcRenameBodies Δ sig sig.length ρ bodies) idx pArgs
  | .letrec sig bodies body =>
    .letrec sig (vcRenameBodies Δ sig sig.length ρ bodies) (vcRenameExpr Δ (vcLiftRen sig.length ρ) body)
  | .methVal selfTy fnBody =>
    .methVal selfTy (vcRenameExpr Δ (vcLiftRen 1 ρ) fnBody)
  | .tyLam body => .tyLam (vcRenameExpr Δ ρ body)
  | .tyApp e argTy => .tyApp (vcRenameExpr Δ ρ e) argTy
  | .keyLam avoid body => .keyLam avoid (vcRenameExpr Δ ρ body)
  | .keyApp e k => .keyApp (vcRenameExpr Δ ρ e) k
  | .rowLam avoid body => .rowLam avoid (vcRenameExpr Δ ρ body)
  | .rowApp e sch => .rowApp (vcRenameExpr Δ ρ e) sch
  | .fold muTy e => .fold muTy (vcRenameExpr Δ ρ e)
  | .unfold e => .unfold (vcRenameExpr Δ ρ e)
  | .tuple alloc es => .tuple alloc (vcRenameExprs Δ ρ es)
  | .tupleGet e idx => .tupleGet (vcRenameExpr Δ ρ e) idx
  | .record alloc fs => .record alloc (vcRenameFields Δ ρ fs)
  | .recExtend base updates => .recExtend (vcRenameExpr Δ ρ base) (vcRenameFields Δ ρ updates)
  | .instFields e insts => .instFields (vcRenameExpr Δ ρ e) insts
  | .getField e k => .getField (vcRenameExpr Δ ρ e) k
  | .getFieldDirect e k => .getFieldDirect (vcRenameExpr Δ ρ e) k
  | .rowLit alloc fs => .rowLit alloc (vcRenameFields Δ ρ fs)
  | .rowLit1 col val => .rowLit1 (vcRenameExpr Δ ρ col) (vcRenameExpr Δ ρ val)
  | .rowGet row col => .rowGet (vcRenameExpr Δ ρ row) (vcRenameExpr Δ ρ col)
  | .rowHas row col => .rowHas (vcRenameExpr Δ ρ row) (vcRenameExpr Δ ρ col)
  | .rowColCount row => .rowColCount (vcRenameExpr Δ ρ row)
  | .rowColNameN row idx => .rowColNameN (vcRenameExpr Δ ρ row) (vcRenameExpr Δ ρ idx)
  | .tableLit alloc cols hintTys rows => .tableLit alloc cols hintTys (vcRenameRows Δ ρ rows)
  | .tableEmpty1 col valTy => .tableEmpty1 (vcRenameExpr Δ ρ col) valTy
  | .tableEmptyFromRow row => .tableEmptyFromRow (vcRenameExpr Δ ρ row)
  | .tableLen tbl => .tableLen (vcRenameExpr Δ ρ tbl)
  | .tableColCount tbl => .tableColCount (vcRenameExpr Δ ρ tbl)
  | .tableColNameN tbl idx => .tableColNameN (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ idx)
  | .tableRowN tbl idx => .tableRowN (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ idx)
  | .tableCell tbl rowIdx col =>
    .tableCell (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ rowIdx) (vcRenameExpr Δ ρ col)
  | .tableCellIndex tbl rowIdx colIdx =>
    .tableCellIndex (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ rowIdx) (vcRenameExpr Δ ρ colIdx)
  | .tableRow tbl args => .tableRow (vcRenameExpr Δ ρ tbl) (vcRenameExprs Δ ρ args)
  | .tableEmpty tbl => .tableEmpty (vcRenameExpr Δ ρ tbl)
  | .tableAddRow tbl row => .tableAddRow (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ row)
  | .tableStack t1 t2 => .tableStack (vcRenameExpr Δ ρ t1) (vcRenameExpr Δ ρ t2)
  | .tableHConcat t1 t2 => .tableHConcat (vcRenameExpr Δ ρ t1) (vcRenameExpr Δ ρ t2)
  | .tableReplaceCol tbl col valsTbl =>
    .tableReplaceCol (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ col) (vcRenameExpr Δ ρ valsTbl)
  | .tableDrop tbl col => .tableDrop (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ col)
  | .tableRename tbl oldCol newCol =>
    .tableRename (vcRenameExpr Δ ρ tbl) (vcRenameExpr Δ ρ oldCol) (vcRenameExpr Δ ρ newCol)
  | .tableSelect tbl colsExprs => .tableSelect (vcRenameExpr Δ ρ tbl) (vcRenameExprs Δ ρ colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef ty (vcRenameExpr Δ ρ init)
  | .allocUninit ty => .allocUninit ty
  | .deref e => .deref (vcRenameExpr Δ ρ e)
  | .setRef r v => .setRef (vcRenameExpr Δ ρ r) (vcRenameExpr Δ ρ v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems => .rawArrayLit elemTy (vcRenameExprs Δ ρ elems)
  | .rawArrayOf elemTy init count => .rawArrayOf elemTy (vcRenameExpr Δ ρ init) (vcRenameExpr Δ ρ count)
  | .rawArrayGet arr idx => .rawArrayGet (vcRenameExpr Δ ρ arr) (vcRenameExpr Δ ρ idx)
  | .rawArraySet arr idx val => .rawArraySet (vcRenameExpr Δ ρ arr) (vcRenameExpr Δ ρ idx) (vcRenameExpr Δ ρ val)
  | .rawArrayLen arr => .rawArrayLen (vcRenameExpr Δ ρ arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx tyArgs alloc (vcRenameExprs Δ ρ args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId tyArgs retTy (vcRenameExpr Δ ρ scrut)
      (vcRenameBranches Δ adtId ρ branches) (vcRenameOpt Δ ρ elseBr)
  | .isAdt adtId e => .isAdt adtId (vcRenameExpr Δ ρ e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (vcRenameExpr Δ ρ e)
  | .asTag tag s e => .asTag tag (vcRenameExpr Δ ρ s) (vcRenameExpr Δ ρ e)
  | .app fn args => .app (vcRenameExpr Δ ρ fn) (vcRenameExprs Δ ρ args)
  | .primApp p args => .primApp p (vcRenameExprs Δ ρ args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (vcRenameExprs Δ ρ args)
  | .let_ ty val body => .let_ ty (vcRenameExpr Δ ρ val) (vcRenameExpr Δ (vcLiftRen 1 ρ) body)
  | .if_ c t e => .if_ (vcRenameExpr Δ ρ c) (vcRenameExpr Δ ρ t) (vcRenameExpr Δ ρ e)
  | .seq e1 e2 => .seq (vcRenameExpr Δ ρ e1) (vcRenameExpr Δ ρ e2)
  | .sub e ty => .sub (vcRenameExpr Δ ρ e) ty
  | .tryCatch b h => .tryCatch (vcRenameExpr Δ ρ b) (vcRenameExpr Δ ρ h)
  | .raise e => .raise (vcRenameExpr Δ ρ e)
  | .refineCast ty lbl val cond => .refineCast ty lbl (vcRenameExpr Δ ρ val) (vcRenameExpr Δ (vcLiftRen 1 ρ) cond)
  | .refineCheck ty lbl val cond => .refineCheck ty lbl (vcRenameExpr Δ ρ val) (vcRenameExpr Δ ρ cond)

def vcRenameExprs (Δ : Adts) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => vcRenameExpr Δ ρ e :: vcRenameExprs Δ ρ es

def vcRenameFields (Δ : Adts) (ρ : Nat → Nat) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, vcRenameExpr Δ ρ e) :: vcRenameFields Δ ρ fs

def vcRenameRows (Δ : Adts) (ρ : Nat → Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => vcRenameExprs Δ ρ r :: vcRenameRows Δ ρ rs

def vcRenameBranches (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs =>
    (vIdx, vcRenameExpr Δ (vcLiftRen (vcBranchArity Δ adtId vIdx) ρ) b) :: vcRenameBranches Δ adtId ρ bs

def vcRenameOpt (Δ : Adts) (ρ : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (vcRenameExpr Δ ρ e)

def vcRenameBodies (Δ : Adts) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => vcRenameExpr Δ (vcLiftRen nRec ρ) b :: vcRenameBodies Δ [] nRec ρ bs
    | (_, ps, _) :: ss => vcRenameExpr Δ (vcLiftRen (ps.length + nRec) ρ) b :: vcRenameBodies Δ ss nRec ρ bs
end

def vcShiftExpr (Δ : Adts) (delta : Nat) (e : Expr) : Expr :=
  if delta == 0 then e else vcRenameExpr Δ (fun i => i + delta) e

private def vcLiftTyRenBinders (ρT : Nat → Nat) : List PolyBinder → (Nat → Nat)
  | [] => ρT
  | .ty :: bs => vcLiftTyRenBinders (liftTyRen 1 ρT) bs
  | .key _ :: bs => vcLiftTyRenBinders ρT bs
  | .row _ :: bs => vcLiftTyRenBinders ρT bs

private def vcRenameTyPolyArgs (ρT : Nat → Nat) : List PolyArg → List PolyArg
  | [] => []
  | .ty t :: rest => .ty (renameTy ρT t) :: vcRenameTyPolyArgs ρT rest
  | .key k :: rest => .key k :: vcRenameTyPolyArgs ρT rest
  | .row s :: rest => .row (renameAllSchema ρT (fun i => i) (fun i => i) s) :: vcRenameTyPolyArgs ρT rest

private def vcRenameTyFieldInsts (ρT : Nat → Nat) : List FieldPolyInst → List FieldPolyInst
  | [] => []
  | (k, pArgs, ps) :: rest =>
    (k, vcRenameTyPolyArgs ρT pArgs, renameTyList ρT ps) :: vcRenameTyFieldInsts ρT rest

private def vcRenameTySig (ρT : Nat → Nat) : List RecSig → List RecSig
  | [] => []
  | (pbs, ps, rt) :: ss =>
    let ρT' := vcLiftTyRenBinders ρT pbs
    (pbs, renameTyList ρT' ps, renameTy ρT' rt) :: vcRenameTySig ρT ss

mutual
def vcRenameTyExpr (ρT : Nat → Nat) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (renameTyList ρT ps) (vcRenameTyExpr ρT body)
  | .recLam sig bodies idx pArgs =>
    .recLam (vcRenameTySig ρT sig) (vcRenameTyBodies sig ρT bodies) idx (vcRenameTyPolyArgs ρT pArgs)
  | .letrec sig bodies body =>
    .letrec (vcRenameTySig ρT sig) (vcRenameTyBodies sig ρT bodies) (vcRenameTyExpr ρT body)
  | .methVal selfTy fnBody => .methVal (renameTy ρT selfTy) (vcRenameTyExpr ρT fnBody)
  | .tyLam body => .tyLam (vcRenameTyExpr (liftTyRen 1 ρT) body)
  | .tyApp e argTy => .tyApp (vcRenameTyExpr ρT e) (renameTy ρT argTy)
  | .keyLam avoid body => .keyLam avoid (vcRenameTyExpr ρT body)
  | .keyApp e k => .keyApp (vcRenameTyExpr ρT e) k
  | .rowLam avoid body => .rowLam avoid (vcRenameTyExpr ρT body)
  | .rowApp e sch => .rowApp (vcRenameTyExpr ρT e) (renameAllSchema ρT (fun i => i) (fun i => i) sch)
  | .fold muTy e => .fold (renameTy ρT muTy) (vcRenameTyExpr ρT e)
  | .unfold e => .unfold (vcRenameTyExpr ρT e)
  | .tuple alloc es => .tuple alloc (vcRenameTyExprs ρT es)
  | .tupleGet e idx => .tupleGet (vcRenameTyExpr ρT e) idx
  | .record alloc fs => .record alloc (vcRenameTyFields ρT fs)
  | .recExtend base updates => .recExtend (vcRenameTyExpr ρT base) (vcRenameTyFields ρT updates)
  | .instFields e insts => .instFields (vcRenameTyExpr ρT e) (vcRenameTyFieldInsts ρT insts)
  | .getField e k => .getField (vcRenameTyExpr ρT e) k
  | .getFieldDirect e k => .getFieldDirect (vcRenameTyExpr ρT e) k
  | .rowLit alloc fs => .rowLit alloc (vcRenameTyFields ρT fs)
  | .rowLit1 col val => .rowLit1 (vcRenameTyExpr ρT col) (vcRenameTyExpr ρT val)
  | .rowGet row col => .rowGet (vcRenameTyExpr ρT row) (vcRenameTyExpr ρT col)
  | .rowHas row col => .rowHas (vcRenameTyExpr ρT row) (vcRenameTyExpr ρT col)
  | .rowColCount row => .rowColCount (vcRenameTyExpr ρT row)
  | .rowColNameN row idx => .rowColNameN (vcRenameTyExpr ρT row) (vcRenameTyExpr ρT idx)
  | .tableLit alloc cols hintTys rows => .tableLit alloc cols (renameTyList ρT hintTys) (vcRenameTyRows ρT rows)
  | .tableEmpty1 col valTy => .tableEmpty1 (vcRenameTyExpr ρT col) (renameTy ρT valTy)
  | .tableEmptyFromRow row => .tableEmptyFromRow (vcRenameTyExpr ρT row)
  | .tableLen tbl => .tableLen (vcRenameTyExpr ρT tbl)
  | .tableColCount tbl => .tableColCount (vcRenameTyExpr ρT tbl)
  | .tableColNameN tbl idx => .tableColNameN (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT idx)
  | .tableRowN tbl idx => .tableRowN (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT idx)
  | .tableCell tbl rowIdx col => .tableCell (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT rowIdx) (vcRenameTyExpr ρT col)
  | .tableCellIndex tbl rowIdx colIdx => .tableCellIndex (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT rowIdx) (vcRenameTyExpr ρT colIdx)
  | .tableRow tbl args => .tableRow (vcRenameTyExpr ρT tbl) (vcRenameTyExprs ρT args)
  | .tableEmpty tbl => .tableEmpty (vcRenameTyExpr ρT tbl)
  | .tableAddRow tbl row => .tableAddRow (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT row)
  | .tableStack t1 t2 => .tableStack (vcRenameTyExpr ρT t1) (vcRenameTyExpr ρT t2)
  | .tableHConcat t1 t2 => .tableHConcat (vcRenameTyExpr ρT t1) (vcRenameTyExpr ρT t2)
  | .tableReplaceCol tbl col valsTbl => .tableReplaceCol (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT col) (vcRenameTyExpr ρT valsTbl)
  | .tableDrop tbl col => .tableDrop (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT col)
  | .tableRename tbl oldCol newCol => .tableRename (vcRenameTyExpr ρT tbl) (vcRenameTyExpr ρT oldCol) (vcRenameTyExpr ρT newCol)
  | .tableSelect tbl colsExprs => .tableSelect (vcRenameTyExpr ρT tbl) (vcRenameTyExprs ρT colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef ty init => .allocRef (renameTy ρT ty) (vcRenameTyExpr ρT init)
  | .allocUninit ty => .allocUninit (renameTy ρT ty)
  | .deref e => .deref (vcRenameTyExpr ρT e)
  | .setRef r v => .setRef (vcRenameTyExpr ρT r) (vcRenameTyExpr ρT v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit elemTy elems => .rawArrayLit (renameTy ρT elemTy) (vcRenameTyExprs ρT elems)
  | .rawArrayOf elemTy init count => .rawArrayOf (renameTy ρT elemTy) (vcRenameTyExpr ρT init) (vcRenameTyExpr ρT count)
  | .rawArrayGet arr idx => .rawArrayGet (vcRenameTyExpr ρT arr) (vcRenameTyExpr ρT idx)
  | .rawArraySet arr idx val => .rawArraySet (vcRenameTyExpr ρT arr) (vcRenameTyExpr ρT idx) (vcRenameTyExpr ρT val)
  | .rawArrayLen arr => .rawArrayLen (vcRenameTyExpr ρT arr)
  | .adtCtor adtId varIdx tyArgs alloc args =>
    .adtCtor adtId varIdx (renameTyList ρT tyArgs) alloc (vcRenameTyExprs ρT args)
  | .cases_ adtId tyArgs retTy scrut branches elseBr =>
    .cases_ adtId (renameTyList ρT tyArgs) (renameTy ρT retTy)
      (vcRenameTyExpr ρT scrut) (vcRenameTyBranches ρT branches) (vcRenameTyOpt ρT elseBr)
  | .isAdt adtId e => .isAdt adtId (vcRenameTyExpr ρT e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (vcRenameTyExpr ρT e)
  | .asTag tag s e => .asTag tag (vcRenameTyExpr ρT s) (vcRenameTyExpr ρT e)
  | .app fn args => .app (vcRenameTyExpr ρT fn) (vcRenameTyExprs ρT args)
  | .primApp p args => .primApp p (vcRenameTyExprs ρT args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (vcRenameTyExprs ρT args)
  | .let_ ty val body => .let_ (renameTy ρT ty) (vcRenameTyExpr ρT val) (vcRenameTyExpr ρT body)
  | .if_ c t e => .if_ (vcRenameTyExpr ρT c) (vcRenameTyExpr ρT t) (vcRenameTyExpr ρT e)
  | .seq e1 e2 => .seq (vcRenameTyExpr ρT e1) (vcRenameTyExpr ρT e2)
  | .sub e ty => .sub (vcRenameTyExpr ρT e) (renameTy ρT ty)
  | .tryCatch b h => .tryCatch (vcRenameTyExpr ρT b) (vcRenameTyExpr ρT h)
  | .raise e => .raise (vcRenameTyExpr ρT e)
  | .refineCast ty lbl val cond =>
    .refineCast (renameTy ρT ty) lbl (vcRenameTyExpr ρT val) (vcRenameTyExpr ρT cond)
  | .refineCheck ty lbl val cond =>
    .refineCheck (renameTy ρT ty) lbl (vcRenameTyExpr ρT val) (vcRenameTyExpr ρT cond)

def vcRenameTyExprs (ρT : Nat → Nat) : List Expr → List Expr
  | [] => []
  | e :: es => vcRenameTyExpr ρT e :: vcRenameTyExprs ρT es

def vcRenameTyFields (ρT : Nat → Nat) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, vcRenameTyExpr ρT e) :: vcRenameTyFields ρT fs

def vcRenameTyRows (ρT : Nat → Nat) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => vcRenameTyExprs ρT r :: vcRenameTyRows ρT rs

def vcRenameTyBranches (ρT : Nat → Nat) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vIdx, b) :: bs => (vIdx, vcRenameTyExpr ρT b) :: vcRenameTyBranches ρT bs

def vcRenameTyOpt (ρT : Nat → Nat) : Option Expr → Option Expr
  | none => none
  | some e => some (vcRenameTyExpr ρT e)

def vcRenameTyBodies (sig : List RecSig) (ρT : Nat → Nat) : List Expr → List Expr
  | [] => []
  | b :: bs =>
    match sig with
    | [] => vcRenameTyExpr ρT b :: vcRenameTyBodies [] ρT bs
    | (pbs, _, _) :: ss =>
      vcRenameTyExpr (vcLiftTyRenBinders ρT pbs) b :: vcRenameTyBodies ss ρT bs
end

def vcShiftTyExpr (dt : Nat) (e : Expr) : Expr :=
  if dt == 0 then e else vcRenameTyExpr (fun i => i + dt) e

mutual
def renameValPredSpec (ρ : Nat → Nat) : ValPredSpec → ValPredSpec
  | .anyVal => .anyVal
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .list adtId elemTy elemPred => .list adtId elemTy (renameValPredSpec ρ elemPred)
  | .adtOther adtId erasedTy argPreds => .adtOther adtId erasedTy (renameValPredSpecList ρ argPreds)
  | .record fs => .record (renameValPredSpecFields ρ fs)
  | .recordSeedOnly ps => .recordSeedOnly (renameValPredSpecList ρ ps)
  | .refine base predIdx tyArgs valArgs =>
    let valArgs' := valArgs.map (fun
      | .localBvar i => .localBvar (ρ i)
      | other => other)
    .refine (renameValPredSpec ρ base) predIdx tyArgs valArgs'

def renameValPredSpecList (ρ : Nat → Nat) : List ValPredSpec → List ValPredSpec
  | [] => []
  | p :: ps => renameValPredSpec ρ p :: renameValPredSpecList ρ ps

def renameValPredSpecFields (ρ : Nat → Nat) : List (PString × ValPredSpec) → List (PString × ValPredSpec)
  | [] => []
  | (k, p) :: rest => (k, renameValPredSpec ρ p) :: renameValPredSpecFields ρ rest
end

mutual
def shiftTyValPredSpec (dt : Nat) : ValPredSpec → ValPredSpec
  | .anyVal => .anyVal
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .list adtId elemTy elemPred => .list adtId (shiftTy dt elemTy) (shiftTyValPredSpec dt elemPred)
  | .adtOther adtId erasedTy argPreds =>
    .adtOther adtId (shiftTy dt erasedTy) (shiftTyValPredSpecList dt argPreds)
  | .record fs => .record (shiftTyValPredSpecFields dt fs)
  | .recordSeedOnly ps => .recordSeedOnly (shiftTyValPredSpecList dt ps)
  | .refine base predIdx tyArgs valArgs =>
    .refine (shiftTyValPredSpec dt base) predIdx (tyArgs.map (shiftTy dt)) valArgs

def shiftTyValPredSpecList (dt : Nat) : List ValPredSpec → List ValPredSpec
  | [] => []
  | p :: ps => shiftTyValPredSpec dt p :: shiftTyValPredSpecList dt ps

def shiftTyValPredSpecFields (dt : Nat) : List (PString × ValPredSpec) → List (PString × ValPredSpec)
  | [] => []
  | (k, p) :: rest => (k, shiftTyValPredSpec dt p) :: shiftTyValPredSpecFields dt rest
end

def isListLikeAdt (Δ : Adts) (adtId : Nat) : Bool :=
  match Δ[adtId]? with
  | some adt =>
    if adt.variances.length != 1 then false
    else
      match adt.variants with
      | [v0, v1] =>
        match v0.fields, v1.fields with
        | [], [(_, .tvar 0), (_, .data aid [(_, .tvar 0)])] => aid == adtId
        | _, _ => false
      | _ => false
  | none => false

def isPolyOrRefCoreTy : Ty → Bool
  | .forall_ _ | .forallKey _ _ | .forallRow _ _ | .ref _ | .rawArray _ => true
  | _ => false

mutual
def valPredOfCoreTy (Δ : Adts) (R : Refines) : Ty → ValPredSpec
  | .num => .num
  | .str | .singStr _ => .str
  | .bool => .bool
  | .nothing => .nothing
  | .data adtId args =>
    let argPreds := valPredOfCoreTyVarArgs Δ R args
    match args, argPreds with
    | [(_, elemTy)], [ep] =>
      if isListLikeAdt Δ adtId then .list adtId elemTy ep
      else .adtOther adtId (.data adtId args) [ep]
    | _, _ =>
      .adtOther adtId (.data adtId args) argPreds
  | .record fs =>
    let allFields := valPredOfCoreTyFields Δ R fs
    if fs.isEmpty then .anyVal
    else if fs.any (fun (_, t) => match t with | .meth _ _ => true | _ => false) then
      let nonMeth := valPredOfCoreTyNonMethFields Δ R fs
      if nonMeth.isEmpty then .anyVal else .recordSeedOnly nonMeth
    else
      .record allFields
  | .openRec s => valPredOfCoreOpenRecSchema Δ R s
  | .refine rId args valArgs u =>
    let _ := valPredOfCoreTyVarArgs Δ R args
    let base := valPredOfCoreTy Δ R u
    let predIdx? := (R[rId]?).bind (·.predDefIdx)
    let tyArgs := args.map Prod.snd
    let vpArgs := valArgs.map (fun
      | .local idx => .localBvar idx
      | .global defIdx false => .globalDef defIdx
      | _ => .unresolvable)
    .refine base predIdx? tyArgs vpArgs
  | .top | .bot | .tvar _ | .arrow _ _ | .meth _ _ | .forall_ _ | .forallKey _ _ | .forallRow _ _
  | .mu _ | .tuple _ | .table _ | .row _ | .ref _ | .rawArray _ | .union _ _ => .anyVal

def valPredOfCoreRowTail (Δ : Adts) (R : Refines) : RowTail → Unit
  | .closed => ()
  | .rvar _ => ()
  | .slush t => let _ := valPredOfCoreTy Δ R t; ()

def valPredOfCoreOpenRecSchema (Δ : Adts) (R : Refines) : Schema → ValPredSpec
  | .mk es tl _ =>
    let _ := valPredOfCoreRowTail Δ R tl
    let nonMeth := valPredOfCoreTyNonMethKeyFields Δ R es
    let litFields := valPredOfCoreTyLitKeyFields Δ R es
    match tl with
    | .closed =>
      if es.isEmpty || es.any (fun (k, _) => match k with | .lit _ => false | .kvar _ => true) then
        .anyVal
      else if es.any (fun (_, t) => match t with | .meth _ _ => true | _ => false) then
        if nonMeth.isEmpty then .anyVal else .recordSeedOnly nonMeth
      else
        .record litFields
    | .slush _ | .rvar _ => .anyVal

def valPredOfCoreTyVarArgs (Δ : Adts) (R : Refines) : List (Variance × Ty) → List ValPredSpec
  | [] => []
  | (_, t) :: rest => valPredOfCoreTy Δ R t :: valPredOfCoreTyVarArgs Δ R rest

def valPredOfCoreTyFields (Δ : Adts) (R : Refines) : List (PString × Ty) → List (PString × ValPredSpec)
  | [] => []
  | (k, t) :: rest => (k, valPredOfCoreTy Δ R t) :: valPredOfCoreTyFields Δ R rest

def valPredOfCoreTyNonMethFields (Δ : Adts) (R : Refines) : List (PString × Ty) → List ValPredSpec
  | [] => []
  | (_, t) :: rest =>
    let p := valPredOfCoreTy Δ R t
    let ps := valPredOfCoreTyNonMethFields Δ R rest
    match t with
    | .meth _ _ => ps
    | _ => p :: ps

def valPredOfCoreTyLitKeyFields (Δ : Adts) (R : Refines) : List (ColKey × Ty) → List (PString × ValPredSpec)
  | [] => []
  | (k, t) :: rest =>
    let p := valPredOfCoreTy Δ R t
    let ps := valPredOfCoreTyLitKeyFields Δ R rest
    match k with
    | .lit nm => (nm, p) :: ps
    | .kvar _ => ps

def valPredOfCoreTyNonMethKeyFields (Δ : Adts) (R : Refines) : List (ColKey × Ty) → List ValPredSpec
  | [] => []
  | (_, t) :: rest =>
    let p := valPredOfCoreTy Δ R t
    let ps := valPredOfCoreTyNonMethKeyFields Δ R rest
    match t with
    | .meth _ _ => ps
    | _ => p :: ps
end

def isEffectfulPrim : Prim → Bool
  | .printVal | .displayVal | .spyVal | .topOutput | .logCheck | .timeNow | .unmodeledHost
  | .equalAlways | .notEqualAlways | .equalNow | .identical | .roughlyEqual | .roughlyEqualNow
  | .within3 | .withinAbs3 | .withinRel3 | .withinNow3 | .withinAbsNow3 | .withinRelNow3
  | .toString | .toRepr => true
  | _ => false

mutual
def exprStoreFreeGiven (defPure : Nat → Bool) : Expr → Bool
  | .bvar _ | .lit _ => true
  | .gvar idx => defPure idx
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => false
  | .primApp p args => !isEffectfulPrim p && exprListStoreFreeGiven defPure args
  | .lam _ b | .methVal _ b | .tyLam b | .keyLam _ b | .rowLam _ b =>
    exprStoreFreeGiven defPure b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprStoreFreeGiven defPure x
  | .recLam _ bodies _ _ => exprListStoreFreeGiven defPure bodies
  | .letrec _ bodies body =>
    exprListStoreFreeGiven defPure bodies && exprStoreFreeGiven defPure body
  | .tuple _ es | .adtCtor _ _ _ _ es => exprListStoreFreeGiven defPure es
  | .record _ fs | .rowLit _ fs => exprFieldsStoreFreeGiven defPure fs
  | .recExtend base updates =>
    exprStoreFreeGiven defPure base && exprFieldsStoreFreeGiven defPure updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ _ a b | .seq a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    exprStoreFreeGiven defPure a && exprStoreFreeGiven defPure b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c =>
    exprStoreFreeGiven defPure a && exprStoreFreeGiven defPure b && exprStoreFreeGiven defPure c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    exprStoreFreeGiven defPure tbl && exprListStoreFreeGiven defPure args
  | .tableLit _ _ _ rows => exprRowsStoreFreeGiven defPure rows
  | .cases_ _ _ _ scrut branches elseBr =>
    exprStoreFreeGiven defPure scrut &&
    exprBranchesStoreFreeGiven defPure branches &&
    exprOptStoreFreeGiven defPure elseBr

def exprListStoreFreeGiven (defPure : Nat → Bool) : List Expr → Bool
  | [] => true
  | x :: xs => exprStoreFreeGiven defPure x && exprListStoreFreeGiven defPure xs

def exprFieldsStoreFreeGiven (defPure : Nat → Bool) : List (PString × Expr) → Bool
  | [] => true
  | (_, x) :: xs => exprStoreFreeGiven defPure x && exprFieldsStoreFreeGiven defPure xs

def exprRowsStoreFreeGiven (defPure : Nat → Bool) : List (List Expr) → Bool
  | [] => true
  | r :: rs => exprListStoreFreeGiven defPure r && exprRowsStoreFreeGiven defPure rs

def exprBranchesStoreFreeGiven (defPure : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => exprStoreFreeGiven defPure b && exprBranchesStoreFreeGiven defPure bs

def exprOptStoreFreeGiven (defPure : Nat → Bool) : Option Expr → Bool
  | none => true
  | some e => exprStoreFreeGiven defPure e
end

def isValidStoreFreeMask (allDefs : List DefEntry) (mask : Array Bool) : Bool :=
  mask.size == allDefs.length &&
  (List.range allDefs.length).all (fun i =>
    !(mask.getD i false) ||
    match allDefs[i]? with
    | some d => exprStoreFreeGiven (fun j => mask.getD j false) d.body
    | none => false)

private def stepStoreFreeMask (allDefs : Array DefEntry) (mask : Array Bool) : Bool × Array Bool := Id.run do
  let mut changed := false
  let mut next := mask
  for i in [0:allDefs.size] do
    if next.getD i false then
      if h : i < allDefs.size then
        if !exprStoreFreeGiven (fun j => mask.getD j false) allDefs[i].body then
          next := next.set! i false
          changed := true
  return (changed, next)

private def computeStoreFreeMaskLoop (allDefs : Array DefEntry) : Nat → Array Bool → Array Bool
  | 0, mask => mask
  | fuel + 1, mask =>
    let (changed, next) := stepStoreFreeMask allDefs mask
    if !changed then next else computeStoreFreeMaskLoop allDefs fuel next

def computeStoreFreeMask (allDefs : Array DefEntry) : Array Bool :=
  computeStoreFreeMaskLoop allDefs allDefs.size ((List.replicate allDefs.size true).toArray)

def storeFreeDefPred (allDefs : List DefEntry) : Nat → Bool :=
  let mask := computeStoreFreeMask allDefs.toArray
  if isValidStoreFreeMask allDefs mask then
    fun j => mask.getD j false
  else
    fun _ => false

def enumList {α : Type} (xs : List α) : List (Nat × α) :=
  (List.range xs.length).zip xs

def stepAstPaths (stepIdx : Nat) (paths : List AstPath) : List AstPath :=
  paths.filterMap (fun
    | h :: tl => if h == stepIdx then some tl else none
    | [] => none)

def stepAstPaths2 (s0 s1 : Nat) (paths : List AstPath) : List AstPath :=
  stepAstPaths s1 (stepAstPaths s0 paths)

def hasEmptyPath (paths : List AstPath) : Bool :=
  paths.any List.isEmpty

def maxAstPathLen : List AstPath → Nat
  | [] => 0
  | p :: ps => Nat.max p.length (maxAstPathLen ps)

def transformExprAtPathsFuel
    (onMatch : Expr → (Nat → Expr → Expr) → Expr) :
    Nat → List AstPath → Expr → Expr
  | 0, _, e => e
  | fuel + 1, paths, e =>
    if paths.isEmpty then e
    else
      let goChild (idx : Nat) (ce : Expr) : Expr :=
        transformExprAtPathsFuel onMatch fuel (stepAstPaths idx paths) ce
      let goChild2 (r c : Nat) (ce : Expr) : Expr :=
        transformExprAtPathsFuel onMatch fuel (stepAstPaths2 r c paths) ce
      if hasEmptyPath paths then
        onMatch e goChild
      else
        match e with
        | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => e
        | .lam ps b => .lam ps (goChild 0 b)
        | .methVal st b => .methVal st (goChild 0 b)
        | .tyLam b => .tyLam (goChild 0 b)
        | .tyApp x t => .tyApp (goChild 0 x) t
        | .keyLam av b => .keyLam av (goChild 0 b)
        | .keyApp x k => .keyApp (goChild 0 x) k
        | .rowLam av b => .rowLam av (goChild 0 b)
        | .rowApp x s => .rowApp (goChild 0 x) s
        | .fold t x => .fold t (goChild 0 x)
        | .unfold x => .unfold (goChild 0 x)
        | .tupleGet x i => .tupleGet (goChild 0 x) i
        | .instFields x is_ => .instFields (goChild 0 x) is_
        | .getField x k => .getField (goChild 0 x) k
        | .getFieldDirect x k => .getFieldDirect (goChild 0 x) k
        | .rowColCount x => .rowColCount (goChild 0 x)
        | .tableEmpty1 x t => .tableEmpty1 (goChild 0 x) t
        | .tableEmptyFromRow x => .tableEmptyFromRow (goChild 0 x)
        | .tableLen x => .tableLen (goChild 0 x)
        | .tableColCount x => .tableColCount (goChild 0 x)
        | .tableEmpty x => .tableEmpty (goChild 0 x)
        | .allocRef t x => .allocRef t (goChild 0 x)
        | .deref x => .deref (goChild 0 x)
        | .rawArrayLen x => .rawArrayLen (goChild 0 x)
        | .isAdt a x => .isAdt a (goChild 0 x)
        | .isVariant a v x => .isVariant a v (goChild 0 x)
        | .sub x t => .sub (goChild 0 x) t
        | .raise x => .raise (goChild 0 x)
        | .rowLit1 a b => .rowLit1 (goChild 0 a) (goChild 1 b)
        | .rowGet a b => .rowGet (goChild 0 a) (goChild 1 b)
        | .rowHas a b => .rowHas (goChild 0 a) (goChild 1 b)
        | .rowColNameN a b => .rowColNameN (goChild 0 a) (goChild 1 b)
        | .tableColNameN a b => .tableColNameN (goChild 0 a) (goChild 1 b)
        | .tableRowN a b => .tableRowN (goChild 0 a) (goChild 1 b)
        | .tableCell a b c => .tableCell (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .tableCellIndex a b c => .tableCellIndex (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .tableAddRow a b => .tableAddRow (goChild 0 a) (goChild 1 b)
        | .tableStack a b => .tableStack (goChild 0 a) (goChild 1 b)
        | .tableHConcat a b => .tableHConcat (goChild 0 a) (goChild 1 b)
        | .tableReplaceCol a b c => .tableReplaceCol (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .tableDrop a b => .tableDrop (goChild 0 a) (goChild 1 b)
        | .tableRename a b c => .tableRename (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .setRef a b => .setRef (goChild 0 a) (goChild 1 b)
        | .rawArrayOf t a b => .rawArrayOf t (goChild 0 a) (goChild 1 b)
        | .rawArrayGet a b => .rawArrayGet (goChild 0 a) (goChild 1 b)
        | .rawArraySet a b c => .rawArraySet (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .asTag g a b => .asTag g (goChild 0 a) (goChild 1 b)
        | .let_ t a b => .let_ t (goChild 0 a) (goChild 1 b)
        | .if_ a b c => .if_ (goChild 0 a) (goChild 1 b) (goChild 2 c)
        | .seq a b => .seq (goChild 0 a) (goChild 1 b)
        | .tryCatch a b => .tryCatch (goChild 0 a) (goChild 1 b)
        | .refineCast t lbl a b => .refineCast t lbl (goChild 0 a) (goChild 1 b)
        | .refineCheck t lbl a b => .refineCheck t lbl (goChild 0 a) (goChild 1 b)
        | .recLam s bs idx pas =>
          .recLam s ((enumList bs).map (fun (i, b) => goChild i b)) idx pas
        | .letrec s bs b =>
          .letrec s ((enumList bs).map (fun (i, x) => goChild i x)) (goChild bs.length b)
        | .tuple al es =>
          .tuple al ((enumList es).map (fun (i, x) => goChild i x))
        | .record al fs =>
          .record al ((enumList fs).map (fun (i, (k, x)) => (k, goChild i x)))
        | .recExtend base updates =>
          .recExtend (goChild 0 base) ((enumList updates).map (fun (i, (k, x)) => (k, goChild (i + 1) x)))
        | .rowLit al fs =>
          .rowLit al ((enumList fs).map (fun (i, (k, x)) => (k, goChild i x)))
        | .tableLit al cs ts rows =>
          .tableLit al cs ts ((enumList rows).map (fun (r, row) => (enumList row).map (fun (c, cell) => goChild2 r c cell)))
        | .tableRow tbl args =>
          .tableRow (goChild 0 tbl) ((enumList args).map (fun (i, x) => goChild (i + 1) x))
        | .tableSelect tbl cols =>
          .tableSelect (goChild 0 tbl) ((enumList cols).map (fun (i, x) => goChild (i + 1) x))
        | .rawArrayLit t es =>
          .rawArrayLit t ((enumList es).map (fun (i, x) => goChild i x))
        | .adtCtor a v ts al args =>
          .adtCtor a v ts al ((enumList args).map (fun (i, x) => goChild i x))
        | .cases_ a ts rt scrut brs elseBr =>
          let brs' := (enumList brs).map (fun (i, (vi, b)) => (vi, goChild (i + 1) b))
          let else' := match elseBr with
            | none => none
            | some eb => some (goChild (brs.length + 1) eb)
          .cases_ a ts rt (goChild 0 scrut) brs' else'
        | .app fn args =>
          .app (goChild 0 fn) ((enumList args).map (fun (i, x) => goChild (i + 1) x))
        | .primApp p args =>
          .primApp p ((enumList args).map (fun (i, x) => goChild i x))
        | .eqStep s r m args =>
          .eqStep s r m ((enumList args).map (fun (i, x) => goChild i x))

def transformExprAtPaths
    (onMatch : Expr → (Nat → Expr → Expr) → Expr)
    (paths : List AstPath)
    (e : Expr) : Expr :=
  transformExprAtPathsFuel onMatch (maxAstPathLen paths + 1) paths e

def transformModuleAtPaths
    (onMatch : Expr → (Nat → Expr → Expr) → Expr)
    (paths : List AstPath)
    (m : ModuleUnit) : ModuleUnit :=
  if paths.isEmpty then m
  else
    let decls' := (enumList m.decls).map (fun (dIdx, decl) =>
      match decl with
      | .funGroup defs =>
        let sub0 := stepAstPaths dIdx (stepAstPaths 0 paths)
        if sub0.isEmpty then .funGroup defs
        else
          .funGroup ((enumList defs).map (fun (fIdx, fd) =>
            let fPaths := stepAstPaths fIdx sub0
            if fPaths.isEmpty then fd
            else { fd with body := transformExprAtPaths onMatch fPaths fd.body }))
      | .valDecl ty init =>
        let vPaths := stepAstPaths dIdx (stepAstPaths 1 paths)
        if vPaths.isEmpty then .valDecl ty init
        else .valDecl ty (transformExprAtPaths onMatch vPaths init))
    let main' := match m.main with
      | none => none
      | some (me, mt) =>
        let mPaths := stepAstPaths 2 paths
        if mPaths.isEmpty then some (me, mt)
        else some (transformExprAtPaths onMatch mPaths me, mt)
    { m with decls := decls', main := main' }

def elideApprovedCastsInModule (approvedPaths : List AstPath) (m : ModuleUnit) : ModuleUnit :=
  transformModuleAtPaths
    (fun e goChild =>
      match e with
      | .refineCast _ _ val _ => goChild 0 val
      | _ => e)
    approvedPaths
    m

mutual
def coneTyAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : Ty → Bool
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => true
  | .arrow ps r => coneTyListAdtsIn numAdts keepAdt ps && coneTyAdtsIn numAdts keepAdt r
  | .meth s fn => coneTyAdtsIn numAdts keepAdt s && coneTyAdtsIn numAdts keepAdt fn
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
    coneTyAdtsIn numAdts keepAdt b
  | .tuple ts => coneTyListAdtsIn numAdts keepAdt ts
  | .record fs => coneTyFieldsAdtsIn numAdts keepAdt fs
  | .openRec s | .table s | .row s => coneSchemaAdtsIn numAdts keepAdt s
  | .data adtId args =>
    (decide (adtId ≥ numAdts) || keepAdt adtId) && coneTyVarsAdtsIn numAdts keepAdt args
  | .refine _ args _ u => coneTyVarsAdtsIn numAdts keepAdt args && coneTyAdtsIn numAdts keepAdt u
  | .union a b => coneTyAdtsIn numAdts keepAdt a && coneTyAdtsIn numAdts keepAdt b

def coneRowTailAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : RowTail → Bool
  | .closed | .rvar _ => true
  | .slush t => coneTyAdtsIn numAdts keepAdt t

def coneSchemaAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : Schema → Bool
  | .mk es tl _ => coneKeyFieldsAdtsIn numAdts keepAdt es && coneRowTailAdtsIn numAdts keepAdt tl

def coneKeyFieldsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List (ColKey × Ty) → Bool
  | [] => true
  | (_, t) :: rest => coneTyAdtsIn numAdts keepAdt t && coneKeyFieldsAdtsIn numAdts keepAdt rest

def coneTyListAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => coneTyAdtsIn numAdts keepAdt t && coneTyListAdtsIn numAdts keepAdt ts

def coneTyFieldsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List (PString × Ty) → Bool
  | [] => true
  | (_, t) :: rest => coneTyAdtsIn numAdts keepAdt t && coneTyFieldsAdtsIn numAdts keepAdt rest

def coneTyVarsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List (Variance × Ty) → Bool
  | [] => true
  | (_, t) :: rest => coneTyAdtsIn numAdts keepAdt t && coneTyVarsAdtsIn numAdts keepAdt rest
end

def conePolyArgsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List PolyArg → Bool
  | [] => true
  | .ty t :: rest => coneTyAdtsIn numAdts keepAdt t && conePolyArgsAdtsIn numAdts keepAdt rest
  | .row s :: rest => coneSchemaAdtsIn numAdts keepAdt s && conePolyArgsAdtsIn numAdts keepAdt rest
  | .key _ :: rest => conePolyArgsAdtsIn numAdts keepAdt rest

def coneFieldInstsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List FieldPolyInst → Bool
  | [] => true
  | (_, pas, ps) :: rest =>
    conePolyArgsAdtsIn numAdts keepAdt pas &&
    coneTyListAdtsIn numAdts keepAdt ps &&
    coneFieldInstsAdtsIn numAdts keepAdt rest

def coneSigsAdtsIn (numAdts : Nat) (keepAdt : Nat → Bool) : List RecSig → Bool
  | [] => true
  | (_, ps, rt) :: rest =>
    coneTyListAdtsIn numAdts keepAdt ps &&
    coneTyAdtsIn numAdts keepAdt rt &&
    coneSigsAdtsIn numAdts keepAdt rest

def coneGroundTagAdtIn (numAdts : Nat) (keepAdt : Nat → Bool) : GroundTag → Bool
  | .adt0 adtId => decide (adtId ≥ numAdts) || keepAdt adtId
  | _ => true

mutual
def coneExprRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : Expr → Bool
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ => true
  | .gvar idx => decide (idx ≥ numDefs) || keepDef idx
  | .lam ps body =>
    coneTyListAdtsIn numAdts keepAdt ps && coneExprRefsIn numAdts numDefs keepAdt keepDef body
  | .recLam sigs bodies _ pas =>
    coneSigsAdtsIn numAdts keepAdt sigs &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef bodies &&
    conePolyArgsAdtsIn numAdts keepAdt pas
  | .letrec sigs bodies body =>
    coneSigsAdtsIn numAdts keepAdt sigs &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef bodies &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef body
  | .methVal selfTy fnBody =>
    coneTyAdtsIn numAdts keepAdt selfTy && coneExprRefsIn numAdts numDefs keepAdt keepDef fnBody
  | .instFields x insts =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x && coneFieldInstsAdtsIn numAdts keepAdt insts
  | .tyLam x | .keyLam _ x | .rowLam _ x | .unfold x | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .deref x | .rawArrayLen x | .raise x | .tupleGet x _ | .keyApp x _ =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x
  | .tyApp x t | .fold t x | .sub x t | .tableEmpty1 x t | .allocRef t x =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x && coneTyAdtsIn numAdts keepAdt t
  | .allocUninit t => coneTyAdtsIn numAdts keepAdt t
  | .rowApp x sch =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x && coneSchemaAdtsIn numAdts keepAdt sch
  | .tuple _ es | .primApp _ es => coneExprListRefsIn numAdts numDefs keepAdt keepDef es
  | .record _ fs | .rowLit _ fs => coneExprFieldsRefsIn numAdts numDefs keepAdt keepDef fs
  | .recExtend base updates =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef base &&
    coneExprFieldsRefsIn numAdts numDefs keepAdt keepDef updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayGet a b | .seq a b | .tryCatch a b =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef a && coneExprRefsIn numAdts numDefs keepAdt keepDef b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef a &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef b &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef c
  | .tableLit _ _ ts rows =>
    coneTyListAdtsIn numAdts keepAdt ts && coneExprRowsRefsIn numAdts numDefs keepAdt keepDef rows
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef tbl &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef args
  | .rawArrayLit t es =>
    coneTyAdtsIn numAdts keepAdt t && coneExprListRefsIn numAdts numDefs keepAdt keepDef es
  | .rawArrayOf t a b =>
    coneTyAdtsIn numAdts keepAdt t &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef a &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef b
  | .adtCtor adtId _ ts _ args =>
    (decide (adtId ≥ numAdts) || keepAdt adtId) &&
    coneTyListAdtsIn numAdts keepAdt ts &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef args
  | .cases_ adtId ts rt scrut brs elseBr =>
    (decide (adtId ≥ numAdts) || keepAdt adtId) &&
    coneTyListAdtsIn numAdts keepAdt ts &&
    coneTyAdtsIn numAdts keepAdt rt &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef scrut &&
    coneExprBranchesRefsIn numAdts numDefs keepAdt keepDef brs &&
    coneExprOptRefsIn numAdts numDefs keepAdt keepDef elseBr
  | .isAdt adtId x | .isVariant adtId _ x =>
    (decide (adtId ≥ numAdts) || keepAdt adtId) && coneExprRefsIn numAdts numDefs keepAdt keepDef x
  | .asTag tag a b =>
    coneGroundTagAdtIn numAdts keepAdt tag &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef a &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef b
  | .eqStep sId rId mId args =>
    (decide (sId ≥ numAdts) || keepAdt sId) &&
    (decide (rId ≥ numAdts) || keepAdt rId) &&
    (decide (mId ≥ numAdts) || keepAdt mId) &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef args
  | .let_ t a b | .refineCast t _ a b | .refineCheck t _ a b =>
    coneTyAdtsIn numAdts keepAdt t &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef a &&
    coneExprRefsIn numAdts numDefs keepAdt keepDef b

def coneExprListRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : List Expr → Bool
  | [] => true
  | x :: xs =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x &&
    coneExprListRefsIn numAdts numDefs keepAdt keepDef xs

def coneExprFieldsRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : List (PString × Expr) → Bool
  | [] => true
  | (_, x) :: xs =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef x &&
    coneExprFieldsRefsIn numAdts numDefs keepAdt keepDef xs

def coneExprRowsRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : List (List Expr) → Bool
  | [] => true
  | r :: rs =>
    coneExprListRefsIn numAdts numDefs keepAdt keepDef r &&
    coneExprRowsRefsIn numAdts numDefs keepAdt keepDef rs

def coneExprBranchesRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs =>
    coneExprRefsIn numAdts numDefs keepAdt keepDef b &&
    coneExprBranchesRefsIn numAdts numDefs keepAdt keepDef bs

def coneExprOptRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) : Option Expr → Bool
  | none => true
  | some e => coneExprRefsIn numAdts numDefs keepAdt keepDef e
end

def coneAdtDeclRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) (adt : AdtDecl) : Bool :=
  adt.variants.all (fun v => coneTyFieldsAdtsIn numAdts keepAdt v.fields) &&
  match adt.equalsHook with
  | none => true
  | some hk =>
    (decide (hk.defIdx ≥ numDefs) || keepDef hk.defIdx) &&
    (decide (hk.eqResAdtId ≥ numAdts) || keepAdt hk.eqResAdtId) &&
    (decide (hk.eqModeAdtId ≥ numAdts) || keepAdt hk.eqModeAdtId)

def coneDefEntryRefsIn (numAdts numDefs : Nat) (keepAdt keepDef : Nat → Bool) (d : DefEntry) : Bool :=
  coneTyAdtsIn numAdts keepAdt d.ty && coneExprRefsIn numAdts numDefs keepAdt keepDef d.body

def isClosedConeFlags
    (allAdts : List AdtDecl)
    (allDefs : List DefEntry)
    (seedAdts : List Nat)
    (seedDefs : List Nat)
    (seedTys : List Ty)
    (seedExprs : List Expr)
    (sa sd : Array Bool) : Bool :=
  let nA := allAdts.length
  let nD := allDefs.length
  let keepAdt (i : Nat) : Bool := sa.getD i false
  let keepDef (i : Nat) : Bool := sd.getD i false
  sa.size == nA &&
  sd.size == nD &&
  seedAdts.all (fun id => decide (id ≥ nA) || keepAdt id) &&
  seedDefs.all (fun id => decide (id ≥ nD) || keepDef id) &&
  coneTyListAdtsIn nA keepAdt seedTys &&
  coneExprListRefsIn nA nD keepAdt keepDef seedExprs &&
  (List.range nA).all (fun i =>
    !(keepAdt i) ||
    match allAdts[i]? with
    | some adt => coneAdtDeclRefsIn nA nD keepAdt keepDef adt
    | none => false) &&
  (List.range nD).all (fun i =>
    !(keepDef i) ||
    match allDefs[i]? with
    | some d => coneDefEntryRefsIn nA nD keepAdt keepDef d
    | none => false)

def buildConeMapAux {α : Type} (keep : Nat → Bool) :
    Nat → Nat → List α → List (Option Nat) × List α
  | _, _, [] => ([], [])
  | oldIdx, nextNew, x :: xs =>
    if keep oldIdx then
      let (mRest, lRest) := buildConeMapAux keep (oldIdx + 1) (nextNew + 1) xs
      (some nextNew :: mRest, x :: lRest)
    else
      let (mRest, lRest) := buildConeMapAux keep (oldIdx + 1) nextNew xs
      (none :: mRest, lRest)

private def markConeAdt (id : Nat) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
  if h : id < sa.size then
    if sa[id] then (sa, aq) else (sa.set id true, aq.push id)
  else (sa, aq)

private def markConeDef (id : Nat) (sd : Array Bool) (dq : Array Nat) : Array Bool × Array Nat :=
  if h : id < sd.size then
    if sd[id] then (sd, dq) else (sd.set id true, dq.push id)
  else (sd, dq)

mutual
private def scanConeTy (t : Ty) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
  match t with
  | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => (sa, aq)
  | .arrow ps r =>
    let (sa1, aq1) := scanConeTyList ps sa aq
    scanConeTy r sa1 aq1
  | .meth s fn =>
    let (sa1, aq1) := scanConeTy s sa aq
    scanConeTy fn sa1 aq1
  | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
    scanConeTy b sa aq
  | .tuple ts => scanConeTyList ts sa aq
  | .record fs => scanConeTyFields fs sa aq
  | .openRec s | .table s | .row s => scanConeSchema s sa aq
  | .data adtId args =>
    let (sa1, aq1) := markConeAdt adtId sa aq
    scanConeTyVars args sa1 aq1
  | .refine _ args _ u =>
    let (sa1, aq1) := scanConeTyVars args sa aq
    scanConeTy u sa1 aq1
  | .union a b =>
    let (sa1, aq1) := scanConeTy a sa aq
    scanConeTy b sa1 aq1

private def scanConeRowTail (tl : RowTail) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
  match tl with
  | .closed | .rvar _ => (sa, aq)
  | .slush st => scanConeTy st sa aq

private def scanConeSchema (sch : Schema) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
  match sch with
  | .mk es tl _ =>
    let (sa1, aq1) := scanConeKeyFields es sa aq
    scanConeRowTail tl sa1 aq1

private def scanConeKeyFields : List (ColKey × Ty) → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | (_, x) :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTy x sa aq
    scanConeKeyFields rest sa1 aq1

private def scanConeTyList : List Ty → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | x :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTy x sa aq
    scanConeTyList rest sa1 aq1

private def scanConeTyFields : List (PString × Ty) → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | (_, x) :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTy x sa aq
    scanConeTyFields rest sa1 aq1

private def scanConeTyVars : List (Variance × Ty) → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | (_, x) :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTy x sa aq
    scanConeTyVars rest sa1 aq1
end

private def scanConePolyArgs : List PolyArg → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | .ty t :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTy t sa aq
    scanConePolyArgs rest sa1 aq1
  | .row sch :: rest, sa, aq =>
    let (sa1, aq1) := scanConeSchema sch sa aq
    scanConePolyArgs rest sa1 aq1
  | .key _ :: rest, sa, aq => scanConePolyArgs rest sa aq

private def scanConeFieldInsts : List FieldPolyInst → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | (_, pas, ps) :: rest, sa, aq =>
    let (sa1, aq1) := scanConePolyArgs pas sa aq
    let (sa2, aq2) := scanConeTyList ps sa1 aq1
    scanConeFieldInsts rest sa2 aq2

private def scanConeSigs : List RecSig → Array Bool → Array Nat → Array Bool × Array Nat
  | [], sa, aq => (sa, aq)
  | (_, ps, rt) :: rest, sa, aq =>
    let (sa1, aq1) := scanConeTyList ps sa aq
    let (sa2, aq2) := scanConeTy rt sa1 aq1
    scanConeSigs rest sa2 aq2

mutual
private def scanConeExpr
    (e : Expr)
    (sa : Array Bool) (aq : Array Nat)
    (sd : Array Bool) (dq : Array Nat) : Array Bool × Array Nat × Array Bool × Array Nat :=
  match e with
  | .bvar _ | .lit _ | .refVal _ | .arrVal _ => (sa, aq, sd, dq)
  | .gvar idx =>
    let (sd1, dq1) := markConeDef idx sd dq
    (sa, aq, sd1, dq1)
  | .lam ps body =>
    let (sa1, aq1) := scanConeTyList ps sa aq
    scanConeExpr body sa1 aq1 sd dq
  | .recLam sigs bodies _ pas =>
    let (sa1, aq1) := scanConeSigs sigs sa aq
    let (sa2, aq2, sd2, dq2) := scanConeExprList bodies sa1 aq1 sd dq
    let (sa3, aq3) := scanConePolyArgs pas sa2 aq2
    (sa3, aq3, sd2, dq2)
  | .letrec sigs bodies body =>
    let (sa1, aq1) := scanConeSigs sigs sa aq
    let (sa2, aq2, sd2, dq2) := scanConeExprList bodies sa1 aq1 sd dq
    scanConeExpr body sa2 aq2 sd2 dq2
  | .methVal selfTy fnBody =>
    let (sa1, aq1) := scanConeTy selfTy sa aq
    scanConeExpr fnBody sa1 aq1 sd dq
  | .instFields x insts =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr x sa aq sd dq
    let (sa2, aq2) := scanConeFieldInsts insts sa1 aq1
    (sa2, aq2, sd1, dq1)
  | .tyLam x | .keyLam _ x | .rowLam _ x | .unfold x | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .deref x | .rawArrayLen x | .raise x | .tupleGet x _ | .keyApp x _ =>
    scanConeExpr x sa aq sd dq
  | .tyApp x t | .fold t x | .sub x t | .tableEmpty1 x t | .allocRef t x =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr x sa aq sd dq
    let (sa2, aq2) := scanConeTy t sa1 aq1
    (sa2, aq2, sd1, dq1)
  | .allocUninit t =>
    let (sa1, aq1) := scanConeTy t sa aq
    (sa1, aq1, sd, dq)
  | .rowApp x sch =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr x sa aq sd dq
    let (sa2, aq2) := scanConeSchema sch sa1 aq1
    (sa2, aq2, sd1, dq1)
  | .tuple _ es | .primApp _ es => scanConeExprList es sa aq sd dq
  | .record _ fs | .rowLit _ fs => scanConeExprFields fs sa aq sd dq
  | .recExtend base updates =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr base sa aq sd dq
    scanConeExprFields updates sa1 aq1 sd1 dq1
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayGet a b | .seq a b | .tryCatch a b =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr a sa aq sd dq
    scanConeExpr b sa1 aq1 sd1 dq1
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr a sa aq sd dq
    let (sa2, aq2, sd2, dq2) := scanConeExpr b sa1 aq1 sd1 dq1
    scanConeExpr c sa2 aq2 sd2 dq2
  | .tableLit _ _ ts rows =>
    let (sa1, aq1) := scanConeTyList ts sa aq
    scanConeExprRows rows sa1 aq1 sd dq
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr tbl sa aq sd dq
    scanConeExprList args sa1 aq1 sd1 dq1
  | .rawArrayLit t es =>
    let (sa1, aq1) := scanConeTy t sa aq
    scanConeExprList es sa1 aq1 sd dq
  | .rawArrayOf t a b =>
    let (sa1, aq1) := scanConeTy t sa aq
    let (sa2, aq2, sd2, dq2) := scanConeExpr a sa1 aq1 sd dq
    scanConeExpr b sa2 aq2 sd2 dq2
  | .adtCtor adtId _ ts _ args =>
    let (sa1, aq1) := markConeAdt adtId sa aq
    let (sa2, aq2) := scanConeTyList ts sa1 aq1
    scanConeExprList args sa2 aq2 sd dq
  | .cases_ adtId ts rt scrut brs elseBr =>
    let (sa1, aq1) := markConeAdt adtId sa aq
    let (sa2, aq2) := scanConeTyList ts sa1 aq1
    let (sa3, aq3) := scanConeTy rt sa2 aq2
    let (sa4, aq4, sd4, dq4) := scanConeExpr scrut sa3 aq3 sd dq
    let (sa5, aq5, sd5, dq5) := scanConeExprBranches brs sa4 aq4 sd4 dq4
    scanConeExprOpt elseBr sa5 aq5 sd5 dq5
  | .isAdt adtId x | .isVariant adtId _ x =>
    let (sa1, aq1) := markConeAdt adtId sa aq
    scanConeExpr x sa1 aq1 sd dq
  | .asTag tag a b =>
    let (sa1, aq1) := match tag with
      | .adt0 adtId => markConeAdt adtId sa aq
      | _ => (sa, aq)
    let (sa2, aq2, sd2, dq2) := scanConeExpr a sa1 aq1 sd dq
    scanConeExpr b sa2 aq2 sd2 dq2
  | .eqStep sId rId mId args =>
    let (sa1, aq1) := markConeAdt sId sa aq
    let (sa2, aq2) := markConeAdt rId sa1 aq1
    let (sa3, aq3) := markConeAdt mId sa2 aq2
    scanConeExprList args sa3 aq3 sd dq
  | .let_ t a b | .refineCast t _ a b | .refineCheck t _ a b =>
    let (sa1, aq1) := scanConeTy t sa aq
    let (sa2, aq2, sd2, dq2) := scanConeExpr a sa1 aq1 sd dq
    scanConeExpr b sa2 aq2 sd2 dq2

private def scanConeExprList :
    List Expr → Array Bool → Array Nat → Array Bool → Array Nat →
    Array Bool × Array Nat × Array Bool × Array Nat
  | [], sa, aq, sd, dq => (sa, aq, sd, dq)
  | x :: xs, sa, aq, sd, dq =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr x sa aq sd dq
    scanConeExprList xs sa1 aq1 sd1 dq1

private def scanConeExprFields :
    List (PString × Expr) → Array Bool → Array Nat → Array Bool → Array Nat →
    Array Bool × Array Nat × Array Bool × Array Nat
  | [], sa, aq, sd, dq => (sa, aq, sd, dq)
  | (_, x) :: xs, sa, aq, sd, dq =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr x sa aq sd dq
    scanConeExprFields xs sa1 aq1 sd1 dq1

private def scanConeExprRows :
    List (List Expr) → Array Bool → Array Nat → Array Bool → Array Nat →
    Array Bool × Array Nat × Array Bool × Array Nat
  | [], sa, aq, sd, dq => (sa, aq, sd, dq)
  | r :: rs, sa, aq, sd, dq =>
    let (sa1, aq1, sd1, dq1) := scanConeExprList r sa aq sd dq
    scanConeExprRows rs sa1 aq1 sd1 dq1

private def scanConeExprBranches :
    List (Nat × Expr) → Array Bool → Array Nat → Array Bool → Array Nat →
    Array Bool × Array Nat × Array Bool × Array Nat
  | [], sa, aq, sd, dq => (sa, aq, sd, dq)
  | (_, b) :: bs, sa, aq, sd, dq =>
    let (sa1, aq1, sd1, dq1) := scanConeExpr b sa aq sd dq
    scanConeExprBranches bs sa1 aq1 sd1 dq1

private def scanConeExprOpt :
    Option Expr → Array Bool → Array Nat → Array Bool → Array Nat →
    Array Bool × Array Nat × Array Bool × Array Nat
  | none, sa, aq, sd, dq => (sa, aq, sd, dq)
  | some e, sa, aq, sd, dq => scanConeExpr e sa aq sd dq
end

private def drainConeQueues
    (allAdts : Array AdtDecl)
    (allDefs : Array DefEntry) :
    Nat → Nat → Nat → Array Bool → Array Nat → Array Bool → Array Nat → Array Bool × Array Bool
  | 0, _, _, sa, _, sd, _ => (sa, sd)
  | fuel + 1, aqIdx, dqIdx, sa, aq, sd, dq =>
    if hAq : aqIdx < aq.size then
      let aid := aq[aqIdx]
      if hA : aid < allAdts.size then
        let adt := allAdts[aid]
        let (sa1, aq1) := adt.variants.foldl (fun (s, q) v => scanConeTyFields v.fields s q) (sa, aq)
        let (sa2, aq2, sd2, dq2) :=
          match adt.equalsHook with
          | some hk =>
            let (sd', dq') := markConeDef hk.defIdx sd dq
            let (s1, q1) := markConeAdt hk.eqResAdtId sa1 aq1
            let (s2, q2) := markConeAdt hk.eqModeAdtId s1 q1
            (s2, q2, sd', dq')
          | none => (sa1, aq1, sd, dq)
        drainConeQueues allAdts allDefs fuel (aqIdx + 1) dqIdx sa2 aq2 sd2 dq2
      else
        drainConeQueues allAdts allDefs fuel (aqIdx + 1) dqIdx sa aq sd dq
    else if hDq : dqIdx < dq.size then
      let did := dq[dqIdx]
      if hD : did < allDefs.size then
        let d := allDefs[did]
        let (sa1, aq1) := scanConeTy d.ty sa aq
        let (sa2, aq2, sd2, dq2) := scanConeExpr d.body sa1 aq1 sd dq
        drainConeQueues allAdts allDefs fuel aqIdx (dqIdx + 1) sa2 aq2 sd2 dq2
      else
        drainConeQueues allAdts allDefs fuel aqIdx (dqIdx + 1) sa aq sd dq
    else
      (sa, sd)

def collectReachableCone
    (allAdts : Array AdtDecl)
    (allDefs : Array DefEntry)
    (seedAdts : List Nat)
    (seedDefs : List Nat)
    (seedTys : List Ty)
    (seedExprs : List Expr) : ReachableCone :=
  let sa0 : Array Bool := (List.replicate allAdts.size false).toArray
  let sd0 : Array Bool := (List.replicate allDefs.size false).toArray
  let (sa1, aq1) := seedAdts.foldl (fun (s, q) id => markConeAdt id s q) (sa0, #[])
  let (sd1, dq1) := seedDefs.foldl (fun (s, q) id => markConeDef id s q) (sd0, #[])
  let (sa2, aq2) := scanConeTyList seedTys sa1 aq1
  let (sa3, aq3, sd3, dq3) := scanConeExprList seedExprs sa2 aq2 sd1 dq1
  let (seenAdts, seenDefs) :=
    drainConeQueues allAdts allDefs (allAdts.size + allDefs.size + 1) 0 0 sa3 aq3 sd3 dq3
  let adtsList := allAdts.toList
  let defsList := allDefs.toList
  let (keepAdt, keepDef) : (Nat → Bool) × (Nat → Bool) :=
    if isClosedConeFlags adtsList defsList seedAdts seedDefs seedTys seedExprs seenAdts seenDefs then
      (fun i => seenAdts.getD i false, fun i => seenDefs.getD i false)
    else
      (fun i => decide (i < adtsList.length), fun i => decide (i < defsList.length))
  let (adtMapList, adtList) := buildConeMapAux keepAdt 0 0 adtsList
  let (defMapList, defList) := buildConeMapAux keepDef 0 0 defsList
  {
    adtOldToNew := adtMapList.toArray
    adtList
    defOldToNew := defMapList.toArray
    defList
  }

private def leanPStr (s : PString) : String := Id.run do
  let isPrintAscii := s.units.all (fun u =>
    u == 9 || u == 10 || u == 13 || (32 ≤ u && u ≤ 126))
  if isPrintAscii then
    let mut out := "\""
    for i in [0:s.units.size] do
      let c := s.units[i]!.toNat
      if c == 34 then out := out ++ "\\\""
      else if c == 92 then out := out ++ "\\\\"
      else if c == 10 then out := out ++ "\\n"
      else if c == 13 then out := out ++ "\\r"
      else if c == 9 then out := out ++ "\\t"
      else out := out.push (Char.ofNat c)
    return "(PString.ofString " ++ out ++ "\")"
  else
    let us := s.units.toList.map (fun u => "(" ++ toString u.toNat ++ " : UInt16)")
    return "(PString.mk #[" ++ String.intercalate ", " us ++ "])"

private def leanInt (n : Int) : String :=
  "(" ++ toString n ++ " : Int)"

private def leanOptNat : Option Nat → String
  | none => "none"
  | some n => "(some " ++ toString n ++ ")"

private def leanVariance : Variance → String
  | .cov => ".cov"
  | .contra => ".contra"
  | .inv => ".inv"
  | .bivar => ".bivar"

private def primToLean (p : Prim) : String := Id.run do
  let wire := p.toWireName
  let mut out := "Prim."
  let mut capNext := false
  for ch in wire.toList do
    if ch == '-' then
      capNext := true
    else if capNext then
      let c := ch.toNat
      if 97 ≤ c && c ≤ 122 then out := out.push (Char.ofNat (c - 32))
      else out := out.push ch
      capNext := false
    else
      out := out.push ch
  return out

mutual
def hasInnerValBinder : Expr → Bool
  | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _ | .cases_ _ _ _ _ _ _ | .let_ _ _ _
  | .refineCast _ _ _ _ | .tyLam _ | .keyLam _ _ | .rowLam _ _ => true
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => false
  | .fold _ x | .unfold x
  | .getField x _ | .getFieldDirect x _ | .instFields x _
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x
  | .tableLen x | .tableColCount x | .tableEmpty x | .deref x | .rawArrayLen x
  | .tupleGet x _ | .allocRef _ x => hasInnerValBinder x
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    hasInnerValBinderList es
  | .record _ fs | .rowLit _ fs => hasInnerValBinderFields fs
  | .recExtend base updates => hasInnerValBinder base || hasInnerValBinderFields updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b =>
    hasInnerValBinder a || hasInnerValBinder b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    hasInnerValBinder a || hasInnerValBinder b || hasInnerValBinder c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    hasInnerValBinder tbl || hasInnerValBinderList args
  | .tableLit _ _ _ rows => hasInnerValBinderRows rows

def hasInnerValBinderList : List Expr → Bool
  | [] => false
  | x :: xs => hasInnerValBinder x || hasInnerValBinderList xs

def hasInnerValBinderFields : List (PString × Expr) → Bool
  | [] => false
  | (_, x) :: xs => hasInnerValBinder x || hasInnerValBinderFields xs

def hasInnerValBinderRows : List (List Expr) → Bool
  | [] => false
  | r :: rs => hasInnerValBinderList r || hasInnerValBinderRows rs
end

def coneRemapAdt (cone : ReachableCone) (id : Nat) : Nat :=
  match cone.adtOldToNew[id]? with
  | some (some newId) =>
    if newId < cone.adtList.length then newId else cone.adtList.length + id
  | _ => cone.adtList.length + id

def coneRemapDef (cone : ReachableCone) (id : Nat) : Nat :=
  match cone.defOldToNew[id]? with
  | some (some newId) =>
    if newId < cone.defList.length then newId else cone.defList.length + id
  | _ => cone.defList.length + id

def coneHasAdt (cone : ReachableCone) (id : Nat) : Bool :=
  match cone.adtOldToNew[id]? with
  | some (some newId) => newId < cone.adtList.length
  | _ => false

def coneHasDef (cone : ReachableCone) (id : Nat) : Bool :=
  match cone.defOldToNew[id]? with
  | some (some newId) => newId < cone.defList.length
  | _ => false

mutual
def remapConeTy (cone : ReachableCone) : Ty → Ty
  | .num => .num
  | .str => .str
  | .singStr k => .singStr k
  | .bool => .bool
  | .nothing => .nothing
  | .top => .top
  | .bot => .bot
  | .tvar i => .tvar i
  | .arrow ps r => .arrow (remapConeTyList cone ps) (remapConeTy cone r)
  | .meth s fn => .meth (remapConeTy cone s) (remapConeTy cone fn)
  | .forall_ b => .forall_ (remapConeTy cone b)
  | .forallKey av b => .forallKey av (remapConeTy cone b)
  | .forallRow av b => .forallRow av (remapConeTy cone b)
  | .mu b => .mu (remapConeTy cone b)
  | .tuple ts => .tuple (remapConeTyList cone ts)
  | .record fs => .record (remapConeTyFields cone fs)
  | .openRec s => .openRec (remapConeSchema cone s)
  | .table s => .table (remapConeSchema cone s)
  | .row s => .row (remapConeSchema cone s)
  | .ref x => .ref (remapConeTy cone x)
  | .rawArray x => .rawArray (remapConeTy cone x)
  | .data adtId args => .data (coneRemapAdt cone adtId) (remapConeTyVars cone args)
  | .refine rId args vas u => .refine rId (remapConeTyVars cone args) vas (remapConeTy cone u)
  | .union a b => .union (remapConeTy cone a) (remapConeTy cone b)

def remapConeRowTail (cone : ReachableCone) : RowTail → RowTail
  | .closed => .closed
  | .rvar i => .rvar i
  | .slush t => .slush (remapConeTy cone t)

def remapConeSchema (cone : ReachableCone) : Schema → Schema
  | .mk es tl ord => .mk (remapConeKeyFields cone es) (remapConeRowTail cone tl) ord

def remapConeKeyFields (cone : ReachableCone) : List (ColKey × Ty) → List (ColKey × Ty)
  | [] => []
  | (k, t) :: rest => (k, remapConeTy cone t) :: remapConeKeyFields cone rest

def remapConeTyList (cone : ReachableCone) : List Ty → List Ty
  | [] => []
  | t :: ts => remapConeTy cone t :: remapConeTyList cone ts

def remapConeTyFields (cone : ReachableCone) : List (PString × Ty) → List (PString × Ty)
  | [] => []
  | (k, t) :: rest => (k, remapConeTy cone t) :: remapConeTyFields cone rest

def remapConeTyVars (cone : ReachableCone) : List (Variance × Ty) → List (Variance × Ty)
  | [] => []
  | (v, t) :: rest => (v, remapConeTy cone t) :: remapConeTyVars cone rest
end

def remapConePolyArg (cone : ReachableCone) : PolyArg → PolyArg
  | .ty t => .ty (remapConeTy cone t)
  | .key k => .key k
  | .row s => .row (remapConeSchema cone s)

def remapConePolyArgs (cone : ReachableCone) : List PolyArg → List PolyArg
  | [] => []
  | a :: rest => remapConePolyArg cone a :: remapConePolyArgs cone rest

def remapConeFieldInsts (cone : ReachableCone) : List FieldPolyInst → List FieldPolyInst
  | [] => []
  | (k, pas, ps) :: rest =>
    (k, remapConePolyArgs cone pas, remapConeTyList cone ps) :: remapConeFieldInsts cone rest

def remapConeRecSig (cone : ReachableCone) : RecSig → RecSig
  | (pbs, ps, rt) => (pbs, remapConeTyList cone ps, remapConeTy cone rt)

def remapConeRecSigs (cone : ReachableCone) : List RecSig → List RecSig
  | [] => []
  | s :: rest => remapConeRecSig cone s :: remapConeRecSigs cone rest

def remapConeGroundTag (cone : ReachableCone) : GroundTag → GroundTag
  | .num => .num
  | .str => .str
  | .bool => .bool
  | .nothing => .nothing
  | .adt0 adtId => .adt0 (coneRemapAdt cone adtId)

mutual
def remapConeExpr (cone : ReachableCone) : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar (coneRemapDef cone i)
  | .lit l => .lit l
  | .lam ps body => .lam (remapConeTyList cone ps) (remapConeExpr cone body)
  | .recLam sigs bodies idx pArgs =>
    .recLam (remapConeRecSigs cone sigs) (remapConeExprList cone bodies) idx (remapConePolyArgs cone pArgs)
  | .letrec sigs bodies body =>
    .letrec (remapConeRecSigs cone sigs) (remapConeExprList cone bodies) (remapConeExpr cone body)
  | .methVal selfTy fnBody => .methVal (remapConeTy cone selfTy) (remapConeExpr cone fnBody)
  | .tyLam body => .tyLam (remapConeExpr cone body)
  | .tyApp x t => .tyApp (remapConeExpr cone x) (remapConeTy cone t)
  | .keyLam av body => .keyLam av (remapConeExpr cone body)
  | .keyApp x k => .keyApp (remapConeExpr cone x) k
  | .rowLam av body => .rowLam av (remapConeExpr cone body)
  | .rowApp x s => .rowApp (remapConeExpr cone x) (remapConeSchema cone s)
  | .fold t x => .fold (remapConeTy cone t) (remapConeExpr cone x)
  | .unfold x => .unfold (remapConeExpr cone x)
  | .tuple al es => .tuple al (remapConeExprList cone es)
  | .tupleGet x idx => .tupleGet (remapConeExpr cone x) idx
  | .record al fs => .record al (remapConeExprFields cone fs)
  | .recExtend base updates => .recExtend (remapConeExpr cone base) (remapConeExprFields cone updates)
  | .instFields x insts => .instFields (remapConeExpr cone x) (remapConeFieldInsts cone insts)
  | .getField x k => .getField (remapConeExpr cone x) k
  | .getFieldDirect x k => .getFieldDirect (remapConeExpr cone x) k
  | .rowLit al fs => .rowLit al (remapConeExprFields cone fs)
  | .rowLit1 a b => .rowLit1 (remapConeExpr cone a) (remapConeExpr cone b)
  | .rowGet a b => .rowGet (remapConeExpr cone a) (remapConeExpr cone b)
  | .rowHas a b => .rowHas (remapConeExpr cone a) (remapConeExpr cone b)
  | .rowColCount a => .rowColCount (remapConeExpr cone a)
  | .rowColNameN a b => .rowColNameN (remapConeExpr cone a) (remapConeExpr cone b)
  | .tableLit al cs ts rows =>
    .tableLit al cs (remapConeTyList cone ts) (remapConeExprRows cone rows)
  | .tableEmpty1 c vt => .tableEmpty1 (remapConeExpr cone c) (remapConeTy cone vt)
  | .tableEmptyFromRow r => .tableEmptyFromRow (remapConeExpr cone r)
  | .tableLen t => .tableLen (remapConeExpr cone t)
  | .tableColCount t => .tableColCount (remapConeExpr cone t)
  | .tableColNameN t i => .tableColNameN (remapConeExpr cone t) (remapConeExpr cone i)
  | .tableRowN t i => .tableRowN (remapConeExpr cone t) (remapConeExpr cone i)
  | .tableCell t i c => .tableCell (remapConeExpr cone t) (remapConeExpr cone i) (remapConeExpr cone c)
  | .tableCellIndex t i j =>
    .tableCellIndex (remapConeExpr cone t) (remapConeExpr cone i) (remapConeExpr cone j)
  | .tableRow t as_ => .tableRow (remapConeExpr cone t) (remapConeExprList cone as_)
  | .tableEmpty t => .tableEmpty (remapConeExpr cone t)
  | .tableAddRow t r => .tableAddRow (remapConeExpr cone t) (remapConeExpr cone r)
  | .tableStack t1 t2 => .tableStack (remapConeExpr cone t1) (remapConeExpr cone t2)
  | .tableHConcat t1 t2 => .tableHConcat (remapConeExpr cone t1) (remapConeExpr cone t2)
  | .tableReplaceCol t c vt =>
    .tableReplaceCol (remapConeExpr cone t) (remapConeExpr cone c) (remapConeExpr cone vt)
  | .tableDrop t c => .tableDrop (remapConeExpr cone t) (remapConeExpr cone c)
  | .tableRename t o n =>
    .tableRename (remapConeExpr cone t) (remapConeExpr cone o) (remapConeExpr cone n)
  | .tableSelect t cs => .tableSelect (remapConeExpr cone t) (remapConeExprList cone cs)
  | .refVal loc => .refVal loc
  | .allocRef t x => .allocRef (remapConeTy cone t) (remapConeExpr cone x)
  | .allocUninit t => .allocUninit (remapConeTy cone t)
  | .deref x => .deref (remapConeExpr cone x)
  | .setRef r v => .setRef (remapConeExpr cone r) (remapConeExpr cone v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit t es => .rawArrayLit (remapConeTy cone t) (remapConeExprList cone es)
  | .rawArrayOf t i c =>
    .rawArrayOf (remapConeTy cone t) (remapConeExpr cone i) (remapConeExpr cone c)
  | .rawArrayGet a i => .rawArrayGet (remapConeExpr cone a) (remapConeExpr cone i)
  | .rawArraySet a i v =>
    .rawArraySet (remapConeExpr cone a) (remapConeExpr cone i) (remapConeExpr cone v)
  | .rawArrayLen a => .rawArrayLen (remapConeExpr cone a)
  | .adtCtor adtId varIdx ts al args =>
    .adtCtor (coneRemapAdt cone adtId) varIdx (remapConeTyList cone ts) al (remapConeExprList cone args)
  | .cases_ adtId ts rt scrut brs elseBr =>
    .cases_ (coneRemapAdt cone adtId) (remapConeTyList cone ts) (remapConeTy cone rt)
      (remapConeExpr cone scrut) (remapConeExprBranches cone brs) (remapConeExprOpt cone elseBr)
  | .isAdt adtId x => .isAdt (coneRemapAdt cone adtId) (remapConeExpr cone x)
  | .isVariant adtId varIdx x => .isVariant (coneRemapAdt cone adtId) varIdx (remapConeExpr cone x)
  | .asTag tag s eb => .asTag (remapConeGroundTag cone tag) (remapConeExpr cone s) (remapConeExpr cone eb)
  | .app fn args => .app (remapConeExpr cone fn) (remapConeExprList cone args)
  | .primApp p args => .primApp p (remapConeExprList cone args)
  | .eqStep s r m args =>
    .eqStep (coneRemapAdt cone s) (coneRemapAdt cone r) (coneRemapAdt cone m) (remapConeExprList cone args)
  | .let_ t val body =>
    .let_ (remapConeTy cone t) (remapConeExpr cone val) (remapConeExpr cone body)
  | .if_ c t eb => .if_ (remapConeExpr cone c) (remapConeExpr cone t) (remapConeExpr cone eb)
  | .seq a b => .seq (remapConeExpr cone a) (remapConeExpr cone b)
  | .sub x t => .sub (remapConeExpr cone x) (remapConeTy cone t)
  | .tryCatch b h => .tryCatch (remapConeExpr cone b) (remapConeExpr cone h)
  | .raise x => .raise (remapConeExpr cone x)
  | .refineCast t lbl val cond =>
    .refineCast (remapConeTy cone t) lbl (remapConeExpr cone val) (remapConeExpr cone cond)
  | .refineCheck t lbl val cond =>
    .refineCheck (remapConeTy cone t) lbl (remapConeExpr cone val) (remapConeExpr cone cond)

def remapConeExprList (cone : ReachableCone) : List Expr → List Expr
  | [] => []
  | x :: xs => remapConeExpr cone x :: remapConeExprList cone xs

def remapConeExprFields (cone : ReachableCone) : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, x) :: xs => (k, remapConeExpr cone x) :: remapConeExprFields cone xs

def remapConeExprRows (cone : ReachableCone) : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => remapConeExprList cone r :: remapConeExprRows cone rs

def remapConeExprBranches (cone : ReachableCone) : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vi, b) :: bs => (vi, remapConeExpr cone b) :: remapConeExprBranches cone bs

def remapConeExprOpt (cone : ReachableCone) : Option Expr → Option Expr
  | none => none
  | some e => some (remapConeExpr cone e)
end

def remapConeVariantDecl (cone : ReachableCone) (v : VariantDecl) : VariantDecl :=
  { v with fields := remapConeTyFields cone v.fields }

def remapConeEqualsHook (cone : ReachableCone) (hk : AdtEqualsHook) : AdtEqualsHook :=
  { defIdx := coneRemapDef cone hk.defIdx
    eqResAdtId := coneRemapAdt cone hk.eqResAdtId
    eqModeAdtId := coneRemapAdt cone hk.eqModeAdtId }

def remapConeAdtDecl (cone : ReachableCone) (a : AdtDecl) : AdtDecl :=
  { a with
    variants := a.variants.map (remapConeVariantDecl cone)
    equalsHook := a.equalsHook.map (remapConeEqualsHook cone) }

def remapConeDefEntry (cone : ReachableCone) (d : DefEntry) : DefEntry :=
  { ty := remapConeTy cone d.ty
    body := remapConeExpr cone d.body }

def coneVcAdts (cone : ReachableCone) : Adts :=
  cone.adtList.map (remapConeAdtDecl cone)

def coneVcDefs (cone : ReachableCone) : Defs :=
  cone.defList.map (remapConeDefEntry cone)

private def printConeColKey : ColKey → String
  | .lit s => "(ColKey.lit " ++ leanPStr s ++ ")"
  | .kvar idx => "(ColKey.kvar " ++ toString idx ++ ")"

private def printConeValIndex : ValIndex → String
  | .global defIdx isRef => "(ValIndex.global " ++ toString defIdx ++ " " ++ (if isRef then "true" else "false") ++ ")"
  | .local idx => "(ValIndex.local " ++ toString idx ++ ")"
  | .param ad p => "(ValIndex.param " ++ toString ad ++ " " ++ toString p ++ ")"
  | .unres => "ValIndex.unres"

mutual
def printConeRowTail (cone : ReachableCone) (tyParamNames : Array String) (tl : RowTail) (tyDepth : Nat) : String :=
  match tl with
  | .closed => "RowTail.closed"
  | .rvar idx => "(RowTail.rvar " ++ toString idx ++ ")"
  | .slush t => "(RowTail.slush " ++ printConeTy cone tyParamNames t tyDepth ++ ")"

def printConeSchema (cone : ReachableCone) (tyParamNames : Array String) (s : Schema) (tyDepth : Nat) : String :=
  match s with
  | .mk entries tl ord =>
    let es := String.intercalate ", " (printConeKeyFields cone tyParamNames entries tyDepth)
    "(Schema.mk [" ++ es ++ "] " ++ printConeRowTail cone tyParamNames tl tyDepth ++ " " ++ (if ord then "true" else "false") ++ ")"

def printConeKeyFields (cone : ReachableCone) (tyParamNames : Array String) :
    List (ColKey × Ty) → Nat → List String
  | [], _ => []
  | (k, t) :: rest, tyDepth =>
    ("(" ++ printConeColKey k ++ ", " ++ printConeTy cone tyParamNames t tyDepth ++ ")") ::
      printConeKeyFields cone tyParamNames rest tyDepth

def printConeTyList (cone : ReachableCone) (tyParamNames : Array String) :
    List Ty → Nat → List String
  | [], _ => []
  | t :: rest, tyDepth =>
    printConeTy cone tyParamNames t tyDepth :: printConeTyList cone tyParamNames rest tyDepth

def printConeTyFields (cone : ReachableCone) (tyParamNames : Array String) :
    List (PString × Ty) → Nat → List String
  | [], _ => []
  | (k, ft) :: rest, tyDepth =>
    ("(" ++ leanPStr k ++ ", " ++ printConeTy cone tyParamNames ft tyDepth ++ ")") ::
      printConeTyFields cone tyParamNames rest tyDepth

def printConeTyVars (cone : ReachableCone) (tyParamNames : Array String) :
    List (Variance × Ty) → Nat → List String
  | [], _ => []
  | (v, aty) :: rest, tyDepth =>
    ("(" ++ leanVariance v ++ ", " ++ printConeTy cone tyParamNames aty tyDepth ++ ")") ::
      printConeTyVars cone tyParamNames rest tyDepth

def printConeTy (cone : ReachableCone) (tyParamNames : Array String) (t : Ty) (tyDepth : Nat := 0) : String :=
  match t with
  | .num => "Ty.num"
  | .str => "Ty.str"
  | .singStr k => "(Ty.singStr " ++ printConeColKey k ++ ")"
  | .bool => "Ty.bool"
  | .nothing => "Ty.nothing"
  | .top => "Ty.top"
  | .bot => "Ty.bot"
  | .tvar idx =>
    if idx < tyDepth then "(Ty.tvar " ++ toString idx ++ ")"
    else
      let pIdx := idx - tyDepth
      if h : pIdx < tyParamNames.size then tyParamNames[pIdx]
      else "(Ty.tvar " ++ toString (idx - tyParamNames.size) ++ ")"
  | .arrow ps r =>
    "(Ty.arrow [" ++ String.intercalate ", " (printConeTyList cone tyParamNames ps tyDepth) ++ "] " ++
      printConeTy cone tyParamNames r tyDepth ++ ")"
  | .meth s fn =>
    "(Ty.meth " ++ printConeTy cone tyParamNames s tyDepth ++ " " ++ printConeTy cone tyParamNames fn tyDepth ++ ")"
  | .forall_ b =>
    "(Ty.forall_ " ++ printConeTy cone tyParamNames b (tyDepth + 1) ++ ")"
  | .forallKey av b =>
    "(Ty.forallKey [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++
      printConeTy cone tyParamNames b tyDepth ++ ")"
  | .forallRow av b =>
    "(Ty.forallRow [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++
      printConeTy cone tyParamNames b tyDepth ++ ")"
  | .mu b =>
    "(Ty.mu " ++ printConeTy cone tyParamNames b (tyDepth + 1) ++ ")"
  | .tuple ts =>
    "(Ty.tuple [" ++ String.intercalate ", " (printConeTyList cone tyParamNames ts tyDepth) ++ "])"
  | .record fs =>
    "(Ty.record [" ++ String.intercalate ", " (printConeTyFields cone tyParamNames fs tyDepth) ++ "])"
  | .openRec s => "(Ty.openRec " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .table s => "(Ty.table " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .row s => "(Ty.row " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .ref x => "(Ty.ref " ++ printConeTy cone tyParamNames x tyDepth ++ ")"
  | .rawArray x => "(Ty.rawArray " ++ printConeTy cone tyParamNames x tyDepth ++ ")"
  | .data adtId args =>
    "(Ty.data " ++ toString (coneRemapAdt cone adtId) ++ " [" ++
      String.intercalate ", " (printConeTyVars cone tyParamNames args tyDepth) ++ "])"
  | .refine rId args vas u =>
    "(Ty.refine " ++ toString rId ++ " [" ++
      String.intercalate ", " (printConeTyVars cone tyParamNames args tyDepth) ++ "] [" ++
      String.intercalate ", " (vas.map printConeValIndex) ++ "] " ++
      printConeTy cone tyParamNames u tyDepth ++ ")"
  | .union a b =>
    "(Ty.union " ++ printConeTy cone tyParamNames a tyDepth ++ " " ++ printConeTy cone tyParamNames b tyDepth ++ ")"
end

private def printConePolyBinder : PolyBinder → String
  | .ty => "PolyBinder.ty"
  | .key av => "(PolyBinder.key [" ++ String.intercalate ", " (av.map printConeColKey) ++ "])"
  | .row av => "(PolyBinder.row [" ++ String.intercalate ", " (av.map printConeColKey) ++ "])"

private def printConePolyArg (cone : ReachableCone) (tyParamNames : Array String) (a : PolyArg) (tyDepth : Nat) : String :=
  match a with
  | .ty t => "(PolyArg.ty " ++ printConeTy cone tyParamNames t tyDepth ++ ")"
  | .key k => "(PolyArg.key " ++ printConeColKey k ++ ")"
  | .row s => "(PolyArg.row " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"

private def printConeNumVal : NumVal → String
  | .exact n d => "(NumVal.exact " ++ leanInt n ++ " " ++ toString d ++ ")"
  | .rough bits => "(NumVal.rough (" ++ toString bits.toNat ++ " : UInt64))"

private def printConeLit : Lit → String
  | .num nv => "(Lit.num " ++ printConeNumVal nv ++ ")"
  | .str s => "(Lit.str " ++ leanPStr s ++ ")"
  | .bool b => "(Lit.bool " ++ (if b then "true" else "false") ++ ")"
  | .nothing => "Lit.nothing"

private def printConeGroundTag (cone : ReachableCone) : GroundTag → String
  | .num => "GroundTag.num"
  | .str => "GroundTag.str"
  | .bool => "GroundTag.bool"
  | .nothing => "GroundTag.nothing"
  | .adt0 adtId => "(GroundTag.adt0 " ++ toString (coneRemapAdt cone adtId) ++ ")"

private def printConeRecSig (cone : ReachableCone) (tyParamNames : Array String) (s : RecSig) (tyDepth : Nat) : String :=
  let (pbs, ps, rt) := s
  let (nt, _, _) := countPolyBinders pbs
  let innerTyD := tyDepth + nt
  "([" ++ String.intercalate ", " (pbs.map printConePolyBinder) ++ "], [" ++
    String.intercalate ", " (printConeTyList cone tyParamNames ps innerTyD) ++ "], " ++
    printConeTy cone tyParamNames rt innerTyD ++ ")"

mutual
def printConeRawExpr
    (cone : ReachableCone)
    (tyParamNames : Array String)
    (e : Expr)
    (tyDepth : Nat)
    (directBvarNames : Option (Nat × Array String)) : String :=
  match e with
  | .bvar idx =>
    match directBvarNames with
    | some (keep, names) =>
      if idx < keep then "(Expr.bvar " ++ toString idx ++ ")"
      else
        let rel := idx - keep
        if h : rel < names.size then names[rel]
        else "(Expr.bvar " ++ toString (idx - names.size) ++ ")"
    | none => "(Expr.bvar " ++ toString idx ++ ")"
  | .gvar idx => "(Expr.gvar " ++ toString (coneRemapDef cone idx) ++ ")"
  | .lit l => "(Expr.lit " ++ printConeLit l ++ ")"
  | .lam ps body =>
    "(Expr.lam [" ++ String.intercalate ", " (printConeTyList cone tyParamNames ps tyDepth) ++ "] " ++
      printConeRawExpr cone tyParamNames body tyDepth none ++ ")"
  | .recLam sigs bodies idx pArgs =>
    let bodiesStr := String.intercalate ", " (printConeRecBodies cone tyParamNames sigs bodies tyDepth)
    "(Expr.recLam [" ++ String.intercalate ", " (sigs.map (printConeRecSig cone tyParamNames · tyDepth)) ++ "] [" ++
      bodiesStr ++ "] " ++ toString idx ++ " [" ++
      String.intercalate ", " (pArgs.map (printConePolyArg cone tyParamNames · tyDepth)) ++ "])"
  | .letrec sigs bodies body =>
    let bodiesStr := String.intercalate ", " (printConeRecBodies cone tyParamNames sigs bodies tyDepth)
    "(Expr.letrec [" ++ String.intercalate ", " (sigs.map (printConeRecSig cone tyParamNames · tyDepth)) ++ "] [" ++
      bodiesStr ++ "] " ++ printConeRawExpr cone tyParamNames body tyDepth none ++ ")"
  | .methVal selfTy fnBody =>
    "(Expr.methVal " ++ printConeTy cone tyParamNames selfTy tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames fnBody tyDepth none ++ ")"
  | .tyLam body => "(Expr.tyLam " ++ printConeRawExpr cone tyParamNames body (tyDepth + 1) none ++ ")"
  | .tyApp x t =>
    "(Expr.tyApp " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++
      printConeTy cone tyParamNames t tyDepth ++ ")"
  | .keyLam av body =>
    "(Expr.keyLam [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++
      printConeRawExpr cone tyParamNames body tyDepth none ++ ")"
  | .keyApp x k =>
    "(Expr.keyApp " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++ printConeColKey k ++ ")"
  | .rowLam av body =>
    "(Expr.rowLam [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++
      printConeRawExpr cone tyParamNames body tyDepth none ++ ")"
  | .rowApp x s =>
    "(Expr.rowApp " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++
      printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .fold t x =>
    "(Expr.fold " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .unfold x => "(Expr.unfold " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .tuple al es =>
    "(Expr.tuple " ++ leanOptNat al ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames es tyDepth directBvarNames) ++ "])"
  | .tupleGet x idx =>
    "(Expr.tupleGet " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++ toString idx ++ ")"
  | .record al fs =>
    "(Expr.record " ++ leanOptNat al ++ " [" ++
      String.intercalate ", " (printConeRawExprFields cone tyParamNames fs tyDepth directBvarNames) ++ "])"
  | .recExtend base updates =>
    "(Expr.recExtend " ++ printConeRawExpr cone tyParamNames base tyDepth directBvarNames ++ " [" ++
      String.intercalate ", " (printConeRawExprFields cone tyParamNames updates tyDepth directBvarNames) ++ "])"
  | .instFields x insts =>
    let isStr := String.intercalate ", " (insts.map (fun (nm, pas, ps) =>
      "(" ++ leanPStr nm ++ ", [" ++
        String.intercalate ", " (pas.map (printConePolyArg cone tyParamNames · tyDepth)) ++ "], [" ++
        String.intercalate ", " (printConeTyList cone tyParamNames ps tyDepth) ++ "])"))
    "(Expr.instFields " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " [" ++ isStr ++ "])"
  | .getField x k =>
    "(Expr.getField " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++ leanPStr k ++ ")"
  | .getFieldDirect x k =>
    "(Expr.getFieldDirect " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++ leanPStr k ++ ")"
  | .rowLit al fs =>
    "(Expr.rowLit " ++ leanOptNat al ++ " [" ++
      String.intercalate ", " (printConeRawExprFields cone tyParamNames fs tyDepth directBvarNames) ++ "])"
  | .rowLit1 a b =>
    "(Expr.rowLit1 " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ ")"
  | .rowGet a b =>
    "(Expr.rowGet " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ ")"
  | .rowHas a b =>
    "(Expr.rowHas " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ ")"
  | .rowColCount a =>
    "(Expr.rowColCount " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ ")"
  | .rowColNameN a b =>
    "(Expr.rowColNameN " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ ")"
  | .tableLit al cs ts rows =>
    let csStr := String.intercalate ", " (cs.map leanPStr)
    let tsStr := String.intercalate ", " (printConeTyList cone tyParamNames ts tyDepth)
    let rsStr := String.intercalate ", " (printConeRawExprRows cone tyParamNames rows tyDepth directBvarNames)
    "(Expr.tableLit " ++ leanOptNat al ++ " [" ++ csStr ++ "] [" ++ tsStr ++ "] [" ++ rsStr ++ "])"
  | .tableEmpty1 c vt =>
    "(Expr.tableEmpty1 " ++ printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ " " ++
      printConeTy cone tyParamNames vt tyDepth ++ ")"
  | .tableEmptyFromRow r =>
    "(Expr.tableEmptyFromRow " ++ printConeRawExpr cone tyParamNames r tyDepth directBvarNames ++ ")"
  | .tableLen t => "(Expr.tableLen " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ ")"
  | .tableColCount t =>
    "(Expr.tableColCount " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ ")"
  | .tableColNameN t i =>
    "(Expr.tableColNameN " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ ")"
  | .tableRowN t i =>
    "(Expr.tableRowN " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ ")"
  | .tableCell t i c =>
    "(Expr.tableCell " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ ")"
  | .tableCellIndex t i j =>
    "(Expr.tableCellIndex " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames j tyDepth directBvarNames ++ ")"
  | .tableRow t as_ =>
    "(Expr.tableRow " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames as_ tyDepth directBvarNames) ++ "])"
  | .tableEmpty t => "(Expr.tableEmpty " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ ")"
  | .tableAddRow t r =>
    "(Expr.tableAddRow " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames r tyDepth directBvarNames ++ ")"
  | .tableStack t1 t2 =>
    "(Expr.tableStack " ++ printConeRawExpr cone tyParamNames t1 tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames t2 tyDepth directBvarNames ++ ")"
  | .tableHConcat t1 t2 =>
    "(Expr.tableHConcat " ++ printConeRawExpr cone tyParamNames t1 tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames t2 tyDepth directBvarNames ++ ")"
  | .tableReplaceCol t c vt =>
    "(Expr.tableReplaceCol " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames vt tyDepth directBvarNames ++ ")"
  | .tableDrop t c =>
    "(Expr.tableDrop " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ ")"
  | .tableRename t o n =>
    "(Expr.tableRename " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames o tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames n tyDepth directBvarNames ++ ")"
  | .tableSelect t cs =>
    "(Expr.tableSelect " ++ printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames cs tyDepth directBvarNames) ++ "])"
  | .refVal loc => "(Expr.refVal " ++ toString loc ++ ")"
  | .allocRef t x =>
    "(Expr.allocRef " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .allocUninit t => "(Expr.allocUninit " ++ printConeTy cone tyParamNames t tyDepth ++ ")"
  | .deref x => "(Expr.deref " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .setRef r v =>
    "(Expr.setRef " ++ printConeRawExpr cone tyParamNames r tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames v tyDepth directBvarNames ++ ")"
  | .arrVal loc => "(Expr.arrVal " ++ toString loc ++ ")"
  | .rawArrayLit t es =>
    "(Expr.rawArrayLit " ++ printConeTy cone tyParamNames t tyDepth ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames es tyDepth directBvarNames) ++ "])"
  | .rawArrayOf t i c =>
    "(Expr.rawArrayOf " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ ")"
  | .rawArrayGet a i =>
    "(Expr.rawArrayGet " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ ")"
  | .rawArraySet a i v =>
    "(Expr.rawArraySet " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames i tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames v tyDepth directBvarNames ++ ")"
  | .rawArrayLen a => "(Expr.rawArrayLen " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ ")"
  | .adtCtor adtId varIdx ts al args =>
    "(Expr.adtCtor " ++ toString (coneRemapAdt cone adtId) ++ " " ++ toString varIdx ++ " [" ++
      String.intercalate ", " (printConeTyList cone tyParamNames ts tyDepth) ++ "] " ++
      leanOptNat al ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames args tyDepth directBvarNames) ++ "])"
  | .cases_ adtId ts rt scrut brs elseBr =>
    let brsStr := String.intercalate ", " (printConeRawExprBranches cone tyParamNames brs tyDepth)
    let elseStr := printConeRawExprOpt cone tyParamNames elseBr tyDepth directBvarNames
    "(Expr.cases_ " ++ toString (coneRemapAdt cone adtId) ++ " [" ++
      String.intercalate ", " (printConeTyList cone tyParamNames ts tyDepth) ++ "] " ++
      printConeTy cone tyParamNames rt tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames scrut tyDepth directBvarNames ++ " [" ++ brsStr ++ "] " ++ elseStr ++ ")"
  | .isAdt adtId x =>
    "(Expr.isAdt " ++ toString (coneRemapAdt cone adtId) ++ " " ++
      printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .isVariant adtId varIdx x =>
    "(Expr.isVariant " ++ toString (coneRemapAdt cone adtId) ++ " " ++ toString varIdx ++ " " ++
      printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .asTag tag s eb =>
    "(Expr.asTag " ++ printConeGroundTag cone tag ++ " " ++
      printConeRawExpr cone tyParamNames s tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames eb tyDepth directBvarNames ++ ")"
  | .app fn args =>
    "(Expr.app " ++ printConeRawExpr cone tyParamNames fn tyDepth directBvarNames ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames args tyDepth directBvarNames) ++ "])"
  | .primApp p args =>
    "(Expr.primApp " ++ primToLean p ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames args tyDepth directBvarNames) ++ "])"
  | .eqStep s r m args =>
    "(Expr.eqStep " ++ toString (coneRemapAdt cone s) ++ " " ++ toString (coneRemapAdt cone r) ++ " " ++
      toString (coneRemapAdt cone m) ++ " [" ++
      String.intercalate ", " (printConeRawExprList cone tyParamNames args tyDepth directBvarNames) ++ "])"
  | .let_ t val body =>
    "(Expr.let_ " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++
      printConeRawExpr cone tyParamNames val tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames body tyDepth none ++ ")"
  | .if_ c t eb =>
    "(Expr.if_ " ++ printConeRawExpr cone tyParamNames c tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames t tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames eb tyDepth directBvarNames ++ ")"
  | .seq a b =>
    "(Expr.seq " ++ printConeRawExpr cone tyParamNames a tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ ")"
  | .sub x t =>
    "(Expr.sub " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ " " ++
      printConeTy cone tyParamNames t tyDepth ++ ")"
  | .tryCatch b h =>
    "(Expr.tryCatch " ++ printConeRawExpr cone tyParamNames b tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames h tyDepth directBvarNames ++ ")"
  | .raise x => "(Expr.raise " ++ printConeRawExpr cone tyParamNames x tyDepth directBvarNames ++ ")"
  | .refineCast t lbl val cond =>
    "(Expr.refineCast " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ leanPStr lbl ++ " " ++
      printConeRawExpr cone tyParamNames val tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames cond tyDepth none ++ ")"
  | .refineCheck t lbl val cond =>
    "(Expr.refineCheck " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ leanPStr lbl ++ " " ++
      printConeRawExpr cone tyParamNames val tyDepth directBvarNames ++ " " ++
      printConeRawExpr cone tyParamNames cond tyDepth directBvarNames ++ ")"

def printConeRawExprList
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    List Expr → Nat → Option (Nat × Array String) → List String
  | [], _, _ => []
  | x :: xs, tyDepth, db =>
    printConeRawExpr cone tyParamNames x tyDepth db :: printConeRawExprList cone tyParamNames xs tyDepth db

def printConeRawExprFields
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    List (PString × Expr) → Nat → Option (Nat × Array String) → List String
  | [], _, _ => []
  | (k, x) :: xs, tyDepth, db =>
    ("(" ++ leanPStr k ++ ", " ++ printConeRawExpr cone tyParamNames x tyDepth db ++ ")") ::
      printConeRawExprFields cone tyParamNames xs tyDepth db

def printConeRawExprRows
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    List (List Expr) → Nat → Option (Nat × Array String) → List String
  | [], _, _ => []
  | r :: rs, tyDepth, db =>
    ("[" ++ String.intercalate ", " (printConeRawExprList cone tyParamNames r tyDepth db) ++ "]") ::
      printConeRawExprRows cone tyParamNames rs tyDepth db

def printConeRawExprBranches
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    List (Nat × Expr) → Nat → List String
  | [], _ => []
  | (vi, b) :: rest, tyDepth =>
    ("(" ++ toString vi ++ ", " ++ printConeRawExpr cone tyParamNames b tyDepth none ++ ")") ::
      printConeRawExprBranches cone tyParamNames rest tyDepth

def printConeRawExprOpt
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    Option Expr → Nat → Option (Nat × Array String) → String
  | none, _, _ => "none"
  | some eb, tyDepth, db => "(some " ++ printConeRawExpr cone tyParamNames eb tyDepth db ++ ")"

def printConeRecBodies
    (cone : ReachableCone)
    (tyParamNames : Array String) :
    List RecSig → List Expr → Nat → List String
  | _, [], _ => []
  | [], b :: bs, tyDepth =>
    printConeRawExpr cone tyParamNames b tyDepth none :: printConeRecBodies cone tyParamNames [] bs tyDepth
  | (pbs, _, _) :: ss, b :: bs, tyDepth =>
    printConeRawExpr cone tyParamNames b (tyDepth + (countPolyBinders pbs).1) none ::
      printConeRecBodies cone tyParamNames ss bs tyDepth
end

private def printOpenExprInEnv
    (cone : ReachableCone)
    (tyParamNames : Array String)
    (e : Expr)
    (envVarNames : Array String) : String :=
  if !hasInnerValBinder e then
    printConeRawExpr cone tyParamNames e 0 (some (0, envVarNames))
  else
    "(substList vcAdts [" ++ String.intercalate ", " envVarNames.toList ++ "] " ++
      printConeRawExpr cone tyParamNames e 0 none ++ ")"

private def printConeAdtDecl (cone : ReachableCone) (a : AdtDecl) : String :=
  let vars := String.intercalate ", " (a.variances.map leanVariance)
  let variants := String.intercalate ",\n    " (a.variants.map (fun v =>
    let fs := String.intercalate ", " (v.fields.map (fun (fnm, ft) =>
      "(" ++ leanPStr fnm ++ ", " ++ printConeTy cone #[] ft a.variances.length ++ ")"))
    "{ name := " ++ leanPStr v.name ++ ", isSingleton := " ++ (if v.isSingleton then "true" else "false") ++
      ", fields := [" ++ fs ++ "] }"))
  let hook := match a.equalsHook with
    | some hk =>
      "(some { defIdx := " ++ toString (coneRemapDef cone hk.defIdx) ++
        ", eqResAdtId := " ++ toString (coneRemapAdt cone hk.eqResAdtId) ++
        ", eqModeAdtId := " ++ toString (coneRemapAdt cone hk.eqModeAdtId) ++ " })"
    | none => "none"
  "{ name := " ++ leanPStr a.name ++ ", variances := [" ++ vars ++ "], variants := [\n    " ++
    variants ++ "\n  ], equalsHook := " ++ hook ++ " }"

private def printConeDefEntry (cone : ReachableCone) (d : DefEntry) : String :=
  "{ ty := " ++ printConeTy cone #[] d.ty 0 ++
    ", body := " ++ printConeRawExpr cone #[] d.body 0 none ++ " }"

private def sanitizeIdent (raw : Option PString) (fallbackIdx : Nat) : String :=
  match raw with
  | none => "v_" ++ toString fallbackIdx
  | some s =>
    let mapped := s.units.toList.map (fun u =>
      let c := u.toNat
      if (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c == 95 then Char.ofNat c
      else '_')
    let trimmed := mapped.dropWhile (· == '_')
    match trimmed with
    | [] => "v_" ++ toString fallbackIdx
    | hd :: _ =>
      let c := hd.toNat
      if 48 ≤ c && c ≤ 57 then "v_" ++ toString fallbackIdx
      else "v" ++ toString fallbackIdx ++ "_" ++ String.ofList trimmed

mutual
def collectSeedRefsFromValPred
    (p : ValPredSpec)
    (seedAdts : List Nat)
    (seedDefs : List Nat)
    (seedTys : List Ty) : List Nat × List Nat × List Ty :=
  match p with
  | .anyVal | .num | .str | .bool | .nothing => (seedAdts, seedDefs, seedTys)
  | .list adtId elemTy elemPred =>
    let (sa1, sd1, st1) := collectSeedRefsFromValPred elemPred (adtId :: seedAdts) seedDefs seedTys
    (sa1, sd1, .data adtId [(.cov, elemTy)] :: elemTy :: st1)
  | .adtOther adtId erasedTy argPreds =>
    let (sa1, sd1, st1) := collectSeedRefsFromValPredList argPreds (adtId :: seedAdts) seedDefs seedTys
    (sa1, sd1, erasedTy :: st1)
  | .record fs =>
    collectSeedRefsFromValPredFields fs seedAdts seedDefs seedTys
  | .recordSeedOnly ps =>
    collectSeedRefsFromValPredList ps seedAdts seedDefs seedTys
  | .refine base predIdx tyArgs valArgs =>
    let (sa1, sd1, st1) := collectSeedRefsFromValPred base seedAdts seedDefs seedTys
    let sd2 := match predIdx with
      | some pid => pid :: sd1
      | none => sd1
    let st2 := tyArgs ++ st1
    let sd3 := valArgs.foldl (fun acc va =>
      match va with
      | .globalDef did => did :: acc
      | _ => acc) sd2
    (sa1, sd3, st2)

def collectSeedRefsFromValPredList :
    List ValPredSpec → List Nat → List Nat → List Ty → List Nat × List Nat × List Ty
  | [], sa, sd, st => (sa, sd, st)
  | p :: ps, sa, sd, st =>
    let (sa1, sd1, st1) := collectSeedRefsFromValPred p sa sd st
    collectSeedRefsFromValPredList ps sa1 sd1 st1

def collectSeedRefsFromValPredFields :
    List (PString × ValPredSpec) → List Nat → List Nat → List Ty → List Nat × List Nat × List Ty
  | [], sa, sd, st => (sa, sd, st)
  | (_, p) :: fs, sa, sd, st =>
    let (sa1, sd1, st1) := collectSeedRefsFromValPred p sa sd st
    collectSeedRefsFromValPredFields fs sa1 sd1 st1
end

private def buildEmitValPredArgs
    (cone : ReachableCone)
    (vcDefPure : Nat → Bool)
    (envEntries : Array VcBinderEntry)
    (varNames : Array String) :
    List ValPredArg → List String → Option (List String)
  | [], acc => some acc.reverse
  | .localBvar idx :: rest, acc =>
    if h1 : idx < envEntries.size then
      if h2 : idx < varNames.size then
        if envEntries[idx].isPolyOrRef then none
        else buildEmitValPredArgs cone vcDefPure envEntries varNames rest (varNames[idx] :: acc)
      else none
    else none
  | .globalDef defIdx :: rest, acc =>
    if !coneHasDef cone defIdx || !vcDefPure (coneRemapDef cone defIdx) then none
    else
      buildEmitValPredArgs cone vcDefPure envEntries varNames rest
        (("(Expr.gvar " ++ toString (coneRemapDef cone defIdx) ++ ")") :: acc)
  | .unresolvable :: _, _ => none

mutual
def emitValPredLean
    (cone : ReachableCone)
    (vcDefPure : Nat → Bool)
    (tyParamNames : Array String)
    (envEntries : Array VcBinderEntry)
    (varNames : Array String)
    (spec : ValPredSpec)
    (depth : Nat := 0) : String :=
  match spec with
  | .num => "ValNum"
  | .str => "ValStr"
  | .bool => "ValBool"
  | .nothing => "ValNothing"
  | .anyVal | .adtOther _ _ _ | .recordSeedOnly _ => "(fun v => isVal v = true)"
  | .list adtId elemTy elemPred =>
    let elemTyStr := printConeTy cone tyParamNames elemTy 0
    let epStr := emitValPredLean cone vcDefPure tyParamNames envEntries varNames elemPred (depth + 1)
    "(ValList " ++ toString (coneRemapAdt cone adtId) ++ " " ++ elemTyStr ++ " " ++ epStr ++ ")"
  | .record fs =>
    if fs.isEmpty then "(fun v => isVal v = true)"
    else
      let binder := "r_" ++ toString depth
      let clauses := ("isVal " ++ binder ++ " = true") ::
        emitValPredRecordClauses cone vcDefPure tyParamNames envEntries varNames binder fs (depth + 1)
      "(fun " ++ binder ++ " => " ++ String.intercalate " ∧ " clauses ++ ")"
  | .refine base predIdx? tyArgs valArgs =>
    let baseStr := emitValPredLean cone vcDefPure tyParamNames envEntries varNames base (depth + 1)
    match predIdx? with
    | none => baseStr
    | some predDefIdx =>
      if !coneHasDef cone predDefIdx || !vcDefPure (coneRemapDef cone predDefIdx) then baseStr
      else
        let fnLean := tyArgs.foldl
          (fun acc ta => "(Expr.tyApp " ++ acc ++ " " ++ printConeTy cone tyParamNames ta 0 ++ ")")
          ("(Expr.gvar " ++ toString (coneRemapDef cone predDefIdx) ++ ")")
        match buildEmitValPredArgs cone vcDefPure envEntries varNames valArgs [] with
        | none => baseStr
        | some argTerms =>
          let binder := "x_" ++ toString depth
          let allArgs := argTerms ++ [binder]
          "(fun " ++ binder ++ " => " ++ baseStr ++ " " ++ binder ++
            " ∧ EvalPureTrue vcAdts vcDefs (Expr.app " ++ fnLean ++ " [" ++
            String.intercalate ", " allArgs ++ "]))"

def emitValPredRecordClauses
    (cone : ReachableCone)
    (vcDefPure : Nat → Bool)
    (tyParamNames : Array String)
    (envEntries : Array VcBinderEntry)
    (varNames : Array String)
    (binder : String) :
    List (PString × ValPredSpec) → Nat → List String
  | [], _ => []
  | (fnm, fp) :: rest, depth =>
    let fpStr := emitValPredLean cone vcDefPure tyParamNames envEntries varNames fp depth
    ("HasDirectField " ++ leanPStr fnm ++ " " ++ fpStr ++ " " ++ binder) ::
      emitValPredRecordClauses cone vcDefPure tyParamNames envEntries varNames binder rest depth
end

mutual
def collectFreeBvars (Δ : Adts) (cutoff : Nat) (e : Expr) (acc : List Nat) : List Nat :=
  match e with
  | .bvar i =>
    if i ≥ cutoff then
      let idx := i - cutoff
      if acc.contains idx then acc else idx :: acc
    else acc
  | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => acc
  | .lam ps body => collectFreeBvars Δ (cutoff + ps.length) body acc
  | .recLam sig bodies _ _ => collectFreeBvarsBodies Δ cutoff sig sig.length bodies acc
  | .letrec sig bodies body =>
    let acc1 := collectFreeBvarsBodies Δ cutoff sig sig.length bodies acc
    collectFreeBvars Δ (cutoff + sig.length) body acc1
  | .methVal _ fnBody => collectFreeBvars Δ (cutoff + 1) fnBody acc
  | .tyLam x | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => collectFreeBvars Δ cutoff x acc
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    collectFreeBvarsList Δ cutoff es acc
  | .record _ fs | .rowLit _ fs => collectFreeBvarsFields Δ cutoff fs acc
  | .recExtend base updates =>
    collectFreeBvarsFields Δ cutoff updates (collectFreeBvars Δ cutoff base acc)
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b =>
    collectFreeBvars Δ cutoff b (collectFreeBvars Δ cutoff a acc)
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    collectFreeBvars Δ cutoff c (collectFreeBvars Δ cutoff b (collectFreeBvars Δ cutoff a acc))
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    collectFreeBvarsList Δ cutoff args (collectFreeBvars Δ cutoff tbl acc)
  | .tableLit _ _ _ rows => collectFreeBvarsRows Δ cutoff rows acc
  | .cases_ adtId _ _ scrut branches elseBr =>
    let acc1 := collectFreeBvars Δ cutoff scrut acc
    let acc2 := collectFreeBvarsBranches Δ cutoff adtId branches acc1
    match elseBr with
    | none => acc2
    | some eb => collectFreeBvars Δ cutoff eb acc2
  | .let_ _ val body | .refineCast _ _ val body =>
    collectFreeBvars Δ (cutoff + 1) body (collectFreeBvars Δ cutoff val acc)

def collectFreeBvarsList (Δ : Adts) (cutoff : Nat) : List Expr → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => collectFreeBvarsList Δ cutoff xs (collectFreeBvars Δ cutoff x acc)

def collectFreeBvarsFields (Δ : Adts) (cutoff : Nat) : List (PString × Expr) → List Nat → List Nat
  | [], acc => acc
  | (_, x) :: xs, acc => collectFreeBvarsFields Δ cutoff xs (collectFreeBvars Δ cutoff x acc)

def collectFreeBvarsRows (Δ : Adts) (cutoff : Nat) : List (List Expr) → List Nat → List Nat
  | [], acc => acc
  | r :: rs, acc => collectFreeBvarsRows Δ cutoff rs (collectFreeBvarsList Δ cutoff r acc)

def collectFreeBvarsBranches (Δ : Adts) (cutoff adtId : Nat) : List (Nat × Expr) → List Nat → List Nat
  | [], acc => acc
  | (vi, b) :: rest, acc =>
    let acc1 := collectFreeBvars Δ (cutoff + vcBranchArity Δ adtId vi) b acc
    collectFreeBvarsBranches Δ cutoff adtId rest acc1

def collectFreeBvarsBodies (Δ : Adts) (cutoff : Nat) (sig : List RecSig) (nRec : Nat) :
    List Expr → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
    match sig with
    | [] => collectFreeBvarsBodies Δ cutoff [] nRec bs (collectFreeBvars Δ (cutoff + nRec) b acc)
    | (_, ps, _) :: ss =>
      collectFreeBvarsBodies Δ cutoff ss nRec bs (collectFreeBvars Δ (cutoff + ps.length + nRec) b acc)
end

mutual
def collectValPredBvars (p : ValPredSpec) (acc : List Nat) : List Nat :=
  match p with
  | .anyVal | .num | .str | .bool | .nothing => acc
  | .list _ _ ep => collectValPredBvars ep acc
  | .adtOther _ _ aps | .recordSeedOnly aps => collectValPredBvarsList aps acc
  | .record fs => collectValPredBvarsFields fs acc
  | .refine base _ _ vas =>
    let acc1 := collectValPredBvars base acc
    vas.foldl (fun a va =>
      match va with
      | .localBvar i => if a.contains i then a else i :: a
      | _ => a) acc1

def collectValPredBvarsList : List ValPredSpec → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => collectValPredBvarsList xs (collectValPredBvars x acc)

def collectValPredBvarsFields : List (PString × ValPredSpec) → List Nat → List Nat
  | [], acc => acc
  | (_, x) :: xs, acc => collectValPredBvarsFields xs (collectValPredBvars x acc)
end

def pathFactFreeBvars (Δ : Adts) : VcPathFact → List Nat
  | .ifCond _ c => collectFreeBvars Δ 0 c []
  | .casesMatch s _ _ _ fIdxs =>
    fIdxs.foldl (fun a i => if a.contains i then a else i :: a) (collectFreeBvars Δ 0 s [])

def isPathFactRelevant (n : Nat) (live : Nat → Bool) (fvs : List Nat) : Bool :=
  fvs.isEmpty || fvs.any (fun b => b < n && live b)

def isClosedPruneLive
    (Δ : Adts)
    (env : List VcBinderEntry)
    (purePathFacts : List VcPathFact)
    (isValPure : Bool)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (actualPred : ValPredSpec)
    (liveArr : Array Bool) : Bool :=
  let n := env.length
  let live (i : Nat) : Bool := liveArr.getD i false
  liveArr.size == n &&
  (if isValPure then
    (collectFreeBvars Δ 0 canonValExpr []).all (fun b => decide (b ≥ n) || live b)
   else
    (collectValPredBvars actualPred []).all (fun b => decide (b ≥ n) || live b)) &&
  (collectFreeBvars Δ 1 canonCondExpr []).all (fun b => decide (b ≥ n) || live b) &&
  (List.range n).all (fun i =>
    !(live i) ||
    match env[i]? with
    | some ent =>
      (collectValPredBvars ent.predSpec []).all (fun b => decide (b ≥ n) || live b) &&
      match ent.letRhs? with
      | some rhs => (collectFreeBvars Δ 0 rhs []).all (fun b => decide (b ≥ n) || live b)
      | none => true
    | none => false) &&
  purePathFacts.all (fun pf =>
    let fvs := pathFactFreeBvars Δ pf
    !(isPathFactRelevant n live fvs) ||
    fvs.all (fun b => decide (b ≥ n) || live b))

def buildPruneMapAux (live : Nat → Bool) : Nat → Nat → Nat → List Nat × List Nat
  | 0, _, _ => ([], [])
  | rem + 1, oldIdx, nextNew =>
    if live oldIdx then
      let (mRest, kRest) := buildPruneMapAux live rem (oldIdx + 1) (nextNew + 1)
      (nextNew :: mRest, oldIdx :: kRest)
    else
      let (mRest, kRest) := buildPruneMapAux live rem (oldIdx + 1) nextNew
      (0 :: mRest, kRest)

def pruneRenameFn (n nextIdx : Nat) (oldToNewArr : Array Nat) (old : Nat) : Nat :=
  if h : old < oldToNewArr.size then oldToNewArr[old] else old - (n - nextIdx)

def pruneRenameBinder (Δ : Adts) (ρ : Nat → Nat) (ent : VcBinderEntry) : VcBinderEntry :=
  { ent with
    predSpec := renameValPredSpec ρ ent.predSpec
    letRhs? := ent.letRhs?.map (vcRenameExpr Δ ρ) }

def pruneRenamePathFact (Δ : Adts) (ρ : Nat → Nat) : VcPathFact → VcPathFact
  | .ifCond pol c => .ifCond pol (vcRenameExpr Δ ρ c)
  | .casesMatch s aid vi ts fIdxs =>
    .casesMatch (vcRenameExpr Δ ρ s) aid vi ts (fIdxs.map ρ)

private def stepPruneLivePass
    (Δ : Adts)
    (envArr : Array VcBinderEntry)
    (purePathFacts : List VcPathFact)
    (live0 : Array Bool) : Bool × Array Bool := Id.run do
  let n := envArr.size
  let mut live := live0
  let mut changed := false
  for i in [0:n] do
    if live.getD i false then
      if h : i < envArr.size then
        let ent := envArr[i]
        for b in collectValPredBvars ent.predSpec [] do
          if b < n && !(live.getD b false) then
            live := live.set! b true
            changed := true
        match ent.letRhs? with
        | some rhs =>
          for b in collectFreeBvars Δ 0 rhs [] do
            if b < n && !(live.getD b false) then
              live := live.set! b true
              changed := true
        | none => pure ()
  for pf in purePathFacts do
    let fvs := pathFactFreeBvars Δ pf
    let relevant := fvs.isEmpty || fvs.any (fun b => b < n && live.getD b false)
    if relevant then
      for b in fvs do
        if b < n && !(live.getD b false) then
          live := live.set! b true
          changed := true
  return (changed, live)

private def computePruneLiveLoop
    (Δ : Adts)
    (envArr : Array VcBinderEntry)
    (purePathFacts : List VcPathFact) :
    Nat → Array Bool → Array Bool
  | 0, live => live
  | fuel + 1, live =>
    let (changed, next) := stepPruneLivePass Δ envArr purePathFacts live
    if !changed then next else computePruneLiveLoop Δ envArr purePathFacts fuel next

def computePruneLiveMask
    (Δ : Adts)
    (env : List VcBinderEntry)
    (purePathFacts : List VcPathFact)
    (isValPure : Bool)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (actualPred : ValPredSpec) : Array Bool := Id.run do
  let n := env.length
  let envArr := env.toArray
  let mut live : Array Bool := (List.replicate n false).toArray
  for i in [0:n] do
    if h : i < envArr.size then
      if envArr[i].isUserBinder then
        live := live.set! i true
  if isValPure then
    for b in collectFreeBvars Δ 0 canonValExpr [] do
      if b < n then live := live.set! b true
  else
    for b in collectValPredBvars actualPred [] do
      if b < n then live := live.set! b true
  for b in collectFreeBvars Δ 1 canonCondExpr [] do
    if b < n then live := live.set! b true
  return computePruneLiveLoop Δ envArr purePathFacts n live

def pruneDeadAnonBinders
    (Δ : Adts)
    (env : List VcBinderEntry)
    (purePathFacts : List VcPathFact)
    (isValPure : Bool)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (actualPred : ValPredSpec) :
    List VcBinderEntry × List VcPathFact × Expr × Expr × ValPredSpec :=
  if env.all (·.isUserBinder) then
    (env, purePathFacts, canonValExpr, canonCondExpr, actualPred)
  else
    let n := env.length
    let liveArr := computePruneLiveMask Δ env purePathFacts isValPure canonValExpr canonCondExpr actualPred
    if !isClosedPruneLive Δ env purePathFacts isValPure canonValExpr canonCondExpr actualPred liveArr then
      (env, purePathFacts, canonValExpr, canonCondExpr, actualPred)
    else
      let live (i : Nat) : Bool := liveArr.getD i false
      let (oldToNewList, keptIndices) := buildPruneMapAux live n 0 0
      let nextIdx := keptIndices.length
      if nextIdx == n then
        (env, purePathFacts, canonValExpr, canonCondExpr, actualPred)
      else
        let oldToNewArr := oldToNewList.toArray
        let ρ := pruneRenameFn n nextIdx oldToNewArr
        let newEnv := keptIndices.filterMap (fun i => (env[i]?).map (pruneRenameBinder Δ ρ))
        let newFacts := purePathFacts.filterMap (fun pf =>
          let fvs := pathFactFreeBvars Δ pf
          if !(isPathFactRelevant n live fvs) then none
          else some (pruneRenamePathFact Δ ρ pf))
        let newVal := vcRenameExpr Δ ρ canonValExpr
        let newCond := vcRenameExpr Δ (vcLiftRen 1 ρ) canonCondExpr
        let newActualPred := renameValPredSpec ρ actualPred
        (newEnv, newFacts, newVal, newCond, newActualPred)

def filterEnvPureRhs (defPure : Nat → Bool) : List VcBinderEntry → List VcBinderEntry
  | [] => []
  | ent :: rest =>
    let ent' :=
      match ent.letRhs? with
      | some rhs =>
        if ent.isPolyOrRef then { ent with letRhs? := none }
        else { ent with letRhs? := if exprStoreFreeGiven defPure rhs then some rhs else none }
      | none => ent
    ent' :: filterEnvPureRhs defPure rest

def isPathFactStoreFree (defPure : Nat → Bool) : VcPathFact → Bool
  | .ifCond _ c => exprStoreFreeGiven defPure c
  | .casesMatch s _ _ _ _ => exprStoreFreeGiven defPure s

def filterPurePathFacts (defPure : Nat → Bool) (pfs : List VcPathFact) : List VcPathFact :=
  pfs.filter (isPathFactStoreFree defPure)

def collectBinderConeSeeds :
    List VcBinderEntry → List Nat → List Nat → List Ty → List Expr →
    List Nat × List Nat × List Ty × List Expr
  | [], sa, sd, st, se => (sa, sd, st, se)
  | ent :: rest, sa, sd, st, se =>
    if ent.isPolyOrRef then
      collectBinderConeSeeds rest sa sd st se
    else
      let (sa1, sd1, st1) := collectSeedRefsFromValPred ent.predSpec sa sd st
      let se1 := match ent.letRhs? with | some rhs => rhs :: se | none => se
      collectBinderConeSeeds rest sa1 sd1 st1 se1

def collectPathFactConeSeeds :
    List VcPathFact → List Nat → List Ty → List Expr →
    List Nat × List Ty × List Expr
  | [], sa, st, se => (sa, st, se)
  | .ifCond _ c :: rest, sa, st, se =>
    collectPathFactConeSeeds rest sa st (c :: se)
  | .casesMatch s aid _ ts _ :: rest, sa, st, se =>
    collectPathFactConeSeeds rest (aid :: sa) (ts ++ st) (s :: se)

def collectVcConeSeeds
    (isValPure : Bool)
    (baseTy : Ty)
    (valExpr condExpr : Expr)
    (env : List VcBinderEntry)
    (actualPred : ValPredSpec)
    (purePathFacts : List VcPathFact) : List Nat × List Nat × List Ty × List Expr :=
  let se0 : List Expr := if isValPure then [condExpr, valExpr] else [condExpr]
  let (sa1, sd1, st1, se1) := collectBinderConeSeeds env [] [] [baseTy] se0
  let (sa2, sd2, st2) :=
    if !isValPure then collectSeedRefsFromValPred actualPred sa1 sd1 st1
    else (sa1, sd1, st1)
  let (sa3, st3, se3) := collectPathFactConeSeeds purePathFacts sa2 st2 se1
  (sa3, sd2, st3, se3)

def optimizeVc
    (Δ : Adts)
    (allAdts : Array AdtDecl)
    (canonicalDefs : Array DefEntry)
    (defPure : Nat → Bool)
    (raw : RawVc) : GeneratedVcItem := Id.run do
  let isPredPure := raw.isPredicateStoreFree
  let isValPure := raw.isValStoreFree
  let envWithPureRhs := filterEnvPureRhs defPure raw.rawEnv
  let pureFacts0 := filterPurePathFacts defPure raw.rawPathFacts

  let (env, purePathFacts, valExpr, condExpr, actualPred) :=
    pruneDeadAnonBinders Δ envWithPureRhs pureFacts0 isValPure raw.valExpr raw.condOnBvar0Expr raw.rawActualPred

  let (seedAdts, seedDefs, seedTys, seedExprs) :=
    collectVcConeSeeds isValPure raw.baseTy valExpr condExpr env actualPred purePathFacts

  let cone := collectReachableCone allAdts canonicalDefs seedAdts seedDefs seedTys seedExprs
  let vcDefPure := storeFreeDefPred (coneVcDefs cone)
  let tyParamNames : Array String := ((List.range raw.tyVarCount).map (fun i => "ty_" ++ toString i)).toArray
  let envArr := env.toArray
  let varNames : Array String := ((enumList env).map (fun (idx, ent) => sanitizeIdent ent.rawName idx)).toArray

  let mut quantParts : List String := []
  if tyParamNames.size > 0 then
    quantParts := quantParts ++ ["(" ++ String.intercalate " " tyParamNames.toList ++ " : Ty)"]
  if varNames.size > 0 then
    quantParts := quantParts ++ ["(" ++ String.intercalate " " varNames.toList ++ " : Expr)"]

  let mut hyps : List String := []
  for i in [0:envArr.size] do
    let ent := envArr[i]!
    let vn := varNames[i]!
    if ent.isPolyOrRef then
      hyps := hyps ++ ["isVal " ++ vn ++ " = true"]
    else
      let predStr := emitValPredLean cone vcDefPure tyParamNames envArr varNames ent.predSpec 0
      hyps := hyps ++ [predStr ++ " " ++ vn]
      match ent.letRhs? with
      | some rhs =>
        hyps := hyps ++ ["EvalPureEq vcAdts vcDefs " ++ printOpenExprInEnv cone tyParamNames rhs varNames ++ " " ++ vn]
      | none => pure ()

  let mut casesAidCounter := 0
  for pf in purePathFacts do
    match pf with
    | .ifCond pol c =>
      let condLean := printOpenExprInEnv cone tyParamNames c varNames
      let predName := if pol then "EvalPureTrue" else "EvalPureFalse"
      hyps := hyps ++ [predName ++ " vcAdts vcDefs " ++ condLean]
    | .casesMatch s aid vi _ fIdxs =>
      let scrutLean := printOpenExprInEnv cone tyParamNames s varNames
      let aidName := "aid_" ++ toString casesAidCounter
      let ctysName := "ctys_" ++ toString casesAidCounter
      casesAidCounter := casesAidCounter + 1
      quantParts := quantParts ++ ["(" ++ aidName ++ " : Nat)", "(" ++ ctysName ++ " : List Ty)"]
      let fieldVars := fIdxs.map (fun idx =>
        if h : idx < varNames.size then varNames[idx] else "(Expr.lit Lit.nothing)")
      let ctorLean := "(Expr.adtCtor " ++ toString (coneRemapAdt cone aid) ++ " " ++ toString vi ++
        " " ++ ctysName ++ " (some " ++ aidName ++ ") [" ++ String.intercalate ", " fieldVars ++ "])"
      match s with
      | .bvar bIdx =>
        if bIdx < varNames.size then
          hyps := hyps ++ [scrutLean ++ " = " ++ ctorLean]
        else
          hyps := hyps ++ ["(∀ a0 : Nat, ∃ a1 : Nat, PureRed vcAdts vcDefs a0 " ++ scrutLean ++ " a1 " ++ ctorLean ++ ")"]
      | _ =>
        hyps := hyps ++ ["(∀ a0 : Nat, ∃ a1 : Nat, PureRed vcAdts vcDefs a0 " ++ scrutLean ++ " a1 " ++ ctorLean ++ ")"]

  let mut goalStr := ""
  if isValPure then
    if !hasInnerValBinder valExpr && !hasInnerValBinder condExpr then
      let valLean := printConeRawExpr cone tyParamNames valExpr 0 (some (0, varNames))
      let condLean := printConeRawExpr cone tyParamNames condExpr 0 (some (1, varNames))
      goalStr := "EvalPureTrue vcAdts vcDefs (Expr.let_ " ++ printConeTy cone tyParamNames raw.baseTy 0 ++
        " " ++ valLean ++ " " ++ condLean ++ ")"
    else
      let targetLet : Expr := .let_ raw.baseTy valExpr condExpr
      goalStr := "EvalPureTrue vcAdts vcDefs " ++ printOpenExprInEnv cone tyParamNames targetLet varNames
  else
    let targetVar := "v_target"
    quantParts := quantParts ++ ["(" ++ targetVar ++ " : Expr)"]
    let actualPredStr := emitValPredLean cone vcDefPure tyParamNames envArr varNames actualPred 0
    hyps := hyps ++ [actualPredStr ++ " " ++ targetVar]
    let condNames := (#[targetVar] ++ varNames)
    let condLean := printOpenExprInEnv cone tyParamNames condExpr condNames
    goalStr := "EvalPureTrue vcAdts vcDefs " ++ condLean

  let adtsBlock :=
    if cone.adtList.isEmpty then "def vcAdts : Adts := []"
    else "def vcAdts : Adts := [\n  " ++
      String.intercalate ",\n  " (cone.adtList.map (printConeAdtDecl cone)) ++ "\n]"

  let defsBlock :=
    if cone.defList.isEmpty then "def vcDefs : Defs := []"
    else "def vcDefs : Defs := [\n  " ++
      String.intercalate ",\n  " (cone.defList.map (printConeDefEntry cone)) ++ "\n]"

  let quantHeader :=
    if quantParts.isEmpty then ""
    else "∀ " ++ String.intercalate " " quantParts ++ ",\n    "
  let hypChain := String.join (hyps.map (fun h => "(" ++ h ++ ") →\n    "))
  let statementBody := quantHeader ++ hypChain ++ goalStr

  let hashPayload := adtsBlock ++ "\n" ++ defsBlock ++ "\n" ++ statementBody
  let fullHex := pureSha256Hex hashPayload
  let vcHash := String.ofList (fullHex.toList.take 16)
  let leanModuleName := "VC_" ++ vcHash

  let leanVcSource :=
    "import StaticPyretVerify\n\n" ++
    "namespace " ++ leanModuleName ++ "\n\n" ++
    "open StaticPyret\n" ++
    "open StaticPyretVerify\n\n" ++
    adtsBlock ++ "\n\n" ++
    defsBlock ++ "\n\n" ++
    "abbrev Statement : Prop :=\n  " ++ statementBody ++ "\n\n" ++
    "end " ++ leanModuleName ++ "\n"

  return {
    siteId := raw.siteId
    castPath := raw.castPath
    vcHash
    leanModuleName
    leanVcSource
    isPredicateStoreFree := isPredPure
    isValStoreFree := isValPure
    tyVarCount := raw.tyVarCount
    baseTy := raw.baseTy
    actualPred
    cone
    binders := env
    pathFacts := purePathFacts
    valExpr
    condOnBvar0Expr := condExpr
  }

def buildGeneratedVcItem
    (Δ : Adts)
    (allAdts : Array AdtDecl)
    (canonicalDefs : Array DefEntry)
    (defPure : Nat → Bool)
    (siteId : Nat)
    (castPath : AstPath)
    (tyVarCount : Nat)
    (rawEnv : List VcBinderEntry)
    (rawPathFacts : List VcPathFact)
    (baseTy : Ty)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (rawActualPred : ValPredSpec) : GeneratedVcItem :=
  optimizeVc Δ allAdts canonicalDefs defPure {
    siteId
    castPath
    isPredicateStoreFree := exprStoreFreeGiven defPure canonCondExpr
    isValStoreFree := exprStoreFreeGiven defPure canonValExpr
    tyVarCount
    rawEnv
    rawPathFacts
    baseTy
    valExpr := canonValExpr
    condOnBvar0Expr := canonCondExpr
    rawActualPred
  }

def shiftBinderEntry (Δ : Adts) (delta : Nat) (ent : VcBinderEntry) : VcBinderEntry :=
  if delta == 0 then ent
  else
    { ent with
      predSpec := renameValPredSpec (· + delta) ent.predSpec
      letRhs? := ent.letRhs?.map (vcShiftExpr Δ delta) }

def shiftTyBinderEntry (dt : Nat) (ent : VcBinderEntry) : VcBinderEntry :=
  if dt == 0 then ent
  else
    { ent with
      predSpec := shiftTyValPredSpec dt ent.predSpec
      letRhs? := ent.letRhs?.map (vcShiftTyExpr dt) }

def shiftPathFact (Δ : Adts) (delta : Nat) : VcPathFact → VcPathFact
  | .ifCond pol c => .ifCond pol (vcShiftExpr Δ delta c)
  | .casesMatch s aid vi ts fIdxs =>
    .casesMatch (vcShiftExpr Δ delta s) aid vi ts (fIdxs.map (· + delta))

def shiftTyPathFact (dt : Nat) : VcPathFact → VcPathFact
  | .ifCond pol c => .ifCond pol (vcShiftTyExpr dt c)
  | .casesMatch s aid vi ts fIdxs =>
    .casesMatch (vcShiftTyExpr dt s) aid vi (ts.map (shiftTy dt)) fIdxs

mutual
def exprHasRefineCast : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => false
  | .refineCast _ _ _ _ => true
  | .lam _ x | .methVal _ x | .tyLam x | .keyLam _ x | .rowLam _ x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprHasRefineCast x
  | .recLam _ bs _ _ => exprListHasRefineCast bs
  | .letrec _ bs b => exprListHasRefineCast bs || exprHasRefineCast b
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    exprListHasRefineCast es
  | .record _ fs | .rowLit _ fs => exprFieldsHasRefineCast fs
  | .recExtend base updates => exprHasRefineCast base || exprFieldsHasRefineCast updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b =>
    exprHasRefineCast a || exprHasRefineCast b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    exprHasRefineCast a || exprHasRefineCast b || exprHasRefineCast c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    exprHasRefineCast tbl || exprListHasRefineCast args
  | .tableLit _ _ _ rows => exprRowsHasRefineCast rows
  | .cases_ _ _ _ scrut branches elseBr =>
    exprHasRefineCast scrut || exprBranchesHasRefineCast branches || exprOptHasRefineCast elseBr

def exprListHasRefineCast : List Expr → Bool
  | [] => false
  | x :: xs => exprHasRefineCast x || exprListHasRefineCast xs

def exprFieldsHasRefineCast : List (PString × Expr) → Bool
  | [] => false
  | (_, x) :: xs => exprHasRefineCast x || exprFieldsHasRefineCast xs

def exprRowsHasRefineCast : List (List Expr) → Bool
  | [] => false
  | r :: rs => exprListHasRefineCast r || exprRowsHasRefineCast rs

def exprBranchesHasRefineCast : List (Nat × Expr) → Bool
  | [] => false
  | (_, b) :: bs => exprHasRefineCast b || exprBranchesHasRefineCast bs

def exprOptHasRefineCast : Option Expr → Bool
  | none => false
  | some x => exprHasRefineCast x
end

mutual
def exprAstDepth : Expr → Nat
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => 1
  | .lam _ x | .methVal _ x | .tyLam x | .keyLam _ x | .rowLam _ x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprAstDepth x + 1
  | .recLam _ bs _ _ => exprListAstDepth bs + 1
  | .letrec _ bs b => Nat.max (exprListAstDepth bs) (exprAstDepth b) + 1
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    exprListAstDepth es + 1
  | .record _ fs | .rowLit _ fs => exprFieldsAstDepth fs + 1
  | .recExtend base updates => Nat.max (exprAstDepth base) (exprFieldsAstDepth updates) + 1
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    Nat.max (exprAstDepth a) (exprAstDepth b) + 1
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    Nat.max (exprAstDepth a) (Nat.max (exprAstDepth b) (exprAstDepth c)) + 1
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    Nat.max (exprAstDepth tbl) (exprListAstDepth args) + 1
  | .tableLit _ _ _ rows => exprRowsAstDepth rows + 1
  | .cases_ _ _ _ scrut branches elseBr =>
    Nat.max (exprAstDepth scrut) (Nat.max (exprBranchesAstDepth branches) (exprOptAstDepth elseBr)) + 1

def exprListAstDepth : List Expr → Nat
  | [] => 0
  | x :: xs => Nat.max (exprAstDepth x) (exprListAstDepth xs)

def exprFieldsAstDepth : List (PString × Expr) → Nat
  | [] => 0
  | (_, x) :: xs => Nat.max (exprAstDepth x) (exprFieldsAstDepth xs)

def exprRowsAstDepth : List (List Expr) → Nat
  | [] => 0
  | r :: rs => Nat.max (exprListAstDepth r) (exprRowsAstDepth rs)

def exprBranchesAstDepth : List (Nat × Expr) → Nat
  | [] => 0
  | (_, b) :: bs => Nat.max (exprAstDepth b) (exprBranchesAstDepth bs)

def exprOptAstDepth : Option Expr → Nat
  | none => 0
  | some x => exprAstDepth x
end

def collectRawVcsInExprFuel
    (fuel : Nat)
    (Δ : Adts)
    (R : Refines)
    (D : Defs)
    (defPure : Nat → Bool)
    (tvars : Nat)
    (ΓK ΓR : List (List ColKey))
    (Γ : List Ty)
    (env : List VcBinderEntry)
    (pathFacts : List VcPathFact)
    (e : Expr)
    (st : Nat × List RawVc)
    (curAbsPath : AstPath) : Nat × List RawVc :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    if !exprHasRefineCast e then st
    else
      let goChild (idx : Nat) (tD : Nat) (gK gR : List (List ColKey)) (gV : List Ty)
          (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr)
          (cur : Nat × List RawVc) : Nat × List RawVc :=
        collectRawVcsInExprFuel fuel' Δ R D defPure tD gK gR gV ev pfs ce cur (curAbsPath ++ [idx])
      let goChild2 (r c : Nat) (ce : Expr) (cur : Nat × List RawVc) : Nat × List RawVc :=
        collectRawVcsInExprFuel fuel' Δ R D defPure tvars ΓK ΓR Γ env pathFacts ce cur (curAbsPath ++ [r, c])
      match e with
      | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => st
      | .lam ps body =>
        let m := ps.length
        let openPs := ps.map (openArrowTy m 0)
        let Γ' := openPs ++ Γ.map (shiftValTy m)
        let env' := env.map (shiftBinderEntry Δ m)
        let pfs' := pathFacts.map (shiftPathFact Δ m)
        let paramEntries : List VcBinderEntry :=
          openPs.map (fun pt =>
            let ipr := isPolyOrRefCoreTy pt
            { isUserBinder := true
              rawName := none
              isPolyOrRef := ipr
              predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
              letRhs? := none })
        goChild 0 tvars ΓK ΓR Γ' (paramEntries ++ env') pfs' body st
      | .methVal selfTy fnBody =>
        let pt := shiftValTy 1 selfTy
        let ipr := isPolyOrRefCoreTy pt
        let Γ' := pt :: Γ.map (shiftValTy 1)
        let env' := env.map (shiftBinderEntry Δ 1)
        let pfs' := pathFacts.map (shiftPathFact Δ 1)
        let selfEnt : VcBinderEntry :=
          { isUserBinder := true
            rawName := some (PString.ofString "self")
            isPolyOrRef := ipr
            predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
            letRhs? := none }
        goChild 0 tvars ΓK ΓR Γ' (selfEnt :: env') pfs' fnBody st
      | .tyLam body =>
        let env' := env.map (shiftTyBinderEntry 1)
        let pfs' := pathFacts.map (shiftTyPathFact 1)
        goChild 0 (tvars + 1) ΓK ΓR (Γ.map (shiftAll 1 0 0)) env' pfs' body st
      | .keyLam avoid body =>
        let ΓK' := (shiftKeyList 1 avoid) :: ΓK.map (shiftKeyList 1)
        let ΓR' := ΓR.map (shiftKeyList 1)
        goChild 0 tvars ΓK' ΓR' (Γ.map (shiftAll 0 1 0)) env pathFacts body st
      | .rowLam avoid body =>
        goChild 0 tvars ΓK (avoid :: ΓR) (Γ.map (shiftAll 0 0 1)) env pathFacts body st
      | .let_ ty val body =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts val st
        let pt := shiftValTy 1 ty
        let ipr := isPolyOrRefCoreTy pt
        let shiftedVal := vcShiftExpr Δ 1 val
        let Γ' := pt :: Γ.map (shiftValTy 1)
        let env' := env.map (shiftBinderEntry Δ 1)
        let pfs' := pathFacts.map (shiftPathFact Δ 1)
        let headEnt : VcBinderEntry :=
          { isUserBinder := false
            rawName := none
            isPolyOrRef := ipr
            predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
            letRhs? := if ipr then none else some shiftedVal }
        goChild 1 tvars ΓK ΓR Γ' (headEnt :: env') pfs' body st1
      | .refineCast castTy _ valExpr condExpr =>
        match castTy with
        | .refine rId _ _ unfolded =>
          match (R[rId]?).bind (·.predDefIdx) with
          | some _ =>
            let isPredPure := exprStoreFreeGiven defPure condExpr
            let isValPure := exprStoreFreeGiven defPure valExpr
            let actualTy :=
              if isValPure then unfolded
              else
                let peeled := match valExpr with | .sub inner _ => inner | other => other
                match synthExpr Δ R D tvars ΓK ΓR Γ peeled with
                | .ok t => t
                | .error _ => unfolded
            let rawItem : RawVc := {
              siteId := st.1
              castPath := curAbsPath
              isPredicateStoreFree := isPredPure
              isValStoreFree := isValPure
              tyVarCount := tvars
              rawEnv := env
              rawPathFacts := pathFacts
              baseTy := unfolded
              valExpr
              condOnBvar0Expr := condExpr
              rawActualPred := valPredOfCoreTy Δ R actualTy
            }
            goChild 0 tvars ΓK ΓR Γ env pathFacts valExpr (st.1 + 1, rawItem :: st.2)
          | none =>
            let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts valExpr st
            let pt := shiftValTy 1 unfolded
            let ipr := isPolyOrRefCoreTy pt
            let headEnt : VcBinderEntry :=
              { isUserBinder := false
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
                letRhs? := if ipr then none else some (vcShiftExpr Δ 1 valExpr) }
            goChild 1 tvars ΓK ΓR (pt :: Γ.map (shiftValTy 1))
              (headEnt :: env.map (shiftBinderEntry Δ 1)) (pathFacts.map (shiftPathFact Δ 1)) condExpr st1
        | _ =>
          let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts valExpr st
          let pt := shiftValTy 1 castTy
          let ipr := isPolyOrRefCoreTy pt
          let headEnt : VcBinderEntry :=
            { isUserBinder := false
              rawName := none
              isPolyOrRef := ipr
              predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
              letRhs? := if ipr then none else some (vcShiftExpr Δ 1 valExpr) }
          goChild 1 tvars ΓK ΓR (pt :: Γ.map (shiftValTy 1))
            (headEnt :: env.map (shiftBinderEntry Δ 1)) (pathFacts.map (shiftPathFact Δ 1)) condExpr st1
      | .if_ c t eb =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts c st
        let st2 := goChild 1 tvars ΓK ΓR Γ env (pathFacts ++ [.ifCond true c]) t st1
        goChild 2 tvars ΓK ΓR Γ env (pathFacts ++ [.ifCond false c]) eb st2
      | .cases_ adtId tyArgs _ scrut branches elseBr =>
        let st0 := goChild 0 tvars ΓK ΓR Γ env pathFacts scrut st
        let stBrs := (enumList branches).foldl (fun stCur (bi, (varIdx, brBody)) =>
          let vdecl? := Δ[adtId]?.bind (fun d => d.variants[varIdx]?)
          let inst := match vdecl? with | some vd => instantiateVariantFields vd tyArgs | none => []
          let m := inst.length
          let hasMutField := match vdecl? with
            | some vd => vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
            | none => false
          let shiftedInst := inst.map (shiftValTy m)
          let Γ_br := shiftedInst ++ Γ.map (shiftValTy m)
          let env' := env.map (shiftBinderEntry Δ m)
          let pfsShift := pathFacts.map (shiftPathFact Δ m)
          let pfs' :=
            if hasMutField then pfsShift
            else pfsShift ++ [.casesMatch (vcShiftExpr Δ m scrut) adtId varIdx tyArgs (List.range m)]
          let fieldEntries : List VcBinderEntry :=
            shiftedInst.map (fun ft =>
              let ipr := hasMutField || isPolyOrRefCoreTy ft
              { isUserBinder := true
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R ft
                letRhs? := none })
          goChild (bi + 1) tvars ΓK ΓR Γ_br (fieldEntries ++ env') pfs' brBody stCur) st0
        match elseBr with
        | none => stBrs
        | some eb => goChild (branches.length + 1) tvars ΓK ΓR Γ env pathFacts eb stBrs
      | .letrec sigs bodies body =>
        let k := sigs.length
        let Γ_rec := (sigRecTys sigs).map (shiftValTy k) ++ Γ.map (shiftValTy k)
        let recEntries : List VcBinderEntry := sigs.map (fun (pbs, _, _) =>
          { isUserBinder := true, rawName := none, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
        let stBodies := (enumList bodies).foldl (fun stCur (bi, bExpr) =>
          let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
          let (nt, _, _) := countPolyBinders pbs
          let (tvars_b, ΓK_b, ΓR_b, Γ_rec_b) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
          let m := ps.length
          let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
          let Γ_body := instPs ++ Γ_rec_b.map (shiftValTy m)
          let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
          let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
          let paramEntries : List VcBinderEntry :=
            instPs.map (fun pt =>
              let ipr := isPolyOrRefCoreTy pt
              { isUserBinder := true
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
                letRhs? := none })
          goChild bi tvars_b ΓK_b ΓR_b Γ_body (paramEntries ++ recEntries ++ envShift) pfsShift bExpr stCur) st
        let envShift := env.map (shiftBinderEntry Δ k)
        let pfsShift := pathFacts.map (shiftPathFact Δ k)
        goChild bodies.length tvars ΓK ΓR Γ_rec (recEntries ++ envShift) pfsShift body stBodies
      | .recLam sigs bodies _ _ =>
        let k := sigs.length
        let Γ_rec := (sigRecTys sigs).map (shiftValTy k) ++ Γ.map (shiftValTy k)
        let recEntries : List VcBinderEntry := sigs.map (fun (pbs, _, _) =>
          { isUserBinder := true, rawName := none, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
        (enumList bodies).foldl (fun stCur (bi, bExpr) =>
          let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
          let (nt, _, _) := countPolyBinders pbs
          let (tvars_b, ΓK_b, ΓR_b, Γ_rec_b) := enterPolyBinders tvars ΓK ΓR Γ_rec pbs
          let m := ps.length
          let instPs := (ps.map (shiftValTy k)).map (openArrowTy m 0)
          let Γ_body := instPs ++ Γ_rec_b.map (shiftValTy m)
          let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
          let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
          let paramEntries : List VcBinderEntry :=
            instPs.map (fun pt =>
              let ipr := isPolyOrRefCoreTy pt
              { isUserBinder := true
                rawName := none
                isPolyOrRef := ipr
                predSpec := if ipr then .anyVal else valPredOfCoreTy Δ R pt
                letRhs? := none })
          goChild bi tvars_b ΓK_b ΓR_b Γ_body (paramEntries ++ recEntries ++ envShift) pfsShift bExpr stCur) st
      | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
      | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
      | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
      | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
        goChild 0 tvars ΓK ΓR Γ env pathFacts x st
      | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
      | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
      | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
      | .asTag _ a b | .seq a b | .tryCatch a b | .refineCheck _ _ a b =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts a st
        goChild 1 tvars ΓK ΓR Γ env pathFacts b st1
      | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .rawArraySet a b c =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts a st
        let st2 := goChild 1 tvars ΓK ΓR Γ env pathFacts b st1
        goChild 2 tvars ΓK ΓR Γ env pathFacts c st2
      | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
        (enumList es).foldl (fun cur (i, x) => goChild i tvars ΓK ΓR Γ env pathFacts x cur) st
      | .record _ fs | .rowLit _ fs =>
        (enumList fs).foldl (fun cur (i, (_, x)) => goChild i tvars ΓK ΓR Γ env pathFacts x cur) st
      | .recExtend base updates =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts base st
        (enumList updates).foldl (fun cur (i, (_, x)) => goChild (i + 1) tvars ΓK ΓR Γ env pathFacts x cur) st1
      | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
        let st1 := goChild 0 tvars ΓK ΓR Γ env pathFacts tbl st
        (enumList args).foldl (fun cur (i, x) => goChild (i + 1) tvars ΓK ΓR Γ env pathFacts x cur) st1
      | .tableLit _ _ _ rows =>
        (enumList rows).foldl (fun stR (r, row) =>
          (enumList row).foldl (fun stC (c, cell) => goChild2 r c cell stC) stR) st

def collectRawVcsInExpr
    (Δ : Adts)
    (R : Refines)
    (D : Defs)
    (defPure : Nat → Bool)
    (e : Expr)
    (st : Nat × List RawVc)
    (curAbsPath : AstPath) : Nat × List RawVc :=
  if !exprHasRefineCast e then st
  else
    collectRawVcsInExprFuel (exprAstDepth e + 1) Δ R D defPure 0 [] [] [] [] [] e st curAbsPath

def exprAtAstPath : AstPath → Expr → Option Expr
  | [], e => some e
  | idx :: rest, e =>
    match e with
    | .tableLit _ _ _ rows =>
      match rest with
      | c :: rest' =>
        match (rows[idx]?).bind (·[c]?) with
        | some cell => exprAtAstPath rest' cell
        | none => none
      | [] => none
    | _ =>
      let child? : Option Expr :=
        match e with
        | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ | .tableLit _ _ _ _ => none
        | .lam _ x | .methVal _ x | .tyLam x | .keyLam _ x | .rowLam _ x
        | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
        | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
        | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
        | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
          if idx == 0 then some x else none
        | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
        | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
        | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
        | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
          if idx == 0 then some a else if idx == 1 then some b else none
        | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
        | .rawArraySet a b c | .if_ a b c =>
          if idx == 0 then some a else if idx == 1 then some b else if idx == 2 then some c else none
        | .recLam _ bs _ _ => bs[idx]?
        | .letrec _ bs b => if idx < bs.length then bs[idx]? else if idx == bs.length then some b else none
        | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es => es[idx]?
        | .record _ fs | .rowLit _ fs => (fs[idx]?).map Prod.snd
        | .recExtend base updates => if idx == 0 then some base else (updates[idx - 1]?).map Prod.snd
        | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
          if idx == 0 then some tbl else args[idx - 1]?
        | .cases_ _ _ _ scrut brs elseBr =>
          if idx == 0 then some scrut
          else if idx - 1 < brs.length then (brs[idx - 1]?).map Prod.snd
          else if idx == brs.length + 1 then elseBr
          else none
      match child? with
      | some ce => exprAtAstPath rest ce
      | none => none

def moduleExprAtAstPath (p : AstPath) (u : ModuleUnit) : Option Expr :=
  match p with
  | 0 :: dIdx :: fIdx :: rest =>
    match u.decls[dIdx]? with
    | some (.funGroup fds) =>
      match fds[fIdx]? with
      | some fd => exprAtAstPath rest fd.body
      | none => none
    | _ => none
  | 1 :: dIdx :: rest =>
    match u.decls[dIdx]? with
    | some (.valDecl _ init) => exprAtAstPath rest init
    | _ => none
  | 2 :: rest =>
    match u.main with
    | some (mainExpr, _) => exprAtAstPath rest mainExpr
    | none => none
  | _ => none

def appendModuleEnv (u : ModuleUnit) (adts : List AdtDecl) (refines : List RefineDecl) (defs : List DefEntry) :
    List AdtDecl × List RefineDecl × List DefEntry :=
  let adts' := adts ++ u.adts
  let refines' := refines ++ u.refines
  let defs' := u.decls.foldl (fun acc d =>
    match d with
    | .funGroup fds => acc ++ fds
    | .valDecl ty init => acc ++ [{ ty, body := init }]) defs
  (adts', refines', defs')

def collectDagEnv (depUnits : List ModuleUnit) (leafUnit : ModuleUnit) :
    List AdtDecl × List RefineDecl × List DefEntry :=
  let depAcc := depUnits.foldl (fun (a, r, d) u => appendModuleEnv u a r d) ([], [], [])
  appendModuleEnv leafUnit depAcc.1 depAcc.2.1 depAcc.2.2

def collectRawVcsInTopDecl
    (Δ : Adts)
    (R : Refines)
    (D : Defs)
    (defPure : Nat → Bool)
    (st : Nat × List RawVc)
    (dIdx : Nat)
    (decl : TopDecl) : Nat × List RawVc :=
  match decl with
  | .funGroup fds =>
    (enumList fds).foldl (fun cur (fIdx, fd) =>
      collectRawVcsInExpr Δ R D defPure fd.body cur [0, dIdx, fIdx]) st
  | .valDecl _ init =>
    collectRawVcsInExpr Δ R D defPure init st [1, dIdx]

def collectRawVcsInModule (depUnits : List ModuleUnit) (leafUnit : ModuleUnit) : List RawVc :=
  let (allAdts, allRefines, allDefs) := collectDagEnv depUnits leafUnit
  let defPure := storeFreeDefPred allDefs
  let stDecls := (enumList leafUnit.decls).foldl
    (fun st (dIdx, decl) => collectRawVcsInTopDecl allAdts allRefines allDefs defPure st dIdx decl)
    (0, [])
  let stAll :=
    match leafUnit.main with
    | some (mainExpr, _) => collectRawVcsInExpr allAdts allRefines allDefs defPure mainExpr stDecls [2]
    | none => stDecls
  stAll.2.reverse

def runVcGenAndElide
    (depUnits : List ModuleUnit)
    (leafUnit : ModuleUnit)
    (verifiedHashes : List String) : VcGenOutput :=
  let rawVcs := collectRawVcsInModule depUnits leafUnit
  if rawVcs.isEmpty then
    { vcs := []
      elidedUnit := leafUnit
      elidedSiteIds := []
      elidedCastPaths := [] }
  else
    let (allAdtsList, _, allDefsList) := collectDagEnv depUnits leafUnit
    let allAdtsArr := allAdtsList.toArray
    let allDefsArr := allDefsList.toArray
    let defPure := storeFreeDefPred allDefsList
    let vcs := rawVcs.map (optimizeVc allAdtsList allAdtsArr allDefsArr defPure)
    let approved := vcs.filter (fun vc => vc.isPredicateStoreFree && verifiedHashes.contains vc.vcHash)
    let elidedSiteIds := approved.map (·.siteId)
    let approvedPaths := approved.map (·.castPath)
    if approvedPaths.isEmpty then
      { vcs
        elidedUnit := leafUnit
        elidedSiteIds := []
        elidedCastPaths := [] }
    else
      { vcs
        elidedUnit := elideApprovedCastsInModule approvedPaths leafUnit
        elidedSiteIds
        elidedCastPaths := approvedPaths }

private def mapOptList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← mapOptList f xs
    pure (y :: ys)

def decodeVerifiedHashList : SExp → Option (List String)
  | .list items => do
    let ps ← mapOptList (fun | .str s => some s | _ => none) items
    pure (ps.filterMap PString.toAsciiString?)
  | _ => none

def encodeWireColKey : ColKey → String
  | .lit s => "(klit " ++ escapeWirePString s ++ ")"
  | .kvar i => "(kvar " ++ toString i ++ ")"

def encodeWireVariance : Variance → String
  | .cov => "cov"
  | .contra => "contra"
  | .inv => "inv"
  | .bivar => "bivar"

def encodeWireValIndex : ValIndex → String
  | .global defIdx isRef => "(vg " ++ toString defIdx ++ " " ++ (if isRef then "true" else "false") ++ ")"
  | .local idx => "(vl " ++ toString idx ++ ")"
  | .param ad p => "(vp " ++ toString ad ++ " " ++ toString p ++ ")"
  | .unres => "vunres"

mutual
partial def encodeWireRowTail : RowTail → String
  | .closed => "rclosed"
  | .slush t => "(rslush " ++ encodeWireTy t ++ ")"
  | .rvar i => "(rvar " ++ toString i ++ ")"

partial def encodeWireSchema : Schema → String
  | .mk es tl ord =>
    let esStr := String.intercalate " " (es.map (fun (k, t) => "(" ++ encodeWireColKey k ++ " " ++ encodeWireTy t ++ ")"))
    "(schema (" ++ esStr ++ ") " ++ encodeWireRowTail tl ++ " " ++ (if ord then "true" else "false") ++ ")"

partial def encodeWireTy : Ty → String
  | .num => "num"
  | .str => "str"
  | .singStr k => "(sing-str " ++ encodeWireColKey k ++ ")"
  | .bool => "bool"
  | .nothing => "nothing"
  | .top => "top"
  | .bot => "bot"
  | .tvar i => "(tvar " ++ toString i ++ ")"
  | .arrow ps r => "(arrow (" ++ String.intercalate " " (ps.map encodeWireTy) ++ ") " ++ encodeWireTy r ++ ")"
  | .meth s fn => "(meth " ++ encodeWireTy s ++ " " ++ encodeWireTy fn ++ ")"
  | .forall_ b => "(forall " ++ encodeWireTy b ++ ")"
  | .forallKey av b => "(forall-key (" ++ String.intercalate " " (av.map encodeWireColKey) ++ ") " ++ encodeWireTy b ++ ")"
  | .forallRow av b => "(forall-row (" ++ String.intercalate " " (av.map encodeWireColKey) ++ ") " ++ encodeWireTy b ++ ")"
  | .mu b => "(mu " ++ encodeWireTy b ++ ")"
  | .tuple ts => "(tuple (" ++ String.intercalate " " (ts.map encodeWireTy) ++ "))"
  | .record fs =>
    "(record (" ++ String.intercalate " " (fs.map (fun (k, t) => "(" ++ escapeWirePString k ++ " " ++ encodeWireTy t ++ ")")) ++ "))"
  | .openRec s => "(open-rec " ++ encodeWireSchema s ++ ")"
  | .table s => "(table " ++ encodeWireSchema s ++ ")"
  | .row s => "(row " ++ encodeWireSchema s ++ ")"
  | .ref t => "(ref " ++ encodeWireTy t ++ ")"
  | .rawArray t => "(raw-array " ++ encodeWireTy t ++ ")"
  | .data id args =>
    "(data " ++ toString id ++ " (" ++
      String.intercalate " " (args.map (fun (v, t) => "(" ++ encodeWireVariance v ++ " " ++ encodeWireTy t ++ ")")) ++ "))"
  | .refine id args vas u =>
    "(refine " ++ toString id ++ " (" ++
      String.intercalate " " (args.map (fun (v, t) => "(" ++ encodeWireVariance v ++ " " ++ encodeWireTy t ++ ")")) ++ ") (" ++
      String.intercalate " " (vas.map encodeWireValIndex) ++ ") " ++ encodeWireTy u ++ ")"
  | .union a b => "(union " ++ encodeWireTy a ++ " " ++ encodeWireTy b ++ ")"
end

private def encodeWirePolyBinder : PolyBinder → String
  | .ty => "pb-ty"
  | .key av => "(pb-key (" ++ String.intercalate " " (av.map encodeWireColKey) ++ "))"
  | .row av => "(pb-row (" ++ String.intercalate " " (av.map encodeWireColKey) ++ "))"

private def encodeWirePolyArg : PolyArg → String
  | .ty t => "(pa-ty " ++ encodeWireTy t ++ ")"
  | .key k => "(pa-key " ++ encodeWireColKey k ++ ")"
  | .row s => "(pa-row " ++ encodeWireSchema s ++ ")"

private def encodeWireLit : Lit → String
  | .num nv => "(lnum " ++ encodeNumVal nv ++ ")"
  | .str s => "(lstr " ++ escapeWirePString s ++ ")"
  | .bool b => "(lbool " ++ (if b then "true" else "false") ++ ")"
  | .nothing => "(lnothing)"

private def encodeWireAlloc : Option Nat → String
  | none => "none"
  | some n => "(some " ++ toString n ++ ")"

private def encodeWireRecSig : RecSig → String
  | (pbs, ps, rt) =>
    "((" ++ String.intercalate " " (pbs.map encodeWirePolyBinder) ++ ") (" ++
      String.intercalate " " (ps.map encodeWireTy) ++ ") " ++ encodeWireTy rt ++ ")"

private def encodeWireGroundTag : GroundTag → String
  | .num => "num"
  | .str => "str"
  | .bool => "bool"
  | .nothing => "nothing"
  | .adt0 aid => "(adt0 " ++ toString aid ++ ")"

partial def encodeWireExpr : Expr → String
  | .bvar i => "(bvar " ++ toString i ++ ")"
  | .gvar i => "(gvar " ++ toString i ++ ")"
  | .lit l => "(lit " ++ encodeWireLit l ++ ")"
  | .lam ps b => "(lam (" ++ String.intercalate " " (ps.map encodeWireTy) ++ ") " ++ encodeWireExpr b ++ ")"
  | .recLam sigs bs idx pas =>
    "(rec-lam (" ++ String.intercalate " " (sigs.map encodeWireRecSig) ++ ") (" ++
      String.intercalate " " (bs.map encodeWireExpr) ++ ") " ++ toString idx ++ " (" ++
      String.intercalate " " (pas.map encodeWirePolyArg) ++ "))"
  | .letrec sigs bs b =>
    "(letrec (" ++ String.intercalate " " (sigs.map encodeWireRecSig) ++ ") (" ++
      String.intercalate " " (bs.map encodeWireExpr) ++ ") " ++ encodeWireExpr b ++ ")"
  | .methVal st b => "(meth-val " ++ encodeWireTy st ++ " " ++ encodeWireExpr b ++ ")"
  | .instFields e insts =>
    let isStr := String.intercalate " " (insts.map (fun (k, pas, ps) =>
      "(" ++ escapeWirePString k ++ " (" ++ String.intercalate " " (pas.map encodeWirePolyArg) ++ ") (" ++
        String.intercalate " " (ps.map encodeWireTy) ++ "))"))
    "(inst-fields " ++ encodeWireExpr e ++ " (" ++ isStr ++ "))"
  | .tyLam b => "(ty-lam " ++ encodeWireExpr b ++ ")"
  | .tyApp e t => "(ty-app " ++ encodeWireExpr e ++ " " ++ encodeWireTy t ++ ")"
  | .keyLam av b => "(key-lam (" ++ String.intercalate " " (av.map encodeWireColKey) ++ ") " ++ encodeWireExpr b ++ ")"
  | .keyApp e k => "(key-app " ++ encodeWireExpr e ++ " " ++ encodeWireColKey k ++ ")"
  | .rowLam av b => "(row-lam (" ++ String.intercalate " " (av.map encodeWireColKey) ++ ") " ++ encodeWireExpr b ++ ")"
  | .rowApp e s => "(row-app " ++ encodeWireExpr e ++ " " ++ encodeWireSchema s ++ ")"
  | .fold t e => "(fold " ++ encodeWireTy t ++ " " ++ encodeWireExpr e ++ ")"
  | .unfold e => "(unfold " ++ encodeWireExpr e ++ ")"
  | .tuple al es => "(tuple " ++ encodeWireAlloc al ++ " (" ++ String.intercalate " " (es.map encodeWireExpr) ++ "))"
  | .tupleGet e i => "(tuple-get " ++ encodeWireExpr e ++ " " ++ toString i ++ ")"
  | .record al fs =>
    "(record " ++ encodeWireAlloc al ++ " (" ++
      String.intercalate " " (fs.map (fun (k, v) => "(" ++ escapeWirePString k ++ " " ++ encodeWireExpr v ++ ")")) ++ "))"
  | .recExtend base upd =>
    "(rec-extend " ++ encodeWireExpr base ++ " (" ++
      String.intercalate " " (upd.map (fun (k, v) => "(" ++ escapeWirePString k ++ " " ++ encodeWireExpr v ++ ")")) ++ "))"
  | .getField e k => "(get-field " ++ encodeWireExpr e ++ " " ++ escapeWirePString k ++ ")"
  | .getFieldDirect e k => "(get-field-direct " ++ encodeWireExpr e ++ " " ++ escapeWirePString k ++ ")"
  | .rowLit al fs =>
    "(row-lit " ++ encodeWireAlloc al ++ " (" ++
      String.intercalate " " (fs.map (fun (k, v) => "(" ++ escapeWirePString k ++ " " ++ encodeWireExpr v ++ ")")) ++ "))"
  | .rowLit1 a b => "(row-lit1 " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .rowGet a b => "(row-get " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .rowHas a b => "(row-has " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .rowColCount a => "(row-col-count " ++ encodeWireExpr a ++ ")"
  | .rowColNameN a b => "(row-col-name-n " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableLit al cs ts rows =>
    let csS := String.intercalate " " (cs.map escapeWirePString)
    let tsS := String.intercalate " " (ts.map encodeWireTy)
    let rsS := String.intercalate " " (rows.map (fun r => "(" ++ String.intercalate " " (r.map encodeWireExpr) ++ ")"))
    "(table-lit " ++ encodeWireAlloc al ++ " (" ++ csS ++ ") (" ++ tsS ++ ") (" ++ rsS ++ "))"
  | .tableEmpty1 c t => "(table-empty1 " ++ encodeWireExpr c ++ " " ++ encodeWireTy t ++ ")"
  | .tableEmptyFromRow r => "(table-empty-from-row " ++ encodeWireExpr r ++ ")"
  | .tableLen t => "(table-len " ++ encodeWireExpr t ++ ")"
  | .tableColCount t => "(table-col-count " ++ encodeWireExpr t ++ ")"
  | .tableColNameN a b => "(table-col-name-n " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableRowN a b => "(table-row-n " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableCell a b c => "(table-cell " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .tableCellIndex a b c => "(table-cell-index " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .tableRow t as_ => "(table-row " ++ encodeWireExpr t ++ " (" ++ String.intercalate " " (as_.map encodeWireExpr) ++ "))"
  | .tableEmpty t => "(table-empty " ++ encodeWireExpr t ++ ")"
  | .tableAddRow a b => "(table-add-row " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableStack a b => "(table-stack " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableHConcat a b => "(table-hconcat " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableReplaceCol a b c => "(table-replace-col " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .tableDrop a b => "(table-drop " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .tableRename a b c => "(table-rename " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .tableSelect t cs => "(table-select " ++ encodeWireExpr t ++ " (" ++ String.intercalate " " (cs.map encodeWireExpr) ++ "))"
  | .refVal i => "(ref-val " ++ toString i ++ ")"
  | .allocRef t e => "(alloc-ref " ++ encodeWireTy t ++ " " ++ encodeWireExpr e ++ ")"
  | .allocUninit t => "(alloc-uninit " ++ encodeWireTy t ++ ")"
  | .deref e => "(deref " ++ encodeWireExpr e ++ ")"
  | .setRef a b => "(set-ref " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .arrVal i => "(arr-val " ++ toString i ++ ")"
  | .rawArrayLit t es => "(raw-array-lit " ++ encodeWireTy t ++ " (" ++ String.intercalate " " (es.map encodeWireExpr) ++ "))"
  | .rawArrayOf t a b => "(raw-array-of " ++ encodeWireTy t ++ " " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .rawArrayGet a b => "(raw-array-get " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .rawArraySet a b c => "(raw-array-set " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .rawArrayLen a => "(raw-array-len " ++ encodeWireExpr a ++ ")"
  | .adtCtor a v ts al args =>
    "(adt-ctor " ++ toString a ++ " " ++ toString v ++ " (" ++ String.intercalate " " (ts.map encodeWireTy) ++ ") " ++
      encodeWireAlloc al ++ " (" ++ String.intercalate " " (args.map encodeWireExpr) ++ "))"
  | .cases_ a ts rt scrut brs elseBr =>
    let brsS := String.intercalate " " (brs.map (fun (vi, b) => "(" ++ toString vi ++ " " ++ encodeWireExpr b ++ ")"))
    let elseS := match elseBr with | none => "none" | some eb => "(some " ++ encodeWireExpr eb ++ ")"
    "(cases " ++ toString a ++ " (" ++ String.intercalate " " (ts.map encodeWireTy) ++ ") " ++ encodeWireTy rt ++ " " ++
      encodeWireExpr scrut ++ " (" ++ brsS ++ ") " ++ elseS ++ ")"
  | .isAdt a e => "(is-adt " ++ toString a ++ " " ++ encodeWireExpr e ++ ")"
  | .isVariant a v e => "(is-variant " ++ toString a ++ " " ++ toString v ++ " " ++ encodeWireExpr e ++ ")"
  | .asTag g a b => "(as-tag " ++ encodeWireGroundTag g ++ " " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .app fn args => "(app " ++ encodeWireExpr fn ++ " (" ++ String.intercalate " " (args.map encodeWireExpr) ++ "))"
  | .primApp p args => "(prim " ++ p.toWireName ++ " (" ++ String.intercalate " " (args.map encodeWireExpr) ++ "))"
  | .eqStep s r m args =>
    "(eq-step " ++ toString s ++ " " ++ toString r ++ " " ++ toString m ++ " (" ++
      String.intercalate " " (args.map encodeWireExpr) ++ "))"
  | .let_ t a b => "(let " ++ encodeWireTy t ++ " " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .if_ a b c => "(if " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ " " ++ encodeWireExpr c ++ ")"
  | .seq a b => "(seq " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .sub e t => "(sub " ++ encodeWireExpr e ++ " " ++ encodeWireTy t ++ ")"
  | .tryCatch a b => "(try-catch " ++ encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .raise e => "(raise " ++ encodeWireExpr e ++ ")"
  | .refineCast t lbl a b =>
    "(refine-cast " ++ encodeWireTy t ++ " " ++ escapeWirePString lbl ++ " " ++
      encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"
  | .refineCheck t lbl a b =>
    "(refine-cast " ++ encodeWireTy t ++ " " ++ escapeWirePString lbl ++ " " ++
      encodeWireExpr a ++ " " ++ encodeWireExpr b ++ ")"

private def encodeWireOptPString : Option PString → String
  | none => "none"
  | some s => "(some " ++ escapeWirePString s ++ ")"

private def encodeWireValPredArg : ValPredArg → String
  | .localBvar i => "(va-local " ++ toString i ++ ")"
  | .globalDef d => "(va-global " ++ toString d ++ ")"
  | .unresolvable => "va-unres"

partial def encodeWireValPredSpec : ValPredSpec → String
  | .anyVal => "vp-any"
  | .num => "vp-num"
  | .str => "vp-str"
  | .bool => "vp-bool"
  | .nothing => "vp-nothing"
  | .list aid et ep => "(vp-list " ++ toString aid ++ " " ++ encodeWireTy et ++ " " ++ encodeWireValPredSpec ep ++ ")"
  | .adtOther aid et aps =>
    "(vp-adt " ++ toString aid ++ " " ++ encodeWireTy et ++ " (" ++
      String.intercalate " " (aps.map encodeWireValPredSpec) ++ "))"
  | .record fs =>
    "(vp-rec (" ++ String.intercalate " " (fs.map (fun (k, p) =>
      "(" ++ escapeWirePString k ++ " " ++ encodeWireValPredSpec p ++ ")")) ++ "))"
  | .recordSeedOnly ps =>
    "(vp-rec-seed (" ++ String.intercalate " " (ps.map encodeWireValPredSpec) ++ "))"
  | .refine base predIdx? tys vas =>
    let pS := match predIdx? with | none => "none" | some i => "(some " ++ toString i ++ ")"
    "(vp-refine " ++ encodeWireValPredSpec base ++ " " ++ pS ++ " (" ++
      String.intercalate " " (tys.map encodeWireTy) ++ ") (" ++
      String.intercalate " " (vas.map encodeWireValPredArg) ++ "))"

private def encodeWireBinderEntry (b : VcBinderEntry) : String :=
  let rhsS := match b.letRhs? with
    | none => "none"
    | some e => "(some " ++ encodeWireExpr e ++ ")"
  "(vc-binder " ++ encodeWireOptPString b.rawName ++ " " ++ (if b.isPolyOrRef then "true" else "false") ++ " " ++
    encodeWireValPredSpec b.predSpec ++ " " ++ rhsS ++ ")"

private def encodeWirePathFact : VcPathFact → String
  | .ifCond pol c => "(pf-if " ++ (if pol then "true" else "false") ++ " " ++ encodeWireExpr c ++ ")"
  | .casesMatch s aid vi ts fIdxs =>
    "(pf-cases " ++ encodeWireExpr s ++ " " ++ toString aid ++ " " ++ toString vi ++ " (" ++
      String.intercalate " " (ts.map encodeWireTy) ++ ") (" ++
      String.intercalate " " (fIdxs.map toString) ++ "))"

private def encodeWireAstPath (p : AstPath) : String :=
  "(" ++ String.intercalate " " (p.map toString) ++ ")"

private def encodeWireVcItem (v : GeneratedVcItem) : String :=
  "(vc-item " ++ toString v.siteId ++ " " ++
    encodeWireAstPath v.castPath ++ " " ++
    escapeWireString v.vcHash ++ " " ++
    escapeWireString v.leanModuleName ++ " " ++
    escapeWireString v.leanVcSource ++ " " ++
    (if v.isPredicateStoreFree then "true" else "false") ++ " (" ++
    String.intercalate " " (v.binders.map encodeWireBinderEntry) ++ ") (" ++
    String.intercalate " " (v.pathFacts.map encodeWirePathFact) ++ ") " ++
    encodeWireExpr v.valExpr ++ " " ++
    encodeWireExpr v.condOnBvar0Expr ++ ")"

def encodeVcGenOutput (out : VcGenOutput) : String :=
  let vcsS := String.intercalate " " (out.vcs.map encodeWireVcItem)
  let sidsS := String.intercalate " " (out.elidedSiteIds.map toString)
  let cpathsS := String.intercalate " " (out.elidedCastPaths.map encodeWireAstPath)
  "(vc-ok (" ++ vcsS ++ ") (" ++ sidsS ++ ") (" ++ cpathsS ++ "))"

end StaticPyret
