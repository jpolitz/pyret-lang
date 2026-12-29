import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Wire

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

inductive PathHint where
  | castSite      : AstPath → Nat → ValPredSpec → PathHint
  | letBinder     : AstPath → Option PString → Bool → ValPredSpec → PathHint
  | lamBinders    : AstPath → List (Option PString × Bool × ValPredSpec) → PathHint
  | casesBinders  : AstPath → List (Nat × List (Option PString × ValPredSpec)) → PathHint
  | letrecBinders : AstPath → List (Option PString) → List (List (Option PString × Bool × ValPredSpec)) → PathHint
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

structure GeneratedVcItem where
  siteId               : Nat
  vcHash               : String
  leanModuleName       : String
  leanVcSource         : String
  isPredicateStoreFree : Bool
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

partial def valPredOfCoreTy (Δ : Adts) : Ty → ValPredSpec
  | .num => .num
  | .str | .singStr _ => .str
  | .bool => .bool
  | .nothing => .nothing
  | .data adtId args =>
    match args with
    | [(_, elemTy)] =>
      if isListLikeAdt Δ adtId then .list adtId elemTy (valPredOfCoreTy Δ elemTy)
      else .adtOther adtId (.data adtId args) [valPredOfCoreTy Δ elemTy]
    | _ =>
      .adtOther adtId (.data adtId args) (args.map (fun (_, t) => valPredOfCoreTy Δ t))
  | .record fs =>
    if fs.isEmpty then .anyVal
    else if fs.any (fun (_, t) => match t with | .meth _ _ => true | _ => false) then
      .recordSeedOnly (fs.filterMap (fun (_, t) => match t with | .meth _ _ => none | _ => some (valPredOfCoreTy Δ t)))
    else
      .record (fs.map (fun (k, t) => (k, valPredOfCoreTy Δ t)))
  | .openRec (.mk es .closed _) =>
    if es.isEmpty || es.any (fun (k, _) => match k with | .lit _ => false | .kvar _ => true) then
      .anyVal
    else if es.any (fun (_, t) => match t with | .meth _ _ => true | _ => false) then
      .recordSeedOnly (es.filterMap (fun (_, t) => match t with | .meth _ _ => none | _ => some (valPredOfCoreTy Δ t)))
    else
      .record (es.filterMap (fun (k, t) => match k with | .lit nm => some (nm, valPredOfCoreTy Δ t) | .kvar _ => none))
  | _ => .anyVal

def isEffectfulPrim : Prim → Bool
  | .printVal | .displayVal | .spyVal | .topOutput | .logCheck | .timeNow | .unmodeledHost => true
  | _ => false

partial def checkStoreFreeExprWithMemo
    (allDefs : Array DefEntry)
    (visiting : List Nat)
    (memo : Array (Option Bool))
    (e : Expr) : Bool × Array (Option Bool) :=
  let rec goList (es : List Expr) (m : Array (Option Bool)) : Bool × Array (Option Bool) :=
    match es with
    | [] => (true, m)
    | x :: xs =>
      let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting m x
      if !ok then (false, m1) else goList xs m1
  let rec goFields (fs : List (PString × Expr)) (m : Array (Option Bool)) : Bool × Array (Option Bool) :=
    match fs with
    | [] => (true, m)
    | (_, x) :: xs =>
      let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting m x
      if !ok then (false, m1) else goFields xs m1
  let rec goRows (rs : List (List Expr)) (m : Array (Option Bool)) : Bool × Array (Option Bool) :=
    match rs with
    | [] => (true, m)
    | r :: rest =>
      let (ok, m1) := goList r m
      if !ok then (false, m1) else goRows rest m1
  let rec goBranches (bs : List (Nat × Expr)) (m : Array (Option Bool)) : Bool × Array (Option Bool) :=
    match bs with
    | [] => (true, m)
    | (_, b) :: rest =>
      let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting m b
      if !ok then (false, m1) else goBranches rest m1
  match e with
  | .bvar _ | .lit _ => (true, memo)
  | .gvar idx =>
    if h : idx < memo.size then
      match memo[idx] with
      | some res => (res, memo)
      | none =>
        if visiting.contains idx then (true, memo)
        else if hd : idx < allDefs.size then
          let (ok, m1) := checkStoreFreeExprWithMemo allDefs (idx :: visiting) memo allDefs[idx].body
          let m2 := if h2 : idx < m1.size then m1.set idx (some ok) else m1
          (ok, m2)
        else (false, memo.set idx (some false))
    else (false, memo)
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _ =>
    (false, memo)
  | .primApp p args =>
    if isEffectfulPrim p then (false, memo) else goList args memo
  | .lam _ b | .methVal _ b | .tyLam b | .keyLam _ b | .rowLam _ b =>
    checkStoreFreeExprWithMemo allDefs visiting memo b
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    checkStoreFreeExprWithMemo allDefs visiting memo x
  | .recLam _ bodies _ _ => goList bodies memo
  | .letrec _ bodies body =>
    let (ok, m1) := goList bodies memo
    if !ok then (false, m1) else checkStoreFreeExprWithMemo allDefs visiting m1 body
  | .tuple _ es | .adtCtor _ _ _ _ es | .eqStep _ _ _ es => goList es memo
  | .record _ fs | .rowLit _ fs => goFields fs memo
  | .recExtend base updates =>
    let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting memo base
    if !ok then (false, m1) else goFields updates m1
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b =>
    let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting memo a
    if !ok then (false, m1) else checkStoreFreeExprWithMemo allDefs visiting m1 b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c =>
    let (ok1, m1) := checkStoreFreeExprWithMemo allDefs visiting memo a
    if !ok1 then (false, m1) else
      let (ok2, m2) := checkStoreFreeExprWithMemo allDefs visiting m1 b
      if !ok2 then (false, m2) else checkStoreFreeExprWithMemo allDefs visiting m2 c
  | .tableDrop a b =>
    let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting memo a
    if !ok then (false, m1) else checkStoreFreeExprWithMemo allDefs visiting m1 b
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    let (ok, m1) := checkStoreFreeExprWithMemo allDefs visiting memo tbl
    if !ok then (false, m1) else goList args m1
  | .tableLit _ _ _ rows => goRows rows memo
  | .cases_ _ _ _ scrut branches elseBr =>
    let (ok1, m1) := checkStoreFreeExprWithMemo allDefs visiting memo scrut
    if !ok1 then (false, m1) else
      let (ok2, m2) := goBranches branches m1
      if !ok2 then (false, m2) else
        match elseBr with
        | none => (true, m2)
        | some eb => checkStoreFreeExprWithMemo allDefs visiting m2 eb

private def enumList {α : Type} (xs : List α) : List (Nat × α) :=
  (List.range xs.length).zip xs

private def stepAstPaths (stepIdx : Nat) (paths : List AstPath) : List AstPath :=
  paths.filterMap (fun
    | h :: tl => if h == stepIdx then some tl else none
    | [] => none)

private def stepAstPaths2 (s0 s1 : Nat) (paths : List AstPath) : List AstPath :=
  stepAstPaths s1 (stepAstPaths s0 paths)

private def hasEmptyPath (paths : List AstPath) : Bool :=
  paths.any List.isEmpty

partial def transformExprAtPaths
    (onMatch : Expr → (Nat → Expr → Expr) → Expr)
    (paths : List AstPath)
    (e : Expr) : Expr :=
  if paths.isEmpty then e
  else
    let goChild (idx : Nat) (ce : Expr) : Expr :=
      transformExprAtPaths onMatch (stepAstPaths idx paths) ce
    let goChild2 (r c : Nat) (ce : Expr) : Expr :=
      transformExprAtPaths onMatch (stepAstPaths2 r c paths) ce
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

def canonicalizeModuleForVc (castPaths : List AstPath) (m : ModuleUnit) : ModuleUnit :=
  transformModuleAtPaths
    (fun e goChild =>
      match e with
      | .let_ ty val (.if_ cond thenBr _) =>
        .let_ ty (goChild 0 val) (goChild 1 (.if_ cond thenBr (.raise (.lit .nothing))))
      | _ => e)
    castPaths
    m

private def canonicalizeSubExprWithCastPaths (castPaths : List AstPath) (e : Expr) : Expr :=
  transformExprAtPaths
    (fun node goChild =>
      match node with
      | .let_ ty val (.if_ cond thenBr _) =>
        .let_ ty (goChild 0 val) (goChild 1 (.if_ cond thenBr (.raise (.lit .nothing))))
      | _ => node)
    castPaths
    e

def elideApprovedCastsInModule (approvedPaths : List AstPath) (m : ModuleUnit) : ModuleUnit :=
  transformModuleAtPaths
    (fun e goChild =>
      match e with
      | .let_ _ val _ => goChild 0 val
      | _ => e)
    approvedPaths
    m

structure ReachableCone where
  adtOldToNew : Array (Option Nat)
  adtList     : List AdtDecl
  defOldToNew : Array (Option Nat)
  defList     : List DefEntry

partial def collectReachableCone
    (allAdts : Array AdtDecl)
    (allDefs : Array DefEntry)
    (seedAdts : List Nat)
    (seedDefs : List Nat)
    (seedTys : List Ty)
    (seedExprs : List Expr) : ReachableCone := Id.run do
  let mut seenAdts : Array Bool := (List.replicate allAdts.size false).toArray
  let mut seenDefs : Array Bool := (List.replicate allDefs.size false).toArray
  let mut adtQueue : Array Nat := #[]
  let mut defQueue : Array Nat := #[]

  let markAdt := fun (id : Nat) (sa : Array Bool) (aq : Array Nat) =>
    if h : id < sa.size then
      if sa[id] then (sa, aq) else (sa.set id true, aq.push id)
    else (sa, aq)

  let markDef := fun (id : Nat) (sd : Array Bool) (dq : Array Nat) =>
    if h : id < sd.size then
      if sd[id] then (sd, dq) else (sd.set id true, dq.push id)
    else (sd, dq)

  let rec scanTy (t : Ty) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
    match t with
    | .num | .str | .singStr _ | .bool | .nothing | .top | .bot | .tvar _ => (sa, aq)
    | .arrow ps r =>
      let (sa1, aq1) := ps.foldl (fun (s, q) p => scanTy p s q) (sa, aq)
      scanTy r sa1 aq1
    | .meth s fn =>
      let (sa1, aq1) := scanTy s sa aq
      scanTy fn sa1 aq1
    | .forall_ b | .forallKey _ b | .forallRow _ b | .mu b | .ref b | .rawArray b =>
      scanTy b sa aq
    | .tuple ts => ts.foldl (fun (s, q) x => scanTy x s q) (sa, aq)
    | .record fs => fs.foldl (fun (s, q) (_, x) => scanTy x s q) (sa, aq)
    | .openRec (.mk es tl _) | .table (.mk es tl _) | .row (.mk es tl _) =>
      let (sa1, aq1) := es.foldl (fun (s, q) (_, x) => scanTy x s q) (sa, aq)
      match tl with
      | .slush st => scanTy st sa1 aq1
      | _ => (sa1, aq1)
    | .data adtId args =>
      let (sa1, aq1) := markAdt adtId sa aq
      args.foldl (fun (s, q) (_, x) => scanTy x s q) (sa1, aq1)
    | .union a b =>
      let (sa1, aq1) := scanTy a sa aq
      scanTy b sa1 aq1

  let scanSchema (sch : Schema) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
    match sch with
    | .mk es tl _ =>
      let (sa1, aq1) := es.foldl (fun (s, q) (_, x) => scanTy x s q) (sa, aq)
      match tl with
      | .slush st => scanTy st sa1 aq1
      | _ => (sa1, aq1)

  let scanPolyArgs (pas : List PolyArg) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
    pas.foldl (fun (s, q) pa =>
      match pa with
      | .ty t => scanTy t s q
      | .row sch => scanSchema sch s q
      | .key _ => (s, q)) (sa, aq)

  let scanSigs (sigs : List RecSig) (sa : Array Bool) (aq : Array Nat) : Array Bool × Array Nat :=
    sigs.foldl (fun (s, q) (_, ps, rt) =>
      let (s1, q1) := ps.foldl (fun (sa', aq') p => scanTy p sa' aq') (s, q)
      scanTy rt s1 q1) (sa, aq)

  let rec scanExpr
      (e : Expr)
      (sa : Array Bool) (aq : Array Nat)
      (sd : Array Bool) (dq : Array Nat) : Array Bool × Array Nat × Array Bool × Array Nat :=
    let scanList (es : List Expr) (s0 : Array Bool) (q0 : Array Nat) (d0 : Array Bool) (dq0 : Array Nat) :=
      es.foldl (fun (s, q, d, r) x => scanExpr x s q d r) (s0, q0, d0, dq0)
    match e with
    | .bvar _ | .lit _ | .refVal _ | .arrVal _ => (sa, aq, sd, dq)
    | .gvar idx =>
      let (sd1, dq1) := markDef idx sd dq
      (sa, aq, sd1, dq1)
    | .lam ps body =>
      let (sa1, aq1) := ps.foldl (fun (s, q) p => scanTy p s q) (sa, aq)
      scanExpr body sa1 aq1 sd dq
    | .recLam sigs bodies _ pas =>
      let (sa1, aq1) := scanSigs sigs sa aq
      let (sa2, aq2, sd2, dq2) := scanList bodies sa1 aq1 sd dq
      let (sa3, aq3) := scanPolyArgs pas sa2 aq2
      (sa3, aq3, sd2, dq2)
    | .letrec sigs bodies body =>
      let (sa1, aq1) := scanSigs sigs sa aq
      let (sa2, aq2, sd2, dq2) := scanList bodies sa1 aq1 sd dq
      scanExpr body sa2 aq2 sd2 dq2
    | .methVal selfTy fnBody =>
      let (sa1, aq1) := scanTy selfTy sa aq
      scanExpr fnBody sa1 aq1 sd dq
    | .instFields x insts =>
      let (sa1, aq1, sd1, dq1) := scanExpr x sa aq sd dq
      let (sa2, aq2) := insts.foldl (fun (s, q) (_, pas, ps) =>
        let (s', q') := scanPolyArgs pas s q
        ps.foldl (fun (sa', aq') p => scanTy p sa' aq') (s', q')) (sa1, aq1)
      (sa2, aq2, sd1, dq1)
    | .tyLam x | .keyLam _ x | .rowLam _ x | .unfold x | .getField x _ | .getFieldDirect x _
    | .rowColCount x | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
    | .deref x | .rawArrayLen x | .raise x | .tupleGet x _ | .keyApp x _ =>
      scanExpr x sa aq sd dq
    | .tyApp x t | .fold t x | .sub x t | .tableEmpty1 x t | .allocRef t x =>
      let (sa1, aq1, sd1, dq1) := scanExpr x sa aq sd dq
      let (sa2, aq2) := scanTy t sa1 aq1
      (sa2, aq2, sd1, dq1)
    | .allocUninit t =>
      let (sa1, aq1) := scanTy t sa aq
      (sa1, aq1, sd, dq)
    | .rowApp x sch =>
      let (sa1, aq1, sd1, dq1) := scanExpr x sa aq sd dq
      let (sa2, aq2) := scanSchema sch sa1 aq1
      (sa2, aq2, sd1, dq1)
    | .tuple _ es | .primApp _ es => scanList es sa aq sd dq
    | .record _ fs | .rowLit _ fs =>
      fs.foldl (fun (s, q, d, r) (_, x) => scanExpr x s q d r) (sa, aq, sd, dq)
    | .recExtend base updates =>
      let (sa1, aq1, sd1, dq1) := scanExpr base sa aq sd dq
      updates.foldl (fun (s, q, d, r) (_, x) => scanExpr x s q d r) (sa1, aq1, sd1, dq1)
    | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
    | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
    | .tableDrop a b | .setRef a b | .rawArrayGet a b | .seq a b | .tryCatch a b =>
      let (sa1, aq1, sd1, dq1) := scanExpr a sa aq sd dq
      scanExpr b sa1 aq1 sd1 dq1
    | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
    | .rawArraySet a b c | .if_ a b c =>
      let (sa1, aq1, sd1, dq1) := scanExpr a sa aq sd dq
      let (sa2, aq2, sd2, dq2) := scanExpr b sa1 aq1 sd1 dq1
      scanExpr c sa2 aq2 sd2 dq2
    | .tableLit _ _ ts rows =>
      let (sa1, aq1) := ts.foldl (fun (s, q) t => scanTy t s q) (sa, aq)
      rows.foldl (fun (s, q, d, r) row => scanList row s q d r) (sa1, aq1, sd, dq)
    | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
      let (sa1, aq1, sd1, dq1) := scanExpr tbl sa aq sd dq
      scanList args sa1 aq1 sd1 dq1
    | .rawArrayLit t es =>
      let (sa1, aq1) := scanTy t sa aq
      scanList es sa1 aq1 sd dq
    | .rawArrayOf t a b =>
      let (sa1, aq1) := scanTy t sa aq
      let (sa2, aq2, sd2, dq2) := scanExpr a sa1 aq1 sd dq
      scanExpr b sa2 aq2 sd2 dq2
    | .adtCtor adtId _ ts _ args =>
      let (sa1, aq1) := markAdt adtId sa aq
      let (sa2, aq2) := ts.foldl (fun (s, q) t => scanTy t s q) (sa1, aq1)
      scanList args sa2 aq2 sd dq
    | .cases_ adtId ts rt scrut brs elseBr =>
      let (sa1, aq1) := markAdt adtId sa aq
      let (sa2, aq2) := ts.foldl (fun (s, q) t => scanTy t s q) (sa1, aq1)
      let (sa3, aq3) := scanTy rt sa2 aq2
      let (sa4, aq4, sd4, dq4) := scanExpr scrut sa3 aq3 sd dq
      let (sa5, aq5, sd5, dq5) := brs.foldl (fun (s, q, d, r) (_, b) => scanExpr b s q d r) (sa4, aq4, sd4, dq4)
      match elseBr with
      | none => (sa5, aq5, sd5, dq5)
      | some eb => scanExpr eb sa5 aq5 sd5 dq5
    | .isAdt adtId x | .isVariant adtId _ x =>
      let (sa1, aq1) := markAdt adtId sa aq
      scanExpr x sa1 aq1 sd dq
    | .asTag tag a b =>
      let (sa1, aq1) := match tag with
        | .adt0 adtId => markAdt adtId sa aq
        | _ => (sa, aq)
      let (sa2, aq2, sd2, dq2) := scanExpr a sa1 aq1 sd dq
      scanExpr b sa2 aq2 sd2 dq2
    | .eqStep sId rId mId args =>
      let (sa1, aq1) := markAdt sId sa aq
      let (sa2, aq2) := markAdt rId sa1 aq1
      let (sa3, aq3) := markAdt mId sa2 aq2
      scanList args sa3 aq3 sd dq
    | .let_ t a b =>
      let (sa1, aq1) := scanTy t sa aq
      let (sa2, aq2, sd2, dq2) := scanExpr a sa1 aq1 sd dq
      scanExpr b sa2 aq2 sd2 dq2

  for id in seedAdts do
    let (sa', aq') := markAdt id seenAdts adtQueue
    seenAdts := sa'; adtQueue := aq'
  for id in seedDefs do
    let (sd', dq') := markDef id seenDefs defQueue
    seenDefs := sd'; defQueue := dq'
  for t in seedTys do
    let (sa', aq') := scanTy t seenAdts adtQueue
    seenAdts := sa'; adtQueue := aq'
  for e in seedExprs do
    let (sa', aq', sd', dq') := scanExpr e seenAdts adtQueue seenDefs defQueue
    seenAdts := sa'; adtQueue := aq'; seenDefs := sd'; defQueue := dq'

  let mut aqIdx := 0
  let mut dqIdx := 0
  while aqIdx < adtQueue.size || dqIdx < defQueue.size do
    while aqIdx < adtQueue.size do
      let aid := adtQueue[aqIdx]!
      aqIdx := aqIdx + 1
      if ha : aid < allAdts.size then
        let adt := allAdts[aid]
        for v in adt.variants do
          for (_, ft) in v.fields do
            let (sa', aq') := scanTy ft seenAdts adtQueue
            seenAdts := sa'; adtQueue := aq'
        match adt.equalsHook with
        | some hk =>
          let (sd', dq') := markDef hk.defIdx seenDefs defQueue
          seenDefs := sd'; defQueue := dq'
          let (sa1, aq1) := markAdt hk.eqResAdtId seenAdts adtQueue
          let (sa2, aq2) := markAdt hk.eqModeAdtId sa1 aq1
          seenAdts := sa2; adtQueue := aq2
        | none => pure ()
    while dqIdx < defQueue.size do
      let did := defQueue[dqIdx]!
      dqIdx := dqIdx + 1
      if hd : did < allDefs.size then
        let d := allDefs[did]
        let (sa1, aq1) := scanTy d.ty seenAdts adtQueue
        let (sa2, aq2, sd2, dq2) := scanExpr d.body sa1 aq1 seenDefs defQueue
        seenAdts := sa2; adtQueue := aq2; seenDefs := sd2; defQueue := dq2

  let mut adtOldToNew : Array (Option Nat) := (List.replicate allAdts.size none).toArray
  let mut adtListRev : List AdtDecl := []
  let mut nextAdtIdx := 0
  for i in [0:allAdts.size] do
    if seenAdts[i]! then
      adtOldToNew := adtOldToNew.set! i (some nextAdtIdx)
      adtListRev := allAdts[i]! :: adtListRev
      nextAdtIdx := nextAdtIdx + 1

  let mut defOldToNew : Array (Option Nat) := (List.replicate allDefs.size none).toArray
  let mut defListRev : List DefEntry := []
  let mut nextDefIdx := 0
  for i in [0:allDefs.size] do
    if seenDefs[i]! then
      defOldToNew := defOldToNew.set! i (some nextDefIdx)
      defListRev := allDefs[i]! :: defListRev
      nextDefIdx := nextDefIdx + 1

  return {
    adtOldToNew
    adtList := adtListRev.reverse
    defOldToNew
    defList := defListRev.reverse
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
  | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _ | .cases_ _ _ _ _ _ _ | .let_ _ _ _ => true
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => false
  | .tyLam x | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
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
  | .asTag _ a b | .seq a b | .tryCatch a b =>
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

private def coneRemapAdt (cone : ReachableCone) (id : Nat) : Nat :=
  if h : id < cone.adtOldToNew.size then
    cone.adtOldToNew[id].getD 0
  else 0

private def coneRemapDef (cone : ReachableCone) (id : Nat) : Nat :=
  if h : id < cone.defOldToNew.size then
    cone.defOldToNew[id].getD 0
  else 0

private def coneHasDef (cone : ReachableCone) (id : Nat) : Bool :=
  if h : id < cone.defOldToNew.size then
    cone.defOldToNew[id].isSome
  else false

private def printConeColKey : ColKey → String
  | .lit s => "(ColKey.lit " ++ leanPStr s ++ ")"
  | .kvar idx => "(ColKey.kvar " ++ toString idx ++ ")"

mutual
partial def printConeRowTail (cone : ReachableCone) (tyParamNames : Array String) (tl : RowTail) (tyDepth : Nat) : String :=
  match tl with
  | .closed => "RowTail.closed"
  | .rvar idx => "(RowTail.rvar " ++ toString idx ++ ")"
  | .slush t => "(RowTail.slush " ++ printConeTy cone tyParamNames t tyDepth ++ ")"

partial def printConeSchema (cone : ReachableCone) (tyParamNames : Array String) (s : Schema) (tyDepth : Nat) : String :=
  match s with
  | .mk entries tl ord =>
    let es := String.intercalate ", " (entries.map (fun (k, t) =>
      "(" ++ printConeColKey k ++ ", " ++ printConeTy cone tyParamNames t tyDepth ++ ")"))
    "(Schema.mk [" ++ es ++ "] " ++ printConeRowTail cone tyParamNames tl tyDepth ++ " " ++ (if ord then "true" else "false") ++ ")"

partial def printConeTy (cone : ReachableCone) (tyParamNames : Array String) (t : Ty) (tyDepth : Nat := 0) : String :=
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
      else "(Ty.tvar " ++ toString idx ++ ")"
  | .arrow ps r =>
    "(Ty.arrow [" ++ String.intercalate ", " (ps.map (printConeTy cone tyParamNames · tyDepth)) ++ "] " ++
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
    "(Ty.tuple [" ++ String.intercalate ", " (ts.map (printConeTy cone tyParamNames · tyDepth)) ++ "])"
  | .record fs =>
    "(Ty.record [" ++ String.intercalate ", " (fs.map (fun (k, ft) =>
      "(" ++ leanPStr k ++ ", " ++ printConeTy cone tyParamNames ft tyDepth ++ ")")) ++ "])"
  | .openRec s => "(Ty.openRec " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .table s => "(Ty.table " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .row s => "(Ty.row " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .ref x => "(Ty.ref " ++ printConeTy cone tyParamNames x tyDepth ++ ")"
  | .rawArray x => "(Ty.rawArray " ++ printConeTy cone tyParamNames x tyDepth ++ ")"
  | .data adtId args =>
    "(Ty.data " ++ toString (coneRemapAdt cone adtId) ++ " [" ++
      String.intercalate ", " (args.map (fun (v, aty) =>
        "(" ++ leanVariance v ++ ", " ++ printConeTy cone tyParamNames aty tyDepth ++ ")")) ++ "])"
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
    String.intercalate ", " (ps.map (printConeTy cone tyParamNames · innerTyD)) ++ "], " ++
    printConeTy cone tyParamNames rt innerTyD ++ ")"

partial def printConeRawExpr
    (cone : ReachableCone)
    (tyParamNames : Array String)
    (e : Expr)
    (tyDepth : Nat)
    (directBvarNames : Option (Array String)) : String :=
  let sub (x : Expr) (tD : Nat := tyDepth) (bNames : Option (Array String) := directBvarNames) :=
    printConeRawExpr cone tyParamNames x tD bNames
  match e with
  | .bvar idx =>
    match directBvarNames with
    | some names =>
      if h : idx < names.size then names[idx]
      else "(Expr.bvar " ++ toString idx ++ ")"
    | none => "(Expr.bvar " ++ toString idx ++ ")"
  | .gvar idx => "(Expr.gvar " ++ toString (coneRemapDef cone idx) ++ ")"
  | .lit l => "(Expr.lit " ++ printConeLit l ++ ")"
  | .lam ps body =>
    "(Expr.lam [" ++ String.intercalate ", " (ps.map (printConeTy cone tyParamNames · tyDepth)) ++ "] " ++
      sub body tyDepth none ++ ")"
  | .recLam sigs bodies idx pArgs =>
    let bodiesStr := String.intercalate ", " ((enumList bodies).map (fun (bi, b) =>
      let nt := match sigs[bi]? with | some (pbs, _, _) => (countPolyBinders pbs).1 | none => 0
      sub b (tyDepth + nt) none))
    "(Expr.recLam [" ++ String.intercalate ", " (sigs.map (printConeRecSig cone tyParamNames · tyDepth)) ++ "] [" ++
      bodiesStr ++ "] " ++ toString idx ++ " [" ++
      String.intercalate ", " (pArgs.map (printConePolyArg cone tyParamNames · tyDepth)) ++ "])"
  | .letrec sigs bodies body =>
    let bodiesStr := String.intercalate ", " ((enumList bodies).map (fun (bi, b) =>
      let nt := match sigs[bi]? with | some (pbs, _, _) => (countPolyBinders pbs).1 | none => 0
      sub b (tyDepth + nt) none))
    "(Expr.letrec [" ++ String.intercalate ", " (sigs.map (printConeRecSig cone tyParamNames · tyDepth)) ++ "] [" ++
      bodiesStr ++ "] " ++ sub body tyDepth none ++ ")"
  | .methVal selfTy fnBody =>
    "(Expr.methVal " ++ printConeTy cone tyParamNames selfTy tyDepth ++ " " ++ sub fnBody tyDepth none ++ ")"
  | .tyLam body => "(Expr.tyLam " ++ sub body (tyDepth + 1) directBvarNames ++ ")"
  | .tyApp x t => "(Expr.tyApp " ++ sub x ++ " " ++ printConeTy cone tyParamNames t tyDepth ++ ")"
  | .keyLam av body =>
    "(Expr.keyLam [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++ sub body ++ ")"
  | .keyApp x k => "(Expr.keyApp " ++ sub x ++ " " ++ printConeColKey k ++ ")"
  | .rowLam av body =>
    "(Expr.rowLam [" ++ String.intercalate ", " (av.map printConeColKey) ++ "] " ++ sub body ++ ")"
  | .rowApp x s => "(Expr.rowApp " ++ sub x ++ " " ++ printConeSchema cone tyParamNames s tyDepth ++ ")"
  | .fold t x => "(Expr.fold " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ sub x ++ ")"
  | .unfold x => "(Expr.unfold " ++ sub x ++ ")"
  | .tuple al es =>
    "(Expr.tuple " ++ leanOptNat al ++ " [" ++ String.intercalate ", " (es.map (sub ·)) ++ "])"
  | .tupleGet x idx => "(Expr.tupleGet " ++ sub x ++ " " ++ toString idx ++ ")"
  | .record al fs =>
    "(Expr.record " ++ leanOptNat al ++ " [" ++
      String.intercalate ", " (fs.map (fun (k, x) => "(" ++ leanPStr k ++ ", " ++ sub x ++ ")")) ++ "])"
  | .recExtend base updates =>
    "(Expr.recExtend " ++ sub base ++ " [" ++
      String.intercalate ", " (updates.map (fun (k, x) => "(" ++ leanPStr k ++ ", " ++ sub x ++ ")")) ++ "])"
  | .instFields x insts =>
    let isStr := String.intercalate ", " (insts.map (fun (nm, pas, ps) =>
      "(" ++ leanPStr nm ++ ", [" ++
        String.intercalate ", " (pas.map (printConePolyArg cone tyParamNames · tyDepth)) ++ "], [" ++
        String.intercalate ", " (ps.map (printConeTy cone tyParamNames · tyDepth)) ++ "])"))
    "(Expr.instFields " ++ sub x ++ " [" ++ isStr ++ "])"
  | .getField x k => "(Expr.getField " ++ sub x ++ " " ++ leanPStr k ++ ")"
  | .getFieldDirect x k => "(Expr.getFieldDirect " ++ sub x ++ " " ++ leanPStr k ++ ")"
  | .rowLit al fs =>
    "(Expr.rowLit " ++ leanOptNat al ++ " [" ++
      String.intercalate ", " (fs.map (fun (k, x) => "(" ++ leanPStr k ++ ", " ++ sub x ++ ")")) ++ "])"
  | .rowLit1 a b => "(Expr.rowLit1 " ++ sub a ++ " " ++ sub b ++ ")"
  | .rowGet a b => "(Expr.rowGet " ++ sub a ++ " " ++ sub b ++ ")"
  | .rowHas a b => "(Expr.rowHas " ++ sub a ++ " " ++ sub b ++ ")"
  | .rowColCount a => "(Expr.rowColCount " ++ sub a ++ ")"
  | .rowColNameN a b => "(Expr.rowColNameN " ++ sub a ++ " " ++ sub b ++ ")"
  | .tableLit al cs ts rows =>
    let csStr := String.intercalate ", " (cs.map leanPStr)
    let tsStr := String.intercalate ", " (ts.map (printConeTy cone tyParamNames · tyDepth))
    let rsStr := String.intercalate ", " (rows.map (fun r => "[" ++ String.intercalate ", " (r.map (sub ·)) ++ "]"))
    "(Expr.tableLit " ++ leanOptNat al ++ " [" ++ csStr ++ "] [" ++ tsStr ++ "] [" ++ rsStr ++ "])"
  | .tableEmpty1 c vt => "(Expr.tableEmpty1 " ++ sub c ++ " " ++ printConeTy cone tyParamNames vt tyDepth ++ ")"
  | .tableEmptyFromRow r => "(Expr.tableEmptyFromRow " ++ sub r ++ ")"
  | .tableLen t => "(Expr.tableLen " ++ sub t ++ ")"
  | .tableColCount t => "(Expr.tableColCount " ++ sub t ++ ")"
  | .tableColNameN t i => "(Expr.tableColNameN " ++ sub t ++ " " ++ sub i ++ ")"
  | .tableRowN t i => "(Expr.tableRowN " ++ sub t ++ " " ++ sub i ++ ")"
  | .tableCell t i c => "(Expr.tableCell " ++ sub t ++ " " ++ sub i ++ " " ++ sub c ++ ")"
  | .tableCellIndex t i j => "(Expr.tableCellIndex " ++ sub t ++ " " ++ sub i ++ " " ++ sub j ++ ")"
  | .tableRow t as_ => "(Expr.tableRow " ++ sub t ++ " [" ++ String.intercalate ", " (as_.map (sub ·)) ++ "])"
  | .tableEmpty t => "(Expr.tableEmpty " ++ sub t ++ ")"
  | .tableAddRow t r => "(Expr.tableAddRow " ++ sub t ++ " " ++ sub r ++ ")"
  | .tableStack t1 t2 => "(Expr.tableStack " ++ sub t1 ++ " " ++ sub t2 ++ ")"
  | .tableHConcat t1 t2 => "(Expr.tableHConcat " ++ sub t1 ++ " " ++ sub t2 ++ ")"
  | .tableReplaceCol t c vt => "(Expr.tableReplaceCol " ++ sub t ++ " " ++ sub c ++ " " ++ sub vt ++ ")"
  | .tableDrop t c => "(Expr.tableDrop " ++ sub t ++ " " ++ sub c ++ ")"
  | .tableRename t o n => "(Expr.tableRename " ++ sub t ++ " " ++ sub o ++ " " ++ sub n ++ ")"
  | .tableSelect t cs => "(Expr.tableSelect " ++ sub t ++ " [" ++ String.intercalate ", " (cs.map (sub ·)) ++ "])"
  | .refVal loc => "(Expr.refVal " ++ toString loc ++ ")"
  | .allocRef t x => "(Expr.allocRef " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ sub x ++ ")"
  | .allocUninit t => "(Expr.allocUninit " ++ printConeTy cone tyParamNames t tyDepth ++ ")"
  | .deref x => "(Expr.deref " ++ sub x ++ ")"
  | .setRef r v => "(Expr.setRef " ++ sub r ++ " " ++ sub v ++ ")"
  | .arrVal loc => "(Expr.arrVal " ++ toString loc ++ ")"
  | .rawArrayLit t es =>
    "(Expr.rawArrayLit " ++ printConeTy cone tyParamNames t tyDepth ++ " [" ++
      String.intercalate ", " (es.map (sub ·)) ++ "])"
  | .rawArrayOf t i c =>
    "(Expr.rawArrayOf " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ sub i ++ " " ++ sub c ++ ")"
  | .rawArrayGet a i => "(Expr.rawArrayGet " ++ sub a ++ " " ++ sub i ++ ")"
  | .rawArraySet a i v => "(Expr.rawArraySet " ++ sub a ++ " " ++ sub i ++ " " ++ sub v ++ ")"
  | .rawArrayLen a => "(Expr.rawArrayLen " ++ sub a ++ ")"
  | .adtCtor adtId varIdx ts al args =>
    "(Expr.adtCtor " ++ toString (coneRemapAdt cone adtId) ++ " " ++ toString varIdx ++ " [" ++
      String.intercalate ", " (ts.map (printConeTy cone tyParamNames · tyDepth)) ++ "] " ++
      leanOptNat al ++ " [" ++ String.intercalate ", " (args.map (sub ·)) ++ "])"
  | .cases_ adtId ts rt scrut brs elseBr =>
    let brsStr := String.intercalate ", " (brs.map (fun (vi, b) =>
      "(" ++ toString vi ++ ", " ++ sub b tyDepth none ++ ")"))
    let elseStr := match elseBr with
      | none => "none"
      | some eb => "(some " ++ sub eb ++ ")"
    "(Expr.cases_ " ++ toString (coneRemapAdt cone adtId) ++ " [" ++
      String.intercalate ", " (ts.map (printConeTy cone tyParamNames · tyDepth)) ++ "] " ++
      printConeTy cone tyParamNames rt tyDepth ++ " " ++ sub scrut ++ " [" ++ brsStr ++ "] " ++ elseStr ++ ")"
  | .isAdt adtId x => "(Expr.isAdt " ++ toString (coneRemapAdt cone adtId) ++ " " ++ sub x ++ ")"
  | .isVariant adtId varIdx x =>
    "(Expr.isVariant " ++ toString (coneRemapAdt cone adtId) ++ " " ++ toString varIdx ++ " " ++ sub x ++ ")"
  | .asTag tag s eb =>
    "(Expr.asTag " ++ printConeGroundTag cone tag ++ " " ++ sub s ++ " " ++ sub eb ++ ")"
  | .app fn args =>
    "(Expr.app " ++ sub fn ++ " [" ++ String.intercalate ", " (args.map (sub ·)) ++ "])"
  | .primApp p args =>
    "(Expr.primApp " ++ primToLean p ++ " [" ++ String.intercalate ", " (args.map (sub ·)) ++ "])"
  | .eqStep s r m args =>
    "(Expr.eqStep " ++ toString (coneRemapAdt cone s) ++ " " ++ toString (coneRemapAdt cone r) ++ " " ++
      toString (coneRemapAdt cone m) ++ " [" ++ String.intercalate ", " (args.map (sub ·)) ++ "])"
  | .let_ t val body =>
    "(Expr.let_ " ++ printConeTy cone tyParamNames t tyDepth ++ " " ++ sub val ++ " " ++ sub body tyDepth none ++ ")"
  | .if_ c t eb => "(Expr.if_ " ++ sub c ++ " " ++ sub t ++ " " ++ sub eb ++ ")"
  | .seq a b => "(Expr.seq " ++ sub a ++ " " ++ sub b ++ ")"
  | .sub x t => "(Expr.sub " ++ sub x ++ " " ++ printConeTy cone tyParamNames t tyDepth ++ ")"
  | .tryCatch b h => "(Expr.tryCatch " ++ sub b ++ " " ++ sub h ++ ")"
  | .raise x => "(Expr.raise " ++ sub x ++ ")"

private def printOpenExprInEnv
    (cone : ReachableCone)
    (tyParamNames : Array String)
    (e : Expr)
    (envVarNames : Array String) : String :=
  if !hasInnerValBinder e then
    printConeRawExpr cone tyParamNames e 0 (some envVarNames)
  else
    "(substList vcAdts [" ++ String.intercalate ", " envVarNames.toList ++ "] " ++
      printConeRawExpr cone tyParamNames e 0 none ++ ")"

private def printConeAdtDecl (cone : ReachableCone) (tyParamNames : Array String) (a : AdtDecl) : String :=
  let vars := String.intercalate ", " (a.variances.map leanVariance)
  let variants := String.intercalate ",\n    " (a.variants.map (fun v =>
    let fs := String.intercalate ", " (v.fields.map (fun (fnm, ft) =>
      "(" ++ leanPStr fnm ++ ", " ++ printConeTy cone tyParamNames ft a.variances.length ++ ")"))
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

private def printConeDefEntry (cone : ReachableCone) (tyParamNames : Array String) (d : DefEntry) : String :=
  "{ ty := " ++ printConeTy cone tyParamNames d.ty 0 ++
    ", body := " ++ printConeRawExpr cone tyParamNames d.body 0 none ++ " }"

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

partial def collectSeedRefsFromValPred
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
    let (sa1, sd1, st1) := argPreds.foldl
      (fun (sa, sd, st) ap => collectSeedRefsFromValPred ap sa sd st)
      (adtId :: seedAdts, seedDefs, seedTys)
    (sa1, sd1, erasedTy :: st1)
  | .record fs =>
    fs.foldl (fun (sa, sd, st) (_, fp) => collectSeedRefsFromValPred fp sa sd st) (seedAdts, seedDefs, seedTys)
  | .recordSeedOnly ps =>
    ps.foldl (fun (sa, sd, st) fp => collectSeedRefsFromValPred fp sa sd st) (seedAdts, seedDefs, seedTys)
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

partial def emitValPredLean
    (allDefs : Array DefEntry)
    (cone : ReachableCone)
    (tyParamNames : Array String)
    (envEntries : Array VcBinderEntry)
    (varNames : Array String)
    (spec : ValPredSpec)
    (memo : Array (Option Bool))
    (depth : Nat := 0) : String × Array (Option Bool) :=
  match spec with
  | .num => ("ValNum", memo)
  | .str => ("ValStr", memo)
  | .bool => ("ValBool", memo)
  | .nothing => ("ValNothing", memo)
  | .anyVal | .adtOther _ _ _ | .recordSeedOnly _ => ("(fun v => isVal v = true)", memo)
  | .list adtId elemTy elemPred =>
    let elemTyStr := printConeTy cone tyParamNames elemTy 0
    let (epStr, m1) := emitValPredLean allDefs cone tyParamNames envEntries varNames elemPred memo (depth + 1)
    ("(ValList " ++ toString (coneRemapAdt cone adtId) ++ " " ++ elemTyStr ++ " " ++ epStr ++ ")", m1)
  | .record fs =>
    if fs.isEmpty then ("(fun v => isVal v = true)", memo)
    else
      let binder := "r_" ++ toString depth
      let (revClauses, mFinal) := fs.foldl
        (fun (acc, mCur) (fnm, fp) =>
          let (fpStr, mNext) := emitValPredLean allDefs cone tyParamNames envEntries varNames fp mCur (depth + 1)
          let cl := "HasDirectField " ++ leanPStr fnm ++ " " ++ fpStr ++ " " ++ binder
          (cl :: acc, mNext))
        (["isVal " ++ binder ++ " = true"], memo)
      ("(fun " ++ binder ++ " => " ++ String.intercalate " ∧ " revClauses.reverse ++ ")", mFinal)
  | .refine base predIdx? tyArgs valArgs =>
    let (baseStr, m1) := emitValPredLean allDefs cone tyParamNames envEntries varNames base memo (depth + 1)
    match predIdx? with
    | none => (baseStr, m1)
    | some predDefIdx =>
      if hp : predDefIdx < allDefs.size then
        let (okPred, m2) := checkStoreFreeExprWithMemo allDefs [] m1 allDefs[predDefIdx].body
        if !okPred || !coneHasDef cone predDefIdx then (baseStr, m2)
        else
          let fnLean := tyArgs.foldl
            (fun acc ta => "(Expr.tyApp " ++ acc ++ " " ++ printConeTy cone tyParamNames ta 0 ++ ")")
            ("(Expr.gvar " ++ toString (coneRemapDef cone predDefIdx) ++ ")")
          let rec buildArgs (vas : List ValPredArg) (acc : List String) (mCur : Array (Option Bool)) :
              Option (List String) × Array (Option Bool) :=
            match vas with
            | [] => (some acc.reverse, mCur)
            | .localBvar idx :: rest =>
              if idx < envEntries.size && idx < varNames.size then
                if envEntries[idx]!.isPolyOrRef then (none, mCur)
                else buildArgs rest (varNames[idx]! :: acc) mCur
              else (none, mCur)
            | .globalDef defIdx :: rest =>
              if !coneHasDef cone defIdx then (none, mCur)
              else if hd : defIdx < allDefs.size then
                let (okG, mNext) := checkStoreFreeExprWithMemo allDefs [] mCur allDefs[defIdx].body
                if !okG then (none, mNext)
                else buildArgs rest (("(Expr.gvar " ++ toString (coneRemapDef cone defIdx) ++ ")") :: acc) mNext
              else (none, mCur)
            | .unresolvable :: _ => (none, mCur)
          let (argsOpt, m3) := buildArgs valArgs [] m2
          match argsOpt with
          | none => (baseStr, m3)
          | some argTerms =>
            let binder := "x_" ++ toString depth
            let allArgs := argTerms ++ [binder]
            ("(fun " ++ binder ++ " => " ++ baseStr ++ " " ++ binder ++
              " ∧ EvalPureTrue vcAdts vcDefs (Expr.app " ++ fnLean ++ " [" ++
              String.intercalate ", " allArgs ++ "]))", m3)
      else (baseStr, m1)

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
  | .asTag _ a b | .seq a b | .tryCatch a b =>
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
  | .let_ _ val body =>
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

partial def collectValPredBvars (p : ValPredSpec) (acc : List Nat) : List Nat :=
  match p with
  | .anyVal | .num | .str | .bool | .nothing => acc
  | .list _ _ ep => collectValPredBvars ep acc
  | .adtOther _ _ aps | .recordSeedOnly aps => aps.foldl (fun a x => collectValPredBvars x a) acc
  | .record fs => fs.foldl (fun a (_, x) => collectValPredBvars x a) acc
  | .refine base _ _ vas =>
    let acc1 := collectValPredBvars base acc
    vas.foldl (fun a va =>
      match va with
      | .localBvar i => if a.contains i then a else i :: a
      | _ => a) acc1

private def pathFactFreeBvars (Δ : Adts) : VcPathFact → List Nat
  | .ifCond _ c => collectFreeBvars Δ 0 c []
  | .casesMatch s _ _ _ fIdxs =>
    fIdxs.foldl (fun a i => if a.contains i then a else i :: a) (collectFreeBvars Δ 0 s [])

private def pruneDeadAnonBinders
    (Δ : Adts)
    (env : List VcBinderEntry)
    (purePathFacts : List VcPathFact)
    (isValPure : Bool)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (actualPred : ValPredSpec) :
    List VcBinderEntry × List VcPathFact × Expr × Expr × ValPredSpec := Id.run do
  if env.all (·.isUserBinder) then
    return (env, purePathFacts, canonValExpr, canonCondExpr, actualPred)
  let n := env.length
  let envArr := env.toArray
  let mut live : Array Bool := (List.replicate n false).toArray
  for i in [0:n] do
    if envArr[i]!.isUserBinder then
      live := live.set! i true
  if isValPure then
    for b in collectFreeBvars Δ 0 canonValExpr [] do
      if b < n then live := live.set! b true
  else
    for b in collectValPredBvars actualPred [] do
      if b < n then live := live.set! b true
  for b in collectFreeBvars Δ 1 canonCondExpr [] do
    if b < n then live := live.set! b true

  let mut changed := true
  while changed do
    changed := false
    for i in [0:n] do
      if live[i]! then
        let ent := envArr[i]!
        for b in collectValPredBvars ent.predSpec [] do
          if b < n && !live[b]! then
            live := live.set! b true
            changed := true
        match ent.letRhs? with
        | some rhs =>
          for b in collectFreeBvars Δ 0 rhs [] do
            if b < n && !live[b]! then
              live := live.set! b true
              changed := true
        | none => pure ()
    for pf in purePathFacts do
      let fvs := pathFactFreeBvars Δ pf
      let relevant := fvs.isEmpty || fvs.any (fun b => b < n && live[b]!)
      if relevant then
        for b in fvs do
          if b < n && !live[b]! then
            live := live.set! b true
            changed := true

  let mut oldToNewArr : Array Nat := (List.replicate n 0).toArray
  let mut nextIdx := 0
  let mut keptRev : List Nat := []
  for i in [0:n] do
    if live[i]! then
      oldToNewArr := oldToNewArr.set! i nextIdx
      keptRev := i :: keptRev
      nextIdx := nextIdx + 1

  if nextIdx == n then
    return (env, purePathFacts, canonValExpr, canonCondExpr, actualPred)

  let ρ (old : Nat) : Nat :=
    if h : old < oldToNewArr.size then oldToNewArr[old] else old - (n - nextIdx)

  let newEnv := keptRev.reverse.map (fun i =>
    let ent := envArr[i]!
    { ent with
      predSpec := renameValPredSpec ρ ent.predSpec
      letRhs? := ent.letRhs?.map (vcRenameExpr Δ ρ) })

  let newFacts := purePathFacts.filterMap (fun pf =>
    let fvs := pathFactFreeBvars Δ pf
    let relevant := fvs.isEmpty || fvs.any (fun b => b < n && live[b]!)
    if !relevant then none
    else
      match pf with
      | .ifCond pol c => some (.ifCond pol (vcRenameExpr Δ ρ c))
      | .casesMatch s aid vi ts fIdxs =>
        some (.casesMatch (vcRenameExpr Δ ρ s) aid vi ts (fIdxs.map ρ)))

  let newVal := vcRenameExpr Δ ρ canonValExpr
  let newCond := vcRenameExpr Δ (vcLiftRen 1 ρ) canonCondExpr
  let newActualPred := renameValPredSpec ρ actualPred
  return (newEnv, newFacts, newVal, newCond, newActualPred)

private def buildGeneratedVcItem
    (Δ : Adts)
    (allAdts : Array AdtDecl)
    (canonicalDefs : Array DefEntry)
    (siteId : Nat)
    (tyVarCount : Nat)
    (rawEnv : List VcBinderEntry)
    (rawPathFacts : List VcPathFact)
    (baseTy : Ty)
    (canonValExpr : Expr)
    (canonCondExpr : Expr)
    (rawActualPred : ValPredSpec)
    (memo0 : Array (Option Bool)) : GeneratedVcItem × Array (Option Bool) := Id.run do
  let mut memo := memo0
  let (isPredPure, m1) := checkStoreFreeExprWithMemo canonicalDefs [] memo canonCondExpr
  memo := m1
  let (isValPure, m2) := checkStoreFreeExprWithMemo canonicalDefs [] memo canonValExpr
  memo := m2

  let mut envWithPureRhsRev : List VcBinderEntry := []
  for ent in rawEnv do
    match ent.letRhs? with
    | some rhs =>
      if ent.isPolyOrRef then
        envWithPureRhsRev := { ent with letRhs? := none } :: envWithPureRhsRev
      else
        let (okR, mNext) := checkStoreFreeExprWithMemo canonicalDefs [] memo rhs
        memo := mNext
        envWithPureRhsRev := { ent with letRhs? := if okR then some rhs else none } :: envWithPureRhsRev
    | none =>
      envWithPureRhsRev := ent :: envWithPureRhsRev
  let envWithPureRhs := envWithPureRhsRev.reverse

  let mut pureFactsRev : List VcPathFact := []
  for pf in rawPathFacts do
    match pf with
    | .ifCond _ c =>
      let (okC, mNext) := checkStoreFreeExprWithMemo canonicalDefs [] memo c
      memo := mNext
      if okC then pureFactsRev := pf :: pureFactsRev
    | .casesMatch s _ _ _ _ =>
      let (okS, mNext) := checkStoreFreeExprWithMemo canonicalDefs [] memo s
      memo := mNext
      if okS then pureFactsRev := pf :: pureFactsRev
  let pureFacts0 := pureFactsRev.reverse

  let (env, purePathFacts, valExpr, condExpr, actualPred) :=
    pruneDeadAnonBinders Δ envWithPureRhs pureFacts0 isValPure canonValExpr canonCondExpr rawActualPred

  let mut seedAdts : List Nat := []
  let mut seedDefs : List Nat := []
  let mut seedTys : List Ty := [baseTy]
  let mut seedExprs : List Expr := if isValPure then [condExpr, valExpr] else [condExpr]

  for ent in env do
    if !ent.isPolyOrRef then
      let (sa, sd, st) := collectSeedRefsFromValPred ent.predSpec seedAdts seedDefs seedTys
      seedAdts := sa; seedDefs := sd; seedTys := st
      match ent.letRhs? with
      | some rhs => seedExprs := rhs :: seedExprs
      | none => pure ()

  if !isValPure then
    let (sa, sd, st) := collectSeedRefsFromValPred actualPred seedAdts seedDefs seedTys
    seedAdts := sa; seedDefs := sd; seedTys := st

  for pf in purePathFacts do
    match pf with
    | .ifCond _ c => seedExprs := c :: seedExprs
    | .casesMatch s aid _ ts _ =>
      seedAdts := aid :: seedAdts
      seedTys := ts ++ seedTys
      seedExprs := s :: seedExprs

  let cone := collectReachableCone allAdts canonicalDefs seedAdts seedDefs seedTys seedExprs
  let tyParamNames : Array String := ((List.range tyVarCount).map (fun i => "ty_" ++ toString i)).toArray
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
      let (predStr, mNext) := emitValPredLean canonicalDefs cone tyParamNames envArr varNames ent.predSpec memo 0
      memo := mNext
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
    | .casesMatch s aid vi ts fIdxs =>
      let scrutLean := printOpenExprInEnv cone tyParamNames s varNames
      let aidName := "aid_" ++ toString casesAidCounter
      casesAidCounter := casesAidCounter + 1
      quantParts := quantParts ++ ["(" ++ aidName ++ " : Nat)"]
      let fieldVars := fIdxs.map (fun idx =>
        if h : idx < varNames.size then varNames[idx] else "(Expr.lit Lit.nothing)")
      let tyArgsLean := String.intercalate ", " (ts.map (printConeTy cone tyParamNames · 0))
      let ctorLean := "(Expr.adtCtor " ++ toString (coneRemapAdt cone aid) ++ " " ++ toString vi ++
        " [" ++ tyArgsLean ++ "] (some " ++ aidName ++ ") [" ++ String.intercalate ", " fieldVars ++ "])"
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
      let valLean := printConeRawExpr cone tyParamNames valExpr 0 (some varNames)
      let condUnderLetNames := (#["(Expr.bvar 0)"] ++ varNames)
      let condLean := printConeRawExpr cone tyParamNames condExpr 0 (some condUnderLetNames)
      goalStr := "EvalPureTrue vcAdts vcDefs (Expr.let_ " ++ printConeTy cone tyParamNames baseTy 0 ++
        " " ++ valLean ++ " " ++ condLean ++ ")"
    else
      let targetLet : Expr := .let_ baseTy valExpr condExpr
      goalStr := "EvalPureTrue vcAdts vcDefs " ++ printOpenExprInEnv cone tyParamNames targetLet varNames
  else
    let targetVar := "v_target"
    quantParts := quantParts ++ ["(" ++ targetVar ++ " : Expr)"]
    let (actualPredStr, mNext) := emitValPredLean canonicalDefs cone tyParamNames envArr varNames actualPred memo 0
    memo := mNext
    hyps := hyps ++ [actualPredStr ++ " " ++ targetVar]
    let condNames := (#[targetVar] ++ varNames)
    let condLean := printOpenExprInEnv cone tyParamNames condExpr condNames
    goalStr := "EvalPureTrue vcAdts vcDefs " ++ condLean

  let adtsBlock :=
    if cone.adtList.isEmpty then "def vcAdts : Adts := []"
    else "def vcAdts : Adts := [\n  " ++
      String.intercalate ",\n  " (cone.adtList.map (printConeAdtDecl cone tyParamNames)) ++ "\n]"

  let defsBlock :=
    if cone.defList.isEmpty then "def vcDefs : Defs := []"
    else "def vcDefs : Defs := [\n  " ++
      String.intercalate ",\n  " (cone.defList.map (printConeDefEntry cone tyParamNames)) ++ "\n]"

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

  let item : GeneratedVcItem := {
    siteId
    vcHash
    leanModuleName
    leanVcSource
    isPredicateStoreFree := isPredPure
    binders := env
    pathFacts := purePathFacts
    valExpr
    condOnBvar0Expr := condExpr
  }
  return (item, memo)

private def PathHint.path : PathHint → AstPath
  | .castSite p _ _ => p
  | .letBinder p _ _ _ => p
  | .lamBinders p _ => p
  | .casesBinders p _ => p
  | .letrecBinders p _ _ => p

private def PathHint.withPath (p : AstPath) : PathHint → PathHint
  | .castSite _ sid pred => .castSite p sid pred
  | .letBinder _ nm ipr pred => .letBinder p nm ipr pred
  | .lamBinders _ ps => .lamBinders p ps
  | .casesBinders _ brs => .casesBinders p brs
  | .letrecBinders _ fns pss => .letrecBinders p fns pss

private def stepHints (stepIdx : Nat) (hints : List PathHint) : List PathHint :=
  hints.filterMap (fun h =>
    match h.path with
    | hd :: tl => if hd == stepIdx then some (h.withPath tl) else none
    | [] => none)

private def stepHints2 (s0 s1 : Nat) (hints : List PathHint) : List PathHint :=
  stepHints s1 (stepHints s0 hints)

private def hasAnyCastHint (hints : List PathHint) : Bool :=
  hints.any (fun | .castSite _ _ _ => true | _ => false)

private def findHereCastHint? : List PathHint → Option (Nat × ValPredSpec)
  | [] => none
  | .castSite [] sid pred :: _ => some (sid, pred)
  | _ :: rest => findHereCastHint? rest

private def findHereLetHint? : List PathHint → Option (Option PString × Bool × ValPredSpec)
  | [] => none
  | .letBinder [] nm ipr pred :: _ => some (nm, ipr, pred)
  | _ :: rest => findHereLetHint? rest

private def findHereLamHint? : List PathHint → Option (List (Option PString × Bool × ValPredSpec))
  | [] => none
  | .lamBinders [] ps :: _ => some ps
  | _ :: rest => findHereLamHint? rest

private def findHereCasesHint? : List PathHint → Option (List (Nat × List (Option PString × ValPredSpec)))
  | [] => none
  | .casesBinders [] brs :: _ => some brs
  | _ :: rest => findHereCasesHint? rest

private def findHereLetrecHint? :
    List PathHint → Option (List (Option PString) × List (List (Option PString × Bool × ValPredSpec)))
  | [] => none
  | .letrecBinders [] fns pss :: _ => some (fns, pss)
  | _ :: rest => findHereLetrecHint? rest

private def shiftBinderEntry (Δ : Adts) (delta : Nat) (ent : VcBinderEntry) : VcBinderEntry :=
  if delta == 0 then ent
  else
    { ent with
      predSpec := renameValPredSpec (· + delta) ent.predSpec
      letRhs? := ent.letRhs?.map (vcShiftExpr Δ delta) }

private def shiftTyBinderEntry (dt : Nat) (ent : VcBinderEntry) : VcBinderEntry :=
  if dt == 0 then ent
  else
    { ent with
      predSpec := shiftTyValPredSpec dt ent.predSpec
      letRhs? := ent.letRhs?.map (vcShiftTyExpr dt) }

private def shiftPathFact (Δ : Adts) (delta : Nat) : VcPathFact → VcPathFact
  | .ifCond pol c => .ifCond pol (vcShiftExpr Δ delta c)
  | .casesMatch s aid vi ts fIdxs =>
    .casesMatch (vcShiftExpr Δ delta s) aid vi ts (fIdxs.map (· + delta))

private def shiftTyPathFact (dt : Nat) : VcPathFact → VcPathFact
  | .ifCond pol c => .ifCond pol (vcShiftTyExpr dt c)
  | .casesMatch s aid vi ts fIdxs =>
    .casesMatch (vcShiftTyExpr dt s) aid vi (ts.map (shiftTy dt)) fIdxs

partial def collectVcsInExpr
    (Δ : Adts)
    (allAdts : Array AdtDecl)
    (canonicalDefs : Array DefEntry)
    (subHints : List PathHint)
    (subCastPaths : List AstPath)
    (tyDepth : Nat)
    (env : List VcBinderEntry)
    (pathFacts : List VcPathFact)
    (e : Expr)
    (acc : List (GeneratedVcItem × AstPath))
    (curAbsPath : AstPath)
    (memo : Array (Option Bool)) : List (GeneratedVcItem × AstPath) × Array (Option Bool) :=
  if !hasAnyCastHint subHints then (acc, memo)
  else
    let goChild (idx : Nat) (tD : Nat) (ev : List VcBinderEntry) (pfs : List VcPathFact) (ce : Expr)
        (st : List (GeneratedVcItem × AstPath) × Array (Option Bool)) :=
      collectVcsInExpr Δ allAdts canonicalDefs
        (stepHints idx subHints) (stepAstPaths idx subCastPaths)
        tD ev pfs ce st.1 (curAbsPath ++ [idx]) st.2
    let goChild2 (r c : Nat) (ce : Expr) (st : List (GeneratedVcItem × AstPath) × Array (Option Bool)) :=
      collectVcsInExpr Δ allAdts canonicalDefs
        (stepHints2 r c subHints) (stepAstPaths2 r c subCastPaths)
        tyDepth env pathFacts ce st.1 (curAbsPath ++ [r, c]) st.2
    match findHereCastHint? subHints, e with
    | some (siteId, actualPred), .let_ baseTy valExpr (.if_ condExpr (.bvar 0) _) =>
      let canonVal := canonicalizeSubExprWithCastPaths (stepAstPaths 0 subCastPaths) valExpr
      let canonCond := canonicalizeSubExprWithCastPaths (stepAstPaths 0 (stepAstPaths 1 subCastPaths)) condExpr
      let (vcItem, memo1) := buildGeneratedVcItem Δ allAdts canonicalDefs
        siteId tyDepth env pathFacts baseTy canonVal canonCond actualPred memo
      let acc1 := (vcItem, curAbsPath) :: acc
      goChild 0 tyDepth env pathFacts valExpr (acc1, memo1)
    | _, _ =>
      match e with
      | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => (acc, memo)
      | .lam ps body =>
        let bHints := stepHints 0 subHints
        if !hasAnyCastHint bHints then (acc, memo)
        else
          let m := ps.length
          let env' := env.map (shiftBinderEntry Δ m)
          let pfs' := pathFacts.map (shiftPathFact Δ m)
          let paramEntries : List VcBinderEntry :=
            match findHereLamHint? subHints with
            | some pSpecs =>
              if pSpecs.length == m then
                pSpecs.map (fun (nm, ipr, pred) =>
                  { isUserBinder := true, rawName := nm, isPolyOrRef := ipr, predSpec := pred, letRhs? := none })
              else
                ps.map (fun pt =>
                  { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := valPredOfCoreTy Δ pt, letRhs? := none })
            | none =>
              ps.map (fun pt =>
                { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := valPredOfCoreTy Δ pt, letRhs? := none })
          goChild 0 tyDepth (paramEntries ++ env') pfs' body (acc, memo)
      | .methVal selfTy fnBody =>
        let bHints := stepHints 0 subHints
        if !hasAnyCastHint bHints then (acc, memo)
        else
          let env' := env.map (shiftBinderEntry Δ 1)
          let pfs' := pathFacts.map (shiftPathFact Δ 1)
          let selfEnt : VcBinderEntry :=
            { isUserBinder := true, rawName := some (PString.ofString "self"), isPolyOrRef := false, predSpec := valPredOfCoreTy Δ selfTy, letRhs? := none }
          goChild 0 tyDepth (selfEnt :: env') pfs' fnBody (acc, memo)
      | .tyLam body =>
        let bHints := stepHints 0 subHints
        if !hasAnyCastHint bHints then (acc, memo)
        else
          let env' := env.map (shiftTyBinderEntry 1)
          let pfs' := pathFacts.map (shiftTyPathFact 1)
          goChild 0 (tyDepth + 1) env' pfs' body (acc, memo)
      | .let_ ty val body =>
        let st1 := goChild 0 tyDepth env pathFacts val (acc, memo)
        let bHints := stepHints 1 subHints
        if !hasAnyCastHint bHints then st1
        else
          let canonVal := canonicalizeSubExprWithCastPaths (stepAstPaths 0 subCastPaths) val
          let shiftedVal := vcShiftExpr Δ 1 canonVal
          let env' := env.map (shiftBinderEntry Δ 1)
          let pfs' := pathFacts.map (shiftPathFact Δ 1)
          let headEnt : VcBinderEntry :=
            match findHereLetHint? subHints with
            | some (nm, ipr, pred) =>
              { isUserBinder := true
                rawName := nm
                isPolyOrRef := ipr
                predSpec := pred
                letRhs? := if ipr then none else some shiftedVal }
            | none =>
              { isUserBinder := false
                rawName := none
                isPolyOrRef := false
                predSpec := valPredOfCoreTy Δ ty
                letRhs? := some shiftedVal }
          goChild 1 tyDepth (headEnt :: env') pfs' body st1
      | .if_ c t eb =>
        let st1 := goChild 0 tyDepth env pathFacts c (acc, memo)
        let canonC := canonicalizeSubExprWithCastPaths (stepAstPaths 0 subCastPaths) c
        let st2 := goChild 1 tyDepth env (pathFacts ++ [.ifCond true canonC]) t st1
        goChild 2 tyDepth env (pathFacts ++ [.ifCond false canonC]) eb st2
      | .cases_ adtId tyArgs _ scrut branches elseBr =>
        let st0 := goChild 0 tyDepth env pathFacts scrut (acc, memo)
        let canonScrut := canonicalizeSubExprWithCastPaths (stepAstPaths 0 subCastPaths) scrut
        let brHintsMap := findHereCasesHint? subHints
        let stBrs := (enumList branches).foldl (fun stCur (bi, (varIdx, brBody)) =>
          let bHints := stepHints (bi + 1) subHints
          if !hasAnyCastHint bHints then stCur
          else
            let vdecl? := Δ[adtId]?.bind (fun d => d.variants[varIdx]?)
            let m := match vdecl? with | some vd => vd.fields.length | none => 0
            let hasMutField := match vdecl? with
              | some vd => vd.fields.any (fun (_, ft) => match ft with | .ref _ => true | _ => false)
              | none => false
            let env' := env.map (shiftBinderEntry Δ m)
            let pfsShift := pathFacts.map (shiftPathFact Δ m)
            let pfs' :=
              if hasMutField then pfsShift
              else pfsShift ++ [.casesMatch (vcShiftExpr Δ m canonScrut) adtId varIdx tyArgs (List.range m)]
            let hintedFields? := brHintsMap.bind (fun pairs =>
              match pairs.find? (fun (vi, _) => vi == varIdx) with
              | some (_, fs) => if fs.length == m then some fs else none
              | none => none)
            let fieldEntries : List VcBinderEntry :=
              match hintedFields?, vdecl? with
              | some fs, _ =>
                fs.map (fun (nm, pred) =>
                  { isUserBinder := true, rawName := nm, isPolyOrRef := hasMutField, predSpec := pred, letRhs? := none })
              | none, some vd =>
                vd.fields.map (fun (_, ft) =>
                  let instFt := substTyList tyArgs ft
                  { isUserBinder := true, rawName := none, isPolyOrRef := hasMutField, predSpec := valPredOfCoreTy Δ instFt, letRhs? := none })
              | none, none =>
                (List.range m).map (fun _ =>
                  { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := .anyVal, letRhs? := none })
            goChild (bi + 1) tyDepth (fieldEntries ++ env') pfs' brBody stCur) st0
        match elseBr with
        | none => stBrs
        | some eb => goChild (branches.length + 1) tyDepth env pathFacts eb stBrs
      | .letrec sigs bodies body =>
        let k := sigs.length
        let lrHint? := findHereLetrecHint? subHints
        let recEntries : List VcBinderEntry := (enumList sigs).map (fun (ri, (pbs, _, _)) =>
          let nm := match lrHint? with
            | some (fns, _) => fns[ri]?.join
            | none => none
          { isUserBinder := true, rawName := nm, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
        let stBodies := (enumList bodies).foldl (fun stCur (bi, bExpr) =>
          let bHints := stepHints bi subHints
          if !hasAnyCastHint bHints then stCur
          else
            let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
            let (nt, _, _) := countPolyBinders pbs
            let m := ps.length
            let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
            let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
            let paramEntries : List VcBinderEntry :=
              match lrHint?.bind (fun (_, pss) => pss[bi]?) with
              | some pSpecs =>
                if pSpecs.length == m then
                  pSpecs.map (fun (nm, ipr, pred) =>
                    { isUserBinder := true, rawName := nm, isPolyOrRef := ipr, predSpec := pred, letRhs? := none })
                else
                  ps.map (fun pt =>
                    { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := valPredOfCoreTy Δ pt, letRhs? := none })
              | none =>
                ps.map (fun pt =>
                  { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := valPredOfCoreTy Δ pt, letRhs? := none })
            goChild bi (tyDepth + nt) (paramEntries ++ recEntries ++ envShift) pfsShift bExpr stCur) (acc, memo)
        let mainHints := stepHints bodies.length subHints
        if !hasAnyCastHint mainHints then stBodies
        else
          let envShift := env.map (shiftBinderEntry Δ k)
          let pfsShift := pathFacts.map (shiftPathFact Δ k)
          goChild bodies.length tyDepth (recEntries ++ envShift) pfsShift body stBodies
      | .recLam sigs bodies _ _ =>
        let k := sigs.length
        let lrHint? := findHereLetrecHint? subHints
        let recEntries : List VcBinderEntry := (enumList sigs).map (fun (ri, (pbs, _, _)) =>
          let nm := match lrHint? with
            | some (fns, _) => fns[ri]?.join
            | none => none
          { isUserBinder := true, rawName := nm, isPolyOrRef := !pbs.isEmpty, predSpec := .anyVal, letRhs? := none })
        (enumList bodies).foldl (fun stCur (bi, bExpr) =>
          let bHints := stepHints bi subHints
          if !hasAnyCastHint bHints then stCur
          else
            let (pbs, ps, _) := sigs[bi]?.getD ([], [], .top)
            let (nt, _, _) := countPolyBinders pbs
            let m := ps.length
            let envShift := env.map (fun ent => shiftTyBinderEntry nt (shiftBinderEntry Δ (m + k) ent))
            let pfsShift := pathFacts.map (fun pf => shiftTyPathFact nt (shiftPathFact Δ (m + k) pf))
            let paramEntries : List VcBinderEntry :=
              ps.map (fun pt =>
                { isUserBinder := true, rawName := none, isPolyOrRef := false, predSpec := valPredOfCoreTy Δ pt, letRhs? := none })
            goChild bi (tyDepth + nt) (paramEntries ++ recEntries ++ envShift) pfsShift bExpr stCur) (acc, memo)
      | .tyApp x _ | .keyLam _ x | .keyApp x _ | .rowLam _ x | .rowApp x _ | .fold _ x | .unfold x
      | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
      | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
      | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
        goChild 0 tyDepth env pathFacts x (acc, memo)
      | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
      | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
      | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
      | .asTag _ a b | .seq a b | .tryCatch a b =>
        let st1 := goChild 0 tyDepth env pathFacts a (acc, memo)
        goChild 1 tyDepth env pathFacts b st1
      | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .rawArraySet a b c =>
        let st1 := goChild 0 tyDepth env pathFacts a (acc, memo)
        let st2 := goChild 1 tyDepth env pathFacts b st1
        goChild 2 tyDepth env pathFacts c st2
      | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
        (enumList es).foldl (fun st (i, x) => goChild i tyDepth env pathFacts x st) (acc, memo)
      | .record _ fs | .rowLit _ fs =>
        (enumList fs).foldl (fun st (i, (_, x)) => goChild i tyDepth env pathFacts x st) (acc, memo)
      | .recExtend base updates =>
        let st1 := goChild 0 tyDepth env pathFacts base (acc, memo)
        (enumList updates).foldl (fun st (i, (_, x)) => goChild (i + 1) tyDepth env pathFacts x st) st1
      | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
        let st1 := goChild 0 tyDepth env pathFacts tbl (acc, memo)
        (enumList args).foldl (fun st (i, x) => goChild (i + 1) tyDepth env pathFacts x st) st1
      | .tableLit _ _ _ rows =>
        (enumList rows).foldl (fun stR (r, row) =>
          (enumList row).foldl (fun stC (c, cell) => goChild2 r c cell stC) stR) (acc, memo)

private def appendModuleAdtsAndDefs (u : ModuleUnit) (adts : List AdtDecl) (defs : List DefEntry) :
    List AdtDecl × List DefEntry :=
  let adts' := adts ++ u.adts
  let defs' := u.decls.foldl (fun acc d =>
    match d with
    | .funGroup fds => acc ++ fds
    | .valDecl ty init => acc ++ [{ ty, body := init }]) defs
  (adts', defs')

def runVcGenAndElide
    (depUnits : List ModuleUnit)
    (leafUnit : ModuleUnit)
    (hints : List PathHint)
    (verifiedHashes : List String) : VcGenOutput := Id.run do
  let castPaths : List AstPath := hints.filterMap (fun
    | .castSite p _ _ => some p
    | _ => none)
  if castPaths.isEmpty then
    return {
      vcs := []
      elidedUnit := leafUnit
      elidedSiteIds := []
      elidedCastPaths := []
    }

  let (depAdts, depDefs) := depUnits.foldl (fun (a, d) u => appendModuleAdtsAndDefs u a d) ([], [])
  let canonLeaf := canonicalizeModuleForVc castPaths leafUnit
  let (allAdtsList, canonAllDefsList) := appendModuleAdtsAndDefs canonLeaf depAdts depDefs
  let allAdtsArr := allAdtsList.toArray
  let canonDefsArr := canonAllDefsList.toArray
  let mut sfMemo : Array (Option Bool) := (List.replicate canonDefsArr.size none).toArray

  let mut collectedRev : List (GeneratedVcItem × AstPath) := []
  for (dIdx, decl) in enumList leafUnit.decls do
    match decl with
    | TopDecl.funGroup fds =>
      let sub0 := stepHints dIdx (stepHints 0 hints)
      let cp0 := stepAstPaths dIdx (stepAstPaths 0 castPaths)
      if hasAnyCastHint sub0 then
        for (fIdx, fd) in enumList fds do
          let fHints := stepHints fIdx sub0
          let fCps := stepAstPaths fIdx cp0
          if hasAnyCastHint fHints then
            let (res, mNext) := collectVcsInExpr allAdtsList allAdtsArr canonDefsArr
              fHints fCps 0 [] [] fd.body collectedRev [0, dIdx, fIdx] sfMemo
            collectedRev := res
            sfMemo := mNext
    | TopDecl.valDecl _ init =>
      let vHints := stepHints dIdx (stepHints 1 hints)
      let vCps := stepAstPaths dIdx (stepAstPaths 1 castPaths)
      if hasAnyCastHint vHints then
        let (res, mNext) := collectVcsInExpr allAdtsList allAdtsArr canonDefsArr
          vHints vCps 0 [] [] init collectedRev [1, dIdx] sfMemo
        collectedRev := res
        sfMemo := mNext

  match leafUnit.main with
  | some (mainExpr, _) =>
    let mHints := stepHints 2 hints
    let mCps := stepAstPaths 2 castPaths
    if hasAnyCastHint mHints then
      let (res, mNext) := collectVcsInExpr allAdtsList allAdtsArr canonDefsArr
        mHints mCps 0 [] [] mainExpr collectedRev [2] sfMemo
      collectedRev := res
      sfMemo := mNext
  | none => pure ()

  let collected := collectedRev.reverse
  let vcs := collected.map Prod.fst

  let mut elidedSiteIdsRev : List Nat := []
  let mut approvedPathsRev : List AstPath := []
  for (vc, path) in collected do
    if vc.isPredicateStoreFree && verifiedHashes.contains vc.vcHash then
      elidedSiteIdsRev := vc.siteId :: elidedSiteIdsRev
      approvedPathsRev := path :: approvedPathsRev

  let elidedSiteIds := elidedSiteIdsRev.reverse
  let approvedPaths := approvedPathsRev.reverse

  if approvedPaths.isEmpty then
    return {
      vcs
      elidedUnit := leafUnit
      elidedSiteIds := []
      elidedCastPaths := []
    }

  let postElideLeaf := elideApprovedCastsInModule approvedPaths leafUnit
  return {
    vcs
    elidedUnit := postElideLeaf
    elidedSiteIds
    elidedCastPaths := approvedPaths
  }

private def mapOptList {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← mapOptList f xs
    pure (y :: ys)

def decodeAstPath : SExp → Option AstPath
  | .list items => mapOptList (fun | .atom s => parseNatDec? s | _ => none) items
  | _ => none

def decodeOptPString : SExp → Option (Option PString)
  | .atom "none" => some none
  | .list [.atom "some", .str s] => some (some s)
  | _ => none

def decodeValPredArg : SExp → Option ValPredArg
  | .list [.atom "va-local", .atom iS] => do
    let i ← parseNatDec? iS
    pure (.localBvar i)
  | .list [.atom "va-global", .atom dS] => do
    let d ← parseNatDec? dS
    pure (.globalDef d)
  | .atom "va-unres" => some .unresolvable
  | _ => none

partial def decodeValPredSpec : SExp → Option ValPredSpec
  | .atom "vp-any" => some .anyVal
  | .atom "vp-num" => some .num
  | .atom "vp-str" => some .str
  | .atom "vp-bool" => some .bool
  | .atom "vp-nothing" => some .nothing
  | .list [.atom "vp-list", .atom aS, tS, epS] => do
    let adtId ← parseNatDec? aS
    let elemTy ← decodeTy tS
    let ep ← decodeValPredSpec epS
    pure (.list adtId elemTy ep)
  | .list [.atom "vp-adt", .atom aS, tS, .list apSs] => do
    let adtId ← parseNatDec? aS
    let erasedTy ← decodeTy tS
    let aps ← mapOptList decodeValPredSpec apSs
    pure (.adtOther adtId erasedTy aps)
  | .list [.atom "vp-rec", .list fSs] => do
    let fs ← mapOptList (fun
      | .list [.str k, pS] => do
        let p ← decodeValPredSpec pS
        pure (k, p)
      | _ => none) fSs
    pure (.record fs)
  | .list [.atom "vp-rec-seed", .list pSs] => do
    let ps ← mapOptList decodeValPredSpec pSs
    pure (.recordSeedOnly ps)
  | .list [.atom "vp-refine", baseS, predIdxS, .list tySs, .list vaSs] => do
    let base ← decodeValPredSpec baseS
    let predIdx? ← match predIdxS with
      | .atom "none" => some none
      | .list [.atom "some", .atom iS] => do
        let i ← parseNatDec? iS
        pure (some i)
      | _ => none
    let tys ← mapOptList decodeTy tySs
    let vas ← mapOptList decodeValPredArg vaSs
    pure (.refine base predIdx? tys vas)
  | _ => none

private def decodeParamHintTriple : SExp → Option (Option PString × Bool × ValPredSpec)
  | .list [nmS, iprS, predS] => do
    let nm ← decodeOptPString nmS
    let ipr ← decodeBoolAtom iprS
    let pred ← decodeValPredSpec predS
    pure (nm, ipr, pred)
  | _ => none

def decodePathHint : SExp → Option PathHint
  | .list [.atom "cast", pathS, .atom sidS, predS] => do
    let p ← decodeAstPath pathS
    let sid ← parseNatDec? sidS
    let pred ← decodeValPredSpec predS
    pure (.castSite p sid pred)
  | .list [.atom "let-bind", pathS, nmS, iprS, predS] => do
    let p ← decodeAstPath pathS
    let nm ← decodeOptPString nmS
    let ipr ← decodeBoolAtom iprS
    let pred ← decodeValPredSpec predS
    pure (.letBinder p nm ipr pred)
  | .list [.atom "lam-bind", pathS, .list pSs] => do
    let p ← decodeAstPath pathS
    let ps ← mapOptList decodeParamHintTriple pSs
    pure (.lamBinders p ps)
  | .list [.atom "cases-bind", pathS, .list brSs] => do
    let p ← decodeAstPath pathS
    let brs ← mapOptList (fun
      | .list [.atom viS, .list fSs] => do
        let vi ← parseNatDec? viS
        let fs ← mapOptList (fun
          | .list [nmS, predS] => do
            let nm ← decodeOptPString nmS
            let pred ← decodeValPredSpec predS
            pure (nm, pred)
          | _ => none) fSs
        pure (vi, fs)
      | _ => none) brSs
    pure (.casesBinders p brs)
  | .list [.atom "letrec-bind", pathS, .list fnSs, .list pssSs] => do
    let p ← decodeAstPath pathS
    let fns ← mapOptList decodeOptPString fnSs
    let pss ← mapOptList (fun
      | .list pSs => mapOptList decodeParamHintTriple pSs
      | _ => none) pssSs
    pure (.letrecBinders p fns pss)
  | _ => none

def decodePathHints : SExp → Option (List PathHint)
  | .list items => mapOptList decodePathHint items
  | _ => none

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
