import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax

namespace StaticPyret

inductive SExp where
  | atom : String → SExp
  | str  : String → SExp
  | list : List SExp → SExp
  deriving Repr, BEq, Inhabited

private def isWs (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

private def isDelim (b : UInt8) : Bool :=
  isWs b || b == 40 || b == 41 || b == 34

private def hexVal? (b : UInt8) : Option UInt32 :=
  if 48 ≤ b && b ≤ 57 then some (b.toUInt32 - 48)
  else if 65 ≤ b && b ≤ 70 then some (b.toUInt32 - 55)
  else if 97 ≤ b && b ≤ 102 then some (b.toUInt32 - 87)
  else none

private def pushUtf8CodePoint (acc : ByteArray) (cp : UInt32) : ByteArray :=
  if cp ≤ 0x7F then
    acc.push cp.toUInt8
  else if cp ≤ 0x7FF then
    let b1 := ((0xC0 : UInt32) ||| (cp >>> 6)).toUInt8
    let b2 := ((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8
    (acc.push b1).push b2
  else if cp ≤ 0xFFFF then
    let b1 := ((0xE0 : UInt32) ||| (cp >>> 12)).toUInt8
    let b2 := ((0x80 : UInt32) ||| ((cp >>> 6) &&& 0x3F)).toUInt8
    let b3 := ((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8
    ((acc.push b1).push b2).push b3
  else
    let b1 := ((0xF0 : UInt32) ||| (cp >>> 18)).toUInt8
    let b2 := ((0x80 : UInt32) ||| ((cp >>> 12) &&& 0x3F)).toUInt8
    let b3 := ((0x80 : UInt32) ||| ((cp >>> 6) &&& 0x3F)).toUInt8
    let b4 := ((0x80 : UInt32) ||| (cp &&& 0x3F)).toUInt8
    (((acc.push b1).push b2).push b3).push b4

private def scanString (bs : ByteArray) : Nat → ByteArray → Nat → Option (String × Nat)
  | 0, _, _ => none
  | fuel + 1, acc, i =>
    if h : i < bs.size then
      let b := bs[i]
      if b == 34 then
        match String.fromUTF8? acc with
        | some s => some (s, i + 1)
        | none => none
      else if b == 92 then
        if h2 : i + 1 < bs.size then
          let esc := bs[i + 1]
          if esc == 34 then scanString bs fuel (acc.push 34) (i + 2)
          else if esc == 92 then scanString bs fuel (acc.push 92) (i + 2)
          else if esc == 110 then scanString bs fuel (acc.push 10) (i + 2)
          else if esc == 114 then scanString bs fuel (acc.push 13) (i + 2)
          else if esc == 116 then scanString bs fuel (acc.push 9) (i + 2)
          else if esc == 117 then
            if h6 : i + 5 < bs.size then
              match hexVal? bs[i + 2], hexVal? bs[i + 3], hexVal? bs[i + 4], hexVal? bs[i + 5] with
              | some d0, some d1, some d2, some d3 =>
                let u16 := (d0 <<< 12) ||| (d1 <<< 8) ||| (d2 <<< 4) ||| d3
                if 0xD800 ≤ u16 && u16 ≤ 0xDBFF && i + 11 < bs.size && bs[i + 6]! == 92 && bs[i + 7]! == 117 then
                  match hexVal? bs[i + 8]!, hexVal? bs[i + 9]!, hexVal? bs[i + 10]!, hexVal? bs[i + 11]! with
                  | some l0, some l1, some l2, some l3 =>
                    let lo := (l0 <<< 12) ||| (l1 <<< 8) ||| (l2 <<< 4) ||| l3
                    if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                      let cp := (0x10000 : UInt32) + (((u16 - 0xD800) <<< 10) ||| (lo - 0xDC00))
                      scanString bs fuel (pushUtf8CodePoint acc cp) (i + 12)
                    else none
                  | _, _, _, _ => none
                else if 0xD800 ≤ u16 && u16 ≤ 0xDFFF then
                  none
                else
                  scanString bs fuel (pushUtf8CodePoint acc u16) (i + 6)
              | _, _, _, _ => none
            else none
          else none
        else none
      else
        scanString bs fuel (acc.push b) (i + 1)
    else none

private def scanAtomEnd (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if h : i < bs.size then
      if isDelim bs[i] then i else scanAtomEnd bs fuel (i + 1)
    else i

private def skipWs (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if h : i < bs.size then
      if isWs bs[i] then skipWs bs fuel (i + 1) else i
    else i

private def parseSExpLoop (bs : ByteArray) : Nat → Nat → List (List SExp) → List SExp → Option (List SExp)
  | 0, _, _, _ => none
  | fuel + 1, i, stack, cur =>
    let j := skipWs bs (bs.size + 1) i
    if h : j < bs.size then
      let b := bs[j]
      if b == 40 then
        parseSExpLoop bs fuel (j + 1) (cur :: stack) []
      else if b == 41 then
        match stack with
        | [] => none
        | parent :: rest =>
          let node := SExp.list cur.reverse
          parseSExpLoop bs fuel (j + 1) rest (node :: parent)
      else if b == 34 then
        match scanString bs (bs.size + 1) ByteArray.empty (j + 1) with
        | some (s, nextIdx) =>
          parseSExpLoop bs fuel nextIdx stack (SExp.str s :: cur)
        | none => none
      else
        let k := scanAtomEnd bs (bs.size + 1) j
        if k > j then
          let slice := bs.extract j k
          match String.fromUTF8? slice with
          | some sym => parseSExpLoop bs fuel k stack (SExp.atom sym :: cur)
          | none => none
        else none
    else
      match stack with
      | [] => some cur.reverse
      | _ => none

def parseSExp (input : String) : Option SExp :=
  let bs := input.toUTF8
  match parseSExpLoop bs (bs.size + 2) 0 [] [] with
  | some [single] => some single
  | _ => none

private def hexDigitByte (n : UInt32) : UInt8 :=
  let d := n &&& 0xF
  if d < 10 then (48 + d).toUInt8 else (55 + d).toUInt8

private def pushHex4 (acc : ByteArray) (u : UInt32) : ByteArray :=
  let a1 := (acc.push 92).push 117
  let a2 := a1.push (hexDigitByte (u >>> 12))
  let a3 := a2.push (hexDigitByte (u >>> 8))
  let a4 := a3.push (hexDigitByte (u >>> 4))
  a4.push (hexDigitByte u)

def escapeWireString (s : String) : String := Id.run do
  let bs := s.toUTF8
  let mut out := ByteArray.empty.push 34
  let mut i : Nat := 0
  while i < bs.size do
    let b0 := bs[i]!
    if b0 == 34 then
      out := (out.push 92).push 34
      i := i + 1
    else if b0 == 92 then
      out := (out.push 92).push 92
      i := i + 1
    else if b0 == 10 then
      out := (out.push 92).push 110
      i := i + 1
    else if b0 == 13 then
      out := (out.push 92).push 114
      i := i + 1
    else if b0 == 9 then
      out := (out.push 92).push 116
      i := i + 1
    else if 32 ≤ b0 && b0 ≤ 126 then
      out := out.push b0
      i := i + 1
    else if b0 < 0x80 then
      out := pushHex4 out b0.toUInt32
      i := i + 1
    else if b0 < 0xE0 && i + 1 < bs.size then
      let cp := ((b0.toUInt32 &&& 0x1F) <<< 6) ||| (bs[i + 1]!.toUInt32 &&& 0x3F)
      out := pushHex4 out cp
      i := i + 2
    else if b0 < 0xF0 && i + 2 < bs.size then
      let cp := ((b0.toUInt32 &&& 0x0F) <<< 12) ||| ((bs[i + 1]!.toUInt32 &&& 0x3F) <<< 6) ||| (bs[i + 2]!.toUInt32 &&& 0x3F)
      out := pushHex4 out cp
      i := i + 3
    else if i + 3 < bs.size then
      let cp := ((b0.toUInt32 &&& 0x07) <<< 18) ||| ((bs[i + 1]!.toUInt32 &&& 0x3F) <<< 12) ||| ((bs[i + 2]!.toUInt32 &&& 0x3F) <<< 6) ||| (bs[i + 3]!.toUInt32 &&& 0x3F)
      let adj := cp - 0x10000
      let hi := (0xD800 : UInt32) + (adj >>> 10)
      let lo := (0xDC00 : UInt32) + (adj &&& 0x3FF)
      out := pushHex4 (pushHex4 out hi) lo
      i := i + 4
    else
      i := i + 1
  out := out.push 34
  return String.fromUTF8! out

def parseNatDec? (s : String) : Option Nat :=
  let bs := s.toUTF8
  if bs.isEmpty then none
  else Id.run do
    let mut acc : Nat := 0
    for i in [0:bs.size] do
      let b := bs[i]!
      if 48 ≤ b && b ≤ 57 then
        acc := acc * 10 + (b.toNat - 48)
      else
        return none
    return some acc

def parseIntDec? (s : String) : Option Int :=
  let bs := s.toUTF8
  if bs.isEmpty then none
  else if bs[0]! == 45 then
    let rest := String.fromUTF8! (bs.extract 1 bs.size)
    match parseNatDec? rest with
    | some n => some (-(Int.ofNat n))
    | none => none
  else
    match parseNatDec? s with
    | some n => some (Int.ofNat n)
    | none => none

def parseUInt64Dec? (s : String) : Option UInt64 :=
  match parseNatDec? s with
  | some n =>
    if n < 18446744073709551616 then some (UInt64.ofNat n) else none
  | none => none

private def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← mapOpt f xs
    pure (y :: ys)

partial def decodeTy : SExp → Option Ty
  | .atom "num" => some .num
  | .atom "str" => some .str
  | .atom "bool" => some .bool
  | .atom "nothing" => some .nothing
  | .atom "top" => some .top
  | .atom "bot" => some .bot
  | .list [.atom "arrow", .list ps, r] => do
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (.arrow dom cod)
  | .list [.atom "union", t1, t2] => do
    let a ← decodeTy t1
    let b ← decodeTy t2
    pure (.union a b)
  | _ => none

def decodeNumVal : SExp → Option NumVal
  | .list [.atom "exact", .atom ns, .atom ds] => do
    let n ← parseIntDec? ns
    let d ← parseNatDec? ds
    if d == 0 then none else some (mkExact n d)
  | .list [.atom "rough", .atom bs] => do
    let bits ← parseUInt64Dec? bs
    if ((bits >>> 52) &&& 0x7FF) == 0x7FF then none
    else some (.rough bits)
  | _ => none

def decodeLit : SExp → Option Lit
  | .list [.atom "lnum", nv] => do
    let n ← decodeNumVal nv
    pure (.num n)
  | .list [.atom "lstr", .str s] => some (.str s)
  | .list [.atom "lbool", .atom "true"] => some (.bool true)
  | .list [.atom "lbool", .atom "false"] => some (.bool false)
  | .list [.atom "lnothing"] => some .nothing
  | _ => none

private def decodeSigEntry : SExp → Option (List Ty × Ty)
  | .list [.list ps, r] => do
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (dom, cod)
  | _ => none

partial def decodeExpr : SExp → Option Expr
  | .list [.atom "bvar", .atom i] => do
    let n ← parseNatDec? i
    pure (.bvar n)
  | .list [.atom "gvar", .atom i] => do
    let n ← parseNatDec? i
    pure (.gvar n)
  | .list [.atom "lit", l] => do
    let lv ← decodeLit l
    pure (.lit lv)
  | .list [.atom "lam", .list ps, body] => do
    let dom ← mapOpt decodeTy ps
    let b ← decodeExpr body
    pure (.lam dom b)
  | .list [.atom "rec-lam", .list sigs, .list bs, .atom idxS] => do
    let sig ← mapOpt decodeSigEntry sigs
    let bodies ← mapOpt decodeExpr bs
    let idx ← parseNatDec? idxS
    pure (.recLam sig bodies idx)
  | .list [.atom "letrec", .list sigs, .list bs, body] => do
    let sig ← mapOpt decodeSigEntry sigs
    let bodies ← mapOpt decodeExpr bs
    let b ← decodeExpr body
    pure (.letrec sig bodies b)
  | .list [.atom "app", fn, .list args] => do
    let f ← decodeExpr fn
    let as_ ← mapOpt decodeExpr args
    pure (.app f as_)
  | .list [.atom "prim", .atom pname, .list args] => do
    let p ← Prim.fromWireName? pname
    let as_ ← mapOpt decodeExpr args
    pure (.primApp p as_)
  | .list [.atom "let", t, val, body] => do
    let ty ← decodeTy t
    let v ← decodeExpr val
    let b ← decodeExpr body
    pure (.let_ ty v b)
  | .list [.atom "if", c, t, e] => do
    let cv ← decodeExpr c
    let tv ← decodeExpr t
    let ev ← decodeExpr e
    pure (.if_ cv tv ev)
  | .list [.atom "seq", e1, e2] => do
    let a ← decodeExpr e1
    let b ← decodeExpr e2
    pure (.seq a b)
  | .list [.atom "sub", e, t] => do
    let ev ← decodeExpr e
    let ty ← decodeTy t
    pure (.sub ev ty)
  | .list [.atom "raise", e] => do
    let ev ← decodeExpr e
    pure (.raise ev)
  | _ => none

def decodeDefEntry : SExp → Option DefEntry
  | .list [.atom "def", t, b] => do
    let ty ← decodeTy t
    let body ← decodeExpr b
    pure { ty, body }
  | _ => none

def decodeProgram : SExp → Option Program
  | .list [.atom "program", .list ds, mainE, mainT] => do
    let defs ← mapOpt decodeDefEntry ds
    let main ← decodeExpr mainE
    let mainTy ← decodeTy mainT
    pure { defs, main, mainTy }
  | _ => none

def encodeNumVal : NumVal → String
  | .exact n d => "(exact " ++ toString n ++ " " ++ toString d ++ ")"
  | .rough bits => "(rough " ++ toString bits.toNat ++ ")"

def encodeValueSummary : Expr → String
  | .lit (.num nv) => "(vnum " ++ encodeNumVal nv ++ ")"
  | .lit (.str s) => "(vstr " ++ escapeWireString s ++ ")"
  | .lit (.bool true) => "(vbool true)"
  | .lit (.bool false) => "(vbool false)"
  | .lit .nothing => "(vnothing)"
  | .lam _ _ => "(vfun)"
  | .recLam _ _ _ => "(vfun)"
  | _ => "(vother)"

end StaticPyret
