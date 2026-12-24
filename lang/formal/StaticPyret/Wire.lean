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
          else if esc == 13 then scanString bs fuel (acc.push 13) (i + 2)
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
                    else
                      scanString bs fuel (pushUtf8CodePoint acc ((0x100000 : UInt32) + u16)) (i + 6)
                  | _, _, _, _ => none
                else if 0xD800 ≤ u16 && u16 ≤ 0xDFFF then
                  scanString bs fuel (pushUtf8CodePoint acc ((0x100000 : UInt32) + u16)) (i + 6)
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
      if 0x10D800 ≤ cp && cp ≤ 0x10DFFF then
        out := pushHex4 out (cp - 0x100000)
      else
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

private def mapOptLoop {α β : Type} (f : α → Option β) : List α → List β → Option (List β)
  | [], acc => some acc.reverse
  | x :: xs, acc =>
    match f x with
    | some y => mapOptLoop f xs (y :: acc)
    | none => none

private def mapOpt {α β : Type} (f : α → Option β) (xs : List α) : Option (List β) :=
  mapOptLoop f xs []

def decodeVariance : SExp → Option Variance
  | .atom "cov" => some .cov
  | .atom "contra" => some .contra
  | .atom "inv" => some .inv
  | .atom "bivar" => some .bivar
  | _ => none

def decodeColKey : SExp → Option ColKey
  | .list [.atom "klit", .str s] => some (.lit s)
  | .list [.atom "kvar", .atom i] => do
    let idx ← parseNatDec? i
    pure (.kvar idx)
  | _ => none

def decodeBoolAtom : SExp → Option Bool
  | .atom "true" => some true
  | .atom "false" => some false
  | _ => none

mutual
partial def decodeRowTail : SExp → Option RowTail
  | .atom "rclosed" => some .closed
  | .list [.atom "rslush", t] => do
    let ty ← decodeTy t
    pure (.slush ty)
  | .list [.atom "rvar", .atom i] => do
    let idx ← parseNatDec? i
    pure (.rvar idx)
  | _ => none

partial def decodeSchema : SExp → Option Schema
  | .list [.atom "schema", .list es, tlS, ordS] => do
    let entries ← mapOpt (fun
      | .list [kS, tS] => do
        let k ← decodeColKey kS
        let t ← decodeTy tS
        pure (k, t)
      | _ => none) es
    let tl ← decodeRowTail tlS
    let ord ← decodeBoolAtom ordS
    pure (.mk entries tl ord)
  | _ => none

partial def decodeTy : SExp → Option Ty
  | .atom "num" => some .num
  | .atom "str" => some .str
  | .list [.atom "sing-str", kS] => do
    let k ← decodeColKey kS
    pure (.singStr k)
  | .atom "bool" => some .bool
  | .atom "nothing" => some .nothing
  | .atom "top" => some .top
  | .atom "bot" => some .bot
  | .list [.atom "tvar", .atom i] => do
    let idx ← parseNatDec? i
    pure (.tvar idx)
  | .list [.atom "arrow", .list ps, r] => do
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (.arrow dom cod)
  | .list [.atom "meth", s, fn] => do
    let st ← decodeTy s
    let fnt ← decodeTy fn
    pure (.meth st fnt)
  | .list [.atom "meth", s, .list ps, r] => do
    let st ← decodeTy s
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (.meth st (.arrow dom cod))
  | .list [.atom "forall", b] => do
    let body ← decodeTy b
    pure (.forall_ body)
  | .list [.atom "forall-key", .list avS, b] => do
    let avoid ← mapOpt decodeColKey avS
    let body ← decodeTy b
    pure (.forallKey avoid body)
  | .list [.atom "forall-row", .list avS, b] => do
    let avoid ← mapOpt decodeColKey avS
    let body ← decodeTy b
    pure (.forallRow avoid body)
  | .list [.atom "mu", b] => do
    let body ← decodeTy b
    pure (.mu body)
  | .list [.atom "tuple", .list ts] => do
    let elems ← mapOpt decodeTy ts
    pure (.tuple elems)
  | .list [.atom "record", .list fs] => do
    let fields ← mapOpt (fun
      | .list [.str k, t] => do
        let ty ← decodeTy t
        pure (k, ty)
      | _ => none) fs
    pure (.record fields)
  | .list [.atom "open-rec", sS] => do
    let s ← decodeSchema sS
    pure (.openRec s)
  | .list [.atom "table", sS] => do
    let s ← decodeSchema sS
    pure (.table s)
  | .list [.atom "row", sS] => do
    let s ← decodeSchema sS
    pure (.row s)
  | .list [.atom "ref", tS] => do
    let t ← decodeTy tS
    pure (.ref t)
  | .list [.atom "raw-array", tS] => do
    let t ← decodeTy tS
    pure (.rawArray t)
  | .list [.atom "data", .atom idS, .list as_] => do
    let id ← parseNatDec? idS
    let args ← mapOpt (fun
      | .list [v, t] => do
        let vr ← decodeVariance v
        let ty ← decodeTy t
        pure (vr, ty)
      | _ => none) as_
    pure (.data id args)
  | .list [.atom "union", t1, t2] => do
    let a ← decodeTy t1
    let b ← decodeTy t2
    pure (.union a b)
  | _ => none
end

def decodePolyBinder : SExp → Option PolyBinder
  | .atom "pb-ty" => some .ty
  | .list [.atom "pb-key", .list avS] => do
    let av ← mapOpt decodeColKey avS
    pure (.key av)
  | .list [.atom "pb-row", .list avS] => do
    let av ← mapOpt decodeColKey avS
    pure (.row av)
  | _ => none

def decodePolyArg : SExp → Option PolyArg
  | .list [.atom "pa-ty", tS] => do
    let t ← decodeTy tS
    pure (.ty t)
  | .list [.atom "pa-key", kS] => do
    let k ← decodeColKey kS
    pure (.key k)
  | .list [.atom "pa-row", sS] => do
    let s ← decodeSchema sS
    pure (.row s)
  | tS => do
    let t ← decodeTy tS
    pure (.ty t)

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

private def decodeGroundTag : SExp → Option GroundTag
  | .atom "num" => some .num
  | .atom "str" => some .str
  | .atom "bool" => some .bool
  | .atom "nothing" => some .nothing
  | .list [.atom "adt0", .atom aS] => do
    let adtId ← parseNatDec? aS
    pure (.adt0 adtId)
  | _ => none

private def decodeSigEntry : SExp → Option RecSig
  | .list [.atom arS, .list ps, r] => do
    let ar ← parseNatDec? arS
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (List.replicate ar .ty, dom, cod)
  | .list [.list pbsS, .list ps, r] => do
    let pbs ← mapOpt decodePolyBinder pbsS
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure (pbs, dom, cod)
  | .list [.list ps, r] => do
    let dom ← mapOpt decodeTy ps
    let cod ← decodeTy r
    pure ([], dom, cod)
  | _ => none

private def decodeOptAlloc : SExp → Option (Option Nat)
  | .atom "none" => some none
  | .list [.atom "some", .atom i] => do
    let n ← parseNatDec? i
    pure (some n)
  | _ => none

private def decodeStrList : List SExp → Option (List String) :=
  mapOpt (fun | .str s => some s | _ => none)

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
  | .list [.atom "rec-lam", .list sigs, .list bs, .atom idxS, .list targs] => do
    let sig ← mapOpt decodeSigEntry sigs
    let bodies ← mapOpt decodeExpr bs
    let idx ← parseNatDec? idxS
    let pas ← mapOpt decodePolyArg targs
    pure (.recLam sig bodies idx pas)
  | .list [.atom "rec-lam", .list sigs, .list bs, .atom idxS] => do
    let sig ← mapOpt decodeSigEntry sigs
    let bodies ← mapOpt decodeExpr bs
    let idx ← parseNatDec? idxS
    pure (.recLam sig bodies idx [])
  | .list [.atom "letrec", .list sigs, .list bs, body] => do
    let sig ← mapOpt decodeSigEntry sigs
    let bodies ← mapOpt decodeExpr bs
    let b ← decodeExpr body
    pure (.letrec sig bodies b)
  | .list [.atom "meth-val", s, body] => do
    let st ← decodeTy s
    let b ← decodeExpr body
    pure (.methVal st b)
  | .list [.atom "meth-val", s, .list ps, body] => do
    let st ← decodeTy s
    let dom ← mapOpt decodeTy ps
    let b ← decodeExpr body
    pure (.methVal st (.lam dom b))
  | .list [.atom "ty-lam", body] => do
    let b ← decodeExpr body
    pure (.tyLam b)
  | .list [.atom "ty-app", e, t] => do
    let ev ← decodeExpr e
    let ty ← decodeTy t
    pure (.tyApp ev ty)
  | .list [.atom "key-lam", .list avS, body] => do
    let av ← mapOpt decodeColKey avS
    let b ← decodeExpr body
    pure (.keyLam av b)
  | .list [.atom "key-app", e, kS] => do
    let ev ← decodeExpr e
    let k ← decodeColKey kS
    pure (.keyApp ev k)
  | .list [.atom "row-lam", .list avS, body] => do
    let av ← mapOpt decodeColKey avS
    let b ← decodeExpr body
    pure (.rowLam av b)
  | .list [.atom "row-app", e, sS] => do
    let ev ← decodeExpr e
    let s ← decodeSchema sS
    pure (.rowApp ev s)
  | .list [.atom "fold", t, e] => do
    let ty ← decodeTy t
    let ev ← decodeExpr e
    pure (.fold ty ev)
  | .list [.atom "unfold", e] => do
    let ev ← decodeExpr e
    pure (.unfold ev)
  | .list [.atom "tuple", al, .list es] => do
    let alloc ← decodeOptAlloc al
    let elems ← mapOpt decodeExpr es
    pure (.tuple alloc elems)
  | .list [.atom "tuple-get", e, .atom i] => do
    let ev ← decodeExpr e
    let idx ← parseNatDec? i
    pure (.tupleGet ev idx)
  | .list [.atom "record", al, .list fs] => do
    let alloc ← decodeOptAlloc al
    let fields ← mapOpt (fun
      | .list [.str k, v] => do
        let ev ← decodeExpr v
        pure (k, ev)
      | _ => none) fs
    pure (.record alloc fields)
  | .list [.atom "rec-extend", baseS, .list fs] => do
    let base ← decodeExpr baseS
    let updates ← mapOpt (fun
      | .list [.str k, v] => do
        let ev ← decodeExpr v
        pure (k, ev)
      | _ => none) fs
    pure (.recExtend base updates)
  | .list [.atom "inst-fields", eS, .list isS] => do
    let ev ← decodeExpr eS
    let insts ← mapOpt (fun
      | .list [.str k, .list paS, .list psS] => do
        let pas ← mapOpt decodePolyArg paS
        let ps ← mapOpt decodeTy psS
        pure (k, pas, ps)
      | _ => none) isS
    pure (.instFields ev insts)
  | .list [.atom "get-field", e, .str k] => do
    let ev ← decodeExpr e
    pure (.getField ev k)
  | .list [.atom "get-field-direct", e, .str k] => do
    let ev ← decodeExpr e
    pure (.getFieldDirect ev k)
  | .list [.atom "row-lit", al, .list fs] => do
    let alloc ← decodeOptAlloc al
    let fields ← mapOpt (fun
      | .list [.str k, v] => do
        let ev ← decodeExpr v
        pure (k, ev)
      | _ => none) fs
    pure (.rowLit alloc fields)
  | .list [.atom "row-lit1", cS, vS] => do
    let c ← decodeExpr cS
    let v ← decodeExpr vS
    pure (.rowLit1 c v)
  | .list [.atom "row-get", rS, cS] => do
    let r ← decodeExpr rS
    let c ← decodeExpr cS
    pure (.rowGet r c)
  | .list [.atom "row-has", rS, cS] => do
    let r ← decodeExpr rS
    let c ← decodeExpr cS
    pure (.rowHas r c)
  | .list [.atom "row-col-count", rS] => do
    let r ← decodeExpr rS
    pure (.rowColCount r)
  | .list [.atom "row-col-name-n", rS, iS] => do
    let r ← decodeExpr rS
    let i ← decodeExpr iS
    pure (.rowColNameN r i)
  | .list [.atom "table-lit", al, .list csS, .list tsS, .list rsS] => do
    let alloc ← decodeOptAlloc al
    let cols ← decodeStrList csS
    let tys ← mapOpt decodeTy tsS
    let rows ← mapOpt (fun
      | .list cellS => mapOpt decodeExpr cellS
      | _ => none) rsS
    pure (.tableLit alloc cols tys rows)
  | .list [.atom "table-empty1", cS, tS] => do
    let c ← decodeExpr cS
    let t ← decodeTy tS
    pure (.tableEmpty1 c t)
  | .list [.atom "table-empty-from-row", rS] => do
    let r ← decodeExpr rS
    pure (.tableEmptyFromRow r)
  | .list [.atom "table-len", tS] => do
    let t ← decodeExpr tS
    pure (.tableLen t)
  | .list [.atom "table-col-count", tS] => do
    let t ← decodeExpr tS
    pure (.tableColCount t)
  | .list [.atom "table-col-name-n", tS, iS] => do
    let t ← decodeExpr tS
    let i ← decodeExpr iS
    pure (.tableColNameN t i)
  | .list [.atom "table-row-n", tS, iS] => do
    let t ← decodeExpr tS
    let i ← decodeExpr iS
    pure (.tableRowN t i)
  | .list [.atom "table-cell", tS, iS, cS] => do
    let t ← decodeExpr tS
    let i ← decodeExpr iS
    let c ← decodeExpr cS
    pure (.tableCell t i c)
  | .list [.atom "table-cell-index", tS, iS, jS] => do
    let t ← decodeExpr tS
    let i ← decodeExpr iS
    let j ← decodeExpr jS
    pure (.tableCellIndex t i j)
  | .list [.atom "table-row", tS, .list asS] => do
    let t ← decodeExpr tS
    let as_ ← mapOpt decodeExpr asS
    pure (.tableRow t as_)
  | .list [.atom "table-empty", tS] => do
    let t ← decodeExpr tS
    pure (.tableEmpty t)
  | .list [.atom "table-add-row", tS, rS] => do
    let t ← decodeExpr tS
    let r ← decodeExpr rS
    pure (.tableAddRow t r)
  | .list [.atom "table-stack", t1S, t2S] => do
    let t1 ← decodeExpr t1S
    let t2 ← decodeExpr t2S
    pure (.tableStack t1 t2)
  | .list [.atom "table-hconcat", t1S, t2S] => do
    let t1 ← decodeExpr t1S
    let t2 ← decodeExpr t2S
    pure (.tableHConcat t1 t2)
  | .list [.atom "table-replace-col", tS, cS, vtS] => do
    let t ← decodeExpr tS
    let c ← decodeExpr cS
    let vt ← decodeExpr vtS
    pure (.tableReplaceCol t c vt)
  | .list [.atom "table-drop", tS, cS] => do
    let t ← decodeExpr tS
    let c ← decodeExpr cS
    pure (.tableDrop t c)
  | .list [.atom "table-rename", tS, oS, nS] => do
    let t ← decodeExpr tS
    let o ← decodeExpr oS
    let n ← decodeExpr nS
    pure (.tableRename t o n)
  | .list [.atom "table-select", tS, .list csS] => do
    let t ← decodeExpr tS
    let cs ← mapOpt decodeExpr csS
    pure (.tableSelect t cs)
  | .list [.atom "ref-val", .atom iS] => do
    let i ← parseNatDec? iS
    pure (.refVal i)
  | .list [.atom "alloc-ref", tS, eS] => do
    let t ← decodeTy tS
    let e ← decodeExpr eS
    pure (.allocRef t e)
  | .list [.atom "alloc-uninit", tS] => do
    let t ← decodeTy tS
    pure (.allocUninit t)
  | .list [.atom "deref", eS] => do
    let e ← decodeExpr eS
    pure (.deref e)
  | .list [.atom "set-ref", rS, vS] => do
    let r ← decodeExpr rS
    let v ← decodeExpr vS
    pure (.setRef r v)
  | .list [.atom "arr-val", .atom iS] => do
    let i ← parseNatDec? iS
    pure (.arrVal i)
  | .list [.atom "raw-array-lit", tS, .list esS] => do
    let t ← decodeTy tS
    let es ← mapOpt decodeExpr esS
    pure (.rawArrayLit t es)
  | .list [.atom "raw-array-of", tS, vS, nS] => do
    let t ← decodeTy tS
    let v ← decodeExpr vS
    let n ← decodeExpr nS
    pure (.rawArrayOf t v n)
  | .list [.atom "raw-array-get", aS, iS] => do
    let a ← decodeExpr aS
    let i ← decodeExpr iS
    pure (.rawArrayGet a i)
  | .list [.atom "raw-array-set", aS, iS, vS] => do
    let a ← decodeExpr aS
    let i ← decodeExpr iS
    let v ← decodeExpr vS
    pure (.rawArraySet a i v)
  | .list [.atom "raw-array-len", aS] => do
    let a ← decodeExpr aS
    pure (.rawArrayLen a)
  | .list [.atom "adt-ctor", .atom aS, .atom vS, .list ts, al, .list es] => do
    let adtId ← parseNatDec? aS
    let varIdx ← parseNatDec? vS
    let tyArgs ← mapOpt decodeTy ts
    let alloc ← decodeOptAlloc al
    let args ← mapOpt decodeExpr es
    pure (.adtCtor adtId varIdx tyArgs alloc args)
  | .list [.atom "cases", .atom aS, .list ts, rtS, scrutS, .list brS, elseS] => do
    let adtId ← parseNatDec? aS
    let tyArgs ← mapOpt decodeTy ts
    let retTy ← decodeTy rtS
    let scrut ← decodeExpr scrutS
    let branches ← mapOpt (fun
      | .list [.atom vS, bS] => do
        let vIdx ← parseNatDec? vS
        let body ← decodeExpr bS
        pure (vIdx, body)
      | _ => none) brS
    let elseBr ← match elseS with
      | .atom "none" => some none
      | .list [.atom "some", eS] => do
        let e ← decodeExpr eS
        pure (some e)
      | _ => none
    pure (.cases_ adtId tyArgs retTy scrut branches elseBr)
  | .list [.atom "is-adt", .atom aS, e] => do
    let adtId ← parseNatDec? aS
    let ev ← decodeExpr e
    pure (.isAdt adtId ev)
  | .list [.atom "is-variant", .atom aS, .atom vS, e] => do
    let adtId ← parseNatDec? aS
    let varIdx ← parseNatDec? vS
    let ev ← decodeExpr e
    pure (.isVariant adtId varIdx ev)
  | .list [.atom "as-tag", tagS, scrutS, elseS] => do
    let tag ← decodeGroundTag tagS
    let s ← decodeExpr scrutS
    let e ← decodeExpr elseS
    pure (.asTag tag s e)
  | .list [.atom "app", fn, .list args] => do
    let f ← decodeExpr fn
    let as_ ← mapOpt decodeExpr args
    pure (.app f as_)
  | .list [.atom "prim", .atom pname, .list args] =>
    match args with
    | [lS, rS] =>
      let rec loopPrim (cur : SExp) (acc : List (Prim × SExp)) : Option Expr :=
        match cur with
        | .list [.atom "prim", .atom pn, .list [cl, cr]] =>
          match Prim.fromWireName? pn with
          | some p => loopPrim cl ((p, cr) :: acc)
          | none => none
        | _ => do
          let mut res ← decodeExpr cur
          for (p, rs) in acc do
            let rv ← decodeExpr rs
            res := .primApp p [res, rv]
          pure res
      do
        let p0 ← Prim.fromWireName? pname
        loopPrim lS [(p0, rS)]
    | _ => do
      let p ← Prim.fromWireName? pname
      let as_ ← mapOpt decodeExpr args
      pure (.primApp p as_)
  | .list [.atom "eq-step", .atom sS, .atom rS, .atom mS, .list argsS] => do
    let sId ← parseNatDec? sS
    let rId ← parseNatDec? rS
    let mId ← parseNatDec? mS
    let as_ ← mapOpt decodeExpr argsS
    pure (.eqStep sId rId mId as_)
  | .list [.atom "let", t, val, body] =>
    let rec loopLet (cur : SExp) (acc : List (Ty × Expr)) : Option Expr :=
      match cur with
      | .list [.atom "let", ct, cval, cbody] => do
        let ty ← decodeTy ct
        let v ← decodeExpr cval
        loopLet cbody ((ty, v) :: acc)
      | _ => do
        let mut res ← decodeExpr cur
        for (ty, v) in acc do
          res := .let_ ty v res
        pure res
    do
      let ty0 ← decodeTy t
      let v0 ← decodeExpr val
      loopLet body [(ty0, v0)]
  | .list [.atom "if", c, t, e] =>
    let rec loopIf (cur : SExp) (acc : List (Expr × Expr)) : Option Expr :=
      match cur with
      | .list [.atom "if", cc, ct, ce] => do
        let cv ← decodeExpr cc
        let tv ← decodeExpr ct
        loopIf ce ((cv, tv) :: acc)
      | _ => do
        let mut res ← decodeExpr cur
        for (cv, tv) in acc do
          res := .if_ cv tv res
        pure res
    do
      let cv0 ← decodeExpr c
      let tv0 ← decodeExpr t
      loopIf e [(cv0, tv0)]
  | .list [.atom "seq", e1, e2] =>
    let rec loopSeq (cur : SExp) (acc : List Expr) : Option Expr :=
      match cur with
      | .list [.atom "seq", c1, c2] => do
        let a ← decodeExpr c1
        loopSeq c2 (a :: acc)
      | _ => do
        let mut res ← decodeExpr cur
        for a in acc do
          res := .seq a res
        pure res
    do
      let a0 ← decodeExpr e1
      loopSeq e2 [a0]
  | .list [.atom "sub", e, t] => do
    let ev ← decodeExpr e
    let ty ← decodeTy t
    pure (.sub ev ty)
  | .list [.atom "try-catch", bodyS, hdlS] => do
    let b ← decodeExpr bodyS
    let h ← decodeExpr hdlS
    pure (.tryCatch b h)
  | .list [.atom "raise", e] => do
    let ev ← decodeExpr e
    pure (.raise ev)
  | _ => none

def decodeVariantDecl : SExp → Option VariantDecl
  | .list [.str nm, .atom singS, .list fs] => do
    let isSing ← match singS with
      | "true" => some true
      | "false" => some false
      | _ => none
    let fields ← mapOpt (fun
      | .list [.str fnm, ft] => do
        let ty ← decodeTy ft
        pure (fnm, ty)
      | _ => none) fs
    pure { name := nm, isSingleton := isSing, fields }
  | _ => none

def decodeAdtDecl : SExp → Option AdtDecl
  | .list [.atom "adt", .str nm, .list vs, .list vars] => do
    let variances ← mapOpt decodeVariance vs
    let variants ← mapOpt decodeVariantDecl vars
    pure { name := nm, variances, variants, equalsHook := none }
  | .list [.atom "adt", .str nm, .list vs, .list vars, .list [.atom "eq-hook", .atom dS, .atom rS, .atom mS]] => do
    let variances ← mapOpt decodeVariance vs
    let variants ← mapOpt decodeVariantDecl vars
    let d ← parseNatDec? dS
    let r ← parseNatDec? rS
    let m ← parseNatDec? mS
    pure { name := nm, variances, variants, equalsHook := some { defIdx := d, eqResAdtId := r, eqModeAdtId := m } }
  | _ => none

def decodeDefEntry : SExp → Option DefEntry
  | .list [.atom "def", t, b] => do
    let ty ← decodeTy t
    let body ← decodeExpr b
    pure { ty, body }
  | _ => none

def decodeProgram : SExp → Option Program
  | .list [.atom "program", .list as_, .list ds, mainE, mainT] => do
    let adts ← mapOpt decodeAdtDecl as_
    let defs ← mapOpt decodeDefEntry ds
    let main ← decodeExpr mainE
    let mainTy ← decodeTy mainT
    pure { adts, defs, main, mainTy }
  | .list [.atom "program", .list ds, mainE, mainT] => do
    let defs ← mapOpt decodeDefEntry ds
    let main ← decodeExpr mainE
    let mainTy ← decodeTy mainT
    pure { adts := [], defs, main, mainTy }
  | _ => none

def decodeTopDecl : SExp → Option TopDecl
  | .list [.atom "fun-group", .list ds] => do
    let defs ← mapOpt decodeDefEntry ds
    pure (.funGroup defs)
  | .list [.atom "val-decl", tS, eS] => do
    let ty ← decodeTy tS
    let init ← decodeExpr eS
    pure (.valDecl ty init)
  | _ => none

def decodeModuleUnit : SExp → Option ModuleUnit
  | .list [.atom "module", .str nm, .atom bAdtsS, .atom bDefsS, .list as_, .list declsS] => do
    let baseAdts ← parseNatDec? bAdtsS
    let baseDefs ← parseNatDec? bDefsS
    let adts ← mapOpt decodeAdtDecl as_
    let decls ← mapOpt decodeTopDecl declsS
    pure { name := nm, baseAdts, baseDefs, adts, decls, main := none }
  | .list [.atom "module", .str nm, .atom bAdtsS, .atom bDefsS, .list as_, .list declsS, mainES, mainTS] => do
    let baseAdts ← parseNatDec? bAdtsS
    let baseDefs ← parseNatDec? bDefsS
    let adts ← mapOpt decodeAdtDecl as_
    let decls ← mapOpt decodeTopDecl declsS
    let mainE ← decodeExpr mainES
    let mainTy ← decodeTy mainTS
    pure { name := nm, baseAdts, baseDefs, adts, decls, main := some (mainE, mainTy) }
  | _ => none

def decodeModuleUnits : List SExp → Option (List ModuleUnit) :=
  mapOpt decodeModuleUnit

def decodeModuleSig : SExp → Option (String × Nat × Nat × List AdtDecl × List Ty)
  | .list [.atom "module-sig", .str nm, .atom bAdtsS, .atom bDefsS, .list as_, .list tysS] => do
    let baseAdts ← parseNatDec? bAdtsS
    let baseDefs ← parseNatDec? bDefsS
    let adts ← mapOpt decodeAdtDecl as_
    let tys ← mapOpt decodeTy tysS
    pure (nm, baseAdts, baseDefs, adts, tys)
  | _ => none

def encodeNumVal : NumVal → String
  | .exact n d => "(exact " ++ toString n ++ " " ++ toString d ++ ")"
  | .rough bits => "(rough " ++ toString bits.toNat ++ ")"

private def insertSortedField (pair : String × String) : List (String × String) → List (String × String)
  | [] => [pair]
  | (k, v) :: rest =>
    if pair.1 ≤ k then pair :: (k, v) :: rest
    else (k, v) :: insertSortedField pair rest

private def sortEncodedFields : List (String × String) → List (String × String)
  | [] => []
  | p :: ps => insertSortedField p (sortEncodedFields ps)

partial def encodeValueSummaryWithStore (σ : Store) (seen : List Nat) : Expr → String
  | .lit (.num nv) => "(vnum " ++ encodeNumVal nv ++ ")"
  | .lit (.str s) => "(vstr " ++ escapeWireString s ++ ")"
  | .lit (.bool true) => "(vbool true)"
  | .lit (.bool false) => "(vbool false)"
  | .lit .nothing => "(vnothing)"
  | .lam _ _ => "(vfun)"
  | .recLam _ _ _ _ => "(vfun)"
  | .methVal _ _ => "(vmeth)"
  | .refVal _ => "(vref)"
  | .arrVal loc =>
    if seen.contains loc then "(vcycle)"
    else
      match σ[loc]? with
      | some (.arrCell _ es) =>
        let seen' := loc :: seen
        "(varr (" ++ String.intercalate " " (es.map (encodeValueSummaryWithStore σ seen')) ++ "))"
      | _ => "(vother)"
  | .tyLam body => encodeValueSummaryWithStore σ seen body
  | .keyLam _ body => encodeValueSummaryWithStore σ seen body
  | .rowLam _ body => encodeValueSummaryWithStore σ seen body
  | .fold _ e => encodeValueSummaryWithStore σ seen e
  | .tuple _ es =>
    "(vtuple (" ++ String.intercalate " " (es.map (encodeValueSummaryWithStore σ seen)) ++ "))"
  | .record _ fs =>
    let pairs := sortEncodedFields (fs.map (fun (k, v) => (k, "(" ++ escapeWireString k ++ " " ++ encodeValueSummaryWithStore σ seen v ++ ")")))
    "(vrec (" ++ String.intercalate " " (pairs.map Prod.snd) ++ "))"
  | .rowLit _ fs =>
    let enc := fs.map (fun (k, v) => "(" ++ escapeWireString k ++ " " ++ encodeValueSummaryWithStore σ seen v ++ ")")
    "(vrow (" ++ String.intercalate " " enc ++ "))"
  | .tableLit _ cols _ rows =>
    let encCols := cols.map escapeWireString
    let encRows := rows.map (fun r => "(" ++ String.intercalate " " (r.map (encodeValueSummaryWithStore σ seen)) ++ ")")
    "(vtbl (" ++ String.intercalate " " encCols ++ ") (" ++ String.intercalate " " encRows ++ "))"
  | .adtCtor adtId varIdx _ _ es =>
    "(vadt " ++ toString adtId ++ " " ++ toString varIdx ++ " (" ++ String.intercalate " " (es.map (encodeValueSummaryWithStore σ seen)) ++ "))"
  | _ => "(vother)"

def encodeValueSummary (e : Expr) : String :=
  encodeValueSummaryWithStore [] [] e

end StaticPyret
