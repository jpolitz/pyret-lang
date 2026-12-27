import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.PrimSig
import StaticPyret.Syntax
import StaticPyret.Wire
import StaticPyret.Subtyping

namespace StaticPyret

private def minFixnum : Int := -9000000000000000
private def maxFixnum : Int := 9000000000000000

private def normRat (n : Int) (d : Nat) : Int × Nat :=
  match mkExact n d with
  | .exact m q => (m, if q == 0 then 1 else q)
  | .rough _ => (0, 1)

def mkRough (f : Float) : Except DynErr NumVal :=
  if f.isNaN || f.isInf then .error .roughnumOverflow else .ok (.rough f.toBits)

private def scalePow2Up (f : Float) : Nat → Float
  | 0 => f
  | k + 1 => scalePow2Up (f * 2.0) k

private def scalePow2Down (f : Float) : Nat → Float
  | 0 => f
  | k + 1 => scalePow2Down (f * 0.5) k

private def roundScaledFloat (q : Nat) (shift : Int) (sticky : Bool) (neg : Bool) : Float :=
  if q == 0 then
    if neg then -0.0 else 0.0
  else
    let bq := Nat.log2 q + 1
    let e2 : Int := (Int.ofNat bq) - 1 - shift
    if e2 > 1023 then
      if neg then -(1.0 / 0.0) else (1.0 / 0.0)
    else if e2 < -1075 then
      if neg then -0.0 else 0.0
    else
      let keep : Nat := Nat.min 53 (1075 + e2).toNat
      let drop : Nat := bq - keep
      let q2 := if drop == 0 then q else q >>> drop
      let q3 :=
        if drop == 0 then q2
        else
          let rem := q - (q2 <<< drop)
          let half := (1 : Nat) <<< (drop - 1)
          if rem > half || (rem == half && (sticky || q2 % 2 == 1)) then q2 + 1 else q2
      if q3 == 0 then
        if neg then -0.0 else 0.0
      else
        let base := Float.ofNat q3
        let s : Int := e2 - (Int.ofNat keep) + 1
        let scaled :=
          if s ≥ 0 then scalePow2Up base s.toNat
          else scalePow2Down base (-s).toNat
        if neg then -scaled else scaled

private def exactToFloatScaled (n : Int) (d : Nat) (scaleShift : Int) : Float :=
  let d' := if d == 0 then 1 else d
  if n == 0 then 0.0
  else
    let neg := n < 0
    let an := n.natAbs
    let bn := Nat.log2 an + 1
    let bd := Nat.log2 d' + 1
    let shift : Int := 55 - ((Int.ofNat bn) - (Int.ofNat bd))
    let (num, den) :=
      if shift ≥ 0 then (an <<< shift.toNat, d')
      else (an, d' <<< (-shift).toNat)
    let q := num / den
    let sticky := (num % den) != 0
    roundScaledFloat q (shift + scaleShift) sticky neg

def exactToFloat (n : Int) (d : Nat) : Float :=
  exactToFloatScaled n d 0

def numValToFloat : NumVal → Float
  | .rough bits => Float.ofBits bits
  | .exact n d => exactToFloat n d

private def repeatChar (c : Char) (n : Nat) : String :=
  String.ofList (List.replicate n c)

private def adjustDecExpUp (r s mp : Nat) (highOk : Bool) : Nat → Int → (Nat × Int)
  | 0, k => (s, k)
  | fuel + 1, k =>
    let cond := if highOk then r + mp ≥ s else r + mp > s
    if cond then adjustDecExpUp r (s * 10) mp highOk fuel (k + 1)
    else (s, k)

private def adjustDecExpDown (r s mp mm : Nat) (highOk : Bool) : Nat → (Nat × Nat × Nat × Int) → (Nat × Nat × Nat × Int)
  | 0, st => st
  | fuel + 1, (r0, mp0, mm0, k) =>
    let r1 := r0 * 10
    let cond := if highOk then r1 + mp0 * 10 < s else r1 + mp0 * 10 ≤ s
    if r1 < s && cond then
      adjustDecExpDown r s mp mm highOk fuel (r1, mp0 * 10, mm0 * 10, k - 1)
    else
      (r0, mp0, mm0, k)

private def burgerDigits : Nat → Nat → Nat → Nat → Nat → Bool → Bool → List Char → List Char
  | 0, _, _, _, _, _, _, acc => acc.reverse
  | fuel + 1, r, s, mp, mm, lowOk, highOk, acc =>
    let r' := r * 10
    let mp' := mp * 10
    let mm' := mm * 10
    let d := r' / s
    let rem := r' % s
    let tc1 := if lowOk then rem ≤ mm' else rem < mm'
    let tc2 := if highOk then rem + mp' ≥ s else rem + mp' > s
    let mkDigit (v : Nat) : Char := Char.ofNat (48 + v)
    if !tc1 && !tc2 then
      burgerDigits fuel rem s mp' mm' lowOk highOk (mkDigit d :: acc)
    else if tc1 && !tc2 then
      (mkDigit d :: acc).reverse
    else if !tc1 && tc2 then
      (mkDigit (d + 1) :: acc).reverse
    else
      let chosen :=
        if rem * 2 < s then d
        else if rem * 2 > s then d + 1
        else if d % 2 == 0 then d else d + 1
      (mkDigit chosen :: acc).reverse

def floatBitsToJsString (bits : UInt64) : String :=
  let mag := bits &&& 0x7FFFFFFFFFFFFFFF
  if mag == 0 then "0"
  else
    let neg := (bits >>> 63) == 1
    let bexp := ((bits >>> 52) &&& 0x7FF).toNat
    let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
    if bexp == 0x7FF then
      if frac != 0 then "NaN" else if neg then "-Infinity" else "Infinity"
    else
      let (f, e, unequalGap) : Nat × Int × Bool :=
        if bexp == 0 then (frac, -1074, false)
        else ((1 <<< 52) + frac, (Int.ofNat bexp) - 1075, frac == 0 && bexp > 1)
      let even := (f % 2) == 0
      let (r0, s0, mp0, mm0) : Nat × Nat × Nat × Nat :=
        if !unequalGap then
          if e ≥ 0 then
            let p := (1 : Nat) <<< e.toNat
            (2 * f * p, 2, p, p)
          else
            (2 * f, (1 : Nat) <<< (1 - e).toNat, 1, 1)
        else
          if e ≥ 0 then
            let p := (1 : Nat) <<< e.toNat
            (4 * f * p, 4, 2 * p, p)
          else
            (4 * f, (1 : Nat) <<< (2 - e).toNat, 2, 1)
      let bitEst : Int := (Int.ofNat (Nat.log2 f)) + e
      let kEst : Int := (bitEst * 30103) / 100000
      let (r1, s1, mp1, mm1) :=
        if kEst ≥ 0 then
          (r0, s0 * (10 ^ kEst.toNat), mp0, mm0)
        else
          let sc := 10 ^ (-kEst).toNat
          (r0 * sc, s0, mp0 * sc, mm0 * sc)
      let (s2, k2) := adjustDecExpUp r1 s1 mp1 even 10 kEst
      let (r3, mp3, mm3, k) := adjustDecExpDown r1 s2 mp1 mm1 even 10 (r1, mp1, mm1, k2)
      let ds := burgerDigits 30 r3 s2 mp3 mm3 even even []
      let digits := if ds.isEmpty then ['0'] else ds
      let n := digits.length
      let body :=
        if (Int.ofNat n) ≤ k && k ≤ 21 then
          String.ofList digits ++ repeatChar '0' (k.toNat - n)
        else if 0 < k && k < (Int.ofNat n) && k ≤ 21 then
          let kNat := k.toNat
          String.ofList (digits.take kNat) ++ "." ++ String.ofList (digits.drop kNat)
        else if -5 ≤ k && k ≤ 0 then
          "0." ++ repeatChar '0' (-k).toNat ++ String.ofList digits
        else
          let first := String.ofList (digits.take 1)
          let rest := if n > 1 then "." ++ String.ofList (digits.drop 1) else ""
          let expVal := k - 1
          let expSign := if expVal ≥ 0 then "+" else "-"
          first ++ rest ++ "e" ++ expSign ++ toString expVal.natAbs
      if neg then "-" ++ body else body

private def allDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all (fun c => '0' ≤ c && c ≤ '9')

private def charsToNat (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

private def parseSignedDigits? (cs : List Char) : Option (Bool × List Char) :=
  match cs with
  | '-' :: rest => if allDigits rest then some (true, rest) else none
  | '+' :: rest => if allDigits rest then some (false, rest) else none
  | _ => if allDigits cs then some (false, cs) else none

private def splitOnce (sep : Char → Bool) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if sep c then some ([], cs)
    else match splitOnce sep cs with
      | some (l, r) => some (c :: l, r)
      | none => none

private def parseDecRational? (cs : List Char) : Option (Int × Nat) :=
  let (neg, rest) :=
    match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let (mantChars, expOpt) :=
    match splitOnce (fun c => c == 'e' || c == 'E') rest with
    | some (m, ePart) => (m, some ePart)
    | none => (rest, none)
  let expValOpt : Option Int :=
    match expOpt with
    | none => some 0
    | some eChars =>
      match parseSignedDigits? eChars with
      | some (eneg, edigs) =>
        let ev := Int.ofNat (charsToNat edigs)
        some (if eneg then -ev else ev)
      | none => none
  match expValOpt with
  | none => none
  | some expVal =>
    let partsOpt : Option (List Char × List Char) :=
      match splitOnce (· == '.') mantChars with
      | none =>
        if allDigits mantChars then some (mantChars, []) else none
      | some (bef, aft) =>
        if splitOnce (· == '.') aft |>.isSome then none
        else if allDigits bef && allDigits aft then some (bef, aft)
        else none
    match partsOpt with
    | none => none
    | some (bef, aft) =>
      let fracLen := aft.length
      let denTen := 10 ^ fracLen
      let mag := charsToNat bef * denTen + charsToNat aft
      let signedNum : Int := if neg then -(Int.ofNat mag) else Int.ofNat mag
      if expVal == 0 then
        some (signedNum, denTen)
      else if expVal > 0 then
        if expVal > 1000000 then
          none
        else
          some (signedNum * Int.ofNat (10 ^ expVal.toNat), denTen)
      else
        let nexp := (-expVal).toNat
        if nexp > 1000000 then
          none
        else
          some (signedNum, denTen * (10 ^ nexp))

private def parsePyretNumStr? (s : String) : Option (Except DynErr NumVal) :=
  let cs := s.toList
  match cs with
  | '~' :: rest =>
    match splitOnce (· == '/') rest with
    | some (numCs, denCs) =>
      match parseSignedDigits? numCs with
      | some (neg, ndigs) =>
        if allDigits denCs then
          let d := charsToNat denCs
          if d == 0 then none
          else
            let n : Int := if neg then -(Int.ofNat (charsToNat ndigs)) else Int.ofNat (charsToNat ndigs)
            some (mkRough (exactToFloat n d))
        else none
      | none => none
    | none =>
      match parseDecRational? rest with
      | some (n, d) => some (mkRough (exactToFloat n d))
      | none => none
  | _ =>
    match parseSignedDigits? cs with
    | some (neg, ndigs) =>
      let n : Int := if neg then -(Int.ofNat (charsToNat ndigs)) else Int.ofNat (charsToNat ndigs)
      some (.ok (mkExact n 1))
    | none =>
      match splitOnce (· == '/') cs with
      | some (numCs, denCs) =>
        match parseSignedDigits? numCs with
        | some (neg, ndigs) =>
          if allDigits denCs then
            let d := charsToNat denCs
            if d == 0 then none
            else
              let n : Int := if neg then -(Int.ofNat (charsToNat ndigs)) else Int.ofNat (charsToNat ndigs)
              some (.ok (mkExact n d))
          else none
        | none => none
      | none =>
        match parseDecRational? cs with
        | some (n, d) => some (.ok (mkExact n d))
        | none => none

private def roughToRational (bits : UInt64) : Except DynErr NumVal :=
  match parsePyretNumStr? (floatBitsToJsString bits) with
  | some res => res
  | none => .error .domainError

private def toRationalNv : NumVal → Except DynErr (Int × Nat)
  | .exact n d => .ok (normRat n d)
  | .rough bits => do
    let nv ← roughToRational bits
    match nv with
    | .exact n d => .ok (normRat n d)
    | .rough _ => .error .domainError

private def equalsAnyZero : NumVal → Bool
  | .exact n _ => n == 0
  | .rough bits => (Float.ofBits bits) == 0.0

private def isExactZero : NumVal → Bool
  | .exact n _ => n == 0
  | .rough _ => false

private def isExactOne : NumVal → Bool
  | .exact n d => normRat n d == (1, 1)
  | .rough _ => false

private def isExactNegOne : NumVal → Bool
  | .exact n d => normRat n d == (-1, 1)
  | .rough _ => false

def exactInt? : NumVal → Option Int
  | .exact n d =>
    let (m, q) := normRat n d
    if q == 1 then some m else none
  | .rough _ => none

def numIsNeg : NumVal → Bool
  | .exact n _ => n < 0
  | .rough bits => (Float.ofBits bits) < 0.0

private def numIsPos : NumVal → Bool
  | .exact n _ => n > 0
  | .rough bits => (Float.ofBits bits) > 0.0

private def numLtBool : NumVal → NumVal → Bool
  | .exact n1 d1, .exact n2 d2 =>
    let (m1, q1) := normRat n1 d1
    let (m2, q2) := normRat n2 d2
    m1 * (Int.ofNat q2) < m2 * (Int.ofNat q1)
  | a, b => numValToFloat a < numValToFloat b

private def numLeBool : NumVal → NumVal → Bool
  | .exact n1 d1, .exact n2 d2 =>
    let (m1, q1) := normRat n1 d1
    let (m2, q2) := normRat n2 d2
    m1 * (Int.ofNat q2) ≤ m2 * (Int.ofNat q1)
  | a, b => numValToFloat a ≤ numValToFloat b

private def numGtBool (a b : NumVal) : Bool := numLtBool b a
private def numGeBool (a b : NumVal) : Bool := numLeBool b a

private def numNegate : NumVal → Except DynErr NumVal
  | .exact n d => .ok (mkExact (-n) d)
  | .rough bits => mkRough (-(Float.ofBits bits))

private def numAddFn (a b : NumVal) : Except DynErr NumVal :=
  if isExactZero a then .ok b
  else if isExactZero b then .ok a
  else match a, b with
    | .exact n1 d1, .exact n2 d2 =>
      let (m1, q1) := normRat n1 d1
      let (m2, q2) := normRat n2 d2
      .ok (mkExact (m1 * Int.ofNat q2 + m2 * Int.ofNat q1) (q1 * q2))
    | _, _ => mkRough (numValToFloat a + numValToFloat b)

private def numSubFn (a b : NumVal) : Except DynErr NumVal :=
  if isExactZero a then numNegate b
  else if isExactZero b then .ok a
  else match a, b with
    | .exact n1 d1, .exact n2 d2 =>
      let (m1, q1) := normRat n1 d1
      let (m2, q2) := normRat n2 d2
      .ok (mkExact (m1 * Int.ofNat q2 - m2 * Int.ofNat q1) (q1 * q2))
    | _, _ => mkRough (numValToFloat a - numValToFloat b)

private def numMulFn (a b : NumVal) : Except DynErr NumVal :=
  if isExactZero a || isExactZero b then .ok (mkExact 0 1)
  else if isExactOne a then .ok b
  else if isExactOne b then .ok a
  else if isExactNegOne a then numNegate b
  else if isExactNegOne b then numNegate a
  else match a, b with
    | .exact n1 d1, .exact n2 d2 =>
      let (m1, q1) := normRat n1 d1
      let (m2, q2) := normRat n2 d2
      .ok (mkExact (m1 * m2) (q1 * q2))
    | _, _ => mkRough (numValToFloat a * numValToFloat b)

private def numDivFn (a b : NumVal) : Except DynErr NumVal :=
  if equalsAnyZero b then .error .divByZero
  else if isExactZero a then .ok (mkExact 0 1)
  else match a, b with
    | .exact n1 d1, .exact n2 d2 =>
      let (m1, q1) := normRat n1 d1
      let (m2, q2) := normRat n2 d2
      let sign : Int := if m2 < 0 then -1 else 1
      .ok (mkExact (sign * m1 * Int.ofNat q2) (q1 * m2.natAbs))
    | _, _ => mkRough (numValToFloat a / numValToFloat b)

private def numEqualFn (a b : NumVal) : Except DynErr Bool :=
  match a, b with
  | .rough _, _ => .error .equalityFailure
  | _, .rough _ => .error .equalityFailure
  | .exact n1 d1, .exact n2 d2 => .ok (mkExact n1 d1 == mkExact n2 d2)

private def numMaxFn (a b : NumVal) : Except DynErr NumVal :=
  .ok (if numGeBool a b then a else b)

private def numMinFn (a b : NumVal) : Except DynErr NumVal :=
  .ok (if numLeBool a b then a else b)

private def numAbsFn : NumVal → Except DynErr NumVal
  | .exact n d => .ok (mkExact (Int.ofNat n.natAbs) d)
  | .rough bits => mkRough (Float.abs (Float.ofBits bits))

private def natSqrtLoop (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid * mid ≤ n then natSqrtLoop n fuel mid hi
      else natSqrtLoop n fuel lo (mid - 1)

private def natSqrt (n : Nat) : Nat :=
  if n ≤ 1 then n
  else
    let hi := (1 : Nat) <<< ((Nat.log2 n) / 2 + 1)
    natSqrtLoop n ((Nat.log2 n) / 2 + 5) 1 hi

private def natNthRootLoop (k m : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo ≥ hi then lo
    else
      let mid := (lo + hi + 1) / 2
      if mid ^ k ≤ m then natNthRootLoop k m fuel mid hi
      else natNthRootLoop k m fuel lo (mid - 1)

private def natNthRoot (k m : Nat) : Nat :=
  if m ≤ 1 || k ≤ 1 then m
  else
    let hi := (1 : Nat) <<< ((Nat.log2 m) / k + 1)
    natNthRootLoop k m ((Nat.log2 m) / k + 5) 1 hi

private def floorHalfInt (t : Int) : Int :=
  if t ≥ 0 then Int.tdiv t 2
  else -(Int.tdiv (-t + 1) 2)

private def floatBitsToBinaryRat (bits : UInt64) : Int × Nat :=
  let neg := (bits >>> 63) == 1
  let bexp := ((bits >>> 52) &&& 0x7FF).toNat
  let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
  let (mant, e2) : Nat × Int :=
    if bexp == 0 then (frac, -1074)
    else (((1 : Nat) <<< 52) + frac, (Int.ofNat bexp) - 1075)
  if mant == 0 then (0, 1)
  else
    let sm : Int := if neg then -(Int.ofNat mant) else Int.ofNat mant
    if e2 ≥ 0 then (sm * Int.ofNat ((1 : Nat) <<< e2.toNat), 1)
    else normRat sm ((1 : Nat) <<< (-e2).toNat)

private def numValToExactRat : NumVal → Int × Nat
  | .exact n d => normRat n d
  | .rough bits => floatBitsToBinaryRat bits

private def scaleFloatPow2 (val : Float) (expInt : Int) : Float :=
  if val == 0.0 || !val.isFinite then val
  else if expInt > 1030 then
    if val > 0.0 then (1.0 / 0.0) else -(1.0 / 0.0)
  else if expInt < -1085 then
    if val > 0.0 then 0.0 else -0.0
  else if expInt ≥ 0 then
    let e := expInt.toNat
    if e ≤ 900 then val * scalePow2Up 1.0 e
    else (val * scalePow2Up 1.0 900) * scalePow2Up 1.0 (e - 900)
  else
    let e := (-expInt).toNat
    if e ≤ 900 then val * scalePow2Down 1.0 e
    else (val * scalePow2Down 1.0 900) * scalePow2Down 1.0 (e - 900)

private def bigRatSqrtFloat (n d : Nat) : Float :=
  let d' := if d == 0 then 1 else d
  if n == 0 then 0.0
  else
    let bn := Nat.log2 n + 1
    let bd := Nat.log2 d' + 1
    let diff : Int := (Int.ofNat bn) - (Int.ofNat bd)
    if diff > 2050 then (1.0 / 0.0)
    else if diff < -2154 then 0.0
    else
      let k : Int := floorHalfInt (114 - diff)
      let (num, den) :=
        if k ≥ 0 then (n <<< (2 * k.toNat), d')
        else (n, d' <<< (2 * (-k).toNat))
      let m := num / den
      let rem := num % den
      let s := natSqrt m
      let sticky := (s * s != m) || (rem != 0)
      roundScaledFloat s k sticky false

private def bigRatPowFloat (an d : Nat) (py : Int) (qy : Nat) : Float :=
  let d' := if d == 0 then 1 else d
  let qy' := if qy == 0 then 1 else qy
  if an == 0 then 0.0
  else
    let f0 := exactToFloat (Int.ofNat an) d'
    let fy0 := exactToFloat py qy'
    if f0 > 0.0 && f0.isFinite && fy0 != 0.0 && fy0.isFinite then
      Float.pow f0 fy0
    else
      let (yp, yq) : Int × Nat :=
        if fy0 != 0.0 && fy0.isFinite then floatBitsToBinaryRat fy0.toBits
        else (py, qy')
      if yp == 0 then 1.0
      else
        let absYp := yp.natAbs
        if f0 == 0.0 || !f0.isFinite then
          if absYp ≥ 2 * yq then
            if (an > d') == (yp > 0) then (1.0 / 0.0) else 0.0
          else
            let bn := Nat.log2 an + 1
            let bd := Nat.log2 d' + 1
            let k : Int := (Int.ofNat bn) - (Int.ofNat bd)
            let yqInt : Int := Int.ofNat yq
            let kp : Int := k * yp
            let q0 : Int := Int.tdiv kp yqInt
            let r0 : Int := Int.tmod kp yqInt
            let (eBig, rBig) : Int × Nat :=
              if r0 < 0 then (q0 - 1, (r0 + yqInt).toNat)
              else (q0, r0.toNat)
            if eBig > 1030 then (1.0 / 0.0)
            else if eBig < -1085 then 0.0
            else
              let fm := exactToFloatScaled (Int.ofNat an) d' k
              let fy := exactToFloat yp yq
              let fr := exactToFloat (Int.ofNat rBig) yq
              scaleFloatPow2 (Float.pow fm fy * Float.pow 2.0 fr) eBig
        else if fy0 == 0.0 then
          1.0
        else
          if (an > d') == (yp > 0) then (1.0 / 0.0) else 0.0

private def numSqrtFn (nv : NumVal) : Except DynErr NumVal :=
  if numIsNeg nv then .error .domainError
  else match nv with
    | .rough bits => mkRough (Float.sqrt (Float.ofBits bits))
    | .exact n d =>
      let (m, q) := normRat n d
      let rn := natSqrt m.natAbs
      let rq := natSqrt q
      if rn * rn == m.natAbs && rq * rq == q then
        .ok (mkExact (Int.ofNat rn) rq)
      else
        let fix := exactToFloat m q
        if fix > 0.0 && fix.isFinite then
          mkRough (Float.sqrt fix)
        else
          mkRough (bigRatSqrtFloat m.natAbs q)

private def numSinFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 0 1)
  else mkRough (Float.sin (numValToFloat nv))

private def numCosFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 1 1)
  else mkRough (Float.cos (numValToFloat nv))

private def numTanFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 0 1)
  else mkRough (Float.tan (numValToFloat nv))

private def numAsinFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 0 1)
  else if numLtBool nv (mkExact (-1) 1) || numGtBool nv (mkExact 1 1) then .error .domainError
  else mkRough (Float.asin (numValToFloat nv))

private def numAcosFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactOne nv then .ok (mkExact 0 1)
  else if numLtBool nv (mkExact (-1) 1) || numGtBool nv (mkExact 1 1) then .error .domainError
  else mkRough (Float.acos (numValToFloat nv))

private def numAtanFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 0 1)
  else mkRough (Float.atan (numValToFloat nv))

private def twoPiFloat : Float := 2.0 * Float.ofBits 0x400921fb54442d18

private def bitLenNat (n : Nat) : Int :=
  if n == 0 then 0 else Int.ofNat (Nat.log2 n + 1)

private def numAtan2Fn (y x : NumVal) : Except DynErr NumVal :=
  if equalsAnyZero x && equalsAnyZero y then .error .domainError
  else if isExactZero y && numIsPos x then .ok (mkExact 0 1)
  else do
    let fy0 := numValToFloat y
    let fx0 := numValToFloat x
    let yLost := !equalsAnyZero y && (!fy0.isFinite || fy0 == 0.0)
    let xLost := !equalsAnyZero x && (!fx0.isFinite || fx0 == 0.0)
    let (fy, fx) : Float × Float :=
      if !(yLost || xLost) then
        (fy0, fx0)
      else if equalsAnyZero y then
        (fy0, if numIsPos x then 1.0 else -1.0)
      else if equalsAnyZero x then
        (if numIsPos y then 1.0 else -1.0, fx0)
      else
        let (ny, dy) := numValToExactRat y
        let (nx, dx) := numValToExactRat x
        let ky : Int := bitLenNat ny.natAbs - bitLenNat dy
        let kx : Int := bitLenNat nx.natAbs - bitLenNat dx
        let s : Int := if ky ≥ kx then ky else kx
        (exactToFloatScaled ny dy s, exactToFloatScaled nx dx s)
    let res := Float.atan2 fy fx
    let res' := if res < 0.0 || (res == 0.0 && numIsNeg y) then res + twoPiFloat else res
    mkRough res'

private def numExpFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactZero nv then .ok (mkExact 1 1)
  else mkRough (Float.exp (numValToFloat nv))

private def ln2Float : Float := Float.log 2.0

private def bigNatLogFloat (n : Nat) : Float :=
  let b := Nat.log2 n
  if b ≤ 900 then Float.log (Float.ofNat n)
  else
    let shift := b - 53
    let top := n >>> shift
    Float.log (Float.ofNat top) + (Float.ofNat shift) * ln2Float

private def numLogFn (nv : NumVal) : Except DynErr NumVal :=
  if isExactOne nv then .ok (mkExact 0 1)
  else if numLeBool nv (mkExact 0 1) then .error .domainError
  else match nv with
    | .rough bits => mkRough (Float.log (Float.ofBits bits))
    | .exact n d =>
      let (m, q) := normRat n d
      let f := exactToFloat m q
      if f > 0.0 && f.isFinite then
        mkRough (Float.log f)
      else
        mkRough (bigNatLogFloat m.natAbs - bigNatLogFloat q)

private def numExptFn (x y : NumVal) : Except DynErr NumVal :=
  if isExactZero x then
    match y with
    | .rough bits =>
      if (Float.ofBits bits) == 0.0 then .error .domainError
      else if (Float.ofBits bits) < 0.0 then .error .divByZero
      else .ok (mkExact 0 1)
    | .exact yn _ =>
      if yn == 0 then .ok (mkExact 1 1)
      else if yn < 0 then .error .divByZero
      else .ok (mkExact 0 1)
  else if isExactOne x then
    .ok (mkExact 1 1)
  else if isExactZero y then
    .ok (mkExact 1 1)
  else match x, y with
    | .exact xn xd, .exact yn yd =>
      let (mx, qx) := normRat xn xd
      let (my, qy) := normRat yn yd
      let (bx, bq, ay) : Int × Nat × Nat :=
        if my < 0 then
          let sgn : Int := if mx < 0 then -1 else 1
          (sgn * Int.ofNat qx, mx.natAbs, my.natAbs)
        else
          (mx, qx, my.natAbs)
      if qy == 1 then
        if ay > 0xffffffff then .error .domainError
        else
          let sgn : Int := if bx < 0 && ay % 2 == 1 then -1 else 1
          .ok (mkExact (sgn * Int.ofNat (bx.natAbs ^ ay)) (bq ^ ay))
      else if qy ≤ 8 then
        if bx < 0 && qy % 2 == 0 then .error .domainError
        else
          let rn := natNthRoot qy bx.natAbs
          let rd := natNthRoot qy bq
          let sgn : Int := if bx < 0 && ay % 2 == 1 then -1 else 1
          if rn ^ qy == bx.natAbs && rd ^ qy == bq then
            if rn == 1 && rd == 1 then
              .ok (mkExact sgn 1)
            else if ay > 0xffffffff then
              .error .domainError
            else
              .ok (mkExact (sgn * Int.ofNat (rn ^ ay)) (rd ^ ay))
          else
            let mag := bigRatPowFloat bx.natAbs bq (Int.ofNat ay) qy
            mkRough (if bx < 0 && ay % 2 == 1 then -mag else mag)
      else
        if bx < 0 then .error .domainError
        else mkRough (bigRatPowFloat bx.natAbs bq (Int.ofNat ay) qy)
    | .exact xn xd, .rough ybits =>
      let fy := Float.ofBits ybits
      if fy == 0.0 then mkRough 1.0
      else
        let (mx, qx) := normRat xn xd
        let fx0 := exactToFloat mx qx
        if fx0 != 0.0 && fx0.isFinite then
          let p := Float.pow fx0 fy
          if p.isNaN then .error .domainError
          else mkRough p
        else
          let (yp, yq) := floatBitsToBinaryRat ybits
          if mx < 0 && yq != 1 then .error .domainError
          else
            let negOut := mx < 0 && yp.natAbs % 2 == 1
            let mag := bigRatPowFloat mx.natAbs qx yp yq
            mkRough (if negOut then -mag else mag)
    | _, _ =>
      let fx := numValToFloat x
      let fy := numValToFloat y
      if fx == 0.0 && fy < 0.0 then .error .divByZero
      else
        let p := Float.pow fx fy
        if p.isNaN then .error .domainError
        else mkRough p

private def numModuloFn (a b : NumVal) : Except DynErr NumVal :=
  match exactInt? a, exactInt? b with
  | some m, some n =>
    if n == 0 then .error .domainError
    else
      let r := Int.tmod m n
      let ans :=
        if n < 0 then
          if r ≤ 0 then r else r + n
        else
          if r < 0 then r + n else r
      .ok (mkExact ans 1)
  | _, _ => .error .nonInteger

private def floatExactRat (bits : UInt64) : Int × Nat :=
  let mag := bits &&& 0x7FFFFFFFFFFFFFFF
  if mag == 0 then (0, 1)
  else
    let neg := (bits >>> 63) == 1
    let bexp := ((bits >>> 52) &&& 0x7FF).toNat
    let frac := (bits &&& 0xFFFFFFFFFFFFF).toNat
    let (f, e) : Nat × Int :=
      if bexp == 0 then (frac, -1074)
      else ((1 <<< 52) + frac, (Int.ofNat bexp) - 1075)
    let sf : Int := if neg then -(Int.ofNat f) else Int.ofNat f
    if e ≥ 0 then
      (sf * Int.ofNat ((1 : Nat) <<< e.toNat), 1)
    else
      normRat sf ((1 : Nat) <<< (-e).toNat)

private def numRemainderFn (a b : NumVal) : Except DynErr NumVal :=
  if equalsAnyZero b then .error .divByZero
  else match a, b with
    | .exact n1 d1, .exact n2 d2 =>
      let (m1, q1) := normRat n1 d1
      let (m2, q2) := normRat n2 d2
      if q1 == 1 && q2 == 1 then
        .ok (mkExact (Int.tmod m1 m2) 1)
      else
        let g := Nat.gcd q1 q2
        let newD := (q1 / g) * q2
        let newXn := m1 * Int.ofNat (newD / q1)
        let newYn := m2 * Int.ofNat (newD / q2)
        .ok (mkExact (Int.tmod newXn newYn) newD)
    | _, _ =>
      let fx := numValToFloat a
      let fy := numValToFloat b
      if !fx.isFinite then .error .roughnumOverflow
      else if !fy.isFinite then mkRough fx
      else
        let (m1, q1) := floatExactRat fx.toBits
        let (m2, q2) := floatExactRat fy.toBits
        let g := Nat.gcd q1 q2
        let newD := (q1 / g) * q2
        let newXn := m1 * Int.ofNat (newD / q1)
        let newYn := m2 * Int.ofNat (newD / q2)
        let rem := Int.tmod newXn newYn
        if rem == 0 && (fx.toBits >>> 63) == 1 then mkRough (-0.0)
        else mkRough (exactToFloat rem newD)

private def exactFloorInt (n : Int) (d : Nat) : Int :=
  let (m, q) := normRat n d
  m / Int.ofNat q

private def exactCeilInt (n : Int) (d : Nat) : Int :=
  let (m, q) := normRat n d
  0 - ((-m) / Int.ofNat q)

private def exactTruncInt (n : Int) (d : Nat) : Int :=
  let (m, q) := normRat n d
  Int.tdiv m (Int.ofNat q)

private def exactRoundInt (n : Int) (d : Nat) : Int :=
  let (m, q) := normRat n d
  let am := m.natAbs
  let quo := am / q
  let rem := am % q
  let mag := if rem * 2 ≥ q then quo + 1 else quo
  if m < 0 then -(Int.ofNat mag) else Int.ofNat mag

private def exactRoundEvenInt (n : Int) (d : Nat) : Int :=
  let (m, q) := normRat n d
  let am := m.natAbs
  let quo := am / q
  let rem := am % q
  let mag := if rem * 2 > q || (rem * 2 == q && quo % 2 == 1) then quo + 1 else quo
  if m < 0 then -(Int.ofNat mag) else Int.ofNat mag

private def nvToExactRatForRound : NumVal → Int × Nat
  | .exact n d => normRat n d
  | .rough bits =>
    let (m, q) := floatExactRat bits
    if q == 1 && (m < minFixnum || m > maxFixnum) then
      match roughToRational bits with
      | .ok (.exact rn rd) => normRat rn rd
      | _ => (m, q)
    else
      (m, q)

private def numFloorFn (nv : NumVal) : Except DynErr NumVal :=
  let (m, q) := nvToExactRatForRound nv
  .ok (mkExact (exactFloorInt m q) 1)

private def numCeilingFn (nv : NumVal) : Except DynErr NumVal :=
  let (m, q) := nvToExactRatForRound nv
  .ok (mkExact (exactCeilInt m q) 1)

private def numTruncateFn (nv : NumVal) : Except DynErr NumVal :=
  let (m, q) := nvToExactRatForRound nv
  .ok (mkExact (exactTruncInt m q) 1)

private def numRoundFn (nv : NumVal) : Except DynErr NumVal :=
  let (m, q) := nvToExactRatForRound nv
  .ok (mkExact (exactRoundInt m q) 1)

private def numRoundEvenFn (nv : NumVal) : Except DynErr NumVal :=
  let (m, q) := nvToExactRatForRound nv
  .ok (mkExact (exactRoundEvenInt m q) 1)

private def roundDigitsWith (op : NumVal → Except DynErr NumVal) (n digits : NumVal) : Except DynErr NumVal := do
  match exactInt? digits with
  | none => .error .nonInteger
  | some _ =>
    let ten ← numExptFn (mkExact 10 1) digits
    let prod ← numMulFn n ten
    let rnd ← op prod
    numDivFn rnd ten

private def roundPlaceWith (op : NumVal → Except DynErr NumVal) (n place : NumVal) : Except DynErr NumVal := do
  match exactInt? place with
  | none => .error .nonInteger
  | some _ =>
    let ten ← numExptFn (mkExact 10 1) place
    let quot ← numDivFn n ten
    let rnd ← op quot
    numMulFn rnd ten

private def numExactFn : NumVal → Except DynErr NumVal
  | .exact n d => .ok (mkExact n d)
  | .rough bits => roughToRational bits

private def numToRoughnumFn (nv : NumVal) : Except DynErr NumVal :=
  mkRough (numValToFloat nv)

private def numToFixnumFn (nv : NumVal) : Except DynErr NumVal :=
  let f := numValToFloat nv
  if f.isNaN || f.isInf then .error .roughnumOverflow
  else
    let (m, q) := floatExactRat f.toBits
    if q == 1 && minFixnum ≤ m && m ≤ maxFixnum then
      .ok (mkExact m 1)
    else
      .ok (.rough f.toBits)

private def numIsFixnumBool : NumVal → Bool
  | .exact n d =>
    let (m, q) := normRat n d
    q == 1 && minFixnum ≤ m && m ≤ maxFixnum
  | .rough _ => false

private def checkNonNegTolFn (nv : NumVal) : Except DynErr NumVal :=
  if numIsNeg nv then .error .negativeTolerance else .ok nv

private def ratSubAbs (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Int × Nat :=
  let diff := n1 * Int.ofNat d2 - n2 * Int.ofNat d1
  normRat (Int.ofNat diff.natAbs) (d1 * d2)

private def ratMinAbs (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Int × Nat :=
  let a1 := Int.ofNat n1.natAbs
  let a2 := Int.ofNat n2.natAbs
  if a1 * Int.ofNat d2 ≤ a2 * Int.ofNat d1 then (a1, d1) else (a2, d2)

private def ratLe (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Bool :=
  n1 * Int.ofNat d2 ≤ n2 * Int.ofNat d1

private def isRoughNv : NumVal → Bool
  | .rough _ => true
  | .exact _ _ => false

def numWithinAbs3Fn (tol x y : NumVal) : Except DynErr Bool := do
  if numIsNeg tol then .error .negativeTolerance
  else
    if tol == .rough 1 && (isRoughNv x || isRoughNv y) then
      let diff ← numSubFn x y
      if (Float.abs (numValToFloat diff)).toBits == 1 then
        .error .domainError
      else
        let (rx, dx) ← toRationalNv x
        let (ry, dy) ← toRationalNv y
        let (rt, dt) ← toRationalNv tol
        let (en, ed) := ratSubAbs rx dx ry dy
        .ok (ratLe en ed rt dt)
    else
      let (rx, dx) ← toRationalNv x
      let (ry, dy) ← toRationalNv y
      let (rt, dt) ← toRationalNv tol
      let (en, ed) := ratSubAbs rx dx ry dy
      .ok (ratLe en ed rt dt)

def numWithinRelCore (smoothed : Bool) (tol x y : NumVal) : Except DynErr Bool := do
  if numIsNeg tol then .error .negativeTolerance
  else
    let (rx, dx) ← toRationalNv x
    let (ry, dy) ← toRationalNv y
    let (rt, dt) ← toRationalNv tol
    let (en, ed) := ratSubAbs rx dx ry dy
    let (mn0, md0) := ratMinAbs rx dx ry dy
    let (dn, dd) := if smoothed then normRat (mn0 + Int.ofNat md0) md0 else (mn0, md0)
    if ratLe rt dt 1 1 then
      let (adn, add) := normRat (rt * dn) (dt * dd)
      if isRoughNv tol && (isRoughNv x || isRoughNv y) &&
         (exactToFloat adn add).toBits == 1 && (Float.abs (exactToFloat en ed)).toBits == 1 then
        .error .domainError
      else
        .ok (ratLe en ed adn add)
    else
      if dn == 0 then
        if en == 0 then .ok true else .error .divByZero
      else
        let (rn, rd) := normRat (en * Int.ofNat dd) (ed * dn.natAbs)
        .ok (ratLe rn rd rt dt)

private def numToStringStr : NumVal → String
  | .exact n d =>
    let (m, q) := normRat n d
    if q == 1 then toString m else toString m ++ "/" ++ toString q
  | .rough bits => "~" ++ floatBitsToJsString bits

private def zpadLeft (w : Nat) (s : String) : String :=
  let len := s.length
  if len ≥ w then s else repeatChar '0' (w - len) ++ s

private def numToStringDigitsFn (nv digits : NumVal) : Except DynErr String := do
  match exactInt? digits with
  | none => .error .nonInteger
  | some d =>
    if d.natAbs > 10000 then .error .domainError
    else
      let ten ← numExptFn (mkExact 10 1) digits
      let prod ← numMulFn nv ten
      let rnd ← numRoundFn prod
      match exactInt? rnd with
      | none => .error .domainError
      | some m =>
        if d ≤ 0 then
          let val := m * Int.ofNat (10 ^ (-d).toNat)
          .ok (toString val)
        else
          let w := d.toNat
          let sc := 10 ^ w
          let am := m.natAbs
          let quo := am / sc
          let rem := am % sc
          let sign := if m < 0 then "-" else ""
          if rem == 0 then
            .ok (sign ++ toString quo ++ "." ++ repeatChar '0' w)
          else
            .ok (sign ++ toString quo ++ "." ++ zpadLeft w (toString rem))

private def utf16MatchAt (hay needle : Array UInt16) (pos : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, j =>
    if j < needle.size then
      if pos + j < hay.size && hay[pos + j]! == needle[j]! then
        utf16MatchAt hay needle pos fuel (j + 1)
      else false
    else true

private def utf16IndexOfLoop (hay needle : Array UInt16) : Nat → Nat → Int
  | 0, _ => -1
  | fuel + 1, i =>
    if i + needle.size ≤ hay.size then
      if utf16MatchAt hay needle i (needle.size + 1) 0 then Int.ofNat i
      else utf16IndexOfLoop hay needle fuel (i + 1)
    else -1

private def utf16IndexOf (hay needle : Array UInt16) : Int :=
  if needle.size == 0 then 0
  else if needle.size > hay.size then -1
  else utf16IndexOfLoop hay needle (hay.size - needle.size + 2) 0

private def utf16ReplaceLoop (s find repl : Array UInt16) : Nat → Nat → Array UInt16 → Array UInt16
  | 0, _, acc => acc
  | fuel + 1, i, acc =>
    if i < s.size then
      if i + find.size ≤ s.size && utf16MatchAt s find i (find.size + 1) 0 then
        utf16ReplaceLoop s find repl fuel (i + find.size) (acc ++ repl)
      else
        utf16ReplaceLoop s find repl fuel (i + 1) (acc.push s[i]!)
    else acc

private def utf16Intercalate (s repl : Array UInt16) : Array UInt16 := Id.run do
  if s.size == 0 then return #[]
  let mut out : Array UInt16 := #[s[0]!]
  for i in [1:s.size] do
    out := out ++ repl
    out := out.push s[i]!
  return out

private def strRepeatFn (s : PString) (nv : NumVal) : Except DynErr PString :=
  match exactInt? nv with
  | some n =>
    if n < 0 || n > 10000000 then .error .domainError
    else
      let k := n.toNat
      if k == 0 || s.units.isEmpty then .ok PString.empty
      else
        let out := Id.run do
          let mut acc : Array UInt16 := Array.mkEmpty (s.units.size * k)
          for _ in [0:k] do
            acc := acc ++ s.units
          return acc
        .ok ⟨out⟩
  | none => .error .nonInteger

private def strCharAtFn (s : PString) (nv : NumVal) : Except DynErr PString :=
  match exactInt? nv with
  | none => .error .nonInteger
  | some idx =>
    if idx < 0 || idx.toNat ≥ s.units.size then .error .indexOutOfBounds
    else .ok ⟨#[s.units[idx.toNat]!]⟩

private def strSubstringFn (s : PString) (loNv hiNv : NumVal) : Except DynErr PString :=
  match exactInt? loNv, exactInt? hiNv with
  | some lo, some hi =>
    if lo < 0 || hi < lo || hi.toNat > s.units.size then .error .indexOutOfBounds
    else .ok ⟨s.units.extract lo.toNat hi.toNat⟩
  | _, _ => .error .nonInteger

private def strReplaceFn (s find repl : PString) : Except DynErr PString :=
  let us := s.units
  let uf := find.units
  let ur := repl.units
  if uf.size == 0 then
    .ok ⟨utf16Intercalate us ur⟩
  else
    .ok ⟨utf16ReplaceLoop us uf ur (us.size + 1) 0 #[]⟩

private def strFindFn (s find : PString) : Except DynErr NumVal :=
  let idx := utf16IndexOf s.units find.units
  if idx < 0 then .error .stringNotFound else .ok (mkExact idx 1)

private def bmpUpperRuns : Array UInt64 := #[
  0x0061007a0100ffe0, 0x00b500b5010102e7, 0x00e000f60100ffe0, 0x00f800fe0100ffe0, 0x00ff00ff01010079, 0x0101012f0200ffff,
  0x013101310100ff18, 0x013301370200ffff, 0x013a01480200ffff, 0x014b01770200ffff, 0x017a017e0200ffff, 0x017f017f0100fed4,
  0x01800180010100c3, 0x018301850200ffff, 0x018801880100ffff, 0x018c018c0100ffff, 0x019201920100ffff, 0x0195019501010061,
  0x019901990100ffff, 0x019a019a010100a3, 0x019b019b0101a641, 0x019e019e01010082, 0x01a101a50200ffff, 0x01a801a80100ffff,
  0x01ad01ad0100ffff, 0x01b001b00100ffff, 0x01b401b60200ffff, 0x01b901b90100ffff, 0x01bd01bd0100ffff, 0x01bf01bf01010038,
  0x01c501c50100ffff, 0x01c601c60100fffe, 0x01c801c80100ffff, 0x01c901c90100fffe, 0x01cb01cb0100ffff, 0x01cc01cc0100fffe,
  0x01ce01dc0200ffff, 0x01dd01dd0100ffb1, 0x01df01ef0200ffff, 0x01f201f20100ffff, 0x01f301f30100fffe, 0x01f501f50100ffff,
  0x01f9021f0200ffff, 0x022302330200ffff, 0x023c023c0100ffff, 0x023f024001012a3f, 0x024202420100ffff, 0x0247024f0200ffff,
  0x0250025001012a1f, 0x0251025101012a1c, 0x0252025201012a1e, 0x025302530100ff2e, 0x025402540100ff32, 0x025602570100ff33,
  0x025902590100ff36, 0x025b025b0100ff35, 0x025c025c0101a54f, 0x026002600100ff33, 0x026102610101a54b, 0x026302630100ff31,
  0x026402640101a567, 0x026502650101a528, 0x026602660101a544, 0x026802680100ff2f, 0x026902690100ff2d, 0x026a026a0101a544,
  0x026b026b010129f7, 0x026c026c0101a541, 0x026f026f0100ff2d, 0x02710271010129fd, 0x027202720100ff2b, 0x027502750100ff2a,
  0x027d027d010129e7, 0x028002800100ff26, 0x028202820101a543, 0x028302830100ff26, 0x028702870101a52a, 0x028802880100ff26,
  0x028902890100ffbb, 0x028a028b0100ff27, 0x028c028c0100ffb9, 0x029202920100ff25, 0x029d029d0101a515, 0x029e029e0101a512,
  0x0345034501010054, 0x037103730200ffff, 0x037703770100ffff, 0x037b037d01010082, 0x03ac03ac0100ffda, 0x03ad03af0100ffdb,
  0x03b103c10100ffe0, 0x03c203c20100ffe1, 0x03c303cb0100ffe0, 0x03cc03cc0100ffc0, 0x03cd03ce0100ffc1, 0x03d003d00100ffc2,
  0x03d103d10100ffc7, 0x03d503d50100ffd1, 0x03d603d60100ffca, 0x03d703d70100fff8, 0x03d903ef0200ffff, 0x03f003f00100ffaa,
  0x03f103f10100ffb0, 0x03f203f201010007, 0x03f303f30100ff8c, 0x03f503f50100ffa0, 0x03f803f80100ffff, 0x03fb03fb0100ffff,
  0x0430044f0100ffe0, 0x0450045f0100ffb0, 0x046104810200ffff, 0x048b04bf0200ffff, 0x04c204ce0200ffff, 0x04cf04cf0100fff1,
  0x04d1052f0200ffff, 0x056105860100ffd0, 0x10d010fa01010bc0, 0x10fd10ff01010bc0, 0x13f813fd0100fff8, 0x1c801c800100e792,
  0x1c811c810100e793, 0x1c821c820100e79c, 0x1c831c840100e79e, 0x1c851c850100e79d, 0x1c861c860100e7a4, 0x1c871c870100e7db,
  0x1c881c88010189c2, 0x1c8a1c8a0100ffff, 0x1d791d7901018a04, 0x1d7d1d7d01010ee6, 0x1d8e1d8e01018a38, 0x1e011e950200ffff,
  0x1e9b1e9b0100ffc5, 0x1ea11eff0200ffff, 0x1f001f0701010008, 0x1f101f1501010008, 0x1f201f2701010008, 0x1f301f3701010008,
  0x1f401f4501010008, 0x1f511f5702010008, 0x1f601f6701010008, 0x1f701f710101004a, 0x1f721f7501010056, 0x1f761f7701010064,
  0x1f781f7901010080, 0x1f7a1f7b01010070, 0x1f7c1f7d0101007e, 0x1fb01fb101010008, 0x1fbe1fbe0100e3db, 0x1fd01fd101010008,
  0x1fe01fe101010008, 0x1fe51fe501010007, 0x214e214e0100ffe4, 0x2170217f0100fff0, 0x218421840100ffff, 0x24d024e90100ffe6,
  0x2c302c5f0100ffd0, 0x2c612c610100ffff, 0x2c652c650100d5d5, 0x2c662c660100d5d8, 0x2c682c6c0200ffff, 0x2c732c730100ffff,
  0x2c762c760100ffff, 0x2c812ce30200ffff, 0x2cec2cee0200ffff, 0x2cf32cf30100ffff, 0x2d002d250100e3a0, 0x2d272d270100e3a0,
  0x2d2d2d2d0100e3a0, 0xa641a66d0200ffff, 0xa681a69b0200ffff, 0xa723a72f0200ffff, 0xa733a76f0200ffff, 0xa77aa77c0200ffff,
  0xa77fa7870200ffff, 0xa78ca78c0100ffff, 0xa791a7930200ffff, 0xa794a79401010030, 0xa797a7a90200ffff, 0xa7b5a7c30200ffff,
  0xa7c8a7ca0200ffff, 0xa7cda7db0200ffff, 0xa7f6a7f60100ffff, 0xab53ab530100fc60, 0xab70abbf01006830, 0xff41ff5a0100ffe0
]

private def bmpUpperMulti : Nat → Option String
  | 0xdf => some (String.ofList [Char.ofNat 0x53, Char.ofNat 0x53])
  | 0x149 => some (String.ofList [Char.ofNat 0x2bc, Char.ofNat 0x4e])
  | 0x1f0 => some (String.ofList [Char.ofNat 0x4a, Char.ofNat 0x30c])
  | 0x390 => some (String.ofList [Char.ofNat 0x399, Char.ofNat 0x308, Char.ofNat 0x301])
  | 0x3b0 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x308, Char.ofNat 0x301])
  | 0x587 => some (String.ofList [Char.ofNat 0x535, Char.ofNat 0x552])
  | 0x1e96 => some (String.ofList [Char.ofNat 0x48, Char.ofNat 0x331])
  | 0x1e97 => some (String.ofList [Char.ofNat 0x54, Char.ofNat 0x308])
  | 0x1e98 => some (String.ofList [Char.ofNat 0x57, Char.ofNat 0x30a])
  | 0x1e99 => some (String.ofList [Char.ofNat 0x59, Char.ofNat 0x30a])
  | 0x1e9a => some (String.ofList [Char.ofNat 0x41, Char.ofNat 0x2be])
  | 0x1f50 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x313])
  | 0x1f52 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x313, Char.ofNat 0x300])
  | 0x1f54 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x313, Char.ofNat 0x301])
  | 0x1f56 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x313, Char.ofNat 0x342])
  | 0x1f80 => some (String.ofList [Char.ofNat 0x1f08, Char.ofNat 0x399])
  | 0x1f81 => some (String.ofList [Char.ofNat 0x1f09, Char.ofNat 0x399])
  | 0x1f82 => some (String.ofList [Char.ofNat 0x1f0a, Char.ofNat 0x399])
  | 0x1f83 => some (String.ofList [Char.ofNat 0x1f0b, Char.ofNat 0x399])
  | 0x1f84 => some (String.ofList [Char.ofNat 0x1f0c, Char.ofNat 0x399])
  | 0x1f85 => some (String.ofList [Char.ofNat 0x1f0d, Char.ofNat 0x399])
  | 0x1f86 => some (String.ofList [Char.ofNat 0x1f0e, Char.ofNat 0x399])
  | 0x1f87 => some (String.ofList [Char.ofNat 0x1f0f, Char.ofNat 0x399])
  | 0x1f88 => some (String.ofList [Char.ofNat 0x1f08, Char.ofNat 0x399])
  | 0x1f89 => some (String.ofList [Char.ofNat 0x1f09, Char.ofNat 0x399])
  | 0x1f8a => some (String.ofList [Char.ofNat 0x1f0a, Char.ofNat 0x399])
  | 0x1f8b => some (String.ofList [Char.ofNat 0x1f0b, Char.ofNat 0x399])
  | 0x1f8c => some (String.ofList [Char.ofNat 0x1f0c, Char.ofNat 0x399])
  | 0x1f8d => some (String.ofList [Char.ofNat 0x1f0d, Char.ofNat 0x399])
  | 0x1f8e => some (String.ofList [Char.ofNat 0x1f0e, Char.ofNat 0x399])
  | 0x1f8f => some (String.ofList [Char.ofNat 0x1f0f, Char.ofNat 0x399])
  | 0x1f90 => some (String.ofList [Char.ofNat 0x1f28, Char.ofNat 0x399])
  | 0x1f91 => some (String.ofList [Char.ofNat 0x1f29, Char.ofNat 0x399])
  | 0x1f92 => some (String.ofList [Char.ofNat 0x1f2a, Char.ofNat 0x399])
  | 0x1f93 => some (String.ofList [Char.ofNat 0x1f2b, Char.ofNat 0x399])
  | 0x1f94 => some (String.ofList [Char.ofNat 0x1f2c, Char.ofNat 0x399])
  | 0x1f95 => some (String.ofList [Char.ofNat 0x1f2d, Char.ofNat 0x399])
  | 0x1f96 => some (String.ofList [Char.ofNat 0x1f2e, Char.ofNat 0x399])
  | 0x1f97 => some (String.ofList [Char.ofNat 0x1f2f, Char.ofNat 0x399])
  | 0x1f98 => some (String.ofList [Char.ofNat 0x1f28, Char.ofNat 0x399])
  | 0x1f99 => some (String.ofList [Char.ofNat 0x1f29, Char.ofNat 0x399])
  | 0x1f9a => some (String.ofList [Char.ofNat 0x1f2a, Char.ofNat 0x399])
  | 0x1f9b => some (String.ofList [Char.ofNat 0x1f2b, Char.ofNat 0x399])
  | 0x1f9c => some (String.ofList [Char.ofNat 0x1f2c, Char.ofNat 0x399])
  | 0x1f9d => some (String.ofList [Char.ofNat 0x1f2d, Char.ofNat 0x399])
  | 0x1f9e => some (String.ofList [Char.ofNat 0x1f2e, Char.ofNat 0x399])
  | 0x1f9f => some (String.ofList [Char.ofNat 0x1f2f, Char.ofNat 0x399])
  | 0x1fa0 => some (String.ofList [Char.ofNat 0x1f68, Char.ofNat 0x399])
  | 0x1fa1 => some (String.ofList [Char.ofNat 0x1f69, Char.ofNat 0x399])
  | 0x1fa2 => some (String.ofList [Char.ofNat 0x1f6a, Char.ofNat 0x399])
  | 0x1fa3 => some (String.ofList [Char.ofNat 0x1f6b, Char.ofNat 0x399])
  | 0x1fa4 => some (String.ofList [Char.ofNat 0x1f6c, Char.ofNat 0x399])
  | 0x1fa5 => some (String.ofList [Char.ofNat 0x1f6d, Char.ofNat 0x399])
  | 0x1fa6 => some (String.ofList [Char.ofNat 0x1f6e, Char.ofNat 0x399])
  | 0x1fa7 => some (String.ofList [Char.ofNat 0x1f6f, Char.ofNat 0x399])
  | 0x1fa8 => some (String.ofList [Char.ofNat 0x1f68, Char.ofNat 0x399])
  | 0x1fa9 => some (String.ofList [Char.ofNat 0x1f69, Char.ofNat 0x399])
  | 0x1faa => some (String.ofList [Char.ofNat 0x1f6a, Char.ofNat 0x399])
  | 0x1fab => some (String.ofList [Char.ofNat 0x1f6b, Char.ofNat 0x399])
  | 0x1fac => some (String.ofList [Char.ofNat 0x1f6c, Char.ofNat 0x399])
  | 0x1fad => some (String.ofList [Char.ofNat 0x1f6d, Char.ofNat 0x399])
  | 0x1fae => some (String.ofList [Char.ofNat 0x1f6e, Char.ofNat 0x399])
  | 0x1faf => some (String.ofList [Char.ofNat 0x1f6f, Char.ofNat 0x399])
  | 0x1fb2 => some (String.ofList [Char.ofNat 0x1fba, Char.ofNat 0x399])
  | 0x1fb3 => some (String.ofList [Char.ofNat 0x391, Char.ofNat 0x399])
  | 0x1fb4 => some (String.ofList [Char.ofNat 0x386, Char.ofNat 0x399])
  | 0x1fb6 => some (String.ofList [Char.ofNat 0x391, Char.ofNat 0x342])
  | 0x1fb7 => some (String.ofList [Char.ofNat 0x391, Char.ofNat 0x342, Char.ofNat 0x399])
  | 0x1fbc => some (String.ofList [Char.ofNat 0x391, Char.ofNat 0x399])
  | 0x1fc2 => some (String.ofList [Char.ofNat 0x1fca, Char.ofNat 0x399])
  | 0x1fc3 => some (String.ofList [Char.ofNat 0x397, Char.ofNat 0x399])
  | 0x1fc4 => some (String.ofList [Char.ofNat 0x389, Char.ofNat 0x399])
  | 0x1fc6 => some (String.ofList [Char.ofNat 0x397, Char.ofNat 0x342])
  | 0x1fc7 => some (String.ofList [Char.ofNat 0x397, Char.ofNat 0x342, Char.ofNat 0x399])
  | 0x1fcc => some (String.ofList [Char.ofNat 0x397, Char.ofNat 0x399])
  | 0x1fd2 => some (String.ofList [Char.ofNat 0x399, Char.ofNat 0x308, Char.ofNat 0x300])
  | 0x1fd3 => some (String.ofList [Char.ofNat 0x399, Char.ofNat 0x308, Char.ofNat 0x301])
  | 0x1fd6 => some (String.ofList [Char.ofNat 0x399, Char.ofNat 0x342])
  | 0x1fd7 => some (String.ofList [Char.ofNat 0x399, Char.ofNat 0x308, Char.ofNat 0x342])
  | 0x1fe2 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x308, Char.ofNat 0x300])
  | 0x1fe3 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x308, Char.ofNat 0x301])
  | 0x1fe4 => some (String.ofList [Char.ofNat 0x3a1, Char.ofNat 0x313])
  | 0x1fe6 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x342])
  | 0x1fe7 => some (String.ofList [Char.ofNat 0x3a5, Char.ofNat 0x308, Char.ofNat 0x342])
  | 0x1ff2 => some (String.ofList [Char.ofNat 0x1ffa, Char.ofNat 0x399])
  | 0x1ff3 => some (String.ofList [Char.ofNat 0x3a9, Char.ofNat 0x399])
  | 0x1ff4 => some (String.ofList [Char.ofNat 0x38f, Char.ofNat 0x399])
  | 0x1ff6 => some (String.ofList [Char.ofNat 0x3a9, Char.ofNat 0x342])
  | 0x1ff7 => some (String.ofList [Char.ofNat 0x3a9, Char.ofNat 0x342, Char.ofNat 0x399])
  | 0x1ffc => some (String.ofList [Char.ofNat 0x3a9, Char.ofNat 0x399])
  | 0xfb00 => some (String.ofList [Char.ofNat 0x46, Char.ofNat 0x46])
  | 0xfb01 => some (String.ofList [Char.ofNat 0x46, Char.ofNat 0x49])
  | 0xfb02 => some (String.ofList [Char.ofNat 0x46, Char.ofNat 0x4c])
  | 0xfb03 => some (String.ofList [Char.ofNat 0x46, Char.ofNat 0x46, Char.ofNat 0x49])
  | 0xfb04 => some (String.ofList [Char.ofNat 0x46, Char.ofNat 0x46, Char.ofNat 0x4c])
  | 0xfb05 => some (String.ofList [Char.ofNat 0x53, Char.ofNat 0x54])
  | 0xfb06 => some (String.ofList [Char.ofNat 0x53, Char.ofNat 0x54])
  | 0xfb13 => some (String.ofList [Char.ofNat 0x544, Char.ofNat 0x546])
  | 0xfb14 => some (String.ofList [Char.ofNat 0x544, Char.ofNat 0x535])
  | 0xfb15 => some (String.ofList [Char.ofNat 0x544, Char.ofNat 0x53b])
  | 0xfb16 => some (String.ofList [Char.ofNat 0x54e, Char.ofNat 0x546])
  | 0xfb17 => some (String.ofList [Char.ofNat 0x544, Char.ofNat 0x53d])
  | _ => none

private def bmpLowerRuns : Array UInt64 := #[
  0x0041005a01010020, 0x00c000d601010020, 0x00d800de01010020, 0x0100012e02010001, 0x0132013602010001, 0x0139014702010001,
  0x014a017602010001, 0x017801780100ff87, 0x0179017d02010001, 0x01810181010100d2, 0x0182018402010001, 0x01860186010100ce,
  0x0187018701010001, 0x0189018a010100cd, 0x018b018b01010001, 0x018e018e0101004f, 0x018f018f010100ca, 0x01900190010100cb,
  0x0191019101010001, 0x01930193010100cd, 0x01940194010100cf, 0x01960196010100d3, 0x01970197010100d1, 0x0198019801010001,
  0x019c019c010100d3, 0x019d019d010100d5, 0x019f019f010100d6, 0x01a001a402010001, 0x01a601a6010100da, 0x01a701a701010001,
  0x01a901a9010100da, 0x01ac01ac01010001, 0x01ae01ae010100da, 0x01af01af01010001, 0x01b101b2010100d9, 0x01b301b502010001,
  0x01b701b7010100db, 0x01b801b801010001, 0x01bc01bc01010001, 0x01c401c401010002, 0x01c501c501010001, 0x01c701c701010002,
  0x01c801c801010001, 0x01ca01ca01010002, 0x01cb01db02010001, 0x01de01ee02010001, 0x01f101f101010002, 0x01f201f402010001,
  0x01f601f60100ff9f, 0x01f701f70100ffc8, 0x01f8021e02010001, 0x022002200100ff7e, 0x0222023202010001, 0x023a023a01012a2b,
  0x023b023b01010001, 0x023d023d0100ff5d, 0x023e023e01012a28, 0x0241024101010001, 0x024302430100ff3d, 0x0244024401010045,
  0x0245024501010047, 0x0246024e02010001, 0x0370037202010001, 0x0376037601010001, 0x037f037f01010074, 0x0386038601010026,
  0x0388038a01010025, 0x038c038c01010040, 0x038e038f0101003f, 0x039103a101010020, 0x03a303ab01010020, 0x03cf03cf01010008,
  0x03d803ee02010001, 0x03f403f40100ffc4, 0x03f703f701010001, 0x03f903f90100fff9, 0x03fa03fa01010001, 0x03fd03ff0100ff7e,
  0x0400040f01010050, 0x0410042f01010020, 0x0460048002010001, 0x048a04be02010001, 0x04c004c00101000f, 0x04c104cd02010001,
  0x04d0052e02010001, 0x0531055601010030, 0x10a010c501011c60, 0x10c710c701011c60, 0x10cd10cd01011c60, 0x13a013ef010197d0,
  0x13f013f501010008, 0x1c891c8901010001, 0x1c901cba0100f440, 0x1cbd1cbf0100f440, 0x1e001e9402010001, 0x1e9e1e9e0100e241,
  0x1ea01efe02010001, 0x1f081f0f0100fff8, 0x1f181f1d0100fff8, 0x1f281f2f0100fff8, 0x1f381f3f0100fff8, 0x1f481f4d0100fff8,
  0x1f591f5f0200fff8, 0x1f681f6f0100fff8, 0x1f881f8f0100fff8, 0x1f981f9f0100fff8, 0x1fa81faf0100fff8, 0x1fb81fb90100fff8,
  0x1fba1fbb0100ffb6, 0x1fbc1fbc0100fff7, 0x1fc81fcb0100ffaa, 0x1fcc1fcc0100fff7, 0x1fd81fd90100fff8, 0x1fda1fdb0100ff9c,
  0x1fe81fe90100fff8, 0x1fea1feb0100ff90, 0x1fec1fec0100fff9, 0x1ff81ff90100ff80, 0x1ffa1ffb0100ff82, 0x1ffc1ffc0100fff7,
  0x212621260100e2a3, 0x212a212a0100df41, 0x212b212b0100dfba, 0x213221320101001c, 0x2160216f01010010, 0x2183218301010001,
  0x24b624cf0101001a, 0x2c002c2f01010030, 0x2c602c6001010001, 0x2c622c620100d609, 0x2c632c630100f11a, 0x2c642c640100d619,
  0x2c672c6b02010001, 0x2c6d2c6d0100d5e4, 0x2c6e2c6e0100d603, 0x2c6f2c6f0100d5e1, 0x2c702c700100d5e2, 0x2c722c7201010001,
  0x2c752c7501010001, 0x2c7e2c7f0100d5c1, 0x2c802ce202010001, 0x2ceb2ced02010001, 0x2cf22cf201010001, 0xa640a66c02010001,
  0xa680a69a02010001, 0xa722a72e02010001, 0xa732a76e02010001, 0xa779a77b02010001, 0xa77da77d010075fc, 0xa77ea78602010001,
  0xa78ba78b01010001, 0xa78da78d01005ad8, 0xa790a79202010001, 0xa796a7a802010001, 0xa7aaa7aa01005abc, 0xa7aba7ab01005ab1,
  0xa7aca7ac01005ab5, 0xa7ada7ad01005abf, 0xa7aea7ae01005abc, 0xa7b0a7b001005aee, 0xa7b1a7b101005ad6, 0xa7b2a7b201005aeb,
  0xa7b3a7b3010103a0, 0xa7b4a7c202010001, 0xa7c4a7c40100ffd0, 0xa7c5a7c501005abd, 0xa7c6a7c6010075c8, 0xa7c7a7c902010001,
  0xa7cba7cb01005a99, 0xa7cca7da02010001, 0xa7dca7dc010059bf, 0xa7f5a7f501010001, 0xff21ff3a01010020
]

private def bmpLowerMulti : Nat → Option String
  | 0x130 => some (String.ofList [Char.ofNat 0x69, Char.ofNat 0x307])
  | _ => none

private def applyBmpRuns (runs : Array UInt64) (c : Char) : Char := Id.run do
  let cp := c.toNat
  if cp > 0xFFFF then return c
  for w in runs do
    let hi := ((w >>> 32) &&& 0xFFFF).toNat
    if cp ≤ hi then
      let lo := ((w >>> 48) &&& 0xFFFF).toNat
      if lo ≤ cp then
        let step := ((w >>> 24) &&& 0xFF).toNat
        if step == 1 || (cp - lo) % step == 0 then
          let delta := (w &&& 0xFFFFFF).toNat
          return Char.ofNat ((cp + delta) - 65536)
      return c
  return c

private def applyAstralUpper (c : Char) : Char :=
  let cp := c.toNat
  if cp < 66600 || cp > 125251 then c
  else if 66600 ≤ cp && cp ≤ 66639 then Char.ofNat (cp - 40)
  else if 66776 ≤ cp && cp ≤ 66811 then Char.ofNat (cp - 40)
  else if 66967 ≤ cp && cp ≤ 66977 then Char.ofNat (cp - 39)
  else if 66979 ≤ cp && cp ≤ 66993 then Char.ofNat (cp - 39)
  else if 66995 ≤ cp && cp ≤ 67001 then Char.ofNat (cp - 39)
  else if 67003 ≤ cp && cp ≤ 67004 then Char.ofNat (cp - 39)
  else if 68800 ≤ cp && cp ≤ 68850 then Char.ofNat (cp - 64)
  else if 68976 ≤ cp && cp ≤ 68997 then Char.ofNat (cp - 32)
  else if 71872 ≤ cp && cp ≤ 71903 then Char.ofNat (cp - 32)
  else if 93792 ≤ cp && cp ≤ 93823 then Char.ofNat (cp - 32)
  else if 93883 ≤ cp && cp ≤ 93907 then Char.ofNat (cp - 27)
  else if 125218 ≤ cp && cp ≤ 125251 then Char.ofNat (cp - 34)
  else c

private def applyAstralLower (c : Char) : Char :=
  let cp := c.toNat
  if cp < 66560 || cp > 125217 then c
  else if 66560 ≤ cp && cp ≤ 66599 then Char.ofNat (cp + 40)
  else if 66736 ≤ cp && cp ≤ 66771 then Char.ofNat (cp + 40)
  else if 66928 ≤ cp && cp ≤ 66938 then Char.ofNat (cp + 39)
  else if 66940 ≤ cp && cp ≤ 66954 then Char.ofNat (cp + 39)
  else if 66956 ≤ cp && cp ≤ 66962 then Char.ofNat (cp + 39)
  else if 66964 ≤ cp && cp ≤ 66965 then Char.ofNat (cp + 39)
  else if 68736 ≤ cp && cp ≤ 68786 then Char.ofNat (cp + 64)
  else if 68944 ≤ cp && cp ≤ 68965 then Char.ofNat (cp + 32)
  else if 71840 ≤ cp && cp ≤ 71871 then Char.ofNat (cp + 32)
  else if 93760 ≤ cp && cp ≤ 93791 then Char.ofNat (cp + 32)
  else if 93856 ≤ cp && cp ≤ 93880 then Char.ofNat (cp + 27)
  else if 125184 ≤ cp && cp ≤ 125217 then Char.ofNat (cp + 34)
  else c

private def casedExtraRanges : Array UInt64 := #[
  0x0000aa0000aa, 0x0000ba0000ba, 0x000138000138, 0x00018d00018d, 0x0001aa0001ab, 0x0001ba0001ba, 0x0001be0001be, 0x000221000221,
  0x000234000239, 0x000255000255, 0x000258000258, 0x00025a00025a, 0x00025d00025f, 0x000262000262, 0x000267000267, 0x00026d00026e,
  0x000270000270, 0x000273000274, 0x00027600027c, 0x00027e00027f, 0x000281000281, 0x000284000286, 0x00028d000291, 0x000293000293,
  0x00029600029c, 0x00029f0002af, 0x0003d20003d4, 0x0003fc0003fc, 0x000560000560, 0x000588000588, 0x001d00001d2b, 0x001d6b001d77,
  0x001d7a001d7c, 0x001d7e001d8d, 0x001d8f001d9a, 0x001e9c001e9d, 0x001e9f001e9f, 0x002102002102, 0x002107002107, 0x00210a002113,
  0x002115002115, 0x00211900211d, 0x002124002124, 0x002128002128, 0x00212c00212d, 0x00212f002131, 0x002133002134, 0x002139002139,
  0x00213c00213f, 0x002145002149, 0x002c71002c71, 0x002c74002c74, 0x002c77002c7b, 0x002ce4002ce4, 0x00a73000a731, 0x00a77100a778,
  0x00a78e00a78e, 0x00a79500a795, 0x00a7af00a7af, 0x00a7fa00a7fa, 0x00ab3000ab52, 0x00ab5400ab5a, 0x00ab6000ab68, 0x01d40001d454,
  0x01d45601d49c, 0x01d49e01d49f, 0x01d4a201d4a2, 0x01d4a501d4a6, 0x01d4a901d4ac, 0x01d4ae01d4b9, 0x01d4bb01d4bb, 0x01d4bd01d4c3,
  0x01d4c501d505, 0x01d50701d50a, 0x01d50d01d514, 0x01d51601d51c, 0x01d51e01d539, 0x01d53b01d53e, 0x01d54001d544, 0x01d54601d546,
  0x01d54a01d550, 0x01d55201d6a5, 0x01d6a801d6c0, 0x01d6c201d6da, 0x01d6dc01d6fa, 0x01d6fc01d714, 0x01d71601d734, 0x01d73601d74e,
  0x01d75001d76e, 0x01d77001d788, 0x01d78a01d7a8, 0x01d7aa01d7c2, 0x01d7c401d7cb, 0x01df0001df09, 0x01df0b01df1e, 0x01df2501df2a,
  0x01f13001f149, 0x01f15001f169, 0x01f17001f189
]

private def caseIgnorableRanges : Array UInt64 := #[
  0x000027000027, 0x00002e00002e, 0x00003a00003a, 0x00005e00005e, 0x000060000060, 0x0000a80000a8, 0x0000ad0000ad, 0x0000af0000af,
  0x0000b40000b4, 0x0000b70000b8, 0x0002b000036f, 0x000374000375, 0x00037a00037a, 0x000384000385, 0x000387000387, 0x000483000489,
  0x000559000559, 0x00055f00055f, 0x0005910005bd, 0x0005bf0005bf, 0x0005c10005c2, 0x0005c40005c5, 0x0005c70005c7, 0x0005f40005f4,
  0x000600000605, 0x00061000061a, 0x00061c00061c, 0x000640000640, 0x00064b00065f, 0x000670000670, 0x0006d60006dd, 0x0006df0006e8,
  0x0006ea0006ed, 0x00070f00070f, 0x000711000711, 0x00073000074a, 0x0007a60007b0, 0x0007eb0007f5, 0x0007fa0007fa, 0x0007fd0007fd,
  0x00081600082d, 0x00085900085b, 0x000888000888, 0x000890000891, 0x00089700089f, 0x0008c9000902, 0x00093a00093a, 0x00093c00093c,
  0x000941000948, 0x00094d00094d, 0x000951000957, 0x000962000963, 0x000971000971, 0x000981000981, 0x0009bc0009bc, 0x0009c10009c4,
  0x0009cd0009cd, 0x0009e20009e3, 0x0009fe0009fe, 0x000a01000a02, 0x000a3c000a3c, 0x000a41000a42, 0x000a47000a48, 0x000a4b000a4d,
  0x000a51000a51, 0x000a70000a71, 0x000a75000a75, 0x000a81000a82, 0x000abc000abc, 0x000ac1000ac5, 0x000ac7000ac8, 0x000acd000acd,
  0x000ae2000ae3, 0x000afa000aff, 0x000b01000b01, 0x000b3c000b3c, 0x000b3f000b3f, 0x000b41000b44, 0x000b4d000b4d, 0x000b55000b56,
  0x000b62000b63, 0x000b82000b82, 0x000bc0000bc0, 0x000bcd000bcd, 0x000c00000c00, 0x000c04000c04, 0x000c3c000c3c, 0x000c3e000c40,
  0x000c46000c48, 0x000c4a000c4d, 0x000c55000c56, 0x000c62000c63, 0x000c81000c81, 0x000cbc000cbc, 0x000cbf000cbf, 0x000cc6000cc6,
  0x000ccc000ccd, 0x000ce2000ce3, 0x000d00000d01, 0x000d3b000d3c, 0x000d41000d44, 0x000d4d000d4d, 0x000d62000d63, 0x000d81000d81,
  0x000dca000dca, 0x000dd2000dd4, 0x000dd6000dd6, 0x000e31000e31, 0x000e34000e3a, 0x000e46000e4e, 0x000eb1000eb1, 0x000eb4000ebc,
  0x000ec6000ec6, 0x000ec8000ece, 0x000f18000f19, 0x000f35000f35, 0x000f37000f37, 0x000f39000f39, 0x000f71000f7e, 0x000f80000f84,
  0x000f86000f87, 0x000f8d000f97, 0x000f99000fbc, 0x000fc6000fc6, 0x00102d001030, 0x001032001037, 0x00103900103a, 0x00103d00103e,
  0x001058001059, 0x00105e001060, 0x001071001074, 0x001082001082, 0x001085001086, 0x00108d00108d, 0x00109d00109d, 0x0010fc0010fc,
  0x00135d00135f, 0x001712001714, 0x001732001733, 0x001752001753, 0x001772001773, 0x0017b40017b5, 0x0017b70017bd, 0x0017c60017c6,
  0x0017c90017d3, 0x0017d70017d7, 0x0017dd0017dd, 0x00180b00180f, 0x001843001843, 0x001885001886, 0x0018a90018a9, 0x001920001922,
  0x001927001928, 0x001932001932, 0x00193900193b, 0x001a17001a18, 0x001a1b001a1b, 0x001a56001a56, 0x001a58001a5e, 0x001a60001a60,
  0x001a62001a62, 0x001a65001a6c, 0x001a73001a7c, 0x001a7f001a7f, 0x001aa7001aa7, 0x001ab0001add, 0x001ae0001aeb, 0x001b00001b03,
  0x001b34001b34, 0x001b36001b3a, 0x001b3c001b3c, 0x001b42001b42, 0x001b6b001b73, 0x001b80001b81, 0x001ba2001ba5, 0x001ba8001ba9,
  0x001bab001bad, 0x001be6001be6, 0x001be8001be9, 0x001bed001bed, 0x001bef001bf1, 0x001c2c001c33, 0x001c36001c37, 0x001c78001c7d,
  0x001cd0001cd2, 0x001cd4001ce0, 0x001ce2001ce8, 0x001ced001ced, 0x001cf4001cf4, 0x001cf8001cf9, 0x001d2c001d6a, 0x001d78001d78,
  0x001d9b001dff, 0x001fbd001fbd, 0x001fbf001fc1, 0x001fcd001fcf, 0x001fdd001fdf, 0x001fed001fef, 0x001ffd001ffe, 0x00200b00200f,
  0x002018002019, 0x002024002024, 0x002027002027, 0x00202a00202e, 0x002060002064, 0x00206600206f, 0x002071002071, 0x00207f00207f,
  0x00209000209c, 0x0020d00020f0, 0x002c7c002c7d, 0x002cef002cf1, 0x002d6f002d6f, 0x002d7f002d7f, 0x002de0002dff, 0x002e2f002e2f,
  0x003005003005, 0x00302a00302d, 0x003031003035, 0x00303b00303b, 0x00309900309e, 0x0030fc0030fe, 0x00a01500a015, 0x00a4f800a4fd,
  0x00a60c00a60c, 0x00a66f00a672, 0x00a67400a67d, 0x00a67f00a67f, 0x00a69c00a69f, 0x00a6f000a6f1, 0x00a70000a721, 0x00a77000a770,
  0x00a78800a78a, 0x00a7f100a7f4, 0x00a7f800a7f9, 0x00a80200a802, 0x00a80600a806, 0x00a80b00a80b, 0x00a82500a826, 0x00a82c00a82c,
  0x00a8c400a8c5, 0x00a8e000a8f1, 0x00a8ff00a8ff, 0x00a92600a92d, 0x00a94700a951, 0x00a98000a982, 0x00a9b300a9b3, 0x00a9b600a9b9,
  0x00a9bc00a9bd, 0x00a9cf00a9cf, 0x00a9e500a9e6, 0x00aa2900aa2e, 0x00aa3100aa32, 0x00aa3500aa36, 0x00aa4300aa43, 0x00aa4c00aa4c,
  0x00aa7000aa70, 0x00aa7c00aa7c, 0x00aab000aab0, 0x00aab200aab4, 0x00aab700aab8, 0x00aabe00aabf, 0x00aac100aac1, 0x00aadd00aadd,
  0x00aaec00aaed, 0x00aaf300aaf4, 0x00aaf600aaf6, 0x00ab5b00ab5f, 0x00ab6900ab6b, 0x00abe500abe5, 0x00abe800abe8, 0x00abed00abed,
  0x00fb1e00fb1e, 0x00fbb200fbc2, 0x00fe0000fe0f, 0x00fe1300fe13, 0x00fe2000fe2f, 0x00fe5200fe52, 0x00fe5500fe55, 0x00feff00feff,
  0x00ff0700ff07, 0x00ff0e00ff0e, 0x00ff1a00ff1a, 0x00ff3e00ff3e, 0x00ff4000ff40, 0x00ff7000ff70, 0x00ff9e00ff9f, 0x00ffe300ffe3,
  0x00fff900fffb, 0x0101fd0101fd, 0x0102e00102e0, 0x01037601037a, 0x010780010785, 0x0107870107b0, 0x0107b20107ba, 0x010a01010a03,
  0x010a05010a06, 0x010a0c010a0f, 0x010a38010a3a, 0x010a3f010a3f, 0x010ae5010ae6, 0x010d24010d27, 0x010d4e010d4e, 0x010d69010d6d,
  0x010d6f010d6f, 0x010eab010eac, 0x010ec5010ec5, 0x010efa010eff, 0x010f46010f50, 0x010f82010f85, 0x011001011001, 0x011038011046,
  0x011070011070, 0x011073011074, 0x01107f011081, 0x0110b30110b6, 0x0110b90110ba, 0x0110bd0110bd, 0x0110c20110c2, 0x0110cd0110cd,
  0x011100011102, 0x01112701112b, 0x01112d011134, 0x011173011173, 0x011180011181, 0x0111b60111be, 0x0111c90111cc, 0x0111cf0111cf,
  0x01122f011231, 0x011234011234, 0x011236011237, 0x01123e01123e, 0x011241011241, 0x0112df0112df, 0x0112e30112ea, 0x011300011301,
  0x01133b01133c, 0x011340011340, 0x01136601136c, 0x011370011374, 0x0113bb0113c0, 0x0113ce0113ce, 0x0113d00113d0, 0x0113d20113d2,
  0x0113e10113e2, 0x01143801143f, 0x011442011444, 0x011446011446, 0x01145e01145e, 0x0114b30114b8, 0x0114ba0114ba, 0x0114bf0114c0,
  0x0114c20114c3, 0x0115b20115b5, 0x0115bc0115bd, 0x0115bf0115c0, 0x0115dc0115dd, 0x01163301163a, 0x01163d01163d, 0x01163f011640,
  0x0116ab0116ab, 0x0116ad0116ad, 0x0116b00116b5, 0x0116b70116b7, 0x01171d01171d, 0x01171f01171f, 0x011722011725, 0x01172701172b,
  0x01182f011837, 0x01183901183a, 0x01193b01193c, 0x01193e01193e, 0x011943011943, 0x0119d40119d7, 0x0119da0119db, 0x0119e00119e0,
  0x011a01011a0a, 0x011a33011a38, 0x011a3b011a3e, 0x011a47011a47, 0x011a51011a56, 0x011a59011a5b, 0x011a8a011a96, 0x011a98011a99,
  0x011b60011b60, 0x011b62011b64, 0x011b66011b66, 0x011c30011c36, 0x011c38011c3d, 0x011c3f011c3f, 0x011c92011ca7, 0x011caa011cb0,
  0x011cb2011cb3, 0x011cb5011cb6, 0x011d31011d36, 0x011d3a011d3a, 0x011d3c011d3d, 0x011d3f011d45, 0x011d47011d47, 0x011d90011d91,
  0x011d95011d95, 0x011d97011d97, 0x011dd9011dd9, 0x011ef3011ef4, 0x011f00011f01, 0x011f36011f3a, 0x011f40011f40, 0x011f42011f42,
  0x011f5a011f5a, 0x013430013440, 0x013447013455, 0x01611e016129, 0x01612d01612f, 0x016af0016af4, 0x016b30016b36, 0x016b40016b43,
  0x016d40016d42, 0x016d6b016d6c, 0x016f4f016f4f, 0x016f8f016f9f, 0x016fe0016fe1, 0x016fe3016fe4, 0x016ff2016ff3, 0x01aff001aff3,
  0x01aff501affb, 0x01affd01affe, 0x01bc9d01bc9e, 0x01bca001bca3, 0x01cf0001cf2d, 0x01cf3001cf46, 0x01d16701d169, 0x01d17301d182,
  0x01d18501d18b, 0x01d1aa01d1ad, 0x01d24201d244, 0x01da0001da36, 0x01da3b01da6c, 0x01da7501da75, 0x01da8401da84, 0x01da9b01da9f,
  0x01daa101daaf, 0x01e00001e006, 0x01e00801e018, 0x01e01b01e021, 0x01e02301e024, 0x01e02601e02a, 0x01e03001e06d, 0x01e08f01e08f,
  0x01e13001e13d, 0x01e2ae01e2ae, 0x01e2ec01e2ef, 0x01e4eb01e4ef, 0x01e5ee01e5ef, 0x01e6e301e6e3, 0x01e6e601e6e6, 0x01e6ee01e6ef,
  0x01e6f501e6f5, 0x01e6ff01e6ff, 0x01e8d001e8d6, 0x01e94401e94b, 0x01f3fb01f3ff, 0x0e00010e0001, 0x0e00200e007f, 0x0e01000e01ef
]

private def inRanges24 (ranges : Array UInt64) (cp : Nat) : Bool := Id.run do
  for w in ranges do
    let hi := (w &&& 0xFFFFFF).toNat
    if cp ≤ hi then
      let lo := ((w >>> 24) &&& 0xFFFFFF).toNat
      return lo ≤ cp
  return false

private def utf16ToCodePoints (u : Array UInt16) : Array UInt32 := Id.run do
  let mut out : Array UInt32 := Array.mkEmpty u.size
  let mut i : Nat := 0
  while i < u.size do
    let w1 := u[i]!.toUInt32
    if 0xD800 ≤ w1 && w1 ≤ 0xDBFF && i + 1 < u.size then
      let w2 := u[i + 1]!.toUInt32
      if 0xDC00 ≤ w2 && w2 ≤ 0xDFFF then
        let cp := (0x10000 : UInt32) + (((w1 - 0xD800) <<< 10) ||| (w2 - 0xDC00))
        out := out.push cp
        i := i + 2
      else
        out := out.push w1
        i := i + 1
    else
      out := out.push w1
      i := i + 1
  return out

private def pushCodePointUtf16 (out : Array UInt16) (cp : Nat) : Array UInt16 :=
  if cp ≤ 0xFFFF then
    out.push cp.toUInt16
  else
    let adj := cp - 0x10000
    let hi := (0xD800 + (adj >>> 10)).toUInt16
    let lo := (0xDC00 + (adj &&& 0x3FF)).toUInt16
    (out.push hi).push lo

private def pushStringUtf16 (out : Array UInt16) (s : String) : Array UInt16 := Id.run do
  let mut acc := out
  for c in s.toList do
    acc := pushCodePointUtf16 acc c.toNat
  return acc

private def isCpCaseIgnorable (cp : UInt32) : Bool :=
  if 0xD800 ≤ cp && cp ≤ 0xDFFF then false
  else inRanges24 caseIgnorableRanges cp.toNat

private def isCpCased (cp : UInt32) : Bool :=
  if 0xD800 ≤ cp && cp ≤ 0xDFFF then false
  else
    let n := cp.toNat
    let c := Char.ofNat n
    (bmpUpperMulti n).isSome || (bmpLowerMulti n).isSome ||
    applyBmpRuns bmpUpperRuns c != c || applyBmpRuns bmpLowerRuns c != c ||
    applyAstralUpper c != c || applyAstralLower c != c ||
    inRanges24 casedExtraRanges n

private def hasPrevCasedCp (arr : Array UInt32) (idx : Nat) : Bool := Id.run do
  let mut k := idx
  while k > 0 do
    k := k - 1
    let cp := arr[k]!
    if !isCpCaseIgnorable cp then
      return isCpCased cp
  return false

private def hasNextCasedCp (arr : Array UInt32) (start : Nat) : Bool := Id.run do
  let mut k := start
  while k < arr.size do
    let cp := arr[k]!
    if !isCpCaseIgnorable cp then
      return isCpCased cp
    k := k + 1
  return false

private def strToUpperStr (s : PString) : PString := Id.run do
  let cps := utf16ToCodePoints s.units
  let mut out : Array UInt16 := Array.mkEmpty s.units.size
  for cp in cps do
    if 0xD800 ≤ cp && cp ≤ 0xDFFF then
      out := out.push cp.toUInt16
    else
      let n := cp.toNat
      match bmpUpperMulti n with
      | some m => out := pushStringUtf16 out m
      | none =>
        let c := Char.ofNat n
        if n ≤ 0xFFFF then out := pushCodePointUtf16 out (applyBmpRuns bmpUpperRuns c).toNat
        else out := pushCodePointUtf16 out (applyAstralUpper c).toNat
  return ⟨out⟩

private def strToLowerStr (s : PString) : PString := Id.run do
  let cps := utf16ToCodePoints s.units
  let mut out : Array UInt16 := Array.mkEmpty s.units.size
  if !cps.any (fun cp => cp == 0x03A3) then
    for cp in cps do
      if 0xD800 ≤ cp && cp ≤ 0xDFFF then
        out := out.push cp.toUInt16
      else
        let n := cp.toNat
        match bmpLowerMulti n with
        | some m => out := pushStringUtf16 out m
        | none =>
          let c := Char.ofNat n
          if n ≤ 0xFFFF then out := pushCodePointUtf16 out (applyBmpRuns bmpLowerRuns c).toNat
          else out := pushCodePointUtf16 out (applyAstralLower c).toNat
    return ⟨out⟩
  else
    for i in [0:cps.size] do
      let cp := cps[i]!
      if 0xD800 ≤ cp && cp ≤ 0xDFFF then
        out := out.push cp.toUInt16
      else if cp == 0x03A3 then
        if hasPrevCasedCp cps i && !hasNextCasedCp cps (i + 1) then
          out := out.push 0x03C2
        else
          out := out.push 0x03C3
      else
        let n := cp.toNat
        match bmpLowerMulti n with
        | some m => out := pushStringUtf16 out m
        | none =>
          let c := Char.ofNat n
          if n ≤ 0xFFFF then out := pushCodePointUtf16 out (applyBmpRuns bmpLowerRuns c).toNat
          else out := pushCodePointUtf16 out (applyAstralLower c).toNat
    return ⟨out⟩

private def strIsNumberFn (s : PString) : Except DynErr Bool :=
  match s.toAsciiString?.bind parsePyretNumStr? with
  | none => .ok false
  | some (.ok _) => .ok true
  | some (.error err) => .error err

private def strToCodePointFn (s : PString) : Except DynErr NumVal :=
  if s.units.size != 1 then .error .invalidCodePoint
  else .ok (mkExact (Int.ofNat s.units[0]!.toNat) 1)

private def strFromCodePointFn (nv : NumVal) : Except DynErr PString :=
  match exactInt? nv with
  | none => .error .nonInteger
  | some c =>
    if c < 0 || c > 65535 then .error .invalidCodePoint
    else .ok ⟨#[c.toNat.toUInt16]⟩

private def strParseNumFn (s : PString) : Except DynErr NumVal :=
  match s.toAsciiString?.bind parsePyretNumStr? with
  | some res => res
  | none => .error .domainError

private def identicalFn (Δ : Adts) (v1 v2 : Expr) : Except DynErr Bool :=
  let u1 := peelWrappers v1
  let u2 := peelWrappers v2
  if isFuncVal u1 && isFuncVal u2 then .error .equalityFailure
  else if isMethVal u1 && isMethVal u2 then .error .equalityFailure
  else match u1, u2 with
    | .lit (.num (.rough _)), .lit (.num (.rough _)) => .error .equalityFailure
    | .lit (.num (.rough _)), .lit (.num (.exact _ _)) => .ok false
    | .lit (.num (.exact _ _)), .lit (.num (.rough _)) => .ok false
    | .lit (.num (.exact n1 d1)), .lit (.num (.exact n2 d2)) => .ok (mkExact n1 d1 == mkExact n2 d2)
    | .lit (.str s1), .lit (.str s2) => .ok (s1 == s2)
    | .lit (.bool b1), .lit (.bool b2) => .ok (b1 == b2)
    | .lit .nothing, .lit .nothing => .ok true
    | .tuple (some id1) _, .tuple (some id2) _ => .ok (id1 == id2)
    | .record (some id1) _, .record (some id2) _ => .ok (id1 == id2)
    | .rowLit (some id1) _, .rowLit (some id2) _ => .ok (id1 == id2)
    | .tableLit (some id1) _ _ _, .tableLit (some id2) _ _ _ => .ok (id1 == id2)
    | .refVal l1, .refVal l2 => .ok (l1 == l2)
    | .arrVal l1, .arrVal l2 => .ok (l1 == l2)
    | .adtCtor a1 c1 _ (some id1) _, .adtCtor a2 c2 _ (some id2) _ =>
      if a1 != a2 || c1 != c2 then .ok false
      else if ((Δ[a1]?.bind (fun d => d.variants[c1]?)).map (·.isSingleton)) == some true then .ok true
      else .ok (id1 == id2)
    | _, _ => .ok false

inductive EqAns where
  | eqTrue
  | eqFalse
  | eqUnknown
  deriving Repr, DecidableEq, BEq, Inhabited

private def combineEq : EqAns → EqAns → EqAns
  | .eqFalse, _ => .eqFalse
  | _, .eqFalse => .eqFalse
  | .eqTrue, x => x
  | .eqUnknown, .eqTrue => .eqUnknown
  | .eqUnknown, .eqUnknown => .eqUnknown

private def eqAnsToBool : EqAns → Except DynErr Bool
  | .eqTrue => .ok true
  | .eqFalse => .ok false
  | .eqUnknown => .error .equalityFailure

def lookupExprField : List (PString × Expr) → PString → Option Expr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupExprField rest k

def sameRecordKeySet (fs1 fs2 : List (PString × Expr)) : Bool :=
  fs1.length == fs2.length &&
  fs1.all (fun (k, _) => (lookupExprField fs2 k).isSome) &&
  fs2.all (fun (k, _) => (lookupExprField fs1 k).isSome)

private def eqValLoop (numLeaf : NumVal → NumVal → Except DynErr EqAns) :
    Nat → Expr → Expr → Except DynErr EqAns
  | 0, _, _ => .ok .eqFalse
  | fuel + 1, v1, v2 =>
    let u1 := peelWrappers v1
    let u2 := peelWrappers v2
    if isFuncVal u1 && isFuncVal u2 then .ok .eqUnknown
    else if isMethVal u1 && isMethVal u2 then .ok .eqUnknown
    else match u1, u2 with
      | .lit (.num n1), .lit (.num n2) => numLeaf n1 n2
      | .lit (.str s1), .lit (.str s2) => .ok (if s1 == s2 then .eqTrue else .eqFalse)
      | .lit (.bool b1), .lit (.bool b2) => .ok (if b1 == b2 then .eqTrue else .eqFalse)
      | .lit .nothing, .lit .nothing => .ok .eqTrue
      | .tuple id1? es1, .tuple id2? es2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if es1.length != es2.length then .ok .eqFalse
        else
          (es1.zip es2).foldlM (fun acc (a, b) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValLoop numLeaf fuel a b
              pure (combineEq acc r)) .eqTrue
      | .record id1? fs1, .record id2? fs2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if !sameRecordKeySet fs1 fs2 then .ok .eqFalse
        else
          fs1.foldlM (fun acc (k, a) =>
            if acc == .eqFalse then pure .eqFalse
            else
              match lookupExprField fs2 k with
              | none => .ok .eqFalse
              | some b => do
                let r ← eqValLoop numLeaf fuel a b
                pure (combineEq acc r)) .eqTrue
      | .adtCtor a1 c1 _ id1? args1, .adtCtor a2 c2 _ id1_2? args2 =>
        if a1 != a2 || c1 != c2 || args1.length != args2.length then .ok .eqFalse
        else if id1?.isSome && id1? == id1_2? then .ok .eqTrue
        else
          (args1.zip args2).foldlM (fun acc (a, b) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValLoop numLeaf fuel a b
              pure (combineEq acc r)) .eqTrue
      | .rowLit id1? fs1, .rowLit id2? fs2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if fs1.map Prod.fst != fs2.map Prod.fst then .ok .eqFalse
        else
          (fs1.zip fs2).foldlM (fun acc ((_, a), (_, b)) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValLoop numLeaf fuel a b
              pure (combineEq acc r)) .eqTrue
      | .tableLit id1? cols1 _ rows1, .tableLit id2? cols2 _ rows2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if cols1 != cols2 || rows1.length != rows2.length then .ok .eqFalse
        else
          (rows1.zip rows2).foldlM (fun acc (r1, r2) =>
            if acc == .eqFalse then pure .eqFalse
            else if r1.length != r2.length then .ok .eqFalse
            else
              (r1.zip r2).foldlM (fun racc (a, b) =>
                if racc == .eqFalse then pure .eqFalse
                else do
                  let r ← eqValLoop numLeaf fuel a b
                  pure (combineEq racc r)) acc) .eqTrue
      | .refVal l1, .refVal l2 => .ok (if l1 == l2 then .eqTrue else .eqFalse)
      | .arrVal l1, .arrVal l2 => .ok (if l1 == l2 then .eqTrue else .eqFalse)
      | _, _ => .ok .eqFalse

private def eqValNowLoop (σ : Store) (numLeaf : NumVal → NumVal → Except DynErr EqAns) :
    Nat → List (Nat × Nat) → Expr → Expr → Except DynErr EqAns
  | 0, _, _, _ => .ok .eqFalse
  | fuel + 1, seenPairs, v1, v2 =>
    let u1 := peelWrappers v1
    let u2 := peelWrappers v2
    if isFuncVal u1 && isFuncVal u2 then .ok .eqUnknown
    else if isMethVal u1 && isMethVal u2 then .ok .eqUnknown
    else match u1, u2 with
      | .lit (.num n1), .lit (.num n2) => numLeaf n1 n2
      | .lit (.str s1), .lit (.str s2) => .ok (if s1 == s2 then .eqTrue else .eqFalse)
      | .lit (.bool b1), .lit (.bool b2) => .ok (if b1 == b2 then .eqTrue else .eqFalse)
      | .lit .nothing, .lit .nothing => .ok .eqTrue
      | .refVal l1, .refVal l2 =>
        if l1 == l2 || seenPairs.contains (l1, l2) then .ok .eqTrue
        else
          match σ[l1]?, σ[l2]? with
          | some (.refCell _ none), _ => .error .uninitialized
          | _, some (.refCell _ none) => .error .uninitialized
          | some (.refCell _ (some a1)), some (.refCell _ (some a2)) =>
            eqValNowLoop σ numLeaf fuel ((l1, l2) :: seenPairs) a1 a2
          | _, _ => .ok .eqFalse
      | .arrVal l1, .arrVal l2 =>
        if l1 == l2 || seenPairs.contains (l1, l2) then .ok .eqTrue
        else
          match σ[l1]?, σ[l2]? with
          | some (.arrCell _ es1), some (.arrCell _ es2) =>
            if es1.length != es2.length then .ok .eqFalse
            else
              let seen' := (l1, l2) :: seenPairs
              (es1.zip es2).foldlM (fun acc (a, b) =>
                if acc == .eqFalse then pure .eqFalse
                else do
                  let r ← eqValNowLoop σ numLeaf fuel seen' a b
                  pure (combineEq acc r)) .eqTrue
          | _, _ => .ok .eqFalse
      | .tuple id1? es1, .tuple id2? es2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if es1.length != es2.length then .ok .eqFalse
        else
          (es1.zip es2).foldlM (fun acc (a, b) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
              pure (combineEq acc r)) .eqTrue
      | .record id1? fs1, .record id2? fs2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if !sameRecordKeySet fs1 fs2 then .ok .eqFalse
        else
          fs1.foldlM (fun acc (k, a) =>
            if acc == .eqFalse then pure .eqFalse
            else
              match lookupExprField fs2 k with
              | none => .ok .eqFalse
              | some b => do
                let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
                pure (combineEq acc r)) .eqTrue
      | .adtCtor a1 c1 _ id1? args1, .adtCtor a2 c2 _ id2? args2 =>
        if a1 != a2 || c1 != c2 || args1.length != args2.length then .ok .eqFalse
        else if id1?.isSome && id1? == id2? then .ok .eqTrue
        else
          (args1.zip args2).foldlM (fun acc (a, b) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
              pure (combineEq acc r)) .eqTrue
      | .rowLit id1? fs1, .rowLit id2? fs2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if fs1.map Prod.fst != fs2.map Prod.fst then .ok .eqFalse
        else
          (fs1.zip fs2).foldlM (fun acc ((_, a), (_, b)) =>
            if acc == .eqFalse then pure .eqFalse
            else do
              let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
              pure (combineEq acc r)) .eqTrue
      | .tableLit id1? cols1 _ rows1, .tableLit id2? cols2 _ rows2 =>
        if id1?.isSome && id1? == id2? then .ok .eqTrue
        else if cols1 != cols2 || rows1.length != rows2.length then .ok .eqFalse
        else
          (rows1.zip rows2).foldlM (fun acc (r1, r2) =>
            if acc == .eqFalse then pure .eqFalse
            else if r1.length != r2.length then .ok .eqFalse
            else
              (r1.zip r2).foldlM (fun racc (a, b) =>
                if racc == .eqFalse then pure .eqFalse
                else do
                  let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
                  pure (combineEq racc r)) acc) .eqTrue
      | _, _ => .ok .eqFalse

def equalAlwaysLeaf : NumVal → NumVal → Except DynErr EqAns
  | .rough _, _ => .ok .eqUnknown
  | _, .rough _ => .ok .eqUnknown
  | .exact n1 d1, .exact n2 d2 => .ok (if mkExact n1 d1 == mkExact n2 d2 then .eqTrue else .eqFalse)

mutual
private def valDepth : Expr → Nat
  | .fold _ e => valDepth e + 1
  | .tyLam e => valDepth e + 1
  | .keyLam _ e => valDepth e + 1
  | .rowLam _ e => valDepth e + 1
  | .tuple _ es => valDepthList es + 1
  | .record _ fs => valDepthFields fs + 1
  | .rowLit _ fs => valDepthFields fs + 1
  | .tableLit _ _ _ rs => valDepthRows rs + 1
  | .adtCtor _ _ _ _ es => valDepthList es + 1
  | _ => 1

private def valDepthList : List Expr → Nat
  | [] => 1
  | e :: es => Nat.max (valDepth e) (valDepthList es)

private def valDepthFields : List (PString × Expr) → Nat
  | [] => 1
  | (_, e) :: fs => Nat.max (valDepth e) (valDepthFields fs)

private def valDepthRows : List (List Expr) → Nat
  | [] => 1
  | r :: rs => Nat.max (valDepthList r) (valDepthRows rs)
end

private def cellDepth : StoreCell → Nat
  | .refCell _ none => 1
  | .refCell _ (some e) => valDepth e + 1
  | .arrCell _ es => valDepthList es + 1

private def maxStoreDepth : Store → Nat
  | [] => 1
  | c :: cs => Nat.max (cellDepth c) (maxStoreDepth cs)

private def nowEqFuel (σ : Store) (v1 v2 : Expr) : Nat :=
  (σ.length + 2) * (σ.length + 2) * (maxStoreDepth σ + valDepth v1 + valDepth v2 + 4)

private def equalAlwaysFn (v1 v2 : Expr) : Except DynErr Bool := do
  let ans ← eqValLoop equalAlwaysLeaf (valDepth v1 + valDepth v2 + 2) v1 v2
  eqAnsToBool ans

private def valOrderCmpLoop : Nat → Expr → Expr → Except DynErr Ordering
  | 0, _, _ => .error .domainError
  | fuel + 1, v1, v2 =>
    match peelWrappers v1, peelWrappers v2 with
    | .lit (.num n1), .lit (.num n2) =>
      .ok (if numLtBool n1 n2 then .lt else if numGtBool n1 n2 then .gt else .eq)
    | .lit (.str s1), .lit (.str s2) =>
      .ok (PString.cmp s1 s2)
    | .lit (.bool b1), .lit (.bool b2) =>
      .ok (if b1 == b2 then .eq else if !b1 && b2 then .lt else .gt)
    | .tuple _ es1, .tuple _ es2 =>
      if es1.length != es2.length then .error .domainError
      else
        (es1.zip es2).foldlM (fun acc (a, b) => do
          let r ← valOrderCmpLoop fuel a b
          pure (if acc == .eq then r else acc)) .eq
    | _, _ => .error .domainError

private def valLtFn (v1 v2 : Expr) : Except DynErr Bool := do
  let ord ← valOrderCmpLoop (valDepth v1 + valDepth v2 + 2) v1 v2
  pure (ord == .lt)

private def valGtFn (v1 v2 : Expr) : Except DynErr Bool := do
  let ord ← valOrderCmpLoop (valDepth v1 + valDepth v2 + 2) v1 v2
  pure (ord == .gt)

private def equalNowFn (σ : Store) (v1 v2 : Expr) : Except DynErr Bool := do
  let ans ← eqValNowLoop σ equalAlwaysLeaf (nowEqFuel σ v1 v2) [] v1 v2
  eqAnsToBool ans

private def withinAlwaysValWith (numCmp : NumVal → NumVal → NumVal → Except DynErr Bool)
    (tol : NumVal) (v1 v2 : Expr) : Except DynErr Bool := do
  if numIsNeg tol then .error .domainError
  else
    let leaf (n1 n2 : NumVal) : Except DynErr EqAns :=
      match numCmp tol n1 n2 with
      | .ok true => .ok .eqTrue
      | .ok false => .ok .eqFalse
      | .error .equalityFailure => .ok .eqUnknown
      | .error e => .error e
    let ans ← eqValLoop leaf (valDepth v1 + valDepth v2 + 2) v1 v2
    eqAnsToBool ans

private def withinValWith (σ : Store) (numCmp : NumVal → NumVal → NumVal → Except DynErr Bool)
    (tol : NumVal) (v1 v2 : Expr) : Except DynErr Bool := do
  if numIsNeg tol then .error .domainError
  else
    let leaf (n1 n2 : NumVal) : Except DynErr EqAns :=
      match numCmp tol n1 n2 with
      | .ok true => .ok .eqTrue
      | .ok false => .ok .eqFalse
      | .error .equalityFailure => .ok .eqUnknown
      | .error e => .error e
    let ans ← eqValNowLoop σ leaf (nowEqFuel σ v1 v2) [] v1 v2
    eqAnsToBool ans

private structure FmtSt where
  nextFrame : Nat := 0
  nextCid : Nat := 1
  assigned : List (Nat × Nat) := []

private def fmtHitCycle (prefixStr : String) (fid : Nat) (st : FmtSt) : PString × FmtSt :=
  match st.assigned.find? (fun p => p.1 == fid) with
  | some (_, cid) => (PString.ofString (prefixStr ++ toString cid ++ ">"), st)
  | none =>
    let cid := st.nextCid
    (PString.ofString (prefixStr ++ toString cid ++ ">"), { st with nextCid := cid + 1, assigned := (fid, cid) :: st.assigned })

private def fmtValLoop (Δ : Adts) (σ : Store) :
    Nat → Bool → Bool → List (Nat × Nat) → FmtSt → Expr → PString × FmtSt
  | 0, _, _, _, st, _ => ("<value>", st)
  | fuel + 1, isRepr, inAdtField, activeLocs, st, v =>
    let fmtList (rep : Bool) (inAdt : Bool) (act : List (Nat × Nat)) (s0 : FmtSt) (xs : List Expr) : List PString × FmtSt :=
      xs.foldl (fun (acc, curSt) e =>
        let (s, nextSt) := fmtValLoop Δ σ fuel rep inAdt act curSt e
        (acc ++ [s], nextSt)) ([], s0)
    let fmtFields (rep : Bool) (act : List (Nat × Nat)) (s0 : FmtSt) (fs : List (PString × Expr)) : List PString × FmtSt :=
      fs.foldl (fun (acc, curSt) (k, fv) =>
        let (s, nextSt) := fmtValLoop Δ σ fuel rep false act curSt fv
        (acc ++ [k ++ ": " ++ s], nextSt)) ([], s0)
    match peelWrappers v with
    | .lit (.num nv) => (PString.ofString (numToStringStr nv), st)
    | .lit (.str s) => (if isRepr then escapeWirePStringToPString s else s, st)
    | .lit (.bool true) => ("true", st)
    | .lit (.bool false) => ("false", st)
    | .lit .nothing => ("nothing", st)
    | .methVal _ _ => ("<method>", st)
    | .lam _ _ => ("<function>", st)
    | .recLam _ _ _ _ => ("<function>", st)
    | .refVal loc =>
      match activeLocs.find? (fun p => p.1 == loc) with
      | some (_, fid) => fmtHitCycle "<cyclic-ref-" fid st
      | none =>
        match σ[loc]? with
        | some (.refCell _ (some inner)) =>
          let fid := st.nextFrame
          let (innerStr, st') := fmtValLoop Δ σ fuel isRepr false ((loc, fid) :: activeLocs) { st with nextFrame := fid + 1 } inner
          (if isRepr && !inAdtField then "ref(" ++ innerStr ++ ")" else innerStr, st')
        | some (.refCell _ none) => ("<uninitialized-ref>", st)
        | _ => ("<ref>", st)
    | .arrVal loc =>
      match activeLocs.find? (fun p => p.1 == loc) with
      | some (_, fid) => fmtHitCycle "<cyclic-array-" fid st
      | none =>
        match σ[loc]? with
        | some (.arrCell _ es) =>
          let fid := st.nextFrame
          let (parts, st') := fmtList true false ((loc, fid) :: activeLocs) { st with nextFrame := fid + 1 } es
          ("[raw-array: " ++ PString.intercalate ", " parts ++ "]", st')
        | _ => ("[raw-array: ]", st)
    | .tuple _ es =>
      let (parts, st') := fmtList isRepr false activeLocs st es
      ("{ " ++ PString.intercalate "; " parts ++ " }", st')
    | .record _ fs =>
      let (parts, st') := fmtFields isRepr activeLocs st fs
      ("{" ++ PString.intercalate ", " parts ++ "}", st')
    | .rowLit _ fs =>
      let (parts, st') := fmtFields true activeLocs st fs
      ("row: " ++ PString.intercalate ", " parts, st')
    | .tableLit _ cols _ rows =>
      if rows.isEmpty then
        ("table: " ++ PString.intercalate ", " cols ++ " end", st)
      else
        let (rowLines, st') := rows.foldl (fun (acc, curSt) r =>
          let (cells, nextSt) := fmtList true false activeLocs curSt r
          (acc ++ ["  row: " ++ PString.intercalate ", " cells], nextSt)) ([], st)
        ("table: " ++ PString.intercalate ", " cols ++ "\n" ++ PString.intercalate "\n" rowLines ++ "\nend", st')
    | .adtCtor aIdx vIdx _ _ es =>
      let (vname, isSing) :=
        match Δ[aIdx]?.bind (fun d => d.variants[vIdx]?) with
        | some vd => (vd.name, vd.isSingleton)
        | none => (("variant" : PString), false)
      if isSing then (vname, st)
      else
        let (parts, st') := fmtList isRepr true activeLocs st es
        (vname ++ "(" ++ PString.intercalate ", " parts ++ ")", st')
    | _ => ("<function>", st)

def fmtVal (Δ : Adts) (σ : Store) (isRepr : Bool) (v : Expr) : PString :=
  (fmtValLoop Δ σ ((σ.length + 2) * (maxStoreDepth σ + valDepth v + 4)) isRepr false [] {} v).1

private def wrapNum (r : Except DynErr NumVal) : Except DynErr Expr :=
  r.map (fun v => .lit (.num v))

private def wrapStr (r : Except DynErr PString) : Except DynErr Expr :=
  r.map (fun v => .lit (.str v))

private def wrapBool (r : Except DynErr Bool) : Except DynErr Expr :=
  r.map (fun v => .lit (.bool v))

private def unaryNumNum (f : NumVal → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a)] => some (wrapNum (f a))
  | _ => none

private def binNumNum (f : NumVal → NumVal → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a), .lit (.num b)] => some (wrapNum (f a b))
  | _ => none

private def unaryNumBool (f : NumVal → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a)] => some (wrapBool (f a))
  | _ => none

private def binNumBool (f : NumVal → NumVal → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a), .lit (.num b)] => some (wrapBool (f a b))
  | _ => none

private def triNumBool (f : NumVal → NumVal → NumVal → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a), .lit (.num b), .lit (.num c)] => some (wrapBool (f a b c))
  | _ => none

private def unaryNumStr (f : NumVal → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a)] => some (wrapStr (f a))
  | _ => none

private def binNumStr (f : NumVal → NumVal → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a), .lit (.num b)] => some (wrapStr (f a b))
  | _ => none

private def unaryStrStr (f : PString → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapStr (f s))
  | _ => none

private def binStrStr (f : PString → PString → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapStr (f a b))
  | _ => none

private def triStrStr (f : PString → PString → PString → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b), .lit (.str c)] => some (wrapStr (f a b c))
  | _ => none

private def unaryStrNum (f : PString → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapNum (f s))
  | _ => none

private def binStrNum (f : PString → PString → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapNum (f a b))
  | _ => none

private def unaryStrBool (f : PString → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapBool (f s))
  | _ => none

private def binStrBool (f : PString → PString → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapBool (f a b))
  | _ => none

private def strNumStr (f : PString → NumVal → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s), .lit (.num n)] => some (wrapStr (f s n))
  | _ => none

private def strNumNumStr (f : PString → NumVal → NumVal → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s), .lit (.num a), .lit (.num b)] => some (wrapStr (f s a b))
  | _ => none

private def unaryBoolBool (f : Bool → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.bool b)] => some (wrapBool (f b))
  | _ => none

private def unaryTopStr (f : Expr → Except DynErr PString) : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (wrapStr (f v)) else none
  | _ => none

private def unaryTopBool (f : Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (wrapBool (f v)) else none
  | _ => none

private def unaryTopNothing : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (.ok (.lit .nothing)) else none
  | _ => none

private def strTopNothing : List Expr → Option (Except DynErr Expr)
  | [.lit (.str _), v] => if isVal v then some (.ok (.lit .nothing)) else none
  | _ => none

private def binTopBool (f : Expr → Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [v1, v2] => if isVal v1 && isVal v2 then some (wrapBool (f v1 v2)) else none
  | _ => none

private def numTopTopBool (f : NumVal → Expr → Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num n), v1, v2] => if isVal v1 && isVal v2 then some (wrapBool (f n v1 v2)) else none
  | _ => none

private def recStrBool (f : List (PString × Expr) → PString → Except DynErr Bool) :
    List Expr → Option (Except DynErr Expr)
  | [v, .lit (.str k)] =>
    match peelWrappers v with
    | .record (some _) fs => if isVal v then some (wrapBool (f fs k)) else none
    | _ => none
  | _ => none

private def hostPrimStep (arity : Nat) (args : List Expr) : Option (Except DynErr Expr) :=
  if args.length == arity && isValList args then some (.error .hostIO) else none

private def raiseFieldNotFoundStep : List Expr → Option (Except DynErr Expr)
  | [.lit (.str _)] => some (.error .fieldNotFound)
  | _ => none

private def raiseEqualityFailureStep : List Expr → Option (Except DynErr Expr)
  | [.lit (.str _)] => some (.error .equalityFailure)
  | _ => none

private def unmodeledHostPrimStep (arity : Nat) (args : List Expr) : Option (Except DynErr Expr) :=
  if args.length == arity && isValList args then some (.error .unmodeledHost) else none

def δ_step (Δ : Adts) (σ : Store) : Prim → List Expr → Option (Except DynErr Expr)
  | .numAdd => binNumNum numAddFn
  | .numSub => binNumNum numSubFn
  | .numMul => binNumNum numMulFn
  | .numDiv => binNumNum numDivFn
  | .numLt => binNumBool (fun a b => .ok (numLtBool a b))
  | .numLe => binNumBool (fun a b => .ok (numLeBool a b))
  | .numGt => binNumBool (fun a b => .ok (numGtBool a b))
  | .numGe => binNumBool (fun a b => .ok (numGeBool a b))
  | .numEqual => binNumBool numEqualFn
  | .numMax => binNumNum numMaxFn
  | .numMin => binNumNum numMinFn
  | .numAbs => unaryNumNum numAbsFn
  | .numSqr => unaryNumNum (fun a => numMulFn a a)
  | .numSqrt => unaryNumNum numSqrtFn
  | .numSin => unaryNumNum numSinFn
  | .numCos => unaryNumNum numCosFn
  | .numTan => unaryNumNum numTanFn
  | .numAsin => unaryNumNum numAsinFn
  | .numAcos => unaryNumNum numAcosFn
  | .numAtan => unaryNumNum numAtanFn
  | .numAtan2 => binNumNum numAtan2Fn
  | .numExp => unaryNumNum numExpFn
  | .numLog => unaryNumNum numLogFn
  | .numExpt => binNumNum numExptFn
  | .numModulo => binNumNum numModuloFn
  | .numRemainder => binNumNum numRemainderFn
  | .numFloor => unaryNumNum numFloorFn
  | .numCeiling => unaryNumNum numCeilingFn
  | .numTruncate => unaryNumNum numTruncateFn
  | .numRound => unaryNumNum numRoundFn
  | .numRoundEven => unaryNumNum numRoundEvenFn
  | .numFloorDigits => binNumNum (roundDigitsWith numFloorFn)
  | .numCeilingDigits => binNumNum (roundDigitsWith numCeilingFn)
  | .numTruncateDigits => binNumNum (roundDigitsWith numTruncateFn)
  | .numRoundDigits => binNumNum (roundDigitsWith numRoundFn)
  | .numRoundEvenDigits => binNumNum (roundDigitsWith numRoundEvenFn)
  | .numFloorPlace => binNumNum (roundPlaceWith numFloorFn)
  | .numCeilingPlace => binNumNum (roundPlaceWith numCeilingFn)
  | .numTruncatePlace => binNumNum (roundPlaceWith numTruncateFn)
  | .numRoundPlace => binNumNum (roundPlaceWith numRoundFn)
  | .numRoundEvenPlace => binNumNum (roundPlaceWith numRoundEvenFn)
  | .numExact => unaryNumNum numExactFn
  | .numToRoughnum => unaryNumNum numToRoughnumFn
  | .numToFixnum => unaryNumNum numToFixnumFn
  | .numIsInteger => unaryNumBool (fun a => .ok (exactInt? a |>.isSome))
  | .numIsRational => unaryNumBool (fun a => .ok (match a with | .exact _ _ => true | .rough _ => false))
  | .numIsRoughnum => unaryNumBool (fun a => .ok (match a with | .rough _ => true | .exact _ _ => false))
  | .numIsFixnum => unaryNumBool (fun a => .ok (numIsFixnumBool a))
  | .numIsPositive => unaryNumBool (fun a => .ok (numIsPos a))
  | .numIsNegative => unaryNumBool (fun a => .ok (numIsNeg a))
  | .numIsNonPositive => unaryNumBool (fun a => .ok (!numIsPos a))
  | .numIsNonNegative => unaryNumBool (fun a => .ok (!numIsNeg a))
  | .checkNonNegTol => unaryNumNum checkNonNegTolFn
  | .numWithin3 => triNumBool (numWithinRelCore true)
  | .numWithinAbs3 => triNumBool numWithinAbs3Fn
  | .numWithinRel3 => triNumBool (numWithinRelCore false)
  | .numToString => unaryNumStr (fun a => .ok (PString.ofString (numToStringStr a)))
  | .numToStringDigits => binNumStr (fun a b => (numToStringDigitsFn a b).map PString.ofString)
  | .strAppend => binStrStr (fun a b => .ok (a ++ b))
  | .strEqual => binStrBool (fun a b => .ok (a == b))
  | .strLt => binStrBool (fun a b => .ok (PString.cmp a b == .lt))
  | .strLe => binStrBool (fun a b => .ok (PString.cmp a b != .gt))
  | .strGt => binStrBool (fun a b => .ok (PString.cmp a b == .gt))
  | .strGe => binStrBool (fun a b => .ok (PString.cmp a b != .lt))
  | .strLength => unaryStrNum (fun s => .ok (mkExact (Int.ofNat s.units.size) 1))
  | .strRepeat => strNumStr strRepeatFn
  | .strSubstring => strNumNumStr strSubstringFn
  | .strCharAt => strNumStr strCharAtFn
  | .strReplace => triStrStr strReplaceFn
  | .strContains => binStrBool (fun a b => .ok (utf16IndexOf a.units b.units ≥ 0))
  | .strStartsWith => binStrBool (fun a b =>
      let ua := a.units
      let ub := b.units
      .ok (ub.size ≤ ua.size && utf16MatchAt ua ub 0 (ub.size + 1) 0))
  | .strEndsWith => binStrBool (fun a b =>
      let ua := a.units
      let ub := b.units
      .ok (ub.size ≤ ua.size && utf16MatchAt ua ub (ua.size - ub.size) (ub.size + 1) 0))
  | .strIndexOf => binStrNum (fun a b => .ok (mkExact (utf16IndexOf a.units b.units) 1))
  | .strFind => binStrNum strFindFn
  | .strToUpper => unaryStrStr (fun s => .ok (strToUpperStr s))
  | .strToLower => unaryStrStr (fun s => .ok (strToLowerStr s))
  | .strIsNumber => unaryStrBool strIsNumberFn
  | .strParseNum => unaryStrNum strParseNumFn
  | .strToCodePoint => unaryStrNum strToCodePointFn
  | .strFromCodePoint => unaryNumStr strFromCodePointFn
  | .boolNot => unaryBoolBool (fun b => .ok (!b))
  | .equalAlways => binTopBool equalAlwaysFn
  | .notEqualAlways => binTopBool (fun v1 v2 => (equalAlwaysFn v1 v2).map (!·))
  | .equalNow => binTopBool (equalNowFn σ)
  | .identical => binTopBool (identicalFn Δ)
  | .roughlyEqual => binTopBool (withinAlwaysValWith (numWithinRelCore true) (mkExact 1 1000000))
  | .roughlyEqualNow => binTopBool (withinValWith σ (numWithinRelCore true) (mkExact 1 1000000))
  | .valLt => binTopBool valLtFn
  | .valGt => binTopBool valGtFn
  | .within3 => numTopTopBool (withinAlwaysValWith (numWithinRelCore true))
  | .withinAbs3 => numTopTopBool (withinAlwaysValWith numWithinAbs3Fn)
  | .withinRel3 => numTopTopBool (withinAlwaysValWith (numWithinRelCore false))
  | .withinNow3 => numTopTopBool (withinValWith σ (numWithinRelCore true))
  | .withinAbsNow3 => numTopTopBool (withinValWith σ numWithinAbs3Fn)
  | .withinRelNow3 => numTopTopBool (withinValWith σ (numWithinRelCore false))
  | .toString => unaryTopStr (fun v => .ok (fmtVal Δ σ false v))
  | .toRepr => unaryTopStr (fun v => .ok (fmtVal Δ σ true v))
  | .isBoolean => unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.bool _) => true | _ => false))
  | .isNumber => unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.num _) => true | _ => false))
  | .isString => unaryTopBool (fun v => .ok (match peelWrappers v with | .lit (.str _) => true | _ => false))
  | .isNothing => unaryTopBool (fun v => .ok (match peelWrappers v with | .lit .nothing => true | _ => false))
  | .isFunction => unaryTopBool (fun v => .ok (isFuncVal v))
  | .isTuple => unaryTopBool (fun v => .ok (match peelWrappers v with | .tuple (some _) _ => true | _ => false))
  | .isObject => unaryTopBool (fun v => .ok (match peelWrappers v with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false))
  | .isTable => unaryTopBool (fun v => .ok (match peelWrappers v with | .tableLit (some _) _ _ _ => true | _ => false))
  | .isRow => unaryTopBool (fun v => .ok (match peelWrappers v with | .rowLit (some _) _ => true | _ => false))
  | .isRawArray => unaryTopBool (fun v => .ok (match peelWrappers v with | .arrVal _ => true | _ => false))
  | .isRef => unaryTopBool (fun v => .ok (match peelWrappers v with | .refVal _ => true | _ => false))
  | .hasField => recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k)))
  | .printVal | .displayVal | .topOutput | .logCheck => unaryTopNothing
  | .spyVal => strTopNothing
  | .timeNow => hostPrimStep 0
  | .raiseFieldNotFound => raiseFieldNotFoundStep
  | .raiseEqualityFailure => raiseEqualityFailureStep
  | .unmodeledHost => unmodeledHostPrimStep 0

inductive PrimArgMatch : Expr → Ty → Prop where
  | num (nv : NumVal) : PrimArgMatch (.lit (.num nv)) .num
  | str (s : PString) : PrimArgMatch (.lit (.str s)) .str
  | bool (b : Bool) : PrimArgMatch (.lit (.bool b)) .bool
  | recEmpty {id : Nat} {fs : List (PString × Expr)} (hv : isValFields fs = true) :
      PrimArgMatch (.record (some id) fs) (.record [])
  | top {v : Expr} (hv : isVal v = true) : PrimArgMatch v .top

inductive PrimRetMatch : Expr → Ty → Prop where
  | num (nv : NumVal) : PrimRetMatch (.lit (.num nv)) .num
  | str (s : PString) : PrimRetMatch (.lit (.str s)) .str
  | bool (b : Bool) : PrimRetMatch (.lit (.bool b)) .bool
  | nothing : PrimRetMatch (.lit .nothing) .nothing

private theorem wrapNum_match (r : Except DynErr NumVal) :
    ∀ v', wrapNum r = .ok v' → isVal v' = true ∧ PrimRetMatch v' .num := by
  intro v' h
  cases r with
  | error _ => cases h
  | ok nv =>
    cases h
    exact ⟨rfl, .num nv⟩

private theorem wrapStr_match (r : Except DynErr PString) :
    ∀ v', wrapStr r = .ok v' → isVal v' = true ∧ PrimRetMatch v' .str := by
  intro v' h
  cases r with
  | error _ => cases h
  | ok s =>
    cases h
    exact ⟨rfl, .str s⟩

private theorem wrapBool_match (r : Except DynErr Bool) :
    ∀ v', wrapBool r = .ok v' → isVal v' = true ∧ PrimRetMatch v' .bool := by
  intro v' h
  cases r with
  | error _ => cases h
  | ok b =>
    cases h
    exact ⟨rfl, .bool b⟩

private def PrimStepSpec (fn : List Expr → Option (Except DynErr Expr))
    (argTys : List Ty) (retTy : Ty) : Prop :=
  ∀ {vs : List Expr}, List.Forall₂ PrimArgMatch vs argTys →
    ∃ res, fn vs = some res ∧ (∀ v', res = .ok v' → isVal v' = true ∧ PrimRetMatch v' retTy)

private theorem spec_unaryNumNum (f : NumVal → Except DynErr NumVal) :
    PrimStepSpec (unaryNumNum f) [.num] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | num a =>
  exact ⟨wrapNum (f a), rfl, wrapNum_match (f a)⟩

private theorem spec_binNumNum (f : NumVal → NumVal → Except DynErr NumVal) :
    PrimStepSpec (binNumNum f) [.num, .num] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | num a =>
  cases h2 with | num b =>
  exact ⟨wrapNum (f a b), rfl, wrapNum_match (f a b)⟩

private theorem spec_unaryNumBool (f : NumVal → Except DynErr Bool) :
    PrimStepSpec (unaryNumBool f) [.num] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | num a =>
  exact ⟨wrapBool (f a), rfl, wrapBool_match (f a)⟩

private theorem spec_binNumBool (f : NumVal → NumVal → Except DynErr Bool) :
    PrimStepSpec (binNumBool f) [.num, .num] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | num a =>
  cases h2 with | num b =>
  exact ⟨wrapBool (f a b), rfl, wrapBool_match (f a b)⟩

private theorem spec_triNumBool (f : NumVal → NumVal → NumVal → Except DynErr Bool) :
    PrimStepSpec (triNumBool f) [.num, .num, .num] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2 with | cons h3 hrest3 =>
  cases hrest3
  cases h1 with | num a =>
  cases h2 with | num b =>
  cases h3 with | num c =>
  exact ⟨wrapBool (f a b c), rfl, wrapBool_match (f a b c)⟩

private theorem spec_unaryNumStr (f : NumVal → Except DynErr PString) :
    PrimStepSpec (unaryNumStr f) [.num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | num a =>
  exact ⟨wrapStr (f a), rfl, wrapStr_match (f a)⟩

private theorem spec_binNumStr (f : NumVal → NumVal → Except DynErr PString) :
    PrimStepSpec (binNumStr f) [.num, .num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | num a =>
  cases h2 with | num b =>
  exact ⟨wrapStr (f a b), rfl, wrapStr_match (f a b)⟩

private theorem spec_unaryStrStr (f : PString → Except DynErr PString) :
    PrimStepSpec (unaryStrStr f) [.str] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapStr (f s), rfl, wrapStr_match (f s)⟩

private theorem spec_binStrStr (f : PString → PString → Except DynErr PString) :
    PrimStepSpec (binStrStr f) [.str, .str] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapStr (f a b), rfl, wrapStr_match (f a b)⟩

private theorem spec_triStrStr (f : PString → PString → PString → Except DynErr PString) :
    PrimStepSpec (triStrStr f) [.str, .str, .str] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2 with | cons h3 hrest3 =>
  cases hrest3
  cases h1 with | str a =>
  cases h2 with | str b =>
  cases h3 with | str c =>
  exact ⟨wrapStr (f a b c), rfl, wrapStr_match (f a b c)⟩

private theorem spec_unaryStrNum (f : PString → Except DynErr NumVal) :
    PrimStepSpec (unaryStrNum f) [.str] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapNum (f s), rfl, wrapNum_match (f s)⟩

private theorem spec_binStrNum (f : PString → PString → Except DynErr NumVal) :
    PrimStepSpec (binStrNum f) [.str, .str] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapNum (f a b), rfl, wrapNum_match (f a b)⟩

private theorem spec_unaryStrBool (f : PString → Except DynErr Bool) :
    PrimStepSpec (unaryStrBool f) [.str] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapBool (f s), rfl, wrapBool_match (f s)⟩

private theorem spec_binStrBool (f : PString → PString → Except DynErr Bool) :
    PrimStepSpec (binStrBool f) [.str, .str] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapBool (f a b), rfl, wrapBool_match (f a b)⟩

private theorem spec_strNumStr (f : PString → NumVal → Except DynErr PString) :
    PrimStepSpec (strNumStr f) [.str, .num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str s =>
  cases h2 with | num n =>
  exact ⟨wrapStr (f s n), rfl, wrapStr_match (f s n)⟩

private theorem spec_strNumNumStr (f : PString → NumVal → NumVal → Except DynErr PString) :
    PrimStepSpec (strNumNumStr f) [.str, .num, .num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2 with | cons h3 hrest3 =>
  cases hrest3
  cases h1 with | str s =>
  cases h2 with | num a =>
  cases h3 with | num b =>
  exact ⟨wrapStr (f s a b), rfl, wrapStr_match (f s a b)⟩

private theorem spec_unaryBoolBool (f : Bool → Except DynErr Bool) :
    PrimStepSpec (unaryBoolBool f) [.bool] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | bool b =>
  exact ⟨wrapBool (f b), rfl, wrapBool_match (f b)⟩

private theorem spec_unaryTopStr (f : Expr → Except DynErr PString) :
    PrimStepSpec (unaryTopStr f) [.top] .str := by
  intro vs h
  cases h with | @cons v _ _ _ h1 hrest =>
  cases hrest
  cases h1 with | top hv =>
  exact ⟨wrapStr (f v), by simp [unaryTopStr, hv], wrapStr_match (f v)⟩

private theorem spec_unaryTopBool (f : Expr → Except DynErr Bool) :
    PrimStepSpec (unaryTopBool f) [.top] .bool := by
  intro vs h
  cases h with | @cons v _ _ _ h1 hrest =>
  cases hrest
  cases h1 with | top hv =>
  exact ⟨wrapBool (f v), by simp [unaryTopBool, hv], wrapBool_match (f v)⟩

private theorem spec_unaryTopNothing :
    PrimStepSpec unaryTopNothing [.top] .nothing := by
  intro vs h
  cases h with | @cons v _ _ _ h1 hrest =>
  cases hrest
  cases h1 with | top hv =>
  refine ⟨.ok (.lit .nothing), by simp [unaryTopNothing, hv], ?_⟩
  intro v' hok
  cases hok
  exact ⟨rfl, .nothing⟩

private theorem spec_strTopNothing :
    PrimStepSpec strTopNothing [.str, .top] .nothing := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | @cons v _ _ _ h2 hrest2 =>
  cases hrest2
  cases h1 with | str _ =>
  cases h2 with | top hv =>
  refine ⟨.ok (.lit .nothing), by simp [strTopNothing, hv], ?_⟩
  intro v' hok
  cases hok
  exact ⟨rfl, .nothing⟩

private theorem spec_binTopBool (f : Expr → Expr → Except DynErr Bool) :
    PrimStepSpec (binTopBool f) [.top, .top] .bool := by
  intro vs h
  cases h with | @cons v1 _ _ _ h1 hrest =>
  cases hrest with | @cons v2 _ _ _ h2 hrest2 =>
  cases hrest2
  cases h1 with | top hv1 =>
  cases h2 with | top hv2 =>
  exact ⟨wrapBool (f v1 v2), by simp [binTopBool, hv1, hv2], wrapBool_match (f v1 v2)⟩

private theorem spec_numTopTopBool (f : NumVal → Expr → Expr → Except DynErr Bool) :
    PrimStepSpec (numTopTopBool f) [.num, .top, .top] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | @cons v1 _ _ _ h2 hrest2 =>
  cases hrest2 with | @cons v2 _ _ _ h3 hrest3 =>
  cases hrest3
  cases h1 with | num n =>
  cases h2 with | top hv1 =>
  cases h3 with | top hv2 =>
  exact ⟨wrapBool (f n v1 v2), by simp [numTopTopBool, hv1, hv2], wrapBool_match (f n v1 v2)⟩

private theorem spec_recStrBool (f : List (PString × Expr) → PString → Except DynErr Bool) :
    PrimStepSpec (recStrBool f) [.record [], .str] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | @recEmpty id fs hv =>
  cases h2 with | str k =>
  exact ⟨wrapBool (f fs k), by simp [recStrBool, peelWrappers, isVal, hv], wrapBool_match (f fs k)⟩

private theorem primArgMatch_isVal {v : Expr} {t : Ty} (h : PrimArgMatch v t) : isVal v = true := by
  cases h with
  | num _ => rfl
  | str _ => rfl
  | bool _ => rfl
  | recEmpty hv => simp [isVal, hv]
  | top hv => exact hv

private theorem forall2_primArgMatch_isValList :
    ∀ {vs : List Expr} {ts : List Ty}, List.Forall₂ PrimArgMatch vs ts → isValList vs = true
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    simp [isValList, primArgMatch_isVal h, forall2_primArgMatch_isValList hs]

private theorem spec_hostPrimStep (argTys : List Ty) (retTy : Ty) :
    PrimStepSpec (hostPrimStep argTys.length) argTys retTy := by
  intro vs h
  have hlen : vs.length = argTys.length := h.length_eq
  have hvl : isValList vs = true := forall2_primArgMatch_isValList h
  refine ⟨.error .hostIO, by simp [hostPrimStep, hlen, hvl], ?_⟩
  intro _ hok; cases hok

private theorem spec_raiseFieldNotFoundStep :
    PrimStepSpec raiseFieldNotFoundStep [.str] .bot := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str _ =>
  refine ⟨.error .fieldNotFound, rfl, ?_⟩
  intro _ hok; cases hok

private theorem spec_raiseEqualityFailureStep :
    PrimStepSpec raiseEqualityFailureStep [.str] .bot := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str _ =>
  refine ⟨.error .equalityFailure, rfl, ?_⟩
  intro _ hok; cases hok

private theorem spec_unmodeledHostPrimStep (argTys : List Ty) (retTy : Ty) :
    PrimStepSpec (unmodeledHostPrimStep argTys.length) argTys retTy := by
  intro vs h
  have hlen : vs.length = argTys.length := h.length_eq
  have hvl : isValList vs = true := forall2_primArgMatch_isValList h
  refine ⟨.error .unmodeledHost, by simp [unmodeledHostPrimStep, hlen, hvl], ?_⟩
  intro _ hok; cases hok

theorem δ_step_typed (Δ : Adts) (σ : Store) (p : Prim) {vs : List Expr}
    (hargs : List.Forall₂ PrimArgMatch vs (δ_ty p).1) :
    ∃ res, δ_step Δ σ p vs = some res ∧
      (∀ v', res = .ok v' → isVal v' = true ∧ PrimRetMatch v' (δ_ty p).2) := by
  cases p
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumBool _ hargs
  · exact spec_binNumBool _ hargs
  · exact spec_binNumBool _ hargs
  · exact spec_binNumBool _ hargs
  · exact spec_binNumBool _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_binNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumBool _ hargs
  · exact spec_unaryNumNum _ hargs
  · exact spec_triNumBool _ hargs
  · exact spec_triNumBool _ hargs
  · exact spec_triNumBool _ hargs
  · exact spec_unaryNumStr _ hargs
  · exact spec_binNumStr _ hargs
  · exact spec_binStrStr _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_unaryStrNum _ hargs
  · exact spec_strNumStr _ hargs
  · exact spec_strNumNumStr _ hargs
  · exact spec_strNumStr _ hargs
  · exact spec_triStrStr _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrBool _ hargs
  · exact spec_binStrNum _ hargs
  · exact spec_binStrNum _ hargs
  · exact spec_unaryStrStr _ hargs
  · exact spec_unaryStrStr _ hargs
  · exact spec_unaryStrBool _ hargs
  · exact spec_unaryStrNum _ hargs
  · exact spec_unaryStrNum _ hargs
  · exact spec_unaryNumStr _ hargs
  · exact spec_unaryBoolBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_binTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_numTopTopBool _ hargs
  · exact spec_unaryTopStr _ hargs
  · exact spec_unaryTopStr _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_unaryTopBool _ hargs
  · exact spec_recStrBool _ hargs
  · exact spec_unaryTopNothing hargs
  · exact spec_unaryTopNothing hargs
  · exact spec_strTopNothing hargs
  · exact spec_unaryTopNothing hargs
  · exact spec_unaryTopNothing hargs
  all_goals (first | exact spec_hostPrimStep _ _ hargs | exact spec_raiseFieldNotFoundStep hargs | exact spec_raiseEqualityFailureStep hargs | exact spec_unmodeledHostPrimStep _ _ hargs)

end StaticPyret
