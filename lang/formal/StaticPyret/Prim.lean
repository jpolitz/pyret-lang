import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Wire
import StaticPyret.Subtyping

namespace StaticPyret

def δ_ty : Prim → (List Ty × Ty)
  | .numAdd | .numSub | .numMul | .numDiv
  | .numMax | .numMin | .numAtan2 | .numExpt
  | .numModulo | .numRemainder
  | .numFloorDigits | .numCeilingDigits | .numTruncateDigits | .numRoundDigits | .numRoundEvenDigits
  | .numFloorPlace | .numCeilingPlace | .numTruncatePlace | .numRoundPlace | .numRoundEvenPlace =>
    ([.num, .num], .num)
  | .numLt | .numLe | .numGt | .numGe | .numEqual =>
    ([.num, .num], .bool)
  | .numAbs | .numSqr | .numSqrt
  | .numSin | .numCos | .numTan | .numAsin | .numAcos | .numAtan
  | .numExp | .numLog
  | .numFloor | .numCeiling | .numTruncate | .numRound | .numRoundEven
  | .numExact | .numToRoughnum | .numToFixnum
  | .checkNonNegTol =>
    ([.num], .num)
  | .numIsInteger | .numIsRational | .numIsRoughnum | .numIsFixnum
  | .numIsPositive | .numIsNegative | .numIsNonPositive | .numIsNonNegative =>
    ([.num], .bool)
  | .numWithin3 | .numWithinAbs3 | .numWithinRel3 =>
    ([.num, .num, .num], .bool)
  | .numToString =>
    ([.num], .str)
  | .numToStringDigits =>
    ([.num, .num], .str)
  | .strAppend =>
    ([.str, .str], .str)
  | .strEqual | .strLt | .strLe | .strGt | .strGe
  | .strContains | .strStartsWith | .strEndsWith =>
    ([.str, .str], .bool)
  | .strLength | .strParseNum | .strToCodePoint =>
    ([.str], .num)
  | .strRepeat | .strCharAt =>
    ([.str, .num], .str)
  | .strSubstring =>
    ([.str, .num, .num], .str)
  | .strReplace =>
    ([.str, .str, .str], .str)
  | .strIndexOf | .strFind =>
    ([.str, .str], .num)
  | .strToUpper | .strToLower =>
    ([.str], .str)
  | .strIsNumber =>
    ([.str], .bool)
  | .strFromCodePoint =>
    ([.num], .str)
  | .boolNot =>
    ([.bool], .bool)
  | .equalAlways | .notEqualAlways | .equalNow | .identical | .roughlyEqual | .roughlyEqualNow =>
    ([.top, .top], .bool)
  | .within3 | .withinAbs3 | .withinRel3 | .withinNow3 | .withinAbsNow3 | .withinRelNow3 =>
    ([.num, .top, .top], .bool)
  | .toString | .toRepr =>
    ([.top], .str)
  | .isBoolean | .isNumber | .isString | .isNothing | .isFunction | .isTuple | .isObject | .isTable | .isRow | .isRawArray | .isRef =>
    ([.top], .bool)
  | .hasField =>
    ([.record [], .str], .bool)
  | .printVal =>
    ([.top], .nothing)
  | .timeNow =>
    ([], .num)
  | .ioInput | .pathSep =>
    ([], .str)
  | .ioPrompt | .fsReadFile | .fsRealPath | .pathResolve | .pathNormalize | .pathDirname | .pathExtname =>
    ([.str], .str)
  | .fsWriteFile | .fsAppendFile =>
    ([.str, .str], .nothing)
  | .fsExists | .fsIsFile | .fsIsDir | .pathIsAbsolute =>
    ([.str], .bool)
  | .fsCreateDir =>
    ([.str], .nothing)
  | .fsListFiles =>
    ([.str], .rawArray .str)
  | .fsStatTimes =>
    ([.str], .tuple [.num, .num, .num, .num])
  | .pathJoin | .pathRelative | .pathBasename =>
    ([.str, .str], .str)
  | .sysExit =>
    ([.num, .bool], .bot)
  | .sysGetCliArgs =>
    ([], .rawArray .str)
  | .hostImageUrl | .hostImageFile =>
    ([.str], .tuple [.num, .num, .rawArray .num])
  | .hostSaveImage =>
    ([.top, .str], .nothing)
  | .hostRenderImage =>
    ([.top], .tuple [.num, .num, .rawArray .num])
  | .hostReactorOpen =>
    ([.str, .top], .num)
  | .hostReactorStep =>
    ([.num, .top, .num, .bool, .bool], .tuple [.str, .str, .num, .num])

private def minFixnum : Int := -9000000000000000
private def maxFixnum : Int := 9000000000000000

private def normRat (n : Int) (d : Nat) : Int × Nat :=
  match mkExact n d with
  | .exact m q => (m, if q == 0 then 1 else q)
  | .rough _ => (0, 1)

def mkRough (f : Float) : Except DynErr NumVal :=
  if f.isNaN || f.isInf then .error .domainError else .ok (.rough f.toBits)

private def scalePow2Up (f : Float) : Nat → Float
  | 0 => f
  | k + 1 => scalePow2Up (f * 2.0) k

private def scalePow2Down (f : Float) : Nat → Float
  | 0 => f
  | k + 1 => scalePow2Down (f * 0.5) k

def exactToFloat (n : Int) (d : Nat) : Float :=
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
    let bq := if q == 0 then 0 else Nat.log2 q + 1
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
        if expVal > 10000 then
          some (signedNum * (10 ^ 2000), denTen)
        else
          some (signedNum * Int.ofNat (10 ^ expVal.toNat), denTen)
      else
        let nexp := (-expVal).toNat
        if nexp > 10000 then
          some (signedNum, denTen * (10 ^ 2000))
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

private def exactInt? : NumVal → Option Int
  | .exact n d =>
    let (m, q) := normRat n d
    if q == 1 then some m else none
  | .rough _ => none

private def numIsNeg : NumVal → Bool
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

private def bigNatSqrtFloat (n : Nat) : Float :=
  if n == 0 then 0.0
  else
    let bn := Nat.log2 n + 1
    let k : Nat := if bn / 2 < 56 then 56 - bn / 2 else 0
    let m := n <<< (2 * k)
    let s := natSqrt m
    let sticky := (s * s) != m
    let bs := if s == 0 then 0 else Nat.log2 s + 1
    let e2 : Int := (Int.ofNat bs) - 1 - (Int.ofNat k)
    if e2 > 1023 then (1.0 / 0.0)
    else
      let keep : Nat := Nat.min 53 (1075 + e2).toNat
      let drop : Nat := bs - keep
      let q2 := if drop == 0 then s else s >>> drop
      let q3 :=
        if drop == 0 then q2
        else
          let rem := s - (q2 <<< drop)
          let half := (1 : Nat) <<< (drop - 1)
          if rem > half || (rem == half && (sticky || q2 % 2 == 1)) then q2 + 1 else q2
      let base := Float.ofNat q3
      let sc : Int := e2 - (Int.ofNat keep) + 1
      if sc ≥ 0 then scalePow2Up base sc.toNat else scalePow2Down base (-sc).toNat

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
          mkRough (bigNatSqrtFloat m.natAbs / bigNatSqrtFloat q)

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

private def numAtan2Fn (y x : NumVal) : Except DynErr NumVal :=
  if equalsAnyZero x && equalsAnyZero y then .error .domainError
  else if isExactZero y && numIsPos x then .ok (mkExact 0 1)
  else do
    let fy0 := numValToFloat y
    let fx0 := numValToFloat x
    let (fy, fx) ←
      if fy0.isFinite && fx0.isFinite then
        .ok (fy0, fx0)
      else do
        let ay ← numAbsFn y
        let ax ← numAbsFn x
        let m := if numGtBool ay ax then ay else ax
        let sy ← numDivFn y m
        let sx ← numDivFn x m
        .ok (numValToFloat sy, numValToFloat sx)
    let res := Float.atan2 fy fx
    let res' := if res < 0.0 then res + twoPiFloat else res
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
          let rn := natNthRoot qy (bx.natAbs ^ ay)
          let rd := natNthRoot qy (bq ^ ay)
          if rn ^ qy == (bx.natAbs ^ ay) && rd ^ qy == (bq ^ ay) then
            let sgn : Int := if bx < 0 then -1 else 1
            .ok (mkExact (sgn * Int.ofNat rn) rd)
          else
            let mag := Float.pow (exactToFloat (Int.ofNat bx.natAbs) bq) (exactToFloat (Int.ofNat ay) qy)
            mkRough (if bx < 0 then -mag else mag)
      else
        if bx < 0 then .error .domainError
        else mkRough (Float.pow (exactToFloat bx bq) (exactToFloat (Int.ofNat ay) qy))
    | _, _ =>
      let fx := numValToFloat x
      let fy := numValToFloat y
      if fx == 0.0 && fy < 0.0 then .error .divByZero
      else mkRough (Float.pow fx fy)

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
  | _, _ => .error .domainError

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
      let q := Float.floor (Float.abs (fx / fy))
      let mag := Float.abs fx - q * Float.abs fy
      mkRough (if fx < 0.0 then -mag else mag)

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
  | none => .error .domainError
  | some _ =>
    let ten ← numExptFn (mkExact 10 1) digits
    let prod ← numMulFn n ten
    let rnd ← op prod
    numDivFn rnd ten

private def roundPlaceWith (op : NumVal → Except DynErr NumVal) (n place : NumVal) : Except DynErr NumVal := do
  match exactInt? place with
  | none => .error .domainError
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
  if f.isNaN || f.isInf then .error .domainError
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
  if numIsNeg nv then .error .domainError else .ok nv

private def ratSubAbs (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Int × Nat :=
  let diff := n1 * Int.ofNat d2 - n2 * Int.ofNat d1
  normRat (Int.ofNat diff.natAbs) (d1 * d2)

private def ratMinAbs (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Int × Nat :=
  let a1 := Int.ofNat n1.natAbs
  let a2 := Int.ofNat n2.natAbs
  if a1 * Int.ofNat d2 ≤ a2 * Int.ofNat d1 then (a1, d1) else (a2, d2)

private def ratLe (n1 : Int) (d1 : Nat) (n2 : Int) (d2 : Nat) : Bool :=
  n1 * Int.ofNat d2 ≤ n2 * Int.ofNat d1

private def numWithinAbs3Fn (tol x y : NumVal) : Except DynErr Bool := do
  if numIsNeg tol then .error .domainError
  else
    let (rx, dx) ← toRationalNv x
    let (ry, dy) ← toRationalNv y
    let (rt, dt) ← toRationalNv tol
    let (en, ed) := ratSubAbs rx dx ry dy
    .ok (ratLe en ed rt dt)

private def numWithinRelCore (smoothed : Bool) (tol x y : NumVal) : Except DynErr Bool := do
  if numIsNeg tol then .error .domainError
  else
    let (rx, dx) ← toRationalNv x
    let (ry, dy) ← toRationalNv y
    let (rt, dt) ← toRationalNv tol
    let (en, ed) := ratSubAbs rx dx ry dy
    let (mn0, md0) := ratMinAbs rx dx ry dy
    let (dn, dd) := if smoothed then normRat (mn0 + Int.ofNat md0) md0 else (mn0, md0)
    if ratLe rt dt 1 1 then
      let (adn, add) := normRat (rt * dn) (dt * dd)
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
  | none => .error .domainError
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

def toUtf16Units (s : String) : Array UInt16 := Id.run do
  let mut out : Array UInt16 := #[]
  for c in s.toList do
    let cp := c.toNat
    if cp ≤ 0xFFFF then
      out := out.push cp.toUInt16
    else
      let adj := cp - 0x10000
      out := out.push (0xD800 + (adj >>> 10)).toUInt16
      out := out.push (0xDC00 + (adj &&& 0x3FF)).toUInt16
  return out

private def decodeUtf16Loop (u : Array UInt16) : Nat → Nat → List Char → List Char
  | 0, _, acc => acc.reverse
  | fuel + 1, i, acc =>
    if h : i < u.size then
      let w := u[i].toNat
      if 0xD800 ≤ w && w ≤ 0xDBFF && i + 1 < u.size then
        let w2 := u[i + 1]!.toNat
        if 0xDC00 ≤ w2 && w2 ≤ 0xDFFF then
          let cp := 0x10000 + (((w - 0xD800) <<< 10) ||| (w2 - 0xDC00))
          decodeUtf16Loop u fuel (i + 2) (Char.ofNat cp :: acc)
        else
          decodeUtf16Loop u fuel (i + 1) (Char.ofNat 0xFFFD :: acc)
      else if 0xD800 ≤ w && w ≤ 0xDFFF then
        decodeUtf16Loop u fuel (i + 1) (Char.ofNat 0xFFFD :: acc)
      else
        decodeUtf16Loop u fuel (i + 1) (Char.ofNat w :: acc)
    else
      acc.reverse

def fromUtf16Units (u : Array UInt16) : String :=
  String.ofList (decodeUtf16Loop u (u.size + 1) 0 [])

private def utf16CmpLoop (a b : Array UInt16) : Nat → Nat → Ordering
  | 0, _ => compare a.size b.size
  | fuel + 1, i =>
    if ha : i < a.size then
      if hb : i < b.size then
        if a[i] < b[i] then .lt
        else if a[i] > b[i] then .gt
        else utf16CmpLoop a b fuel (i + 1)
      else .gt
    else
      if i < b.size then .lt else .eq

private def utf16Cmp (a b : Array UInt16) : Ordering :=
  utf16CmpLoop a b (Nat.min a.size b.size + 1) 0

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

private def strRepeatFn (s : String) (nv : NumVal) : Except DynErr String :=
  match exactInt? nv with
  | some n =>
    if n < 0 || n > 10000000 then .error .domainError
    else .ok (String.join (List.replicate n.toNat s))
  | none => .error .domainError

private def strCharAtFn (s : String) (nv : NumVal) : Except DynErr String :=
  match exactInt? nv with
  | none => .error .domainError
  | some idx =>
    let u := toUtf16Units s
    if idx < 0 || idx.toNat ≥ u.size then .error .indexOutOfBounds
    else .ok (fromUtf16Units #[u[idx.toNat]!])

private def strSubstringFn (s : String) (loNv hiNv : NumVal) : Except DynErr String :=
  match exactInt? loNv, exactInt? hiNv with
  | some lo, some hi =>
    let u := toUtf16Units s
    if lo < 0 || hi < lo || hi.toNat > u.size then .error .indexOutOfBounds
    else .ok (fromUtf16Units (u.extract lo.toNat hi.toNat))
  | _, _ => .error .domainError

private def strReplaceFn (s find repl : String) : Except DynErr String :=
  let us := toUtf16Units s
  let uf := toUtf16Units find
  let ur := toUtf16Units repl
  if uf.size == 0 then
    .ok (fromUtf16Units (utf16Intercalate us ur))
  else
    .ok (fromUtf16Units (utf16ReplaceLoop us uf ur (us.size + 1) 0 #[]))

private def strFindFn (s find : String) : Except DynErr NumVal :=
  let idx := utf16IndexOf (toUtf16Units s) (toUtf16Units find)
  if idx < 0 then .error .domainError else .ok (mkExact idx 1)

private def strToUpperStr (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.toNat == 0xDF then out := out ++ "SS"
    else out := out.push c.toUpper
  return out

private def strIsNumberFn (s : String) : Except DynErr Bool :=
  match parsePyretNumStr? s with
  | none => .ok false
  | some (.ok _) => .ok true
  | some (.error err) => .error err

private def strToCodePointFn (s : String) : Except DynErr NumVal :=
  let u := toUtf16Units s
  if u.size != 1 then .error .domainError
  else .ok (mkExact (Int.ofNat u[0]!.toNat) 1)

private def strFromCodePointFn (nv : NumVal) : Except DynErr String :=
  match exactInt? nv with
  | none => .error .domainError
  | some c =>
    if c < 0 || c > 65535 then .error .domainError
    else
      let cp := c.toNat
      if 0xD800 ≤ cp && cp ≤ 0xDFFF then .error .domainError
      else .ok (String.singleton (Char.ofNat cp))

private def strParseNumFn (s : String) : Except DynErr NumVal :=
  match parsePyretNumStr? s with
  | some res => res
  | none => .error .domainError

def peelWrappers : Expr → Expr
  | .fold _ e => peelWrappers e
  | .tyLam e => peelWrappers e
  | .keyLam _ e => peelWrappers e
  | .rowLam _ e => peelWrappers e
  | e => e

private def isFuncVal (v : Expr) : Bool :=
  match peelWrappers v with
  | .lam _ _ => true
  | .recLam _ _ _ _ => true
  | _ => false

private def isMethVal (v : Expr) : Bool :=
  match peelWrappers v with
  | .methVal _ _ _ => true
  | _ => false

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

private def lookupExprField : List (String × Expr) → String → Option Expr
  | [], _ => none
  | (k', v) :: rest, k => if k' == k then some v else lookupExprField rest k

private def sameRecordKeySet (fs1 fs2 : List (String × Expr)) : Bool :=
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
      | .tuple _ es1, .tuple _ es2 =>
        if es1.length != es2.length then .ok .eqFalse
        else
          (es1.zip es2).foldlM (fun acc (a, b) => do
            let r ← eqValLoop numLeaf fuel a b
            pure (combineEq acc r)) .eqTrue
      | .record _ fs1, .record _ fs2 =>
        if !sameRecordKeySet fs1 fs2 then .ok .eqFalse
        else
          fs1.foldlM (fun acc (k, a) =>
            match lookupExprField fs2 k with
            | none => .ok .eqFalse
            | some b => do
              let r ← eqValLoop numLeaf fuel a b
              pure (combineEq acc r)) .eqTrue
      | .adtCtor a1 c1 _ _ args1, .adtCtor a2 c2 _ _ args2 =>
        if a1 != a2 || c1 != c2 || args1.length != args2.length then .ok .eqFalse
        else
          (args1.zip args2).foldlM (fun acc (a, b) => do
            let r ← eqValLoop numLeaf fuel a b
            pure (combineEq acc r)) .eqTrue
      | .rowLit _ fs1, .rowLit _ fs2 =>
        if fs1.map Prod.fst != fs2.map Prod.fst then .ok .eqFalse
        else
          (fs1.zip fs2).foldlM (fun acc ((_, a), (_, b)) => do
            let r ← eqValLoop numLeaf fuel a b
            pure (combineEq acc r)) .eqTrue
      | .tableLit _ cols1 _ rows1, .tableLit _ cols2 _ rows2 =>
        if cols1 != cols2 || rows1.length != rows2.length then .ok .eqFalse
        else
          (rows1.zip rows2).foldlM (fun acc (r1, r2) =>
            if r1.length != r2.length then .ok .eqFalse
            else
              (r1.zip r2).foldlM (fun racc (a, b) => do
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
          | some (.refCell none), _ => .error .uninitialized
          | _, some (.refCell none) => .error .uninitialized
          | some (.refCell (some a1)), some (.refCell (some a2)) =>
            eqValNowLoop σ numLeaf fuel ((l1, l2) :: seenPairs) a1 a2
          | _, _ => .ok .eqFalse
      | .arrVal l1, .arrVal l2 =>
        if l1 == l2 || seenPairs.contains (l1, l2) then .ok .eqTrue
        else
          match σ[l1]?, σ[l2]? with
          | some (.arrCell es1), some (.arrCell es2) =>
            if es1.length != es2.length then .ok .eqFalse
            else
              let seen' := (l1, l2) :: seenPairs
              (es1.zip es2).foldlM (fun acc (a, b) => do
                let r ← eqValNowLoop σ numLeaf fuel seen' a b
                pure (combineEq acc r)) .eqTrue
          | _, _ => .ok .eqFalse
      | .tuple _ es1, .tuple _ es2 =>
        if es1.length != es2.length then .ok .eqFalse
        else
          (es1.zip es2).foldlM (fun acc (a, b) => do
            let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
            pure (combineEq acc r)) .eqTrue
      | .record _ fs1, .record _ fs2 =>
        if !sameRecordKeySet fs1 fs2 then .ok .eqFalse
        else
          fs1.foldlM (fun acc (k, a) =>
            match lookupExprField fs2 k with
            | none => .ok .eqFalse
            | some b => do
              let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
              pure (combineEq acc r)) .eqTrue
      | .adtCtor a1 c1 _ _ args1, .adtCtor a2 c2 _ _ args2 =>
        if a1 != a2 || c1 != c2 || args1.length != args2.length then .ok .eqFalse
        else
          (args1.zip args2).foldlM (fun acc (a, b) => do
            let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
            pure (combineEq acc r)) .eqTrue
      | .rowLit _ fs1, .rowLit _ fs2 =>
        if fs1.map Prod.fst != fs2.map Prod.fst then .ok .eqFalse
        else
          (fs1.zip fs2).foldlM (fun acc ((_, a), (_, b)) => do
            let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
            pure (combineEq acc r)) .eqTrue
      | .tableLit _ cols1 _ rows1, .tableLit _ cols2 _ rows2 =>
        if cols1 != cols2 || rows1.length != rows2.length then .ok .eqFalse
        else
          (rows1.zip rows2).foldlM (fun acc (r1, r2) =>
            if r1.length != r2.length then .ok .eqFalse
            else
              (r1.zip r2).foldlM (fun racc (a, b) => do
                let r ← eqValNowLoop σ numLeaf fuel seenPairs a b
                pure (combineEq racc r)) acc) .eqTrue
      | _, _ => .ok .eqFalse

private def equalAlwaysLeaf : NumVal → NumVal → Except DynErr EqAns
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

private def valDepthFields : List (String × Expr) → Nat
  | [] => 1
  | (_, e) :: fs => Nat.max (valDepth e) (valDepthFields fs)

private def valDepthRows : List (List Expr) → Nat
  | [] => 1
  | r :: rs => Nat.max (valDepthList r) (valDepthRows rs)
end

private def cellDepth : StoreCell → Nat
  | .refCell none => 1
  | .refCell (some e) => valDepth e + 1
  | .arrCell es => valDepthList es + 1

private def maxStoreDepth : Store → Nat
  | [] => 1
  | c :: cs => Nat.max (cellDepth c) (maxStoreDepth cs)

private def nowEqFuel (σ : Store) (v1 v2 : Expr) : Nat :=
  (σ.length + 2) * (σ.length + 2) * (maxStoreDepth σ + valDepth v1 + valDepth v2 + 4)

private def equalAlwaysFn (v1 v2 : Expr) : Except DynErr Bool := do
  let ans ← eqValLoop equalAlwaysLeaf (valDepth v1 + valDepth v2 + 2) v1 v2
  eqAnsToBool ans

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

private def fmtValLoop (Δ : Adts) (σ : Store) (isRepr : Bool) : Nat → List (Nat × Nat) → Expr → String
  | 0, _, _ => "<value>"
  | fuel + 1, activeLocs, v =>
    match peelWrappers v with
    | .lit (.num nv) => numToStringStr nv
    | .lit (.str s) => if isRepr then escapeWireString s else s
    | .lit (.bool true) => "true"
    | .lit (.bool false) => "false"
    | .lit .nothing => "nothing"
    | .methVal _ _ _ => "<method>"
    | .lam _ _ => "<function>"
    | .recLam _ _ _ _ => "<function>"
    | .refVal loc =>
      match activeLocs.find? (fun p => p.1 == loc) with
      | some (_, cid) => "<cyclic-ref-" ++ toString cid ++ ">"
      | none =>
        match σ[loc]? with
        | some (.refCell (some inner)) =>
          fmtValLoop Δ σ isRepr fuel ((loc, activeLocs.length + 1) :: activeLocs) inner
        | some (.refCell none) => "<uninitialized-ref>"
        | _ => "<ref>"
    | .arrVal loc =>
      match activeLocs.find? (fun p => p.1 == loc) with
      | some (_, cid) => "<cyclic-array-" ++ toString cid ++ ">"
      | none =>
        match σ[loc]? with
        | some (.arrCell es) =>
          let active' := (loc, activeLocs.length + 1) :: activeLocs
          "[raw-array: " ++ String.intercalate ", " (es.map (fmtValLoop Δ σ true fuel active')) ++ "]"
        | _ => "[raw-array: ]"
    | .tuple _ es =>
      "{ " ++ String.intercalate "; " (es.map (fmtValLoop Δ σ isRepr fuel activeLocs)) ++ " }"
    | .record _ fs =>
      "{" ++ String.intercalate ", " (fs.map (fun (k, fv) => k ++ ": " ++ fmtValLoop Δ σ isRepr fuel activeLocs fv)) ++ "}"
    | .rowLit _ fs =>
      "row: " ++ String.intercalate ", " (fs.map (fun (k, fv) => k ++ ": " ++ fmtValLoop Δ σ true fuel activeLocs fv))
    | .tableLit _ cols _ rows =>
      "table: " ++ String.intercalate ", " cols ++
        (if rows.isEmpty then " end"
         else "\n" ++ String.intercalate "\n"
           (rows.map (fun r => "  row: " ++ String.intercalate ", " (r.map (fmtValLoop Δ σ true fuel activeLocs)))) ++ "\nend")
    | .adtCtor aIdx vIdx _ _ es =>
      let (vname, isSing) :=
        match Δ[aIdx]?.bind (fun d => d.variants[vIdx]?) with
        | some vd => (vd.name, vd.isSingleton)
        | none => ("variant", false)
      if isSing then vname
      else vname ++ "(" ++ String.intercalate ", " (es.map (fmtValLoop Δ σ isRepr fuel activeLocs)) ++ ")"
    | _ => "<function>"

def fmtVal (Δ : Adts) (σ : Store) (isRepr : Bool) (v : Expr) : String :=
  fmtValLoop Δ σ isRepr ((σ.length + 2) * (maxStoreDepth σ + valDepth v + 4)) [] v

private def wrapNum (r : Except DynErr NumVal) : Except DynErr Expr :=
  r.map (fun v => .lit (.num v))

private def wrapStr (r : Except DynErr String) : Except DynErr Expr :=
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

private def unaryNumStr (f : NumVal → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a)] => some (wrapStr (f a))
  | _ => none

private def binNumStr (f : NumVal → NumVal → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num a), .lit (.num b)] => some (wrapStr (f a b))
  | _ => none

private def unaryStrStr (f : String → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapStr (f s))
  | _ => none

private def binStrStr (f : String → String → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapStr (f a b))
  | _ => none

private def triStrStr (f : String → String → String → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b), .lit (.str c)] => some (wrapStr (f a b c))
  | _ => none

private def unaryStrNum (f : String → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapNum (f s))
  | _ => none

private def binStrNum (f : String → String → Except DynErr NumVal) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapNum (f a b))
  | _ => none

private def unaryStrBool (f : String → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s)] => some (wrapBool (f s))
  | _ => none

private def binStrBool (f : String → String → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str a), .lit (.str b)] => some (wrapBool (f a b))
  | _ => none

private def strNumStr (f : String → NumVal → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s), .lit (.num n)] => some (wrapStr (f s n))
  | _ => none

private def strNumNumStr (f : String → NumVal → NumVal → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [.lit (.str s), .lit (.num a), .lit (.num b)] => some (wrapStr (f s a b))
  | _ => none

private def unaryBoolBool (f : Bool → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.bool b)] => some (wrapBool (f b))
  | _ => none

private def unaryTopStr (f : Expr → Except DynErr String) : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (wrapStr (f v)) else none
  | _ => none

private def unaryTopBool (f : Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (wrapBool (f v)) else none
  | _ => none

private def unaryTopNothing : List Expr → Option (Except DynErr Expr)
  | [v] => if isVal v then some (.ok (.lit .nothing)) else none
  | _ => none

private def binTopBool (f : Expr → Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [v1, v2] => if isVal v1 && isVal v2 then some (wrapBool (f v1 v2)) else none
  | _ => none

private def numTopTopBool (f : NumVal → Expr → Expr → Except DynErr Bool) : List Expr → Option (Except DynErr Expr)
  | [.lit (.num n), v1, v2] => if isVal v1 && isVal v2 then some (wrapBool (f n v1 v2)) else none
  | _ => none

private def recStrBool (f : List (String × Expr) → String → Except DynErr Bool) :
    List Expr → Option (Except DynErr Expr)
  | [v, .lit (.str k)] =>
    match peelWrappers v with
    | .record (some _) fs => if isVal v then some (wrapBool (f fs k)) else none
    | _ => none
  | _ => none

private def hostPrimStep (arity : Nat) (args : List Expr) : Option (Except DynErr Expr) :=
  if args.length == arity && isValList args then some (.error .hostIO) else none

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
  | .numToString => unaryNumStr (fun a => .ok (numToStringStr a))
  | .numToStringDigits => binNumStr numToStringDigitsFn
  | .strAppend => binStrStr (fun a b => .ok (a ++ b))
  | .strEqual => binStrBool (fun a b => .ok (a == b))
  | .strLt => binStrBool (fun a b => .ok (utf16Cmp (toUtf16Units a) (toUtf16Units b) == .lt))
  | .strLe => binStrBool (fun a b => .ok (utf16Cmp (toUtf16Units a) (toUtf16Units b) != .gt))
  | .strGt => binStrBool (fun a b => .ok (utf16Cmp (toUtf16Units a) (toUtf16Units b) == .gt))
  | .strGe => binStrBool (fun a b => .ok (utf16Cmp (toUtf16Units a) (toUtf16Units b) != .lt))
  | .strLength => unaryStrNum (fun s => .ok (mkExact (Int.ofNat (toUtf16Units s).size) 1))
  | .strRepeat => strNumStr strRepeatFn
  | .strSubstring => strNumNumStr strSubstringFn
  | .strCharAt => strNumStr strCharAtFn
  | .strReplace => triStrStr strReplaceFn
  | .strContains => binStrBool (fun a b => .ok (utf16IndexOf (toUtf16Units a) (toUtf16Units b) ≥ 0))
  | .strStartsWith => binStrBool (fun a b =>
      let ua := toUtf16Units a
      let ub := toUtf16Units b
      .ok (ub.size ≤ ua.size && utf16MatchAt ua ub 0 (ub.size + 1) 0))
  | .strEndsWith => binStrBool (fun a b =>
      let ua := toUtf16Units a
      let ub := toUtf16Units b
      .ok (ub.size ≤ ua.size && utf16MatchAt ua ub (ua.size - ub.size) (ub.size + 1) 0))
  | .strIndexOf => binStrNum (fun a b => .ok (mkExact (utf16IndexOf (toUtf16Units a) (toUtf16Units b)) 1))
  | .strFind => binStrNum strFindFn
  | .strToUpper => unaryStrStr (fun s => .ok (strToUpperStr s))
  | .strToLower => unaryStrStr (fun s => .ok s.toLower)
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
  | .printVal => unaryTopNothing
  | .timeNow | .ioInput | .pathSep | .sysGetCliArgs => hostPrimStep 0
  | .ioPrompt | .fsReadFile | .fsExists | .fsIsFile | .fsIsDir | .fsCreateDir | .fsListFiles
  | .fsStatTimes | .fsRealPath | .pathResolve | .pathNormalize | .pathDirname | .pathExtname
  | .pathIsAbsolute | .hostImageUrl | .hostImageFile | .hostRenderImage => hostPrimStep 1
  | .fsWriteFile | .fsAppendFile | .pathJoin | .pathRelative | .pathBasename
  | .sysExit | .hostSaveImage | .hostReactorOpen => hostPrimStep 2
  | .hostReactorStep => hostPrimStep 5

inductive PrimArgMatch : Expr → Ty → Prop where
  | num (nv : NumVal) : PrimArgMatch (.lit (.num nv)) .num
  | str (s : String) : PrimArgMatch (.lit (.str s)) .str
  | bool (b : Bool) : PrimArgMatch (.lit (.bool b)) .bool
  | recEmpty {id : Nat} {fs : List (String × Expr)} (hv : isValFields fs = true) :
      PrimArgMatch (.record (some id) fs) (.record [])
  | top {v : Expr} (hv : isVal v = true) : PrimArgMatch v .top

inductive PrimRetMatch : Expr → Ty → Prop where
  | num (nv : NumVal) : PrimRetMatch (.lit (.num nv)) .num
  | str (s : String) : PrimRetMatch (.lit (.str s)) .str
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

private theorem wrapStr_match (r : Except DynErr String) :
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

private theorem spec_unaryNumStr (f : NumVal → Except DynErr String) :
    PrimStepSpec (unaryNumStr f) [.num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | num a =>
  exact ⟨wrapStr (f a), rfl, wrapStr_match (f a)⟩

private theorem spec_binNumStr (f : NumVal → NumVal → Except DynErr String) :
    PrimStepSpec (binNumStr f) [.num, .num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | num a =>
  cases h2 with | num b =>
  exact ⟨wrapStr (f a b), rfl, wrapStr_match (f a b)⟩

private theorem spec_unaryStrStr (f : String → Except DynErr String) :
    PrimStepSpec (unaryStrStr f) [.str] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapStr (f s), rfl, wrapStr_match (f s)⟩

private theorem spec_binStrStr (f : String → String → Except DynErr String) :
    PrimStepSpec (binStrStr f) [.str, .str] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapStr (f a b), rfl, wrapStr_match (f a b)⟩

private theorem spec_triStrStr (f : String → String → String → Except DynErr String) :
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

private theorem spec_unaryStrNum (f : String → Except DynErr NumVal) :
    PrimStepSpec (unaryStrNum f) [.str] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapNum (f s), rfl, wrapNum_match (f s)⟩

private theorem spec_binStrNum (f : String → String → Except DynErr NumVal) :
    PrimStepSpec (binStrNum f) [.str, .str] .num := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapNum (f a b), rfl, wrapNum_match (f a b)⟩

private theorem spec_unaryStrBool (f : String → Except DynErr Bool) :
    PrimStepSpec (unaryStrBool f) [.str] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest
  cases h1 with | str s =>
  exact ⟨wrapBool (f s), rfl, wrapBool_match (f s)⟩

private theorem spec_binStrBool (f : String → String → Except DynErr Bool) :
    PrimStepSpec (binStrBool f) [.str, .str] .bool := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str a =>
  cases h2 with | str b =>
  exact ⟨wrapBool (f a b), rfl, wrapBool_match (f a b)⟩

private theorem spec_strNumStr (f : String → NumVal → Except DynErr String) :
    PrimStepSpec (strNumStr f) [.str, .num] .str := by
  intro vs h
  cases h with | cons h1 hrest =>
  cases hrest with | cons h2 hrest2 =>
  cases hrest2
  cases h1 with | str s =>
  cases h2 with | num n =>
  exact ⟨wrapStr (f s n), rfl, wrapStr_match (f s n)⟩

private theorem spec_strNumNumStr (f : String → NumVal → NumVal → Except DynErr String) :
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

private theorem spec_unaryTopStr (f : Expr → Except DynErr String) :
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

private theorem spec_recStrBool (f : List (String × Expr) → String → Except DynErr Bool) :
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
  all_goals exact spec_hostPrimStep _ _ hargs

end StaticPyret
