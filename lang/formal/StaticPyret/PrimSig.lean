import StaticPyret.Types
import StaticPyret.PrimId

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
  | .equalAlways | .notEqualAlways | .equalNow | .identical | .roughlyEqual | .roughlyEqualNow
  | .valLt | .valGt =>
    ([.top, .top], .bool)
  | .within3 | .withinAbs3 | .withinRel3 | .withinNow3 | .withinAbsNow3 | .withinRelNow3 =>
    ([.num, .top, .top], .bool)
  | .toString | .toRepr =>
    ([.top], .str)
  | .isBoolean | .isNumber | .isString | .isNothing | .isFunction | .isTuple | .isObject | .isTable | .isRow | .isRawArray | .isRef =>
    ([.top], .bool)
  | .hasField =>
    ([.record [], .str], .bool)
  | .printVal | .displayVal | .topOutput | .logCheck =>
    ([.top], .nothing)
  | .spyVal =>
    ([.str, .top], .nothing)
  | .timeNow =>
    ([], .num)
  | .raiseFieldNotFound | .raiseEqualityFailure =>
    ([.str], .bot)
  | .unmodeledHost =>
    ([], .bot)

end StaticPyret
