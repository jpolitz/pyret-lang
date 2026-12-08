namespace StaticPyret

inductive DynErr where
  | divByZero
  | domainError
  | equalityFailure
  | indexOutOfBounds
  | fieldNotFound
  | uninitialized
  | hostIO
  | unmodeledHost
  | userRaise
  deriving Repr, DecidableEq, BEq, Inhabited

inductive Prim where
  | numAdd | numSub | numMul | numDiv
  | numLt | numLe | numGt | numGe
  | numEqual | numMax | numMin
  | numAbs | numSqr | numSqrt
  | numSin | numCos | numTan | numAsin | numAcos | numAtan | numAtan2
  | numExp | numLog | numExpt
  | numModulo | numRemainder
  | numFloor | numCeiling | numTruncate | numRound | numRoundEven
  | numFloorDigits | numCeilingDigits | numTruncateDigits | numRoundDigits | numRoundEvenDigits
  | numFloorPlace | numCeilingPlace | numTruncatePlace | numRoundPlace | numRoundEvenPlace
  | numExact | numToRoughnum | numToFixnum
  | numIsInteger | numIsRational | numIsRoughnum | numIsFixnum
  | numIsPositive | numIsNegative | numIsNonPositive | numIsNonNegative
  | checkNonNegTol
  | numWithin3 | numWithinAbs3 | numWithinRel3
  | numToString | numToStringDigits
  | strAppend | strEqual | strLt | strLe | strGt | strGe
  | strLength | strRepeat | strSubstring | strCharAt | strReplace
  | strContains | strStartsWith | strEndsWith
  | strIndexOf | strFind
  | strToUpper | strToLower
  | strIsNumber | strParseNum | strToCodePoint | strFromCodePoint
  | boolNot
  | equalAlways | notEqualAlways | equalNow | identical | roughlyEqual | roughlyEqualNow
  | within3 | withinAbs3 | withinRel3 | withinNow3 | withinAbsNow3 | withinRelNow3
  | toString | toRepr
  | isBoolean | isNumber | isString | isNothing | isFunction | isTuple | isObject | isTable | isRow | isRawArray | isRef
  | hasField
  | printVal
  | timeNow
  | ioInput | ioPrompt
  | fsReadFile | fsWriteFile | fsAppendFile | fsExists | fsIsFile | fsIsDir | fsCreateDir | fsListFiles | fsStatTimes | fsRealPath
  | pathJoin | pathResolve | pathRelative | pathNormalize | pathDirname | pathBasename | pathExtname | pathIsAbsolute | pathSep
  | sysExit | sysGetCliArgs
  | hostImageUrl | hostImageFile | hostSaveImage | hostRenderImage | hostReactorOpen | hostReactorStep
  | hostChartSpec | hostChartImage | hostChartDisplay
  | hostImageMeasureText | hostImageRasterize | hostImageColorAt | hostImagesDifference | hostImagesEqual
  deriving Repr, DecidableEq, BEq, Inhabited

def Prim.toWireName : Prim → String
  | .numAdd => "num-add"
  | .numSub => "num-sub"
  | .numMul => "num-mul"
  | .numDiv => "num-div"
  | .numLt => "num-lt"
  | .numLe => "num-le"
  | .numGt => "num-gt"
  | .numGe => "num-ge"
  | .numEqual => "num-equal"
  | .numMax => "num-max"
  | .numMin => "num-min"
  | .numAbs => "num-abs"
  | .numSqr => "num-sqr"
  | .numSqrt => "num-sqrt"
  | .numSin => "num-sin"
  | .numCos => "num-cos"
  | .numTan => "num-tan"
  | .numAsin => "num-asin"
  | .numAcos => "num-acos"
  | .numAtan => "num-atan"
  | .numAtan2 => "num-atan2"
  | .numExp => "num-exp"
  | .numLog => "num-log"
  | .numExpt => "num-expt"
  | .numModulo => "num-modulo"
  | .numRemainder => "num-remainder"
  | .numFloor => "num-floor"
  | .numCeiling => "num-ceiling"
  | .numTruncate => "num-truncate"
  | .numRound => "num-round"
  | .numRoundEven => "num-round-even"
  | .numFloorDigits => "num-floor-digits"
  | .numCeilingDigits => "num-ceiling-digits"
  | .numTruncateDigits => "num-truncate-digits"
  | .numRoundDigits => "num-round-digits"
  | .numRoundEvenDigits => "num-round-even-digits"
  | .numFloorPlace => "num-floor-place"
  | .numCeilingPlace => "num-ceiling-place"
  | .numTruncatePlace => "num-truncate-place"
  | .numRoundPlace => "num-round-place"
  | .numRoundEvenPlace => "num-round-even-place"
  | .numExact => "num-exact"
  | .numToRoughnum => "num-to-roughnum"
  | .numToFixnum => "num-to-fixnum"
  | .numIsInteger => "num-is-integer"
  | .numIsRational => "num-is-rational"
  | .numIsRoughnum => "num-is-roughnum"
  | .numIsFixnum => "num-is-fixnum"
  | .numIsPositive => "num-is-positive"
  | .numIsNegative => "num-is-negative"
  | .numIsNonPositive => "num-is-non-positive"
  | .numIsNonNegative => "num-is-non-negative"
  | .checkNonNegTol => "check-non-neg-tol"
  | .numWithin3 => "num-within3"
  | .numWithinAbs3 => "num-within-abs3"
  | .numWithinRel3 => "num-within-rel3"
  | .numToString => "num-to-string"
  | .numToStringDigits => "num-to-string-digits"
  | .strAppend => "str-append"
  | .strEqual => "str-equal"
  | .strLt => "str-lt"
  | .strLe => "str-le"
  | .strGt => "str-gt"
  | .strGe => "str-ge"
  | .strLength => "str-length"
  | .strRepeat => "str-repeat"
  | .strSubstring => "str-substring"
  | .strCharAt => "str-char-at"
  | .strReplace => "str-replace"
  | .strContains => "str-contains"
  | .strStartsWith => "str-starts-with"
  | .strEndsWith => "str-ends-with"
  | .strIndexOf => "str-index-of"
  | .strFind => "str-find"
  | .strToUpper => "str-to-upper"
  | .strToLower => "str-to-lower"
  | .strIsNumber => "str-is-number"
  | .strParseNum => "str-parse-num"
  | .strToCodePoint => "str-to-code-point"
  | .strFromCodePoint => "str-from-code-point"
  | .boolNot => "bool-not"
  | .equalAlways => "equal-always"
  | .notEqualAlways => "not-equal-always"
  | .equalNow => "equal-now"
  | .identical => "identical"
  | .roughlyEqual => "roughly-equal"
  | .roughlyEqualNow => "roughly-equal-now"
  | .within3 => "within3"
  | .withinAbs3 => "within-abs3"
  | .withinRel3 => "within-rel3"
  | .withinNow3 => "within-now3"
  | .withinAbsNow3 => "within-abs-now3"
  | .withinRelNow3 => "within-rel-now3"
  | .toString => "to-string"
  | .toRepr => "to-repr"
  | .isBoolean => "is-boolean"
  | .isNumber => "is-number"
  | .isString => "is-string"
  | .isNothing => "is-nothing"
  | .isFunction => "is-function"
  | .isTuple => "is-tuple"
  | .isObject => "is-object"
  | .isTable => "is-table"
  | .isRow => "is-row"
  | .isRawArray => "is-raw-array"
  | .isRef => "is-ref"
  | .hasField => "has-field"
  | .printVal => "print-val"
  | .timeNow => "time-now"
  | .ioInput => "io-input"
  | .ioPrompt => "io-prompt"
  | .fsReadFile => "fs-read-file"
  | .fsWriteFile => "fs-write-file"
  | .fsAppendFile => "fs-append-file"
  | .fsExists => "fs-exists"
  | .fsIsFile => "fs-is-file"
  | .fsIsDir => "fs-is-dir"
  | .fsCreateDir => "fs-create-dir"
  | .fsListFiles => "fs-list-files"
  | .fsStatTimes => "fs-stat-times"
  | .fsRealPath => "fs-real-path"
  | .pathJoin => "path-join"
  | .pathResolve => "path-resolve"
  | .pathRelative => "path-relative"
  | .pathNormalize => "path-normalize"
  | .pathDirname => "path-dirname"
  | .pathBasename => "path-basename"
  | .pathExtname => "path-extname"
  | .pathIsAbsolute => "path-is-absolute"
  | .pathSep => "path-sep"
  | .sysExit => "sys-exit"
  | .sysGetCliArgs => "sys-get-cli-args"
  | .hostImageUrl => "host-image-url"
  | .hostImageFile => "host-image-file"
  | .hostSaveImage => "host-save-image"
  | .hostRenderImage => "host-render-image"
  | .hostReactorOpen => "host-reactor-open"
  | .hostReactorStep => "host-reactor-step"
  | .hostChartSpec => "host-chart-spec"
  | .hostChartImage => "host-chart-image"
  | .hostChartDisplay => "host-chart-display"
  | .hostImageMeasureText => "host-image-measure-text"
  | .hostImageRasterize => "host-image-rasterize"
  | .hostImageColorAt => "host-image-color-at"
  | .hostImagesDifference => "host-images-difference"
  | .hostImagesEqual => "host-images-equal"

def Prim.fromWireName? : String → Option Prim
  | "num-add" => some .numAdd
  | "num-sub" => some .numSub
  | "num-mul" => some .numMul
  | "num-div" => some .numDiv
  | "num-lt" => some .numLt
  | "num-le" => some .numLe
  | "num-gt" => some .numGt
  | "num-ge" => some .numGe
  | "num-equal" => some .numEqual
  | "num-max" => some .numMax
  | "num-min" => some .numMin
  | "num-abs" => some .numAbs
  | "num-sqr" => some .numSqr
  | "num-sqrt" => some .numSqrt
  | "num-sin" => some .numSin
  | "num-cos" => some .numCos
  | "num-tan" => some .numTan
  | "num-asin" => some .numAsin
  | "num-acos" => some .numAcos
  | "num-atan" => some .numAtan
  | "num-atan2" => some .numAtan2
  | "num-exp" => some .numExp
  | "num-log" => some .numLog
  | "num-expt" => some .numExpt
  | "num-modulo" => some .numModulo
  | "num-remainder" => some .numRemainder
  | "num-floor" => some .numFloor
  | "num-ceiling" => some .numCeiling
  | "num-truncate" => some .numTruncate
  | "num-round" => some .numRound
  | "num-round-even" => some .numRoundEven
  | "num-floor-digits" => some .numFloorDigits
  | "num-ceiling-digits" => some .numCeilingDigits
  | "num-truncate-digits" => some .numTruncateDigits
  | "num-round-digits" => some .numRoundDigits
  | "num-round-even-digits" => some .numRoundEvenDigits
  | "num-floor-place" => some .numFloorPlace
  | "num-ceiling-place" => some .numCeilingPlace
  | "num-truncate-place" => some .numTruncatePlace
  | "num-round-place" => some .numRoundPlace
  | "num-round-even-place" => some .numRoundEvenPlace
  | "num-exact" => some .numExact
  | "num-to-roughnum" => some .numToRoughnum
  | "num-to-fixnum" => some .numToFixnum
  | "num-is-integer" => some .numIsInteger
  | "num-is-rational" => some .numIsRational
  | "num-is-roughnum" => some .numIsRoughnum
  | "num-is-fixnum" => some .numIsFixnum
  | "num-is-positive" => some .numIsPositive
  | "num-is-negative" => some .numIsNegative
  | "num-is-non-positive" => some .numIsNonPositive
  | "num-is-non-negative" => some .numIsNonNegative
  | "check-non-neg-tol" => some .checkNonNegTol
  | "num-within3" => some .numWithin3
  | "num-within-abs3" => some .numWithinAbs3
  | "num-within-rel3" => some .numWithinRel3
  | "num-to-string" => some .numToString
  | "num-to-string-digits" => some .numToStringDigits
  | "str-append" => some .strAppend
  | "str-equal" => some .strEqual
  | "str-lt" => some .strLt
  | "str-le" => some .strLe
  | "str-gt" => some .strGt
  | "str-ge" => some .strGe
  | "str-length" => some .strLength
  | "str-repeat" => some .strRepeat
  | "str-substring" => some .strSubstring
  | "str-char-at" => some .strCharAt
  | "str-replace" => some .strReplace
  | "str-contains" => some .strContains
  | "str-starts-with" => some .strStartsWith
  | "str-ends-with" => some .strEndsWith
  | "str-index-of" => some .strIndexOf
  | "str-find" => some .strFind
  | "str-to-upper" => some .strToUpper
  | "str-to-lower" => some .strToLower
  | "str-is-number" => some .strIsNumber
  | "str-parse-num" => some .strParseNum
  | "str-to-code-point" => some .strToCodePoint
  | "str-from-code-point" => some .strFromCodePoint
  | "bool-not" => some .boolNot
  | "equal-always" => some .equalAlways
  | "not-equal-always" => some .notEqualAlways
  | "equal-now" => some .equalNow
  | "identical" => some .identical
  | "roughly-equal" => some .roughlyEqual
  | "roughly-equal-now" => some .roughlyEqualNow
  | "within3" => some .within3
  | "within-abs3" => some .withinAbs3
  | "within-rel3" => some .withinRel3
  | "within-now3" => some .withinNow3
  | "within-abs-now3" => some .withinAbsNow3
  | "within-rel-now3" => some .withinRelNow3
  | "to-string" => some .toString
  | "to-repr" => some .toRepr
  | "is-boolean" => some .isBoolean
  | "is-number" => some .isNumber
  | "is-string" => some .isString
  | "is-nothing" => some .isNothing
  | "is-function" => some .isFunction
  | "is-tuple" => some .isTuple
  | "is-object" => some .isObject
  | "is-table" => some .isTable
  | "is-row" => some .isRow
  | "is-raw-array" => some .isRawArray
  | "is-ref" => some .isRef
  | "has-field" => some .hasField
  | "print-val" => some .printVal
  | "time-now" => some .timeNow
  | "io-input" => some .ioInput
  | "io-prompt" => some .ioPrompt
  | "fs-read-file" => some .fsReadFile
  | "fs-write-file" => some .fsWriteFile
  | "fs-append-file" => some .fsAppendFile
  | "fs-exists" => some .fsExists
  | "fs-is-file" => some .fsIsFile
  | "fs-is-dir" => some .fsIsDir
  | "fs-create-dir" => some .fsCreateDir
  | "fs-list-files" => some .fsListFiles
  | "fs-stat-times" => some .fsStatTimes
  | "fs-real-path" => some .fsRealPath
  | "path-join" => some .pathJoin
  | "path-resolve" => some .pathResolve
  | "path-relative" => some .pathRelative
  | "path-normalize" => some .pathNormalize
  | "path-dirname" => some .pathDirname
  | "path-basename" => some .pathBasename
  | "path-extname" => some .pathExtname
  | "path-is-absolute" => some .pathIsAbsolute
  | "path-sep" => some .pathSep
  | "sys-exit" => some .sysExit
  | "sys-get-cli-args" => some .sysGetCliArgs
  | "host-image-url" => some .hostImageUrl
  | "host-image-file" => some .hostImageFile
  | "host-save-image" => some .hostSaveImage
  | "host-render-image" => some .hostRenderImage
  | "host-reactor-open" => some .hostReactorOpen
  | "host-reactor-step" => some .hostReactorStep
  | "host-chart-spec" => some .hostChartSpec
  | "host-chart-image" => some .hostChartImage
  | "host-chart-display" => some .hostChartDisplay
  | "host-image-measure-text" => some .hostImageMeasureText
  | "host-image-rasterize" => some .hostImageRasterize
  | "host-image-color-at" => some .hostImageColorAt
  | "host-images-difference" => some .hostImagesDifference
  | "host-images-equal" => some .hostImagesEqual
  | _ => none

def DynErr.toWireName : DynErr → String
  | .divByZero => "div-by-zero"
  | .domainError => "domain-error"
  | .equalityFailure => "equality-failure"
  | .indexOutOfBounds => "index-out-of-bounds"
  | .fieldNotFound => "field-not-found"
  | .uninitialized => "uninitialized"
  | .hostIO => "host-io"
  | .unmodeledHost => "unmodeled-host"
  | .userRaise => "user-raise"

def DynErr.isUncatchable : DynErr → Bool
  | .hostIO | .unmodeledHost => true
  | _ => false

end StaticPyret
