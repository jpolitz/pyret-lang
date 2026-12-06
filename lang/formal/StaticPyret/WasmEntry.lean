import StaticPyret.Wire
import StaticPyret.Checker
import StaticPyret.Eval

namespace StaticPyret

@[export sp_handle_request]
def handleRequest (req : String) : String :=
  match parseSExp req with
  | none => "(parse-err \"invalid sexp\")"
  | some (.list [.atom "check", progSExp]) =>
    match decodeProgram progSExp with
    | none => "(err \"invalid program\")"
    | some prog =>
      match checkProgram prog with
      | .ok () => "(ok)"
      | .error msg => "(err " ++ escapeWireString msg ++ ")"
  | some (.list [.atom "eval", .atom fuelStr, progSExp]) =>
    match parseNatDec? fuelStr, decodeProgram progSExp with
    | some fuel, some prog =>
      match checkProgram prog with
      | .error msg => "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () =>
        match evalSteps fuel prog.adts prog.defs [] 1 prog.main with
        | .val σ v => "(val " ++ encodeValueSummaryWithStore σ [] v ++ ")"
        | .dynErr err => "(dyn-err " ++ escapeWireString err.toWireName ++ ")"
        | .outOfFuel => "(out-of-fuel)"
        | .stuck => "(check-err \"stuck\")"
    | _, _ => "(parse-err \"invalid eval request\")"
  | some _ => "(parse-err \"unknown request\")"

end StaticPyret
