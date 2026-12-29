import StaticPyret.Wire
import StaticPyret.Checker
import StaticPyret.ModuleCheck
import StaticPyret.WasmCheckEntry
import StaticPyret.Eval
import StaticPyret.Modules

namespace StaticPyret

private def encodeEvalResult : EvalResult → String
  | .val σ v => "(val " ++ encodeValueSummaryWithStore σ [] v ++ ")"
  | .dynErr err => "(dyn-err " ++ escapeWireString err.toWireName ++ ")"
  | .outOfFuel => "(out-of-fuel)"
  | .stuck => "(check-err \"stuck\")"

@[export sp_eval_handle_request]
def handleRequest (req : String) : String :=
  match parseSExp req with
  | none => "(parse-err \"invalid sexp\")"
  | some (.list [.atom "eval", .atom fuelStr, progSExp]) =>
    match parseNatDec? fuelStr, decodeProgram progSExp with
    | some fuel, some prog =>
      match checkProgram prog with
      | .error msg => "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => encodeEvalResult (evalSteps fuel prog.adts prog.defs [] 1 prog.main)
    | _, _ => "(parse-err \"invalid eval request\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some fuel, some mods, some leaf =>
      match checkDAG mods leaf with
      | .error msg => "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => encodeEvalResult (evalDAG fuel mods leaf)
    | _, _, _ => "(parse-err \"invalid eval-dag request\")"
  | some sexp => handleCheckSExp sexp

@[export sp_eval_handle_request_io]
def handleRequestIO (req : String) : IO String := do
  match parseSExp req with
  | none => return "(parse-err \"invalid sexp\")"
  | some (.list [.atom "eval", .atom fuelStr, progSExp]) =>
    match parseNatDec? fuelStr, decodeProgram progSExp with
    | some fuel, some prog =>
      match checkProgram prog with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => return encodeEvalResult (evalSteps fuel prog.adts prog.defs [] 1 prog.main)
    | _, _ => return "(parse-err \"invalid eval request\")"
  | some (.list [.atom "eval-leaf", .atom fuelStr, modSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnit modSExp with
    | some fuel, some leaf =>
      let reg ← gModRegistry.get
      let (curAdts, curRefines, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curRefines curDefs leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok _ => return encodeEvalResult (evalDAG fuel (reg.map (·.unit)) leaf)
    | _, _ => return "(parse-err \"invalid eval-leaf request\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some fuel, some mods, some leaf =>
      match checkDAG mods leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => return encodeEvalResult (evalDAG fuel mods leaf)
    | _, _, _ => return "(parse-err \"invalid eval-dag request\")"
  | some sexp => handleCheckSExpIO sexp

end StaticPyret
