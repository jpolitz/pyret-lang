import StaticPyret.Wire
import StaticPyret.Checker
import StaticPyret.ModuleCheck
import StaticPyret.WasmCheckEntry
import StaticPyret.DynEval
import StaticPyret.Modules

namespace StaticPyret

private def encodeEvalResult : DynEvalResult → String
  | .val σ v => "(val " ++ encodeDynValueSummaryWithStore σ [] v ++ ")"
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
      | .ok () => encodeEvalResult (evalDynProgram fuel prog)
    | _, _ => "(parse-err \"invalid eval request\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModules modSExps, decodeModule leafSExp with
    | some fuel, some mods, some leaf =>
      match checkModules mods leaf with
      | .error msg => "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => encodeEvalResult (evalDynModules fuel mods leaf)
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
      | .ok () => return encodeEvalResult (evalDynProgram fuel prog)
    | _, _ => return "(parse-err \"invalid eval request\")"
  | some (.list [.atom "eval-leaf", .atom fuelStr, modSExp]) =>
    match parseNatDec? fuelStr, decodeModule modSExp with
    | some fuel, some leaf =>
      let reg ← gModRegistry.get
      let (curAdts, curRefines, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curRefines curDefs leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok _ => return encodeEvalResult (evalDynModules fuel (reg.map (·.unit)) leaf)
    | _, _ => return "(parse-err \"invalid eval-leaf request\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModules modSExps, decodeModule leafSExp with
    | some fuel, some mods, some leaf =>
      match checkModules mods leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => return encodeEvalResult (evalDynModules fuel mods leaf)
    | _, _, _ => return "(parse-err \"invalid eval-dag request\")"
  | some sexp => handleCheckSExpIO sexp

end StaticPyret
