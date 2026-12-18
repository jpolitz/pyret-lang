import StaticPyret.Wire
import StaticPyret.Checker
import StaticPyret.Eval
import StaticPyret.Modules

namespace StaticPyret

structure VerifiedModEntry where
  unit    : ModuleUnit
  adtsOut : Adts
  defsOut : Defs

initialize gModRegistry : IO.Ref (List VerifiedModEntry) ← IO.mkRef []

private def currentRegistryEnv : List VerifiedModEntry → Adts × Defs
  | [] => ([], [])
  | [e] => (e.adtsOut, e.defsOut)
  | _ :: rest => currentRegistryEnv rest

private def encodeEvalResult : EvalResult → String
  | .val σ v => "(val " ++ encodeValueSummaryWithStore σ [] v ++ ")"
  | .dynErr err => "(dyn-err " ++ escapeWireString err.toWireName ++ ")"
  | .outOfFuel => "(out-of-fuel)"
  | .stuck => "(check-err \"stuck\")"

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
      | .ok () => encodeEvalResult (evalSteps fuel prog.adts prog.defs [] 1 prog.main)
    | _, _ => "(parse-err \"invalid eval request\")"
  | some (.list [.atom "check-dag", .list modSExps, leafSExp]) =>
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some mods, some leaf =>
      match checkDAG mods leaf with
      | .ok () => "(ok)"
      | .error msg => "(err " ++ escapeWireString msg ++ ")"
    | _, _ => "(err \"invalid module\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some fuel, some mods, some leaf =>
      match checkDAG mods leaf with
      | .error msg => "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => encodeEvalResult (evalDAG fuel mods leaf)
    | _, _, _ => "(parse-err \"invalid eval-dag request\")"
  | some _ => "(parse-err \"unknown request\")"

@[export sp_handle_request_io]
def handleRequestIO (req : String) : IO String := do
  match parseSExp req with
  | none => return "(parse-err \"invalid sexp\")"
  | some (.list [.atom "check", progSExp]) =>
    match decodeProgram progSExp with
    | none => return "(err \"invalid program\")"
    | some prog =>
      match checkProgram prog with
      | .ok () => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | some (.list [.atom "eval", .atom fuelStr, progSExp]) =>
    match parseNatDec? fuelStr, decodeProgram progSExp with
    | some fuel, some prog =>
      match checkProgram prog with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => return encodeEvalResult (evalSteps fuel prog.adts prog.defs [] 1 prog.main)
    | _, _ => return "(parse-err \"invalid eval request\")"
  | some (.list [.atom "reset-modules"]) =>
    gModRegistry.set []
    return "(ok)"
  | some (.list [.atom "truncate-modules", .atom kStr]) =>
    match parseNatDec? kStr with
    | some k =>
      gModRegistry.modify (fun ms => ms.take k)
      return "(ok)"
    | none => return "(parse-err \"invalid truncate-modules request\")"
  | some (.list [.atom "register-module", modSExp]) =>
    match decodeModuleUnit modSExp with
    | none => return "(err \"invalid module\")"
    | some mod =>
      let reg ← gModRegistry.get
      let (curAdts, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curDefs mod with
      | .ok (adts', defs') =>
        let idx := reg.length
        gModRegistry.set (reg ++ [{ unit := mod, adtsOut := adts', defsOut := defs' }])
        return "(ok " ++ toString idx ++ ")"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | some (.list [.atom "register-module-sig", sigSExp]) =>
    match decodeModuleSig sigSExp with
    | none => return "(err \"invalid module signature\")"
    | some (nm, baseAdts, baseDefs, adts, slotTys) =>
      let reg ← gModRegistry.get
      let (curAdts, curDefs) := currentRegistryEnv reg
      match checkModuleSigInEnv curAdts curDefs baseAdts baseDefs adts slotTys with
      | .ok (adts', defs') =>
        let idx := reg.length
        let stubUnit : ModuleUnit := { name := nm, baseAdts, baseDefs, adts, decls := [], main := none }
        gModRegistry.set (reg ++ [{ unit := stubUnit, adtsOut := adts', defsOut := defs' }])
        return "(ok " ++ toString idx ++ ")"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | some (.list [.atom "check-leaf", modSExp]) =>
    match decodeModuleUnit modSExp with
    | none => return "(err \"invalid module\")"
    | some leaf =>
      let reg ← gModRegistry.get
      let (curAdts, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curDefs leaf with
      | .ok _ => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | some (.list [.atom "eval-leaf", .atom fuelStr, modSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnit modSExp with
    | some fuel, some leaf =>
      let reg ← gModRegistry.get
      let (curAdts, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curDefs leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok _ => return encodeEvalResult (evalDAG fuel (reg.map (·.unit)) leaf)
    | _, _ => return "(parse-err \"invalid eval-leaf request\")"
  | some (.list [.atom "check-dag", .list modSExps, leafSExp]) =>
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some mods, some leaf =>
      match checkDAG mods leaf with
      | .ok () => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
    | _, _ => return "(err \"invalid module\")"
  | some (.list [.atom "eval-dag", .atom fuelStr, .list modSExps, leafSExp]) =>
    match parseNatDec? fuelStr, decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some fuel, some mods, some leaf =>
      match checkDAG mods leaf with
      | .error msg => return "(check-err " ++ escapeWireString msg ++ ")"
      | .ok () => return encodeEvalResult (evalDAG fuel mods leaf)
    | _, _, _ => return "(parse-err \"invalid eval-dag request\")"
  | some _ => return "(parse-err \"unknown request\")"

end StaticPyret
