import StaticPyret.Wire
import StaticPyret.VCGen
import StaticPyret.Checker
import StaticPyret.ModuleCheck

namespace StaticPyret

structure VerifiedModEntry where
  unit       : ModuleUnit
  adtsOut    : Adts
  refinesOut : Refines
  defsOut    : Defs

initialize gModRegistry : IO.Ref (List VerifiedModEntry) ← IO.mkRef []
initialize gVcDepRegistry : IO.Ref (List ModuleUnit) ← IO.mkRef []

def currentRegistryEnv : List VerifiedModEntry → Adts × Refines × Defs
  | [] => ([], [], [])
  | [e] => (e.adtsOut, e.refinesOut, e.defsOut)
  | _ :: rest => currentRegistryEnv rest

def handleCheckSExp : SExp → String
  | .list [.atom "check", progSExp] =>
    match decodeProgram progSExp with
    | none => "(err \"invalid program\")"
    | some prog =>
      match checkProgram prog with
      | .ok () => "(ok)"
      | .error msg => "(err " ++ escapeWireString msg ++ ")"
  | .list [.atom "check-dag", .list modSExps, leafSExp] =>
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some mods, some leaf =>
      match checkDAG mods leaf with
      | .ok () => "(ok)"
      | .error msg => "(err " ++ escapeWireString msg ++ ")"
    | _, _ => "(err \"invalid module\")"
  | .list [.atom "gen-vcs-dag", .list modSExps, leafSExp, hintsSExp, verHashesSExp] =>
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp, decodePathHints hintsSExp, decodeVerifiedHashList verHashesSExp with
    | some mods, some leaf, some hints, some verHashes =>
      match checkDAG mods leaf with
      | .ok () =>
        let out := runVcGenAndElide mods leaf hints verHashes
        encodeVcGenOutput out
      | .error msg => "(err " ++ escapeWireString ("vc-elision check failed: " ++ msg) ++ ")"
    | _, _, _, _ => "(err \"invalid gen-vcs-dag request\")"
  | _ => "(parse-err \"unknown request\")"

def handleCheckSExpIO : SExp → IO String
  | .list [.atom "check", progSExp] => do
    match decodeProgram progSExp with
    | none => return "(err \"invalid program\")"
    | some prog =>
      match checkProgram prog with
      | .ok () => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | .list [.atom "reset-modules"] => do
    gModRegistry.set []
    return "(ok)"
  | .list [.atom "truncate-modules", .atom kStr] => do
    match parseNatDec? kStr with
    | some k =>
      gModRegistry.modify (fun ms => ms.take k)
      return "(ok)"
    | none => return "(parse-err \"invalid truncate-modules request\")"
  | .list [.atom "register-module", modSExp] => do
    match decodeModuleUnit modSExp with
    | none => return "(err \"invalid module\")"
    | some mod =>
      let reg ← gModRegistry.get
      let (curAdts, curRefines, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curRefines curDefs mod with
      | .ok (adts', refines', defs') =>
        let idx := reg.length
        gModRegistry.set (reg ++ [{ unit := mod, adtsOut := adts', refinesOut := refines', defsOut := defs' }])
        return "(ok " ++ toString idx ++ ")"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | .list [.atom "register-module-sig", sigSExp] => do
    match decodeModuleSig sigSExp with
    | none => return "(err \"invalid module signature\")"
    | some (nm, baseAdts, baseRefines, baseDefs, adts, refines, slotTys) =>
      let reg ← gModRegistry.get
      let (curAdts, curRefines, curDefs) := currentRegistryEnv reg
      match checkModuleSigInEnv curAdts curRefines curDefs baseAdts baseRefines baseDefs adts refines slotTys with
      | .ok (adts', refines', defs') =>
        let idx := reg.length
        let stubUnit : ModuleUnit := { name := nm, baseAdts, baseRefines, baseDefs, adts, refines, decls := [], main := none }
        gModRegistry.set (reg ++ [{ unit := stubUnit, adtsOut := adts', refinesOut := refines', defsOut := defs' }])
        return "(ok " ++ toString idx ++ ")"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | .list [.atom "check-leaf", modSExp] => do
    match decodeModuleUnit modSExp with
    | none => return "(err \"invalid module\")"
    | some leaf =>
      let reg ← gModRegistry.get
      let (curAdts, curRefines, curDefs) := currentRegistryEnv reg
      match checkModuleInEnv curAdts curRefines curDefs leaf with
      | .ok _ => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
  | .list [.atom "check-dag", .list modSExps, leafSExp] => do
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp with
    | some mods, some leaf =>
      match checkDAG mods leaf with
      | .ok () => return "(ok)"
      | .error msg => return "(err " ++ escapeWireString msg ++ ")"
    | _, _ => return "(err \"invalid module\")"
  | .list [.atom "vc-reset-deps"] => do
    gVcDepRegistry.set []
    return "(ok)"
  | .list [.atom "vc-truncate-deps", .atom kStr] => do
    match parseNatDec? kStr with
    | some k =>
      gVcDepRegistry.modify (fun ms => ms.take k)
      return "(ok)"
    | none => return "(parse-err \"invalid vc-truncate-deps request\")"
  | .list [.atom "vc-register-dep", modSExp] => do
    match decodeModuleUnit modSExp with
    | none => return "(err \"invalid module\")"
    | some mod =>
      let deps ← gVcDepRegistry.get
      let idx := deps.length
      gVcDepRegistry.set (deps ++ [mod])
      return "(ok " ++ toString idx ++ ")"
  | .list [.atom "gen-vcs-leaf", leafSExp, hintsSExp, verHashesSExp] => do
    match decodeModuleUnit leafSExp, decodePathHints hintsSExp, decodeVerifiedHashList verHashesSExp with
    | some leaf, some hints, some verHashes =>
      let deps ← gVcDepRegistry.get
      match checkDAG deps leaf with
      | .ok () =>
        let out := runVcGenAndElide deps leaf hints verHashes
        return encodeVcGenOutput out
      | .error msg => return "(err " ++ escapeWireString ("vc-elision check failed: " ++ msg) ++ ")"
    | _, _, _ => return "(err \"invalid gen-vcs-leaf request\")"
  | .list [.atom "gen-vcs-dag", .list modSExps, leafSExp, hintsSExp, verHashesSExp] => do
    match decodeModuleUnits modSExps, decodeModuleUnit leafSExp, decodePathHints hintsSExp, decodeVerifiedHashList verHashesSExp with
    | some mods, some leaf, some hints, some verHashes =>
      match checkDAG mods leaf with
      | .ok () =>
        let out := runVcGenAndElide mods leaf hints verHashes
        return encodeVcGenOutput out
      | .error msg => return "(err " ++ escapeWireString ("vc-elision check failed: " ++ msg) ++ ")"
    | _, _, _, _ => return "(err \"invalid gen-vcs-dag request\")"
  | _ => return "(parse-err \"unknown request\")"

@[export sp_handle_request]
def handleCheckRequest (req : String) : String :=
  match parseSExp req with
  | none => "(parse-err \"invalid sexp\")"
  | some sexp => handleCheckSExp sexp

@[export sp_handle_request_io]
def handleCheckRequestIO (req : String) : IO String := do
  match parseSExp req with
  | none => return "(parse-err \"invalid sexp\")"
  | some sexp => handleCheckSExpIO sexp

end StaticPyret
