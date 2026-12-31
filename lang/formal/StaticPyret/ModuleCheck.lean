import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.PrimSig
import StaticPyret.Typing
import StaticPyret.Checker

namespace StaticPyret

def declSigDefs : TopDecl → Defs
  | .funGroup fg => fg
  | .valDecl ty _ => [{ ty := ty, body := .lit .nothing }]

def checkTopDeclsWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D_sig : Defs) :
    List TopDecl → Except String Defs
  | [] => .ok D_sig
  | .funGroup fg :: rest => do
    checkDefListWith allowVerified Δ R (D_sig ++ fg) fg
    checkTopDeclsWith allowVerified Δ R (D_sig ++ fg) rest
  | .valDecl ty init :: rest =>
    if checkInputAllocsWith allowVerified Δ init && freeFrom 0 0 0 ty && WfTy Δ 0 [] [] ty &&
       WfRefineTy R D_sig 0 [] true ty then do
      let actual ← synthExpr Δ R D_sig 0 [] [] [] init
      if strictSubCheck subCheckFuel actual ty then
        checkTopDeclsWith allowVerified Δ R (D_sig ++ [{ ty := ty, body := .lit .nothing }]) rest
      else .error "val-decl type mismatch"
    else .error "invalid val-decl"

abbrev checkTopDecls := checkTopDeclsWith false
abbrev checkUpgradedTopDecls := checkTopDeclsWith true

def checkModuleInEnvWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D_sig : Defs) (m : ModuleUnit) :
    Except String (Adts × Refines × Defs) :=
  if m.baseAdts == Δ.length && m.baseRefines == R.length && m.baseDefs == D_sig.length then
    let Δ' := Δ ++ m.adts
    let R' := R ++ m.refines
    if checkWfAdts Δ' && checkWfRefines Δ' R' then do
      let D' ← checkTopDeclsWith allowVerified Δ' R' D_sig m.decls
      if checkWfRefinesFull Δ' R' D' && checkHooksInDefs Δ' D' && checkRefinesInDefs R' D' then
        match m.main with
        | none => .ok (Δ', R', D')
        | some (mainE, mainTy) =>
          if checkInputAllocsWith allowVerified Δ' mainE && freeFrom 0 0 0 mainTy && WfTy Δ' 0 [] [] mainTy &&
             WfRefineTy R' D' 0 [] true mainTy then do
            let mTy ← synthExpr Δ' R' D' 0 [] [] [] mainE
            if strictSubCheck subCheckFuel mTy mainTy then
              .ok (Δ', R', D')
            else .error "main expression type mismatch"
          else .error "ill-formed module main"
      else .error "ill-formed module equals hooks or refinements"
    else .error "ill-formed module adts or refinements"
  else .error "module base offset mismatch"

abbrev checkModuleInEnv := checkModuleInEnvWith false
abbrev checkUpgradedModuleInEnv := checkModuleInEnvWith true

def checkModuleSigInEnv (Δ : Adts) (R : Refines) (D_sig : Defs) (baseAdts baseRefines baseDefs : Nat)
    (adts : List AdtDecl) (refines : List RefineDecl) (slotTys : List Ty) :
    Except String (Adts × Refines × Defs) :=
  if baseAdts == Δ.length && baseRefines == R.length && baseDefs == D_sig.length then
    let Δ' := Δ ++ adts
    let R' := R ++ refines
    if checkWfAdts Δ' && checkWfRefines Δ' R' then
      let stubDefs := slotTys.map (fun ty => ({ ty := ty, body := .lit .nothing } : DefEntry))
      let D' := D_sig ++ stubDefs
      if slotTys.all (fun ty => freeFrom 0 0 0 ty && WfTy Δ' 0 [] [] ty && WfRefineTy R' D' 0 [] true ty) then
        if checkWfRefinesFull Δ' R' D' && checkHooksInDefs Δ' D' && checkRefinesInDefs R' D' then
          .ok (Δ', R', D')
        else .error "ill-formed module signature equals hooks or refinements"
      else .error "ill-formed module signature slot type"
    else .error "ill-formed module signature adts or refinements"
  else .error "module signature base offset mismatch"

def checkModuleListWith (allowVerified : Bool) (Δ : Adts) (R : Refines) (D_sig : Defs) :
    List ModuleUnit → Except String (Adts × Refines × Defs)
  | [] => .ok (Δ, R, D_sig)
  | m :: ms => do
    let (Δ', R', D') ← checkModuleInEnvWith allowVerified Δ R D_sig m
    checkModuleListWith allowVerified Δ' R' D' ms

abbrev checkModuleList := checkModuleListWith false
abbrev checkUpgradedModuleList := checkModuleListWith true

def checkDAGWith (allowVerified : Bool) (mods : List ModuleUnit) (leaf : ModuleUnit) : Except String Unit := do
  let _ ← checkModuleListWith allowVerified [] [] [] (mods ++ [leaf])
  .ok ()

abbrev checkDAG := checkDAGWith false
abbrev checkUpgradedDAG := checkDAGWith true

end StaticPyret
