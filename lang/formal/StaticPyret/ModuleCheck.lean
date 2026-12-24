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

def checkTopDecls (Δ : Adts) (D_sig : Defs) : List TopDecl → Except String Defs
  | [] => .ok D_sig
  | .funGroup fg :: rest => do
    checkDefList Δ (D_sig ++ fg) fg
    checkTopDecls Δ (D_sig ++ fg) rest
  | .valDecl ty init :: rest =>
    if checkInputAllocs Δ init && freeFrom 0 0 0 ty && WfTy Δ 0 [] [] ty then do
      let actual ← synthExpr Δ D_sig 0 [] [] [] init
      if subCheck subCheckFuel actual ty then
        checkTopDecls Δ (D_sig ++ [{ ty := ty, body := .lit .nothing }]) rest
      else .error "val-decl type mismatch"
    else .error "invalid val-decl"

def checkModuleInEnv (Δ : Adts) (D_sig : Defs) (m : ModuleUnit) : Except String (Adts × Defs) :=
  if m.baseAdts == Δ.length && m.baseDefs == D_sig.length then
    let Δ' := Δ ++ m.adts
    if checkWfAdts Δ' then do
      let D' ← checkTopDecls Δ' D_sig m.decls
      if checkHooksInDefs Δ' D' then
        match m.main with
        | none => .ok (Δ', D')
        | some (mainE, mainTy) =>
          if checkInputAllocs Δ' mainE && freeFrom 0 0 0 mainTy && WfTy Δ' 0 [] [] mainTy then do
            let mTy ← synthExpr Δ' D' 0 [] [] [] mainE
            if subCheck subCheckFuel mTy mainTy then
              .ok (Δ', D')
            else .error "main expression type mismatch"
          else .error "ill-formed module main"
      else .error "ill-formed module equals hooks"
    else .error "ill-formed module adts"
  else .error "module base offset mismatch"

def checkModuleSigInEnv (Δ : Adts) (D_sig : Defs) (baseAdts baseDefs : Nat)
    (adts : List AdtDecl) (slotTys : List Ty) : Except String (Adts × Defs) :=
  if baseAdts == Δ.length && baseDefs == D_sig.length then
    let Δ' := Δ ++ adts
    if checkWfAdts Δ' then
      if slotTys.all (fun ty => freeFrom 0 0 0 ty && WfTy Δ' 0 [] [] ty) then
        let stubDefs := slotTys.map (fun ty => ({ ty := ty, body := .lit .nothing } : DefEntry))
        let D' := D_sig ++ stubDefs
        if checkHooksInDefs Δ' D' then
          .ok (Δ', D')
        else .error "ill-formed module signature equals hooks"
      else .error "ill-formed module signature slot type"
    else .error "ill-formed module signature adts"
  else .error "module signature base offset mismatch"

def checkModuleList (Δ : Adts) (D_sig : Defs) : List ModuleUnit → Except String (Adts × Defs)
  | [] => .ok (Δ, D_sig)
  | m :: ms => do
    let (Δ', D') ← checkModuleInEnv Δ D_sig m
    checkModuleList Δ' D' ms

def checkDAG (mods : List ModuleUnit) (leaf : ModuleUnit) : Except String Unit := do
  let _ ← checkModuleList [] [] (mods ++ [leaf])
  .ok ()

end StaticPyret
