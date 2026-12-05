import StaticPyret.Types
import StaticPyret.PrimId
import StaticPyret.Syntax
import StaticPyret.Subtyping
import StaticPyret.Prim
import StaticPyret.Typing

namespace StaticPyret

mutual
def synthExpr (Δ : Defs) (Γ : List Ty) : Expr → Except String Ty
  | .bvar i =>
    match Γ[i]? with
    | some t => .ok t
    | none => .error "unbound bvar"
  | .gvar i =>
    match Δ[i]? with
    | some d => .ok d.ty
    | none => .error "unbound gvar"
  | .lit (.num _) => .ok .num
  | .lit (.str _) => .ok .str
  | .lit (.bool _) => .ok .bool
  | .lit .nothing => .ok .nothing
  | .lam paramTys body => do
    let retTy ← synthExpr Δ (paramTys ++ Γ) body
    .ok (.arrow paramTys retTy)
  | .recLam sig bodies idx =>
    if sig.length == bodies.length then
      match sig[idx]? with
      | some (ps, rt) => do
        checkRecBodies Δ (sigArrows sig ++ Γ) sig bodies
        .ok (.arrow ps rt)
      | none => .error "rec-lam index out of bounds"
    else .error "rec-lam signature/body length mismatch"
  | .letrec sig bodies body =>
    if sig.length == bodies.length then do
      checkRecBodies Δ (sigArrows sig ++ Γ) sig bodies
      synthExpr Δ (sigArrows sig ++ Γ) body
    else .error "letrec signature/body length mismatch"
  | .app fn args => do
    let fnTy ← synthExpr Δ Γ fn
    match fnTy with
    | .arrow paramTys retTy =>
      checkArgList Δ Γ args paramTys
      .ok retTy
    | _ => .error "application of non-arrow type"
  | .primApp p args => do
    let dp := δ_ty p
    checkArgList Δ Γ args dp.1
    .ok dp.2
  | .let_ ty val body => do
    let valTy ← synthExpr Δ Γ val
    if subCheck valTy ty then
      synthExpr Δ (ty :: Γ) body
    else .error "let binding type mismatch"
  | .if_ cond tBr eBr => do
    let cTy ← synthExpr Δ Γ cond
    if subCheck cTy .bool then
      let tTy ← synthExpr Δ Γ tBr
      let eTy ← synthExpr Δ Γ eBr
      if subCheck tTy eTy then .ok eTy
      else if subCheck eTy tTy then .ok tTy
      else .ok (.union tTy eTy)
    else .error "if condition must be bool"
  | .seq e1 e2 => do
    let _ ← synthExpr Δ Γ e1
    synthExpr Δ Γ e2
  | .sub e T => do
    let S ← synthExpr Δ Γ e
    if subCheck S T then .ok T
    else .error "invalid subtype coercion"
  | .raise e => do
    let _ ← synthExpr Δ Γ e
    .ok .bot
termination_by e => sizeOf e

def checkArgList (Δ : Defs) (Γ : List Ty) : List Expr → List Ty → Except String Unit
  | [], [] => .ok ()
  | e :: es, t :: ts => do
    let eTy ← synthExpr Δ Γ e
    if subCheck eTy t then
      checkArgList Δ Γ es ts
    else .error "argument type mismatch"
  | _, _ => .error "argument arity mismatch"
termination_by es _ => sizeOf es

def checkRecBodies (Δ : Defs) (Γ_rec : List Ty) :
    List (List Ty × Ty) → List Expr → Except String Unit
  | [], [] => .ok ()
  | s :: ss, b :: bs => do
    let bTy ← synthExpr Δ (s.1 ++ Γ_rec) b
    if subCheck bTy s.2 then
      checkRecBodies Δ Γ_rec ss bs
    else .error "recursive function body type mismatch"
  | _, _ => .error "recursive signature/body arity mismatch"
termination_by _ bs => sizeOf bs
end

def checkDefList (Δ : Defs) : List DefEntry → Except String Unit
  | [] => .ok ()
  | d :: ds =>
    if isVal d.body then do
      let bTy ← synthExpr Δ [] d.body
      if subCheck bTy d.ty then
        checkDefList Δ ds
      else .error "def type mismatch"
    else .error "def body is not a syntactic value"

def checkProgram (p : Program) : Except String Unit := do
  checkDefList p.defs p.defs
  let mainActual ← synthExpr p.defs [] p.main
  if subCheck mainActual p.mainTy then
    .ok ()
  else .error "main expression type mismatch"

private theorem bind_ok_inv {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem synthExpr_sound_aux (Δ : Defs) :
    ∀ n : Nat,
      (∀ Γ e T, sizeOf e ≤ n → synthExpr Δ Γ e = .ok T → HasType Δ Γ e T) ∧
      (∀ Γ es ts, sizeOf es ≤ n → checkArgList Δ Γ es ts = .ok () → HasTypeArgs Δ Γ es ts) ∧
      (∀ Γ_rec ss bs, sizeOf bs ≤ n → checkRecBodies Δ Γ_rec ss bs = .ok () → HasTypeBodies Δ Γ_rec ss bs)
  | 0 =>
    ⟨fun _ e _ hsz _ => by cases e <;> simp +arith at hsz,
     fun _ es ts hsz h => by
       cases es with
       | nil =>
         cases ts with
         | nil => exact .nil
         | cons _ _ => simp [checkArgList] at h
       | cons _ _ => simp +arith at hsz,
     fun _ ss bs hsz h => by
       cases bs with
       | nil =>
         cases ss with
         | nil => exact .nil
         | cons _ _ => simp [checkRecBodies] at h
       | cons _ _ => simp +arith at hsz⟩
  | n + 1 => by
    obtain ⟨ihE, ihArgs, ihBodies⟩ := synthExpr_sound_aux Δ n
    refine ⟨?_, ?_, ?_⟩
    · intro Γ e T hsz h
      cases e with
      | bvar i =>
        unfold synthExpr at h
        cases hget : Γ[i]? with
        | none => simp [hget] at h
        | some t =>
          simp [hget] at h
          cases h
          exact .t_bvar hget
      | gvar i =>
        unfold synthExpr at h
        cases hget : Δ[i]? with
        | none => simp [hget] at h
        | some d =>
          simp [hget] at h
          cases h
          exact .t_gvar hget
      | lit l =>
        cases l <;> unfold synthExpr at h <;> cases h
        · exact .t_lit_num
        · exact .t_lit_str
        · exact .t_lit_bool
        · exact .t_lit_nothing
      | lam paramTys body =>
        unfold synthExpr at h
        obtain ⟨retTy, hbody, hret⟩ := bind_ok_inv h
        cases hret
        have hb : sizeOf body ≤ n := by simp +arith at hsz; omega
        exact .t_lam (ihE (paramTys ++ Γ) body retTy hb hbody)
      | recLam sig bodies idx =>
        unfold synthExpr at h
        split at h
        · rename_i hlenB
          have hlen : sig.length = bodies.length := LawfulBEq.eq_of_beq hlenB
          cases hidx : sig[idx]? with
          | none => simp [hidx] at h
          | some pr =>
            rcases pr with ⟨ps, rt⟩
            simp [hidx] at h
            obtain ⟨_, hbodies, hret⟩ := bind_ok_inv h
            cases hret
            have hbs : sizeOf bodies ≤ n := by simp +arith at hsz; omega
            exact .t_recLam hlen hidx (ihBodies (sigArrows sig ++ Γ) sig bodies hbs hbodies)
        · cases h
      | letrec sig bodies body =>
        unfold synthExpr at h
        split at h
        · rename_i hlenB
          have hlen : sig.length = bodies.length := LawfulBEq.eq_of_beq hlenB
          obtain ⟨_, hbodies, hbody⟩ := bind_ok_inv h
          have hbs : sizeOf bodies ≤ n := by simp +arith at hsz; omega
          have hb : sizeOf body ≤ n := by simp +arith at hsz; omega
          exact .t_letrec hlen
            (ihBodies (sigArrows sig ++ Γ) sig bodies hbs hbodies)
            (ihE (sigArrows sig ++ Γ) body T hb hbody)
        · cases h
      | app fn args =>
        unfold synthExpr at h
        obtain ⟨fnTy, hfn, hrest⟩ := bind_ok_inv h
        cases fnTy with
        | arrow paramTys retTy =>
          obtain ⟨_, hargs, hret⟩ := bind_ok_inv hrest
          cases hret
          have hsFn : sizeOf fn ≤ n := by simp +arith at hsz; omega
          have hsArgs : sizeOf args ≤ n := by simp +arith at hsz; omega
          exact .t_app (ihE Γ fn (.arrow paramTys T) hsFn hfn) (ihArgs Γ args paramTys hsArgs hargs)
        | _ => cases hrest
      | primApp p args =>
        unfold synthExpr at h
        obtain ⟨_, hargs, hret⟩ := bind_ok_inv h
        cases hret
        have hsArgs : sizeOf args ≤ n := by simp +arith at hsz; omega
        have hdp : δ_ty p = ((δ_ty p).1, (δ_ty p).2) := by cases δ_ty p; rfl
        exact .t_primApp hdp (ihArgs Γ args (δ_ty p).1 hsArgs hargs)
      | let_ ty val body =>
        unfold synthExpr at h
        obtain ⟨valTy, hval, hrest⟩ := bind_ok_inv h
        split at hrest
        · rename_i hsub
          have hsVal : sizeOf val ≤ n := by simp +arith at hsz; omega
          have hsBody : sizeOf body ≤ n := by simp +arith at hsz; omega
          have htVal := HasType.t_subsumption (ihE Γ val valTy hsVal hval) (subCheck_sound hsub)
          exact .t_let htVal (ihE (ty :: Γ) body T hsBody hrest)
        · cases hrest
      | if_ cond tBr eBr =>
        unfold synthExpr at h
        obtain ⟨cTy, hc, hrest⟩ := bind_ok_inv h
        split at hrest
        · rename_i hcSub
          obtain ⟨tTy, ht, hrest2⟩ := bind_ok_inv hrest
          obtain ⟨eTy, he, hrest3⟩ := bind_ok_inv hrest2
          have hsC : sizeOf cond ≤ n := by simp +arith at hsz; omega
          have hsT : sizeOf tBr ≤ n := by simp +arith at hsz; omega
          have hsE : sizeOf eBr ≤ n := by simp +arith at hsz; omega
          have htCond := HasType.t_subsumption (ihE Γ cond cTy hsC hc) (subCheck_sound hcSub)
          have htT := ihE Γ tBr tTy hsT ht
          have htE := ihE Γ eBr eTy hsE he
          split at hrest3
          · rename_i hte
            cases hrest3
            exact .t_if htCond (.t_subsumption htT (subCheck_sound hte)) htE
          · split at hrest3
            · rename_i het
              cases hrest3
              exact .t_if htCond htT (.t_subsumption htE (subCheck_sound het))
            · cases hrest3
              exact .t_if htCond
                (.t_subsumption htT (.sub_union_l .sub_refl))
                (.t_subsumption htE (.sub_union_r .sub_refl))
        · cases hrest
      | seq e1 e2 =>
        unfold synthExpr at h
        obtain ⟨T1, he1, he2⟩ := bind_ok_inv h
        have hs1 : sizeOf e1 ≤ n := by simp +arith at hsz; omega
        have hs2 : sizeOf e2 ≤ n := by simp +arith at hsz; omega
        exact .t_seq (ihE Γ e1 T1 hs1 he1) (ihE Γ e2 T hs2 he2)
      | sub e U =>
        unfold synthExpr at h
        obtain ⟨S, he, hrest⟩ := bind_ok_inv h
        split at hrest
        · rename_i hsub
          cases hrest
          have hsE : sizeOf e ≤ n := by simp +arith at hsz; omega
          exact .t_sub (ihE Γ e S hsE he) (subCheck_sound hsub)
        · cases hrest
      | raise e =>
        unfold synthExpr at h
        obtain ⟨eTy, he, hret⟩ := bind_ok_inv h
        cases hret
        have hsE : sizeOf e ≤ n := by simp +arith at hsz; omega
        exact .t_raise (.t_subsumption (ihE Γ e eTy hsE he) .sub_top)
    · intro Γ es ts hsz h
      cases es with
      | nil =>
        cases ts with
        | nil => exact .nil
        | cons _ _ => simp [checkArgList] at h
      | cons e restE =>
        cases ts with
        | nil => simp [checkArgList] at h
        | cons t restT =>
          unfold checkArgList at h
          obtain ⟨eTy, he, hrest⟩ := bind_ok_inv h
          split at hrest
          · rename_i hsub
            have hsE : sizeOf e ≤ n := by simp +arith at hsz; omega
            have hsRest : sizeOf restE ≤ n := by simp +arith at hsz; omega
            exact .cons
              (.t_subsumption (ihE Γ e eTy hsE he) (subCheck_sound hsub))
              (ihArgs Γ restE restT hsRest hrest)
          · cases hrest
    · intro Γ_rec ss bs hsz h
      cases bs with
      | nil =>
        cases ss with
        | nil => exact .nil
        | cons _ _ => simp [checkRecBodies] at h
      | cons b restB =>
        cases ss with
        | nil => simp [checkRecBodies] at h
        | cons s restS =>
          unfold checkRecBodies at h
          obtain ⟨bTy, hb, hrest⟩ := bind_ok_inv h
          split at hrest
          · rename_i hsub
            have hsB : sizeOf b ≤ n := by simp +arith at hsz; omega
            have hsRest : sizeOf restB ≤ n := by simp +arith at hsz; omega
            exact .cons
              (.t_subsumption (ihE (s.1 ++ Γ_rec) b bTy hsB hb) (subCheck_sound hsub))
              (ihBodies Γ_rec restS restB hsRest hrest)
          · cases hrest

theorem synthExpr_sound {Δ : Defs} {Γ : List Ty} {e : Expr} {T : Ty}
    (h : synthExpr Δ Γ e = .ok T) : HasType Δ Γ e T :=
  (synthExpr_sound_aux Δ (sizeOf e)).1 Γ e T (Nat.le_refl _) h

private theorem checkDefList_sound {Δ : Defs} :
    ∀ {ds : List DefEntry}, checkDefList Δ ds = .ok () →
      ∀ d ∈ ds, isVal d.body = true ∧ HasType Δ [] d.body d.ty
  | [], _, d, hd => by cases hd
  | d0 :: ds, h, d, hd => by
    unfold checkDefList at h
    split at h
    · rename_i hv
      obtain ⟨bTy, hb, hrest⟩ := bind_ok_inv h
      split at hrest
      · rename_i hsub
        cases List.mem_cons.mp hd with
        | inl heq =>
          subst heq
          exact ⟨hv, .t_subsumption (synthExpr_sound hb) (subCheck_sound hsub)⟩
        | inr hmem =>
          exact checkDefList_sound hrest d hmem
      · cases hrest
    · cases h

theorem checkProgram_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p := by
  unfold checkProgram at h
  obtain ⟨_, hdefs, hrest⟩ := bind_ok_inv h
  obtain ⟨mainActual, hmain, hsubB⟩ := bind_ok_inv hrest
  split at hsubB
  · rename_i hsub
    exact ⟨checkDefList_sound hdefs, .t_subsumption (synthExpr_sound hmain) (subCheck_sound hsub)⟩
  · cases hsubB

theorem synthCheck_sound {p : Program} (h : checkProgram p = .ok ()) : WfProgram p :=
  checkProgram_sound h

end StaticPyret
