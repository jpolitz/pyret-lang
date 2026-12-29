import StaticPyretVerify.StoreFree

namespace StaticPyretVerify

open StaticPyret

mutual
inductive CanonRel : Expr → Expr → Prop where
  | canon_if_else {c1 c2 t1 t2 e2 : Expr} :
      CanonRel c1 c2 → CanonRel t1 t2 →
      CanonRel (.if_ c1 t1 (.raise (.lit .nothing))) (.if_ c2 t2 e2)
  | c_bvar (i : Nat) : CanonRel (.bvar i) (.bvar i)
  | c_gvar (i : Nat) : CanonRel (.gvar i) (.gvar i)
  | c_lit (l : Lit) : CanonRel (.lit l) (.lit l)
  | c_lam (ps : List Ty) {b1 b2 : Expr} :
      CanonRel b1 b2 → CanonRel (.lam ps b1) (.lam ps b2)
  | c_recLam (sig : List RecSig) {bs1 bs2 : List Expr} (idx : Nat) (pas : List PolyArg) :
      CanonRelList bs1 bs2 → CanonRel (.recLam sig bs1 idx pas) (.recLam sig bs2 idx pas)
  | c_letrec (sig : List RecSig) {bs1 bs2 : List Expr} {b1 b2 : Expr} :
      CanonRelList bs1 bs2 → CanonRel b1 b2 →
      CanonRel (.letrec sig bs1 b1) (.letrec sig bs2 b2)
  | c_methVal (st : Ty) {b1 b2 : Expr} :
      CanonRel b1 b2 → CanonRel (.methVal st b1) (.methVal st b2)
  | c_tyLam {b1 b2 : Expr} : CanonRel b1 b2 → CanonRel (.tyLam b1) (.tyLam b2)
  | c_tyApp {x1 x2 : Expr} (t : Ty) : CanonRel x1 x2 → CanonRel (.tyApp x1 t) (.tyApp x2 t)
  | c_keyLam (av : List ColKey) {b1 b2 : Expr} :
      CanonRel b1 b2 → CanonRel (.keyLam av b1) (.keyLam av b2)
  | c_keyApp {x1 x2 : Expr} (k : ColKey) :
      CanonRel x1 x2 → CanonRel (.keyApp x1 k) (.keyApp x2 k)
  | c_rowLam (av : List ColKey) {b1 b2 : Expr} :
      CanonRel b1 b2 → CanonRel (.rowLam av b1) (.rowLam av b2)
  | c_rowApp {x1 x2 : Expr} (s : Schema) :
      CanonRel x1 x2 → CanonRel (.rowApp x1 s) (.rowApp x2 s)
  | c_fold (t : Ty) {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.fold t x1) (.fold t x2)
  | c_unfold {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.unfold x1) (.unfold x2)
  | c_tuple (al : Option Nat) {es1 es2 : List Expr} :
      CanonRelList es1 es2 → CanonRel (.tuple al es1) (.tuple al es2)
  | c_tupleGet {x1 x2 : Expr} (idx : Nat) :
      CanonRel x1 x2 → CanonRel (.tupleGet x1 idx) (.tupleGet x2 idx)
  | c_record (al : Option Nat) {fs1 fs2 : List (PString × Expr)} :
      CanonRelFields fs1 fs2 → CanonRel (.record al fs1) (.record al fs2)
  | c_recExtend {b1 b2 : Expr} {u1 u2 : List (PString × Expr)} :
      CanonRel b1 b2 → CanonRelFields u1 u2 →
      CanonRel (.recExtend b1 u1) (.recExtend b2 u2)
  | c_instFields {x1 x2 : Expr} (is_ : List FieldPolyInst) :
      CanonRel x1 x2 → CanonRel (.instFields x1 is_) (.instFields x2 is_)
  | c_getField {x1 x2 : Expr} (k : PString) :
      CanonRel x1 x2 → CanonRel (.getField x1 k) (.getField x2 k)
  | c_getFieldDirect {x1 x2 : Expr} (k : PString) :
      CanonRel x1 x2 → CanonRel (.getFieldDirect x1 k) (.getFieldDirect x2 k)
  | c_rowLit (al : Option Nat) {fs1 fs2 : List (PString × Expr)} :
      CanonRelFields fs1 fs2 → CanonRel (.rowLit al fs1) (.rowLit al fs2)
  | c_rowLit1 {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rowLit1 a1 b1) (.rowLit1 a2 b2)
  | c_rowGet {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rowGet a1 b1) (.rowGet a2 b2)
  | c_rowHas {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rowHas a1 b1) (.rowHas a2 b2)
  | c_rowColCount {x1 x2 : Expr} :
      CanonRel x1 x2 → CanonRel (.rowColCount x1) (.rowColCount x2)
  | c_rowColNameN {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rowColNameN a1 b1) (.rowColNameN a2 b2)
  | c_tableLit (al : Option Nat) (cs : List PString) (ts : List Ty) {rs1 rs2 : List (List Expr)} :
      CanonRelRows rs1 rs2 → CanonRel (.tableLit al cs ts rs1) (.tableLit al cs ts rs2)
  | c_tableEmpty1 {x1 x2 : Expr} (vt : Ty) :
      CanonRel x1 x2 → CanonRel (.tableEmpty1 x1 vt) (.tableEmpty1 x2 vt)
  | c_tableEmptyFromRow {x1 x2 : Expr} :
      CanonRel x1 x2 → CanonRel (.tableEmptyFromRow x1) (.tableEmptyFromRow x2)
  | c_tableLen {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.tableLen x1) (.tableLen x2)
  | c_tableColCount {x1 x2 : Expr} :
      CanonRel x1 x2 → CanonRel (.tableColCount x1) (.tableColCount x2)
  | c_tableColNameN {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableColNameN a1 b1) (.tableColNameN a2 b2)
  | c_tableRowN {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableRowN a1 b1) (.tableRowN a2 b2)
  | c_tableCell {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.tableCell a1 b1 c1) (.tableCell a2 b2 c2)
  | c_tableCellIndex {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.tableCellIndex a1 b1 c1) (.tableCellIndex a2 b2 c2)
  | c_tableRow {t1 t2 : Expr} {as1 as2 : List Expr} :
      CanonRel t1 t2 → CanonRelList as1 as2 → CanonRel (.tableRow t1 as1) (.tableRow t2 as2)
  | c_tableEmpty {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.tableEmpty x1) (.tableEmpty x2)
  | c_tableAddRow {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableAddRow a1 b1) (.tableAddRow a2 b2)
  | c_tableStack {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableStack a1 b1) (.tableStack a2 b2)
  | c_tableHConcat {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableHConcat a1 b1) (.tableHConcat a2 b2)
  | c_tableReplaceCol {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.tableReplaceCol a1 b1 c1) (.tableReplaceCol a2 b2 c2)
  | c_tableDrop {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tableDrop a1 b1) (.tableDrop a2 b2)
  | c_tableRename {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.tableRename a1 b1 c1) (.tableRename a2 b2 c2)
  | c_tableSelect {t1 t2 : Expr} {cs1 cs2 : List Expr} :
      CanonRel t1 t2 → CanonRelList cs1 cs2 → CanonRel (.tableSelect t1 cs1) (.tableSelect t2 cs2)
  | c_refVal (loc : Nat) : CanonRel (.refVal loc) (.refVal loc)
  | c_allocRef (t : Ty) {x1 x2 : Expr} :
      CanonRel x1 x2 → CanonRel (.allocRef t x1) (.allocRef t x2)
  | c_allocUninit (t : Ty) : CanonRel (.allocUninit t) (.allocUninit t)
  | c_deref {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.deref x1) (.deref x2)
  | c_setRef {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.setRef a1 b1) (.setRef a2 b2)
  | c_arrVal (loc : Nat) : CanonRel (.arrVal loc) (.arrVal loc)
  | c_rawArrayLit (t : Ty) {es1 es2 : List Expr} :
      CanonRelList es1 es2 → CanonRel (.rawArrayLit t es1) (.rawArrayLit t es2)
  | c_rawArrayOf (t : Ty) {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rawArrayOf t a1 b1) (.rawArrayOf t a2 b2)
  | c_rawArrayGet {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.rawArrayGet a1 b1) (.rawArrayGet a2 b2)
  | c_rawArraySet {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.rawArraySet a1 b1 c1) (.rawArraySet a2 b2 c2)
  | c_rawArrayLen {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.rawArrayLen x1) (.rawArrayLen x2)
  | c_adtCtor (a v : Nat) (ts : List Ty) (al : Option Nat) {es1 es2 : List Expr} :
      CanonRelList es1 es2 → CanonRel (.adtCtor a v ts al es1) (.adtCtor a v ts al es2)
  | c_cases (a : Nat) (ts : List Ty) (rt : Ty) {s1 s2 : Expr} {bs1 bs2 : List (Nat × Expr)} {eb1 eb2 : Option Expr} :
      CanonRel s1 s2 → CanonRelBranches bs1 bs2 → CanonRelOpt eb1 eb2 →
      CanonRel (.cases_ a ts rt s1 bs1 eb1) (.cases_ a ts rt s2 bs2 eb2)
  | c_isAdt (a : Nat) {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.isAdt a x1) (.isAdt a x2)
  | c_isVariant (a v : Nat) {x1 x2 : Expr} :
      CanonRel x1 x2 → CanonRel (.isVariant a v x1) (.isVariant a v x2)
  | c_asTag (g : GroundTag) {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.asTag g a1 b1) (.asTag g a2 b2)
  | c_app {f1 f2 : Expr} {as1 as2 : List Expr} :
      CanonRel f1 f2 → CanonRelList as1 as2 → CanonRel (.app f1 as1) (.app f2 as2)
  | c_primApp (p : Prim) {as1 as2 : List Expr} :
      CanonRelList as1 as2 → CanonRel (.primApp p as1) (.primApp p as2)
  | c_eqStep (s r m : Nat) {as1 as2 : List Expr} :
      CanonRelList as1 as2 → CanonRel (.eqStep s r m as1) (.eqStep s r m as2)
  | c_let (t : Ty) {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.let_ t a1 b1) (.let_ t a2 b2)
  | c_if {a1 a2 b1 b2 c1 c2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel c1 c2 →
      CanonRel (.if_ a1 b1 c1) (.if_ a2 b2 c2)
  | c_seq {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.seq a1 b1) (.seq a2 b2)
  | c_sub {x1 x2 : Expr} (t : Ty) : CanonRel x1 x2 → CanonRel (.sub x1 t) (.sub x2 t)
  | c_tryCatch {a1 a2 b1 b2 : Expr} :
      CanonRel a1 a2 → CanonRel b1 b2 → CanonRel (.tryCatch a1 b1) (.tryCatch a2 b2)
  | c_raise {x1 x2 : Expr} : CanonRel x1 x2 → CanonRel (.raise x1) (.raise x2)

inductive CanonRelList : List Expr → List Expr → Prop where
  | nil : CanonRelList [] []
  | cons {x1 x2 : Expr} {xs1 xs2 : List Expr} :
      CanonRel x1 x2 → CanonRelList xs1 xs2 → CanonRelList (x1 :: xs1) (x2 :: xs2)

inductive CanonRelFields : List (PString × Expr) → List (PString × Expr) → Prop where
  | nil : CanonRelFields [] []
  | cons (k : PString) {x1 x2 : Expr} {fs1 fs2 : List (PString × Expr)} :
      CanonRel x1 x2 → CanonRelFields fs1 fs2 → CanonRelFields ((k, x1) :: fs1) ((k, x2) :: fs2)

inductive CanonRelRows : List (List Expr) → List (List Expr) → Prop where
  | nil : CanonRelRows [] []
  | cons {r1 r2 : List Expr} {rs1 rs2 : List (List Expr)} :
      CanonRelList r1 r2 → CanonRelRows rs1 rs2 → CanonRelRows (r1 :: rs1) (r2 :: rs2)

inductive CanonRelBranches : List (Nat × Expr) → List (Nat × Expr) → Prop where
  | nil : CanonRelBranches [] []
  | cons (vi : Nat) {b1 b2 : Expr} {bs1 bs2 : List (Nat × Expr)} :
      CanonRel b1 b2 → CanonRelBranches bs1 bs2 → CanonRelBranches ((vi, b1) :: bs1) ((vi, b2) :: bs2)

inductive CanonRelOpt : Option Expr → Option Expr → Prop where
  | none : CanonRelOpt none none
  | some {e1 e2 : Expr} : CanonRel e1 e2 → CanonRelOpt (some e1) (some e2)
end

def CanonDefsRel (canonDefs origDefs : Defs) : Prop :=
  List.Forall₂ (fun d1 d2 => d1.ty = d2.ty ∧ CanonRel d1.body d2.body) canonDefs origDefs

mutual
theorem CanonRel.refl : (e : Expr) → CanonRel e e
  | .bvar i => .c_bvar i
  | .gvar i => .c_gvar i
  | .lit l => .c_lit l
  | .lam ps b => .c_lam ps (CanonRel.refl b)
  | .recLam s bs i p => .c_recLam s i p (CanonRelList.refl bs)
  | .letrec s bs b => .c_letrec s (CanonRelList.refl bs) (CanonRel.refl b)
  | .methVal st b => .c_methVal st (CanonRel.refl b)
  | .tyLam b => .c_tyLam (CanonRel.refl b)
  | .tyApp x t => .c_tyApp t (CanonRel.refl x)
  | .keyLam av b => .c_keyLam av (CanonRel.refl b)
  | .keyApp x k => .c_keyApp k (CanonRel.refl x)
  | .rowLam av b => .c_rowLam av (CanonRel.refl b)
  | .rowApp x s => .c_rowApp s (CanonRel.refl x)
  | .fold t x => .c_fold t (CanonRel.refl x)
  | .unfold x => .c_unfold (CanonRel.refl x)
  | .tuple al es => .c_tuple al (CanonRelList.refl es)
  | .tupleGet x i => .c_tupleGet i (CanonRel.refl x)
  | .record al fs => .c_record al (CanonRelFields.refl fs)
  | .recExtend b u => .c_recExtend (CanonRel.refl b) (CanonRelFields.refl u)
  | .instFields x is_ => .c_instFields is_ (CanonRel.refl x)
  | .getField x k => .c_getField k (CanonRel.refl x)
  | .getFieldDirect x k => .c_getFieldDirect k (CanonRel.refl x)
  | .rowLit al fs => .c_rowLit al (CanonRelFields.refl fs)
  | .rowLit1 a b => .c_rowLit1 (CanonRel.refl a) (CanonRel.refl b)
  | .rowGet a b => .c_rowGet (CanonRel.refl a) (CanonRel.refl b)
  | .rowHas a b => .c_rowHas (CanonRel.refl a) (CanonRel.refl b)
  | .rowColCount x => .c_rowColCount (CanonRel.refl x)
  | .rowColNameN a b => .c_rowColNameN (CanonRel.refl a) (CanonRel.refl b)
  | .tableLit al cs ts rs => .c_tableLit al cs ts (CanonRelRows.refl rs)
  | .tableEmpty1 x t => .c_tableEmpty1 t (CanonRel.refl x)
  | .tableEmptyFromRow x => .c_tableEmptyFromRow (CanonRel.refl x)
  | .tableLen x => .c_tableLen (CanonRel.refl x)
  | .tableColCount x => .c_tableColCount (CanonRel.refl x)
  | .tableColNameN a b => .c_tableColNameN (CanonRel.refl a) (CanonRel.refl b)
  | .tableRowN a b => .c_tableRowN (CanonRel.refl a) (CanonRel.refl b)
  | .tableCell a b c => .c_tableCell (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .tableCellIndex a b c => .c_tableCellIndex (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .tableRow t as_ => .c_tableRow (CanonRel.refl t) (CanonRelList.refl as_)
  | .tableEmpty x => .c_tableEmpty (CanonRel.refl x)
  | .tableAddRow a b => .c_tableAddRow (CanonRel.refl a) (CanonRel.refl b)
  | .tableStack a b => .c_tableStack (CanonRel.refl a) (CanonRel.refl b)
  | .tableHConcat a b => .c_tableHConcat (CanonRel.refl a) (CanonRel.refl b)
  | .tableReplaceCol a b c => .c_tableReplaceCol (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .tableDrop a b => .c_tableDrop (CanonRel.refl a) (CanonRel.refl b)
  | .tableRename a b c => .c_tableRename (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .tableSelect t cs => .c_tableSelect (CanonRel.refl t) (CanonRelList.refl cs)
  | .refVal l => .c_refVal l
  | .allocRef t x => .c_allocRef t (CanonRel.refl x)
  | .allocUninit t => .c_allocUninit t
  | .deref x => .c_deref (CanonRel.refl x)
  | .setRef a b => .c_setRef (CanonRel.refl a) (CanonRel.refl b)
  | .arrVal l => .c_arrVal l
  | .rawArrayLit t es => .c_rawArrayLit t (CanonRelList.refl es)
  | .rawArrayOf t a b => .c_rawArrayOf t (CanonRel.refl a) (CanonRel.refl b)
  | .rawArrayGet a b => .c_rawArrayGet (CanonRel.refl a) (CanonRel.refl b)
  | .rawArraySet a b c => .c_rawArraySet (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .rawArrayLen x => .c_rawArrayLen (CanonRel.refl x)
  | .adtCtor a v ts al es => .c_adtCtor a v ts al (CanonRelList.refl es)
  | .cases_ a ts rt s bs eb => .c_cases a ts rt (CanonRel.refl s) (CanonRelBranches.refl bs) (CanonRelOpt.refl eb)
  | .isAdt a x => .c_isAdt a (CanonRel.refl x)
  | .isVariant a v x => .c_isVariant a v (CanonRel.refl x)
  | .asTag g a b => .c_asTag g (CanonRel.refl a) (CanonRel.refl b)
  | .app f as_ => .c_app (CanonRel.refl f) (CanonRelList.refl as_)
  | .primApp p as_ => .c_primApp p (CanonRelList.refl as_)
  | .eqStep s r m as_ => .c_eqStep s r m (CanonRelList.refl as_)
  | .let_ t a b => .c_let t (CanonRel.refl a) (CanonRel.refl b)
  | .if_ a b c => .c_if (CanonRel.refl a) (CanonRel.refl b) (CanonRel.refl c)
  | .seq a b => .c_seq (CanonRel.refl a) (CanonRel.refl b)
  | .sub x t => .c_sub t (CanonRel.refl x)
  | .tryCatch a b => .c_tryCatch (CanonRel.refl a) (CanonRel.refl b)
  | .raise x => .c_raise (CanonRel.refl x)

theorem CanonRelList.refl : (es : List Expr) → CanonRelList es es
  | [] => .nil
  | x :: xs => .cons (CanonRel.refl x) (CanonRelList.refl xs)

theorem CanonRelFields.refl : (fs : List (PString × Expr)) → CanonRelFields fs fs
  | [] => .nil
  | (k, x) :: xs => .cons k (CanonRel.refl x) (CanonRelFields.refl xs)

theorem CanonRelRows.refl : (rs : List (List Expr)) → CanonRelRows rs rs
  | [] => .nil
  | r :: rs => .cons (CanonRelList.refl r) (CanonRelRows.refl rs)

theorem CanonRelBranches.refl : (bs : List (Nat × Expr)) → CanonRelBranches bs bs
  | [] => .nil
  | (vi, b) :: bs => .cons vi (CanonRel.refl b) (CanonRelBranches.refl bs)

theorem CanonRelOpt.refl : (opt : Option Expr) → CanonRelOpt opt opt
  | none => .none
  | some e => .some (CanonRel.refl e)
end

theorem CanonDefsRel.refl (D : Defs) : CanonDefsRel D D := by
  induction D with
  | nil => exact .nil
  | cons d ds ih => exact .cons ⟨rfl, CanonRel.refl d.body⟩ ih

theorem CanonDefsRel.append {xs1 xs2 ys1 ys2 : Defs}
    (hx : CanonDefsRel xs1 xs2) (hy : CanonDefsRel ys1 ys2) :
    CanonDefsRel (xs1 ++ ys1) (xs2 ++ ys2) := by
  induction hx with
  | nil => exact hy
  | cons hd _ ih => exact .cons hd ih

theorem CanonDefsRel.getElem?_some {D1 D2 : Defs} {i : Nat} {d1 : DefEntry}
    (hRel : CanonDefsRel D1 D2) (h : D1[i]? = some d1) :
    ∃ d2, D2[i]? = some d2 ∧ d1.ty = d2.ty ∧ CanonRel d1.body d2.body := by
  induction hRel generalizing i with
  | nil => cases h
  | cons hd _ ih =>
    cases i with
    | zero =>
      cases h
      exact ⟨_, rfl, hd.1, hd.2⟩
    | succ j =>
      exact ih (by simpa using h)

theorem CanonRelList.toForall2 : ∀ {es1 es2 : List Expr},
    CanonRelList es1 es2 → List.Forall₂ CanonRel es1 es2
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons hx hxs.toForall2

theorem CanonRelList.ofForall2 : ∀ {es1 es2 : List Expr},
    List.Forall₂ CanonRel es1 es2 → CanonRelList es1 es2
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons hx (CanonRelList.ofForall2 hxs)

theorem CanonRelFields.toForall2 : ∀ {fs1 fs2 : List (PString × Expr)},
    CanonRelFields fs1 fs2 → List.Forall₂ (fun p1 p2 => p1.1 = p2.1 ∧ CanonRel p1.2 p2.2) fs1 fs2
  | _, _, .nil => .nil
  | _, _, .cons _ hx hxs => .cons ⟨rfl, hx⟩ hxs.toForall2

theorem CanonRelRows.toForall2 : ∀ {rs1 rs2 : List (List Expr)},
    CanonRelRows rs1 rs2 → List.Forall₂ (List.Forall₂ CanonRel) rs1 rs2
  | _, _, .nil => .nil
  | _, _, .cons hr hrs => .cons hr.toForall2 hrs.toForall2

theorem CanonRelList.length_eq {es1 es2 : List Expr} (h : CanonRelList es1 es2) :
    es1.length = es2.length :=
  h.toForall2.length_eq

theorem CanonRelList.append : ∀ {xs1 xs2 ys1 ys2 : List Expr},
    CanonRelList xs1 xs2 → CanonRelList ys1 ys2 → CanonRelList (xs1 ++ ys1) (xs2 ++ ys2)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons hx hxs, hy => .cons hx (hxs.append hy)

theorem CanonRelFields.append : ∀ {xs1 xs2 ys1 ys2 : List (PString × Expr)},
    CanonRelFields xs1 xs2 → CanonRelFields ys1 ys2 → CanonRelFields (xs1 ++ ys1) (xs2 ++ ys2)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons k hx hxs, hy => .cons k hx (hxs.append hy)

theorem CanonRelRows.append : ∀ {xs1 xs2 ys1 ys2 : List (List Expr)},
    CanonRelRows xs1 xs2 → CanonRelRows ys1 ys2 → CanonRelRows (xs1 ++ ys1) (xs2 ++ ys2)
  | _, _, _, _, .nil, hy => hy
  | _, _, _, _, .cons hr hrs, hy => .cons hr (hrs.append hy)

private theorem transformExprAtPathsFuel_lit :
    ∀ (fuel : Nat) (paths : List AstPath) (l : Lit),
      transformExprAtPathsFuel canonicalizeOnMatch fuel paths (.lit l) = .lit l
  | 0, _, _ => rfl
  | fuel + 1, paths, l => by
    unfold transformExprAtPathsFuel
    by_cases he : paths.isEmpty = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : hasEmptyPath paths = true
      · simp [hemp, canonicalizeOnMatch]
      · simp [hemp]

private theorem transformExprAtPathsFuel_raise_nothing :
    ∀ (fuel : Nat) (paths : List AstPath),
      transformExprAtPathsFuel canonicalizeOnMatch fuel paths (.raise (.lit .nothing)) =
        .raise (.lit .nothing)
  | 0, _ => rfl
  | fuel + 1, paths => by
    unfold transformExprAtPathsFuel
    by_cases he : paths.isEmpty = true
    · simp [he]
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : hasEmptyPath paths = true
      · simp [hemp, canonicalizeOnMatch]
      · simp [hemp, transformExprAtPathsFuel_lit]

private theorem zip_map_canonRelList {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2) :
    ∀ {xs1 xs2 : List Expr} (idxs : List Nat),
      CanonRelList xs1 xs2 →
      idxs.length = xs1.length →
      CanonRelList ((idxs.zip xs1).map (fun (i, x) => f i x)) xs2
  | _, _, _, .nil, _ => by simp [List.zip_nil_right]; exact .nil
  | _, _, [], .cons _ _, hlen => by cases hlen
  | _, _, i :: rest, .cons hx hxs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons (hf i hx) (zip_map_canonRelList hf rest hxs hlen)

private theorem enumList_map_canonRelList {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2)
    {xs1 xs2 : List Expr} (hxs : CanonRelList xs1 xs2) :
    CanonRelList ((enumList xs1).map (fun (i, x) => f i x)) xs2 :=
  zip_map_canonRelList hf (List.range xs1.length) hxs List.length_range

private theorem zip_map_canonRelFields {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2) :
    ∀ {fs1 fs2 : List (PString × Expr)} (idxs : List Nat),
      CanonRelFields fs1 fs2 →
      idxs.length = fs1.length →
      CanonRelFields ((idxs.zip fs1).map (fun (i, (k, x)) => (k, f i x))) fs2
  | _, _, _, .nil, _ => by simp [List.zip_nil_right]; exact .nil
  | _, _, [], .cons _ _ _, hlen => by cases hlen
  | _, _, i :: rest, .cons k hx hxs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons k (hf i hx) (zip_map_canonRelFields hf rest hxs hlen)

private theorem enumList_map_canonRelFields {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2)
    {fs1 fs2 : List (PString × Expr)} (hfs : CanonRelFields fs1 fs2) :
    CanonRelFields ((enumList fs1).map (fun (i, (k, x)) => (k, f i x))) fs2 :=
  zip_map_canonRelFields hf (List.range fs1.length) hfs List.length_range

private theorem zip_map_canonRelRows {f : Nat → Nat → Expr → Expr}
    (hf : ∀ (r c : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f r c x1) x2) :
    ∀ {rs1 rs2 : List (List Expr)} (idxs : List Nat),
      CanonRelRows rs1 rs2 →
      idxs.length = rs1.length →
      CanonRelRows ((idxs.zip rs1).map (fun (r, row) => (enumList row).map (fun (c, cell) => f r c cell))) rs2
  | _, _, _, .nil, _ => by simp [List.zip_nil_right]; exact .nil
  | _, _, [], .cons _ _, hlen => by cases hlen
  | _, _, r :: rest, .cons hrow hrows, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons (enumList_map_canonRelList (fun c {_ _} hx => hf r c hx) hrow)
      (zip_map_canonRelRows hf rest hrows hlen)

private theorem enumList_map_canonRelRows {f : Nat → Nat → Expr → Expr}
    (hf : ∀ (r c : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f r c x1) x2)
    {rs1 rs2 : List (List Expr)} (hrs : CanonRelRows rs1 rs2) :
    CanonRelRows ((enumList rs1).map (fun (r, row) => (enumList row).map (fun (c, cell) => f r c cell))) rs2 :=
  zip_map_canonRelRows hf (List.range rs1.length) hrs List.length_range

private theorem zip_map_canonRelBranches {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2) :
    ∀ {bs1 bs2 : List (Nat × Expr)} (idxs : List Nat),
      CanonRelBranches bs1 bs2 →
      idxs.length = bs1.length →
      CanonRelBranches ((idxs.zip bs1).map (fun (i, (vi, b)) => (vi, f i b))) bs2
  | _, _, _, .nil, _ => by simp [List.zip_nil_right]; exact .nil
  | _, _, [], .cons _ _ _, hlen => by cases hlen
  | _, _, i :: rest, .cons vi hb hbs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact .cons vi (hf i hb) (zip_map_canonRelBranches hf rest hbs hlen)

private theorem enumList_map_canonRelBranches {f : Nat → Expr → Expr}
    (hf : ∀ (i : Nat) {x1 x2 : Expr}, CanonRel x1 x2 → CanonRel (f i x1) x2)
    {bs1 bs2 : List (Nat × Expr)} (hbs : CanonRelBranches bs1 bs2) :
    CanonRelBranches ((enumList bs1).map (fun (i, (vi, b)) => (vi, f i b))) bs2 :=
  zip_map_canonRelBranches hf (List.range bs1.length) hbs List.length_range

theorem transformExprAtPathsFuel_canonRel :
    ∀ (fuel : Nat) (paths : List AstPath) {e1 e2 : Expr},
      CanonRel e1 e2 →
      CanonRel (transformExprAtPathsFuel canonicalizeOnMatch fuel paths e1) e2
  | 0, _, _, _, h => h
  | fuel + 1, paths, e1, e2, h => by
    unfold transformExprAtPathsFuel
    by_cases he : paths.isEmpty = true
    · simp [he]; exact h
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hemp : hasEmptyPath paths = true
      · simp only [hemp, ↓reduceIte, canonicalizeOnMatch]
        have h0 := h
        cases h with
        | c_let t hval hbody =>
          have hb0 := hbody
          cases hbody with
          | c_if hc ht _ =>
            exact .c_let t
              (transformExprAtPathsFuel_canonRel fuel (stepAstPaths 0 paths) hval)
              (transformExprAtPathsFuel_canonRel fuel (stepAstPaths 1 paths) (.canon_if_else hc ht))
          | canon_if_else hc ht =>
            exact .c_let t
              (transformExprAtPathsFuel_canonRel fuel (stepAstPaths 0 paths) hval)
              (transformExprAtPathsFuel_canonRel fuel (stepAstPaths 1 paths) (.canon_if_else hc ht))
          | _ => exact .c_let t hval hb0
        | _ => exact h0
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
        have ih : ∀ (idx : Nat) {x1 x2 : Expr}, CanonRel x1 x2 →
            CanonRel (transformExprAtPathsFuel canonicalizeOnMatch fuel (stepAstPaths idx paths) x1) x2 :=
          fun idx {_ _} hx => transformExprAtPathsFuel_canonRel fuel (stepAstPaths idx paths) hx
        have ih2 : ∀ (r c : Nat) {x1 x2 : Expr}, CanonRel x1 x2 →
            CanonRel (transformExprAtPathsFuel canonicalizeOnMatch fuel (stepAstPaths2 r c paths) x1) x2 :=
          fun r c {_ _} hx => transformExprAtPathsFuel_canonRel fuel (stepAstPaths2 r c paths) hx
        cases h with
        | canon_if_else hc ht =>
          dsimp only
          rw [transformExprAtPathsFuel_raise_nothing]
          exact .canon_if_else (ih 0 hc) (ih 1 ht)
        | c_bvar i => exact .c_bvar i
        | c_gvar i => exact .c_gvar i
        | c_lit l => exact .c_lit l
        | c_refVal l => exact .c_refVal l
        | c_arrVal l => exact .c_arrVal l
        | c_allocUninit t => exact .c_allocUninit t
        | c_lam ps hb => exact .c_lam ps (ih 0 hb)
        | c_methVal st hb => exact .c_methVal st (ih 0 hb)
        | c_tyLam hb => exact .c_tyLam (ih 0 hb)
        | c_tyApp t hx => exact .c_tyApp t (ih 0 hx)
        | c_keyLam av hb => exact .c_keyLam av (ih 0 hb)
        | c_keyApp k hx => exact .c_keyApp k (ih 0 hx)
        | c_rowLam av hb => exact .c_rowLam av (ih 0 hb)
        | c_rowApp s hx => exact .c_rowApp s (ih 0 hx)
        | c_fold t hx => exact .c_fold t (ih 0 hx)
        | c_unfold hx => exact .c_unfold (ih 0 hx)
        | c_tupleGet idx hx => exact .c_tupleGet idx (ih 0 hx)
        | c_instFields is_ hx => exact .c_instFields is_ (ih 0 hx)
        | c_getField k hx => exact .c_getField k (ih 0 hx)
        | c_getFieldDirect k hx => exact .c_getFieldDirect k (ih 0 hx)
        | c_rowColCount hx => exact .c_rowColCount (ih 0 hx)
        | c_tableEmpty1 t hx => exact .c_tableEmpty1 t (ih 0 hx)
        | c_tableEmptyFromRow hx => exact .c_tableEmptyFromRow (ih 0 hx)
        | c_tableLen hx => exact .c_tableLen (ih 0 hx)
        | c_tableColCount hx => exact .c_tableColCount (ih 0 hx)
        | c_tableEmpty hx => exact .c_tableEmpty (ih 0 hx)
        | c_allocRef t hx => exact .c_allocRef t (ih 0 hx)
        | c_deref hx => exact .c_deref (ih 0 hx)
        | c_rawArrayLen hx => exact .c_rawArrayLen (ih 0 hx)
        | c_isAdt a hx => exact .c_isAdt a (ih 0 hx)
        | c_isVariant a v hx => exact .c_isVariant a v (ih 0 hx)
        | c_sub t hx => exact .c_sub t (ih 0 hx)
        | c_raise hx => exact .c_raise (ih 0 hx)
        | c_rowLit1 ha hb => exact .c_rowLit1 (ih 0 ha) (ih 1 hb)
        | c_rowGet ha hb => exact .c_rowGet (ih 0 ha) (ih 1 hb)
        | c_rowHas ha hb => exact .c_rowHas (ih 0 ha) (ih 1 hb)
        | c_rowColNameN ha hb => exact .c_rowColNameN (ih 0 ha) (ih 1 hb)
        | c_tableColNameN ha hb => exact .c_tableColNameN (ih 0 ha) (ih 1 hb)
        | c_tableRowN ha hb => exact .c_tableRowN (ih 0 ha) (ih 1 hb)
        | c_tableCell ha hb hc => exact .c_tableCell (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_tableCellIndex ha hb hc => exact .c_tableCellIndex (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_tableAddRow ha hb => exact .c_tableAddRow (ih 0 ha) (ih 1 hb)
        | c_tableStack ha hb => exact .c_tableStack (ih 0 ha) (ih 1 hb)
        | c_tableHConcat ha hb => exact .c_tableHConcat (ih 0 ha) (ih 1 hb)
        | c_tableReplaceCol ha hb hc => exact .c_tableReplaceCol (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_tableDrop ha hb => exact .c_tableDrop (ih 0 ha) (ih 1 hb)
        | c_tableRename ha hb hc => exact .c_tableRename (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_setRef ha hb => exact .c_setRef (ih 0 ha) (ih 1 hb)
        | c_rawArrayOf t ha hb => exact .c_rawArrayOf t (ih 0 ha) (ih 1 hb)
        | c_rawArrayGet ha hb => exact .c_rawArrayGet (ih 0 ha) (ih 1 hb)
        | c_rawArraySet ha hb hc => exact .c_rawArraySet (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_asTag g ha hb => exact .c_asTag g (ih 0 ha) (ih 1 hb)
        | c_let t ha hb => exact .c_let t (ih 0 ha) (ih 1 hb)
        | c_if ha hb hc => exact .c_if (ih 0 ha) (ih 1 hb) (ih 2 hc)
        | c_seq ha hb => exact .c_seq (ih 0 ha) (ih 1 hb)
        | c_tryCatch ha hb => exact .c_tryCatch (ih 0 ha) (ih 1 hb)
        | c_recLam s idx pas hbs =>
          exact .c_recLam s idx pas (enumList_map_canonRelList ih hbs)
        | c_letrec s hbs hb =>
          exact .c_letrec s (enumList_map_canonRelList ih hbs) (ih _ hb)
        | c_tuple al hes =>
          exact .c_tuple al (enumList_map_canonRelList ih hes)
        | c_record al hfs =>
          exact .c_record al (enumList_map_canonRelFields ih hfs)
        | c_recExtend hbase hupd =>
          exact .c_recExtend (ih 0 hbase) (enumList_map_canonRelFields (fun i {_ _} hx => ih (i + 1) hx) hupd)
        | c_rowLit al hfs =>
          exact .c_rowLit al (enumList_map_canonRelFields ih hfs)
        | c_tableLit al cs ts hrs =>
          exact .c_tableLit al cs ts (enumList_map_canonRelRows ih2 hrs)
        | c_tableRow ht has_ =>
          exact .c_tableRow (ih 0 ht) (enumList_map_canonRelList (fun i {_ _} hx => ih (i + 1) hx) has_)
        | c_tableSelect ht hcs =>
          exact .c_tableSelect (ih 0 ht) (enumList_map_canonRelList (fun i {_ _} hx => ih (i + 1) hx) hcs)
        | c_rawArrayLit t hes =>
          exact .c_rawArrayLit t (enumList_map_canonRelList ih hes)
        | c_adtCtor a v ts al hes =>
          exact .c_adtCtor a v ts al (enumList_map_canonRelList ih hes)
        | c_cases a ts rt hs hbs heb =>
          refine .c_cases a ts rt (ih 0 hs)
            (enumList_map_canonRelBranches (fun i {_ _} hx => ih (i + 1) hx) hbs) ?_
          cases heb with
          | none => exact .none
          | some he_ => exact .some (ih _ he_)
        | c_app hf has_ =>
          exact .c_app (ih 0 hf) (enumList_map_canonRelList (fun i {_ _} hx => ih (i + 1) hx) has_)
        | c_primApp p has_ =>
          exact .c_primApp p (enumList_map_canonRelList ih has_)
        | c_eqStep s r m has_ =>
          exact .c_eqStep s r m (enumList_map_canonRelList ih has_)

theorem canonicalizeSubExprWithCastPaths_canonRel (castPaths : List AstPath) (e : Expr) :
    CanonRel (canonicalizeSubExprWithCastPaths castPaths e) e :=
  transformExprAtPathsFuel_canonRel (maxAstPathLen castPaths + 1) castPaths (CanonRel.refl e)

private theorem zip_map_defEntries_canonDefsRel (sub0 : List AstPath) :
    ∀ (fds : List DefEntry) (idxs : List Nat),
      idxs.length = fds.length →
      CanonDefsRel
        ((idxs.zip fds).map (fun (fIdx, fd) =>
          let fPaths := stepAstPaths fIdx sub0
          if fPaths.isEmpty then fd
          else { fd with body := transformExprAtPaths canonicalizeOnMatch fPaths fd.body }))
        fds
  | [], _, _ => by simp [List.zip_nil_right]; exact .nil
  | _ :: _, [], hlen => by cases hlen
  | fd :: rest, fIdx :: idxRest, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.zip, List.zipWith, List.map]
    refine .cons ?_ (zip_map_defEntries_canonDefsRel sub0 rest idxRest hlen)
    split
    · exact ⟨rfl, CanonRel.refl fd.body⟩
    · exact ⟨rfl, canonicalizeSubExprWithCastPaths_canonRel _ fd.body⟩

private theorem foldl_decls_canonDefsRel (paths : List AstPath) :
    ∀ (decls : List TopDecl) (idxs : List Nat) {acc1 acc2 : List DefEntry},
      idxs.length = decls.length →
      CanonDefsRel acc1 acc2 →
      CanonDefsRel
        (((idxs.zip decls).map (fun (dIdx, decl) =>
          match decl with
          | .funGroup defs =>
            let sub0 := stepAstPaths dIdx (stepAstPaths 0 paths)
            if sub0.isEmpty then TopDecl.funGroup defs
            else
              TopDecl.funGroup ((enumList defs).map (fun (fIdx, fd) =>
                let fPaths := stepAstPaths fIdx sub0
                if fPaths.isEmpty then fd
                else { fd with body := transformExprAtPaths canonicalizeOnMatch fPaths fd.body }))
          | .valDecl ty init =>
            let vPaths := stepAstPaths dIdx (stepAstPaths 1 paths)
            if vPaths.isEmpty then TopDecl.valDecl ty init
            else TopDecl.valDecl ty (transformExprAtPaths canonicalizeOnMatch vPaths init))).foldl
          (fun acc d =>
            match d with
            | .funGroup fds => acc ++ fds
            | .valDecl ty init => acc ++ [{ ty, body := init }]) acc1)
        (decls.foldl
          (fun acc d =>
            match d with
            | .funGroup fds => acc ++ fds
            | .valDecl ty init => acc ++ [{ ty, body := init }]) acc2)
  | [], _, _, _, _, hAcc => by simp [List.zip_nil_right]; exact hAcc
  | _ :: _, [], _, _, hlen, _ => by cases hlen
  | decl :: rest, dIdx :: idxRest, _, _, hlen, hAcc => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    dsimp only [List.zip, List.zipWith, List.map, List.foldl]
    refine foldl_decls_canonDefsRel paths rest idxRest hlen ?_
    cases decl with
    | funGroup defs =>
      by_cases hsub : (stepAstPaths dIdx (stepAstPaths 0 paths)).isEmpty = true
      · simp only [hsub, ↓reduceIte]
        exact hAcc.append (CanonDefsRel.refl defs)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte]
        exact hAcc.append (zip_map_defEntries_canonDefsRel _ defs (List.range defs.length) List.length_range)
    | valDecl ty init =>
      by_cases hv : (stepAstPaths dIdx (stepAstPaths 1 paths)).isEmpty = true
      · simp only [hv, ↓reduceIte]
        exact hAcc.append (.cons ⟨rfl, CanonRel.refl init⟩ .nil)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        exact hAcc.append (.cons ⟨rfl, canonicalizeSubExprWithCastPaths_canonRel _ init⟩ .nil)

theorem canonicalizeModuleForVc_append_canonDefsRel
    (castPaths : List AstPath) (m : ModuleUnit) (adts : List AdtDecl)
    {defs1 defs2 : List DefEntry} (hDefs : CanonDefsRel defs1 defs2) :
    (appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths m) adts defs1).1 =
      (appendModuleAdtsAndDefs m adts defs2).1 ∧
    CanonDefsRel
      (appendModuleAdtsAndDefs (canonicalizeModuleForVc castPaths m) adts defs1).2
      (appendModuleAdtsAndDefs m adts defs2).2 := by
  unfold canonicalizeModuleForVc transformModuleAtPaths appendModuleAdtsAndDefs
  by_cases hemp : castPaths.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    clear hemp
    induction m.decls generalizing defs1 defs2 with
    | nil => exact hDefs
    | cons d ds ih =>
      cases d with
      | funGroup fds => exact ih (hDefs.append (CanonDefsRel.refl fds))
      | valDecl ty init => exact ih (hDefs.append (.cons ⟨rfl, CanonRel.refl init⟩ .nil))
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, foldl_decls_canonDefsRel castPaths m.decls (List.range m.decls.length) List.length_range hDefs⟩


mutual
theorem CanonRel.isVal_eq_aux : ∀ (e1 e2 : Expr), CanonRel e1 e2 → isVal e1 = isVal e2
  | _, _, .canon_if_else _ _ => rfl
  | _, _, .c_bvar _ | _, _, .c_gvar _ | _, _, .c_lit _
  | _, _, .c_lam _ _ | _, _, .c_recLam _ _ _ _ | _, _, .c_letrec _ _ _
  | _, _, .c_methVal _ _ | _, _, .c_tyLam _ | _, _, .c_keyLam _ _ | _, _, .c_rowLam _ _
  | _, _, .c_refVal _ | _, _, .c_arrVal _ | _, _, .c_allocUninit _ => rfl
  | _, _, .c_fold _ hx => by simp [isVal, CanonRel.isVal_eq_aux _ _ hx]
  | _, _, .c_tuple opt hes => by cases opt <;> simp [isVal, CanonRelList.isValList_eq_aux _ _ hes]
  | _, _, .c_record opt hfs => by cases opt <;> simp [isVal, CanonRelFields.isValFields_eq_aux _ _ hfs]
  | _, _, .c_rowLit opt hfs => by cases opt <;> simp [isVal, CanonRelFields.isValFields_eq_aux _ _ hfs]
  | _, _, .c_tableLit opt _ _ hrs => by cases opt <;> simp [isVal, CanonRelRows.isValRows_eq_aux _ _ hrs]
  | _, _, .c_adtCtor _ _ _ opt hes => by cases opt <;> simp [isVal, CanonRelList.isValList_eq_aux _ _ hes]
  | _, _, .c_tyApp _ _ | _, _, .c_keyApp _ _ | _, _, .c_rowApp _ _ | _, _, .c_unfold _
  | _, _, .c_tupleGet _ _ | _, _, .c_recExtend _ _ | _, _, .c_instFields _ _
  | _, _, .c_getField _ _ | _, _, .c_getFieldDirect _ _
  | _, _, .c_rowLit1 _ _ | _, _, .c_rowGet _ _ | _, _, .c_rowHas _ _
  | _, _, .c_rowColCount _ | _, _, .c_rowColNameN _ _
  | _, _, .c_tableEmpty1 _ _ | _, _, .c_tableEmptyFromRow _ | _, _, .c_tableLen _
  | _, _, .c_tableColCount _ | _, _, .c_tableColNameN _ _ | _, _, .c_tableRowN _ _
  | _, _, .c_tableCell _ _ _ | _, _, .c_tableCellIndex _ _ _ | _, _, .c_tableRow _ _
  | _, _, .c_tableEmpty _ | _, _, .c_tableAddRow _ _ | _, _, .c_tableStack _ _
  | _, _, .c_tableHConcat _ _ | _, _, .c_tableReplaceCol _ _ _ | _, _, .c_tableDrop _ _
  | _, _, .c_tableRename _ _ _ | _, _, .c_tableSelect _ _
  | _, _, .c_allocRef _ _ | _, _, .c_deref _ | _, _, .c_setRef _ _
  | _, _, .c_rawArrayLit _ _ | _, _, .c_rawArrayOf _ _ _ | _, _, .c_rawArrayGet _ _
  | _, _, .c_rawArraySet _ _ _ | _, _, .c_rawArrayLen _
  | _, _, .c_cases _ _ _ _ _ _ | _, _, .c_isAdt _ _ | _, _, .c_isVariant _ _ _ | _, _, .c_asTag _ _ _
  | _, _, .c_app _ _ | _, _, .c_primApp _ _ | _, _, .c_eqStep _ _ _ _
  | _, _, .c_let _ _ _ | _, _, .c_if _ _ _ | _, _, .c_seq _ _ | _, _, .c_sub _ _
  | _, _, .c_tryCatch _ _ | _, _, .c_raise _ => rfl

theorem CanonRelList.isValList_eq_aux : ∀ (es1 es2 : List Expr),
    CanonRelList es1 es2 → isValList es1 = isValList es2
  | _, _, .nil => rfl
  | _, _, .cons hx hxs => by
    simp [isValList, CanonRel.isVal_eq_aux _ _ hx, CanonRelList.isValList_eq_aux _ _ hxs]

theorem CanonRelFields.isValFields_eq_aux : ∀ (fs1 fs2 : List (PString × Expr)),
    CanonRelFields fs1 fs2 → isValFields fs1 = isValFields fs2
  | _, _, .nil => rfl
  | _, _, .cons _ hx hxs => by
    simp [isValFields, CanonRel.isVal_eq_aux _ _ hx, CanonRelFields.isValFields_eq_aux _ _ hxs]

theorem CanonRelRows.isValRows_eq_aux : ∀ (rs1 rs2 : List (List Expr)),
    CanonRelRows rs1 rs2 → isValRows rs1 = isValRows rs2
  | _, _, .nil => rfl
  | _, _, .cons hr hrs => by
    simp [isValRows, CanonRelList.isValList_eq_aux _ _ hr, CanonRelRows.isValRows_eq_aux _ _ hrs]
end

theorem CanonRel.isVal_eq {e1 e2 : Expr} (h : CanonRel e1 e2) : isVal e1 = isVal e2 :=
  CanonRel.isVal_eq_aux e1 e2 h

theorem CanonRelList.isValList_eq {es1 es2 : List Expr} (h : CanonRelList es1 es2) :
    isValList es1 = isValList es2 :=
  CanonRelList.isValList_eq_aux es1 es2 h

theorem CanonRelFields.isValFields_eq {fs1 fs2 : List (PString × Expr)} (h : CanonRelFields fs1 fs2) :
    isValFields fs1 = isValFields fs2 :=
  CanonRelFields.isValFields_eq_aux fs1 fs2 h

theorem CanonRelRows.isValRows_eq {rs1 rs2 : List (List Expr)} (h : CanonRelRows rs1 rs2) :
    isValRows rs1 = isValRows rs2 :=
  CanonRelRows.isValRows_eq_aux rs1 rs2 h

private theorem peelWrappers_rel_aux : ∀ (n : Nat) {e1 e2 : Expr},
    wrapperDepth e1 ≤ n → CanonRel e1 e2 → CanonRel (peelWrappers e1) (peelWrappers e2)
  | 0, _, _, hle, h => by
    have h0 := h
    cases h <;> first | exact h0 | (simp [wrapperDepth] at hle)
  | n + 1, _, _, hle, h => by
    have h0 := h
    cases h with
    | c_fold _ hx =>
      dsimp only [peelWrappers]
      exact peelWrappers_rel_aux n (by simp [wrapperDepth] at hle; omega) hx
    | c_tyLam hx =>
      dsimp only [peelWrappers]
      exact peelWrappers_rel_aux n (by simp [wrapperDepth] at hle; omega) hx
    | c_keyLam _ hx =>
      dsimp only [peelWrappers]
      exact peelWrappers_rel_aux n (by simp [wrapperDepth] at hle; omega) hx
    | c_rowLam _ hx =>
      dsimp only [peelWrappers]
      exact peelWrappers_rel_aux n (by simp [wrapperDepth] at hle; omega) hx
    | _ => exact h0

theorem CanonRel.peelWrappers_rel {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (peelWrappers e1) (peelWrappers e2) :=
  peelWrappers_rel_aux (wrapperDepth e1) (Nat.le_refl _) h

private theorem peelFold_rel_aux : ∀ (n : Nat) {e1 e2 : Expr},
    wrapperDepth e1 ≤ n → CanonRel e1 e2 → CanonRel (peelFold e1) (peelFold e2)
  | 0, _, _, hle, h => by
    have h0 := h
    cases h <;> first | exact h0 | (simp [wrapperDepth] at hle)
  | n + 1, _, _, hle, h => by
    have h0 := h
    cases h with
    | c_fold _ hx =>
      dsimp only [peelFold]
      exact peelFold_rel_aux n (by simp [wrapperDepth] at hle; omega) hx
    | _ => exact h0

theorem CanonRel.peelFold_rel {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (peelFold e1) (peelFold e2) :=
  peelFold_rel_aux (wrapperDepth e1) (Nat.le_refl _) h

theorem CanonRel.isFuncVal_eq {e1 e2 : Expr} (h : CanonRel e1 e2) :
    isFuncVal e1 = isFuncVal e2 := by
  unfold isFuncVal
  have hu := h.peelWrappers_rel
  generalize peelWrappers e1 = u1, peelWrappers e2 = u2 at hu ⊢
  cases hu <;> rfl

theorem CanonRel.isMethVal_eq {e1 e2 : Expr} (h : CanonRel e1 e2) :
    isMethVal e1 = isMethVal e2 := by
  unfold isMethVal
  have hu := h.peelWrappers_rel
  generalize peelWrappers e1 = u1, peelWrappers e2 = u2 at hu ⊢
  cases hu <;> rfl

theorem CanonRel.isEqStructCtor_eq {e1 e2 : Expr} (h : CanonRel e1 e2) :
    isEqStructCtor e1 = isEqStructCtor e2 := by
  cases h <;> rfl

mutual
theorem CanonRel.valDepth_eq_aux : ∀ (e1 e2 : Expr), CanonRel e1 e2 → valDepth e1 = valDepth e2
  | _, _, .canon_if_else _ _ => rfl
  | _, _, .c_fold _ hx | _, _, .c_tyLam hx | _, _, .c_keyLam _ hx | _, _, .c_rowLam _ hx => by
    simp [valDepth, CanonRel.valDepth_eq_aux _ _ hx]
  | _, _, .c_tuple _ hes | _, _, .c_adtCtor _ _ _ _ hes => by
    simp [valDepth, CanonRelList.valDepthList_eq_aux _ _ hes]
  | _, _, .c_record _ hfs | _, _, .c_rowLit _ hfs => by
    simp [valDepth, CanonRelFields.valDepthFields_eq_aux _ _ hfs]
  | _, _, .c_tableLit _ _ _ hrs => by
    simp [valDepth, CanonRelRows.valDepthRows_eq_aux _ _ hrs]
  | _, _, .c_bvar _ | _, _, .c_gvar _ | _, _, .c_lit _
  | _, _, .c_lam _ _ | _, _, .c_recLam _ _ _ _ | _, _, .c_letrec _ _ _ | _, _, .c_methVal _ _
  | _, _, .c_tyApp _ _ | _, _, .c_keyApp _ _ | _, _, .c_rowApp _ _ | _, _, .c_unfold _
  | _, _, .c_tupleGet _ _ | _, _, .c_recExtend _ _ | _, _, .c_instFields _ _
  | _, _, .c_getField _ _ | _, _, .c_getFieldDirect _ _
  | _, _, .c_rowLit1 _ _ | _, _, .c_rowGet _ _ | _, _, .c_rowHas _ _
  | _, _, .c_rowColCount _ | _, _, .c_rowColNameN _ _
  | _, _, .c_tableEmpty1 _ _ | _, _, .c_tableEmptyFromRow _ | _, _, .c_tableLen _
  | _, _, .c_tableColCount _ | _, _, .c_tableColNameN _ _ | _, _, .c_tableRowN _ _
  | _, _, .c_tableCell _ _ _ | _, _, .c_tableCellIndex _ _ _ | _, _, .c_tableRow _ _
  | _, _, .c_tableEmpty _ | _, _, .c_tableAddRow _ _ | _, _, .c_tableStack _ _
  | _, _, .c_tableHConcat _ _ | _, _, .c_tableReplaceCol _ _ _ | _, _, .c_tableDrop _ _
  | _, _, .c_tableRename _ _ _ | _, _, .c_tableSelect _ _
  | _, _, .c_refVal _ | _, _, .c_allocRef _ _ | _, _, .c_allocUninit _
  | _, _, .c_deref _ | _, _, .c_setRef _ _ | _, _, .c_arrVal _
  | _, _, .c_rawArrayLit _ _ | _, _, .c_rawArrayOf _ _ _ | _, _, .c_rawArrayGet _ _
  | _, _, .c_rawArraySet _ _ _ | _, _, .c_rawArrayLen _
  | _, _, .c_cases _ _ _ _ _ _ | _, _, .c_isAdt _ _ | _, _, .c_isVariant _ _ _ | _, _, .c_asTag _ _ _
  | _, _, .c_app _ _ | _, _, .c_primApp _ _ | _, _, .c_eqStep _ _ _ _
  | _, _, .c_let _ _ _ | _, _, .c_if _ _ _ | _, _, .c_seq _ _ | _, _, .c_sub _ _
  | _, _, .c_tryCatch _ _ | _, _, .c_raise _ => rfl

theorem CanonRelList.valDepthList_eq_aux : ∀ (es1 es2 : List Expr),
    CanonRelList es1 es2 → valDepthList es1 = valDepthList es2
  | _, _, .nil => rfl
  | _, _, .cons hx hxs => by
    simp [valDepthList, CanonRel.valDepth_eq_aux _ _ hx, CanonRelList.valDepthList_eq_aux _ _ hxs]

theorem CanonRelFields.valDepthFields_eq_aux : ∀ (fs1 fs2 : List (PString × Expr)),
    CanonRelFields fs1 fs2 → valDepthFields fs1 = valDepthFields fs2
  | _, _, .nil => rfl
  | _, _, .cons _ hx hxs => by
    simp [valDepthFields, CanonRel.valDepth_eq_aux _ _ hx, CanonRelFields.valDepthFields_eq_aux _ _ hxs]

theorem CanonRelRows.valDepthRows_eq_aux : ∀ (rs1 rs2 : List (List Expr)),
    CanonRelRows rs1 rs2 → valDepthRows rs1 = valDepthRows rs2
  | _, _, .nil => rfl
  | _, _, .cons hr hrs => by
    simp [valDepthRows, CanonRelList.valDepthList_eq_aux _ _ hr, CanonRelRows.valDepthRows_eq_aux _ _ hrs]
end

theorem CanonRel.valDepth_eq {e1 e2 : Expr} (h : CanonRel e1 e2) : valDepth e1 = valDepth e2 :=
  CanonRel.valDepth_eq_aux e1 e2 h

theorem canonRel_purePrimRel : PurePrimRel id CanonRel where
  fAdt_inj := fun _ _ h => h
  isVal_eq := CanonRel.isVal_eq
  isFuncVal_eq := CanonRel.isFuncVal_eq
  isMethVal_eq := CanonRel.isMethVal_eq
  valDepth_eq := CanonRel.valDepth_eq
  peel_rel := CanonRel.peelWrappers_rel
  eqStruct_eq := CanonRel.isEqStructCtor_eq
  lit_inv := fun h => by cases h; rfl
  refVal_inv := fun h => by cases h; rfl
  arrVal_inv := fun h => by cases h; rfl
  tuple_inv := fun h => by cases h with | c_tuple _ hes => exact ⟨_, rfl, hes.toForall2⟩
  record_inv := fun h => by cases h with | c_record _ hfs => exact ⟨_, rfl, hfs.toForall2⟩
  rowLit_inv := fun h => by cases h with | c_rowLit _ hfs => exact ⟨_, rfl, hfs.toForall2⟩
  tableLit_inv := fun h => by cases h with | c_tableLit _ _ _ hrs => exact ⟨_, _, rfl, hrs.toForall2⟩
  adtCtor_inv := fun h => by cases h with | c_adtCtor _ _ _ _ hes => exact ⟨_, _, rfl, hes.toForall2⟩

mutual
theorem CanonRel.rename_aux (Δ : Adts) :
    ∀ (ρ : Nat → Nat) (e1 e2 : Expr), CanonRel e1 e2 → CanonRel (rename Δ ρ e1) (rename Δ ρ e2)
  | ρ, _, _, .canon_if_else hc ht =>
    .canon_if_else (CanonRel.rename_aux Δ ρ _ _ hc) (CanonRel.rename_aux Δ ρ _ _ ht)
  | ρ, _, _, .c_bvar i => .c_bvar (ρ i)
  | _, _, _, .c_gvar i => .c_gvar i
  | _, _, _, .c_lit l => .c_lit l
  | ρ, _, _, .c_lam ps hb => .c_lam ps (CanonRel.rename_aux Δ (liftRen ps.length ρ) _ _ hb)
  | ρ, _, _, .c_recLam s idx pas hbs =>
    .c_recLam s idx pas (CanonRelList.renameBodies_aux Δ s s.length ρ _ _ hbs)
  | ρ, _, _, .c_letrec s hbs hb =>
    .c_letrec s (CanonRelList.renameBodies_aux Δ s s.length ρ _ _ hbs)
      (CanonRel.rename_aux Δ (liftRen s.length ρ) _ _ hb)
  | ρ, _, _, .c_methVal st hb => .c_methVal st (CanonRel.rename_aux Δ (liftRen 1 ρ) _ _ hb)
  | ρ, _, _, .c_tyLam hb => .c_tyLam (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tyApp t hx => .c_tyApp t (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_keyLam av hb => .c_keyLam av (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_keyApp k hx => .c_keyApp k (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_rowLam av hb => .c_rowLam av (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rowApp s hx => .c_rowApp s (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_fold t hx => .c_fold t (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_unfold hx => .c_unfold (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tuple al hes => .c_tuple al (CanonRelList.rename_aux Δ ρ _ _ hes)
  | ρ, _, _, .c_tupleGet idx hx => .c_tupleGet idx (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_record al hfs => .c_record al (CanonRelFields.rename_aux Δ ρ _ _ hfs)
  | ρ, _, _, .c_recExtend hb hu =>
    .c_recExtend (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRelFields.rename_aux Δ ρ _ _ hu)
  | ρ, _, _, .c_instFields is_ hx => .c_instFields is_ (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_getField k hx => .c_getField k (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_getFieldDirect k hx => .c_getFieldDirect k (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_rowLit al hfs => .c_rowLit al (CanonRelFields.rename_aux Δ ρ _ _ hfs)
  | ρ, _, _, .c_rowLit1 ha hb => .c_rowLit1 (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rowGet ha hb => .c_rowGet (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rowHas ha hb => .c_rowHas (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rowColCount hx => .c_rowColCount (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_rowColNameN ha hb =>
    .c_rowColNameN (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableLit al cs ts hrs => .c_tableLit al cs ts (CanonRelRows.rename_aux Δ ρ _ _ hrs)
  | ρ, _, _, .c_tableEmpty1 t hx => .c_tableEmpty1 t (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tableEmptyFromRow hx => .c_tableEmptyFromRow (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tableLen hx => .c_tableLen (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tableColCount hx => .c_tableColCount (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tableColNameN ha hb =>
    .c_tableColNameN (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableRowN ha hb =>
    .c_tableRowN (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableCell ha hb hc =>
    .c_tableCell (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_tableCellIndex ha hb hc =>
    .c_tableCellIndex (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_tableRow ht has_ =>
    .c_tableRow (CanonRel.rename_aux Δ ρ _ _ ht) (CanonRelList.rename_aux Δ ρ _ _ has_)
  | ρ, _, _, .c_tableEmpty hx => .c_tableEmpty (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tableAddRow ha hb =>
    .c_tableAddRow (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableStack ha hb =>
    .c_tableStack (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableHConcat ha hb =>
    .c_tableHConcat (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableReplaceCol ha hb hc =>
    .c_tableReplaceCol (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_tableDrop ha hb =>
    .c_tableDrop (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_tableRename ha hb hc =>
    .c_tableRename (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_tableSelect ht hcs =>
    .c_tableSelect (CanonRel.rename_aux Δ ρ _ _ ht) (CanonRelList.rename_aux Δ ρ _ _ hcs)
  | _, _, _, .c_refVal l => .c_refVal l
  | ρ, _, _, .c_allocRef t hx => .c_allocRef t (CanonRel.rename_aux Δ ρ _ _ hx)
  | _, _, _, .c_allocUninit t => .c_allocUninit t
  | ρ, _, _, .c_deref hx => .c_deref (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_setRef ha hb =>
    .c_setRef (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | _, _, _, .c_arrVal l => .c_arrVal l
  | ρ, _, _, .c_rawArrayLit t hes => .c_rawArrayLit t (CanonRelList.rename_aux Δ ρ _ _ hes)
  | ρ, _, _, .c_rawArrayOf t ha hb =>
    .c_rawArrayOf t (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rawArrayGet ha hb =>
    .c_rawArrayGet (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_rawArraySet ha hb hc =>
    .c_rawArraySet (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_rawArrayLen hx => .c_rawArrayLen (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_adtCtor a v ts al hes => .c_adtCtor a v ts al (CanonRelList.rename_aux Δ ρ _ _ hes)
  | ρ, _, _, .c_cases a ts rt hs hbs heb =>
    .c_cases a ts rt (CanonRel.rename_aux Δ ρ _ _ hs)
      (CanonRelBranches.rename_aux Δ a ρ _ _ hbs) (CanonRelOpt.rename_aux Δ ρ _ _ heb)
  | ρ, _, _, .c_isAdt a hx => .c_isAdt a (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_isVariant a v hx => .c_isVariant a v (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_asTag g ha hb =>
    .c_asTag g (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_app hf has_ =>
    .c_app (CanonRel.rename_aux Δ ρ _ _ hf) (CanonRelList.rename_aux Δ ρ _ _ has_)
  | ρ, _, _, .c_primApp p has_ => .c_primApp p (CanonRelList.rename_aux Δ ρ _ _ has_)
  | ρ, _, _, .c_eqStep s r m has_ => .c_eqStep s r m (CanonRelList.rename_aux Δ ρ _ _ has_)
  | ρ, _, _, .c_let t ha hb =>
    .c_let t (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ (liftRen 1 ρ) _ _ hb)
  | ρ, _, _, .c_if ha hb hc =>
    .c_if (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb) (CanonRel.rename_aux Δ ρ _ _ hc)
  | ρ, _, _, .c_seq ha hb =>
    .c_seq (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_sub t hx => .c_sub t (CanonRel.rename_aux Δ ρ _ _ hx)
  | ρ, _, _, .c_tryCatch ha hb =>
    .c_tryCatch (CanonRel.rename_aux Δ ρ _ _ ha) (CanonRel.rename_aux Δ ρ _ _ hb)
  | ρ, _, _, .c_raise hx => .c_raise (CanonRel.rename_aux Δ ρ _ _ hx)

theorem CanonRelList.rename_aux (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (es1 es2 : List Expr), CanonRelList es1 es2 → CanonRelList (renameExprs Δ ρ es1) (renameExprs Δ ρ es2)
  | _, _, .nil => .nil
  | _, _, .cons hx hxs => .cons (CanonRel.rename_aux Δ ρ _ _ hx) (CanonRelList.rename_aux Δ ρ _ _ hxs)

theorem CanonRelFields.rename_aux (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (fs1 fs2 : List (PString × Expr)),
      CanonRelFields fs1 fs2 → CanonRelFields (renameFields Δ ρ fs1) (renameFields Δ ρ fs2)
  | _, _, .nil => .nil
  | _, _, .cons k hx hxs => .cons k (CanonRel.rename_aux Δ ρ _ _ hx) (CanonRelFields.rename_aux Δ ρ _ _ hxs)

theorem CanonRelRows.rename_aux (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (rs1 rs2 : List (List Expr)), CanonRelRows rs1 rs2 → CanonRelRows (renameRows Δ ρ rs1) (renameRows Δ ρ rs2)
  | _, _, .nil => .nil
  | _, _, .cons hr hrs => .cons (CanonRelList.rename_aux Δ ρ _ _ hr) (CanonRelRows.rename_aux Δ ρ _ _ hrs)

theorem CanonRelBranches.rename_aux (Δ : Adts) (adtId : Nat) (ρ : Nat → Nat) :
    ∀ (bs1 bs2 : List (Nat × Expr)),
      CanonRelBranches bs1 bs2 → CanonRelBranches (renameBranches Δ adtId ρ bs1) (renameBranches Δ adtId ρ bs2)
  | _, _, .nil => .nil
  | _, _, .cons vi hb hbs =>
    .cons vi (CanonRel.rename_aux Δ (liftRen (branchArity Δ adtId vi) ρ) _ _ hb)
      (CanonRelBranches.rename_aux Δ adtId ρ _ _ hbs)

theorem CanonRelOpt.rename_aux (Δ : Adts) (ρ : Nat → Nat) :
    ∀ (o1 o2 : Option Expr), CanonRelOpt o1 o2 → CanonRelOpt (renameOpt Δ ρ o1) (renameOpt Δ ρ o2)
  | _, _, .none => .none
  | _, _, .some hx => .some (CanonRel.rename_aux Δ ρ _ _ hx)

theorem CanonRelList.renameBodies_aux (Δ : Adts) :
    ∀ (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat) (bs1 bs2 : List Expr),
      CanonRelList bs1 bs2 → CanonRelList (renameBodies Δ sig nRec ρ bs1) (renameBodies Δ sig nRec ρ bs2)
  | _, _, _, _, _, .nil => .nil
  | [], nRec, ρ, _, _, .cons hb hbs =>
    .cons (CanonRel.rename_aux Δ (liftRen nRec ρ) _ _ hb)
      (CanonRelList.renameBodies_aux Δ [] nRec ρ _ _ hbs)
  | (_, ps, _) :: ss, nRec, ρ, _, _, .cons hb hbs =>
    .cons (CanonRel.rename_aux Δ (liftRen (ps.length + nRec) ρ) _ _ hb)
      (CanonRelList.renameBodies_aux Δ ss nRec ρ _ _ hbs)
end

theorem CanonRel.rename (Δ : Adts) (ρ : Nat → Nat) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.rename Δ ρ e1) (StaticPyret.rename Δ ρ e2) :=
  CanonRel.rename_aux Δ ρ e1 e2 h

mutual
theorem CanonRel.renameAllExpr_aux :
    ∀ (ρT ρK ρR : Nat → Nat) (e1 e2 : Expr),
      CanonRel e1 e2 → CanonRel (renameAllExpr ρT ρK ρR e1) (renameAllExpr ρT ρK ρR e2)
  | ρT, ρK, ρR, _, _, .canon_if_else hc ht =>
    .canon_if_else (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ht)
  | _, _, _, _, _, .c_bvar i => .c_bvar i
  | _, _, _, _, _, .c_gvar i => .c_gvar i
  | _, _, _, _, _, .c_lit l => .c_lit l
  | ρT, ρK, ρR, _, _, .c_lam ps hb =>
    .c_lam (renameAllList ρT ρK ρR ps) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_recLam s idx pas hbs =>
    .c_recLam (renameAllSig ρT ρK ρR s) idx (renamePolyArgs ρT ρK ρR pas)
      (CanonRelList.renameAllBodies_aux s ρT ρK ρR _ _ hbs)
  | ρT, ρK, ρR, _, _, .c_letrec s hbs hb =>
    .c_letrec (renameAllSig ρT ρK ρR s) (CanonRelList.renameAllBodies_aux s ρT ρK ρR _ _ hbs)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_methVal st hb =>
    .c_methVal (renameAll ρT ρK ρR st) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tyLam hb =>
    .c_tyLam (CanonRel.renameAllExpr_aux (liftTyRen 1 ρT) ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tyApp t hx =>
    .c_tyApp (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_keyLam av hb =>
    .c_keyLam (renameColKeyList ρK av) (CanonRel.renameAllExpr_aux ρT (liftTyRen 1 ρK) ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_keyApp k hx =>
    .c_keyApp (renameColKey ρK k) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_rowLam av hb =>
    .c_rowLam (renameColKeyList ρK av) (CanonRel.renameAllExpr_aux ρT ρK (liftTyRen 1 ρR) _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rowApp s hx =>
    .c_rowApp (renameAllSchema ρT ρK ρR s) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_fold t hx =>
    .c_fold (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_unfold hx => .c_unfold (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tuple al hes => .c_tuple al (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hes)
  | ρT, ρK, ρR, _, _, .c_tupleGet idx hx => .c_tupleGet idx (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_record al hfs => .c_record al (CanonRelFields.renameAllExpr_aux ρT ρK ρR _ _ hfs)
  | ρT, ρK, ρR, _, _, .c_recExtend hb hu =>
    .c_recExtend (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb) (CanonRelFields.renameAllExpr_aux ρT ρK ρR _ _ hu)
  | ρT, ρK, ρR, _, _, .c_instFields is_ hx =>
    .c_instFields (renameFieldInsts ρT ρK ρR is_) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_getField k hx => .c_getField k (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_getFieldDirect k hx => .c_getFieldDirect k (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_rowLit al hfs => .c_rowLit al (CanonRelFields.renameAllExpr_aux ρT ρK ρR _ _ hfs)
  | ρT, ρK, ρR, _, _, .c_rowLit1 ha hb =>
    .c_rowLit1 (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rowGet ha hb =>
    .c_rowGet (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rowHas ha hb =>
    .c_rowHas (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rowColCount hx => .c_rowColCount (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_rowColNameN ha hb =>
    .c_rowColNameN (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableLit al cs ts hrs =>
    .c_tableLit al cs (renameAllList ρT ρK ρR ts) (CanonRelRows.renameAllExpr_aux ρT ρK ρR _ _ hrs)
  | ρT, ρK, ρR, _, _, .c_tableEmpty1 t hx =>
    .c_tableEmpty1 (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tableEmptyFromRow hx => .c_tableEmptyFromRow (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tableLen hx => .c_tableLen (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tableColCount hx => .c_tableColCount (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tableColNameN ha hb =>
    .c_tableColNameN (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableRowN ha hb =>
    .c_tableRowN (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableCell ha hb hc =>
    .c_tableCell (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_tableCellIndex ha hb hc =>
    .c_tableCellIndex (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_tableRow ht has_ =>
    .c_tableRow (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ht) (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ has_)
  | ρT, ρK, ρR, _, _, .c_tableEmpty hx => .c_tableEmpty (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tableAddRow ha hb =>
    .c_tableAddRow (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableStack ha hb =>
    .c_tableStack (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableHConcat ha hb =>
    .c_tableHConcat (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableReplaceCol ha hb hc =>
    .c_tableReplaceCol (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_tableDrop ha hb =>
    .c_tableDrop (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_tableRename ha hb hc =>
    .c_tableRename (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_tableSelect ht hcs =>
    .c_tableSelect (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ht) (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hcs)
  | _, _, _, _, _, .c_refVal l => .c_refVal l
  | ρT, ρK, ρR, _, _, .c_allocRef t hx =>
    .c_allocRef (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_allocUninit t => .c_allocUninit (renameAll ρT ρK ρR t)
  | ρT, ρK, ρR, _, _, .c_deref hx => .c_deref (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_setRef ha hb =>
    .c_setRef (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | _, _, _, _, _, .c_arrVal l => .c_arrVal l
  | ρT, ρK, ρR, _, _, .c_rawArrayLit t hes =>
    .c_rawArrayLit (renameAll ρT ρK ρR t) (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hes)
  | ρT, ρK, ρR, _, _, .c_rawArrayOf t ha hb =>
    .c_rawArrayOf (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rawArrayGet ha hb =>
    .c_rawArrayGet (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_rawArraySet ha hb hc =>
    .c_rawArraySet (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_rawArrayLen hx => .c_rawArrayLen (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_adtCtor a v ts al hes =>
    .c_adtCtor a v (renameAllList ρT ρK ρR ts) al (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hes)
  | ρT, ρK, ρR, _, _, .c_cases a ts rt hs hbs heb =>
    .c_cases a (renameAllList ρT ρK ρR ts) (renameAll ρT ρK ρR rt)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hs)
      (CanonRelBranches.renameAllExpr_aux ρT ρK ρR _ _ hbs)
      (CanonRelOpt.renameAllExpr_aux ρT ρK ρR _ _ heb)
  | ρT, ρK, ρR, _, _, .c_isAdt a hx => .c_isAdt a (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_isVariant a v hx => .c_isVariant a v (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_asTag g ha hb =>
    .c_asTag g (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_app hf has_ =>
    .c_app (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hf) (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ has_)
  | ρT, ρK, ρR, _, _, .c_primApp p has_ => .c_primApp p (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ has_)
  | ρT, ρK, ρR, _, _, .c_eqStep s r m has_ => .c_eqStep s r m (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ has_)
  | ρT, ρK, ρR, _, _, .c_let t ha hb =>
    .c_let (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_if ha hb hc =>
    .c_if (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hc)
  | ρT, ρK, ρR, _, _, .c_seq ha hb =>
    .c_seq (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_sub t hx =>
    .c_sub (renameAll ρT ρK ρR t) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)
  | ρT, ρK, ρR, _, _, .c_tryCatch ha hb =>
    .c_tryCatch (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ ha) (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
  | ρT, ρK, ρR, _, _, .c_raise hx => .c_raise (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)

theorem CanonRelList.renameAllExpr_aux (ρT ρK ρR : Nat → Nat) :
    ∀ (es1 es2 : List Expr),
      CanonRelList es1 es2 → CanonRelList (renameAllExprList ρT ρK ρR es1) (renameAllExprList ρT ρK ρR es2)
  | _, _, .nil => .nil
  | _, _, .cons hx hxs =>
    .cons (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx) (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hxs)

theorem CanonRelFields.renameAllExpr_aux (ρT ρK ρR : Nat → Nat) :
    ∀ (fs1 fs2 : List (PString × Expr)),
      CanonRelFields fs1 fs2 → CanonRelFields (renameAllExprFields ρT ρK ρR fs1) (renameAllExprFields ρT ρK ρR fs2)
  | _, _, .nil => .nil
  | _, _, .cons k hx hxs =>
    .cons k (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx) (CanonRelFields.renameAllExpr_aux ρT ρK ρR _ _ hxs)

theorem CanonRelRows.renameAllExpr_aux (ρT ρK ρR : Nat → Nat) :
    ∀ (rs1 rs2 : List (List Expr)),
      CanonRelRows rs1 rs2 → CanonRelRows (renameAllExprRows ρT ρK ρR rs1) (renameAllExprRows ρT ρK ρR rs2)
  | _, _, .nil => .nil
  | _, _, .cons hr hrs =>
    .cons (CanonRelList.renameAllExpr_aux ρT ρK ρR _ _ hr) (CanonRelRows.renameAllExpr_aux ρT ρK ρR _ _ hrs)

theorem CanonRelBranches.renameAllExpr_aux (ρT ρK ρR : Nat → Nat) :
    ∀ (bs1 bs2 : List (Nat × Expr)),
      CanonRelBranches bs1 bs2 →
      CanonRelBranches (renameAllExprBranches ρT ρK ρR bs1) (renameAllExprBranches ρT ρK ρR bs2)
  | _, _, .nil => .nil
  | _, _, .cons vi hb hbs =>
    .cons vi (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb) (CanonRelBranches.renameAllExpr_aux ρT ρK ρR _ _ hbs)

theorem CanonRelOpt.renameAllExpr_aux (ρT ρK ρR : Nat → Nat) :
    ∀ (o1 o2 : Option Expr),
      CanonRelOpt o1 o2 → CanonRelOpt (renameAllExprOpt ρT ρK ρR o1) (renameAllExprOpt ρT ρK ρR o2)
  | _, _, .none => .none
  | _, _, .some hx => .some (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hx)

theorem CanonRelList.renameAllBodies_aux :
    ∀ (sig : List RecSig) (ρT ρK ρR : Nat → Nat) (bs1 bs2 : List Expr),
      CanonRelList bs1 bs2 → CanonRelList (renameAllBodies sig ρT ρK ρR bs1) (renameAllBodies sig ρT ρK ρR bs2)
  | _, _, _, _, _, _, .nil => .nil
  | [], ρT, ρK, ρR, _, _, .cons hb hbs =>
    .cons (CanonRel.renameAllExpr_aux ρT ρK ρR _ _ hb)
      (CanonRelList.renameAllBodies_aux [] ρT ρK ρR _ _ hbs)
  | (pbs, _, _) :: ss, ρT, ρK, ρR, _, _, .cons hb hbs =>
    .cons (CanonRel.renameAllExpr_aux
      (liftAllRenBinders ρT ρK ρR pbs).1
      (liftAllRenBinders ρT ρK ρR pbs).2.1
      (liftAllRenBinders ρT ρK ρR pbs).2.2 _ _ hb)
      (CanonRelList.renameAllBodies_aux ss ρT ρK ρR _ _ hbs)
end

theorem CanonRel.renameAllExpr (ρT ρK ρR : Nat → Nat) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.renameAllExpr ρT ρK ρR e1) (StaticPyret.renameAllExpr ρT ρK ρR e2) :=
  CanonRel.renameAllExpr_aux ρT ρK ρR e1 e2 h

mutual
theorem CanonRel.substAllExpr_aux :
    ∀ (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (e1 e2 : Expr),
      CanonRel e1 e2 → CanonRel (substAllExpr σT σK σR e1) (substAllExpr σT σK σR e2)
  | σT, σK, σR, _, _, .canon_if_else hc ht =>
    .canon_if_else (CanonRel.substAllExpr_aux σT σK σR _ _ hc) (CanonRel.substAllExpr_aux σT σK σR _ _ ht)
  | _, _, _, _, _, .c_bvar i => .c_bvar i
  | _, _, _, _, _, .c_gvar i => .c_gvar i
  | _, _, _, _, _, .c_lit l => .c_lit l
  | σT, σK, σR, _, _, .c_lam ps hb =>
    .c_lam (substAllList σT σK σR ps) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_recLam s idx pas hbs =>
    .c_recLam (substAllSig σT σK σR s) idx (substPolyArgs σT σK σR pas)
      (CanonRelList.substAllBodies_aux s σT σK σR _ _ hbs)
  | σT, σK, σR, _, _, .c_letrec s hbs hb =>
    .c_letrec (substAllSig σT σK σR s) (CanonRelList.substAllBodies_aux s σT σK σR _ _ hbs)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_methVal st hb =>
    .c_methVal (substAll σT σK σR st) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tyLam hb =>
    .c_tyLam (CanonRel.substAllExpr_aux (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) _ _ hb)
  | σT, σK, σR, _, _, .c_tyApp t hx =>
    .c_tyApp (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_keyLam av hb =>
    .c_keyLam (substColKeyList σK av)
      (CanonRel.substAllExpr_aux (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) _ _ hb)
  | σT, σK, σR, _, _, .c_keyApp k hx =>
    .c_keyApp (substColKey σK k) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_rowLam av hb =>
    .c_rowLam (substColKeyList σK av)
      (CanonRel.substAllExpr_aux (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) _ _ hb)
  | σT, σK, σR, _, _, .c_rowApp s hx =>
    .c_rowApp (substAllSchema σT σK σR s) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_fold t hx =>
    .c_fold (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_unfold hx => .c_unfold (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tuple al hes => .c_tuple al (CanonRelList.substAllExpr_aux σT σK σR _ _ hes)
  | σT, σK, σR, _, _, .c_tupleGet idx hx => .c_tupleGet idx (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_record al hfs => .c_record al (CanonRelFields.substAllExpr_aux σT σK σR _ _ hfs)
  | σT, σK, σR, _, _, .c_recExtend hb hu =>
    .c_recExtend (CanonRel.substAllExpr_aux σT σK σR _ _ hb) (CanonRelFields.substAllExpr_aux σT σK σR _ _ hu)
  | σT, σK, σR, _, _, .c_instFields is_ hx =>
    .c_instFields (substFieldInsts σT σK σR is_) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_getField k hx => .c_getField k (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_getFieldDirect k hx => .c_getFieldDirect k (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_rowLit al hfs => .c_rowLit al (CanonRelFields.substAllExpr_aux σT σK σR _ _ hfs)
  | σT, σK, σR, _, _, .c_rowLit1 ha hb =>
    .c_rowLit1 (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_rowGet ha hb =>
    .c_rowGet (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_rowHas ha hb =>
    .c_rowHas (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_rowColCount hx => .c_rowColCount (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_rowColNameN ha hb =>
    .c_rowColNameN (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableLit al cs ts hrs =>
    .c_tableLit al cs (substAllList σT σK σR ts) (CanonRelRows.substAllExpr_aux σT σK σR _ _ hrs)
  | σT, σK, σR, _, _, .c_tableEmpty1 t hx =>
    .c_tableEmpty1 (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tableEmptyFromRow hx => .c_tableEmptyFromRow (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tableLen hx => .c_tableLen (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tableColCount hx => .c_tableColCount (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tableColNameN ha hb =>
    .c_tableColNameN (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableRowN ha hb =>
    .c_tableRowN (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableCell ha hb hc =>
    .c_tableCell (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_tableCellIndex ha hb hc =>
    .c_tableCellIndex (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_tableRow ht has_ =>
    .c_tableRow (CanonRel.substAllExpr_aux σT σK σR _ _ ht) (CanonRelList.substAllExpr_aux σT σK σR _ _ has_)
  | σT, σK, σR, _, _, .c_tableEmpty hx => .c_tableEmpty (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tableAddRow ha hb =>
    .c_tableAddRow (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableStack ha hb =>
    .c_tableStack (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableHConcat ha hb =>
    .c_tableHConcat (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableReplaceCol ha hb hc =>
    .c_tableReplaceCol (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_tableDrop ha hb =>
    .c_tableDrop (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_tableRename ha hb hc =>
    .c_tableRename (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_tableSelect ht hcs =>
    .c_tableSelect (CanonRel.substAllExpr_aux σT σK σR _ _ ht) (CanonRelList.substAllExpr_aux σT σK σR _ _ hcs)
  | _, _, _, _, _, .c_refVal l => .c_refVal l
  | σT, σK, σR, _, _, .c_allocRef t hx =>
    .c_allocRef (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_allocUninit t => .c_allocUninit (substAll σT σK σR t)
  | σT, σK, σR, _, _, .c_deref hx => .c_deref (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_setRef ha hb =>
    .c_setRef (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | _, _, _, _, _, .c_arrVal l => .c_arrVal l
  | σT, σK, σR, _, _, .c_rawArrayLit t hes =>
    .c_rawArrayLit (substAll σT σK σR t) (CanonRelList.substAllExpr_aux σT σK σR _ _ hes)
  | σT, σK, σR, _, _, .c_rawArrayOf t ha hb =>
    .c_rawArrayOf (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ ha)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_rawArrayGet ha hb =>
    .c_rawArrayGet (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_rawArraySet ha hb hc =>
    .c_rawArraySet (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_rawArrayLen hx => .c_rawArrayLen (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_adtCtor a v ts al hes =>
    .c_adtCtor a v (substAllList σT σK σR ts) al (CanonRelList.substAllExpr_aux σT σK σR _ _ hes)
  | σT, σK, σR, _, _, .c_cases a ts rt hs hbs heb =>
    .c_cases a (substAllList σT σK σR ts) (substAll σT σK σR rt)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hs)
      (CanonRelBranches.substAllExpr_aux σT σK σR _ _ hbs)
      (CanonRelOpt.substAllExpr_aux σT σK σR _ _ heb)
  | σT, σK, σR, _, _, .c_isAdt a hx => .c_isAdt a (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_isVariant a v hx => .c_isVariant a v (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_asTag g ha hb =>
    .c_asTag g (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_app hf has_ =>
    .c_app (CanonRel.substAllExpr_aux σT σK σR _ _ hf) (CanonRelList.substAllExpr_aux σT σK σR _ _ has_)
  | σT, σK, σR, _, _, .c_primApp p has_ => .c_primApp p (CanonRelList.substAllExpr_aux σT σK σR _ _ has_)
  | σT, σK, σR, _, _, .c_eqStep s r m has_ => .c_eqStep s r m (CanonRelList.substAllExpr_aux σT σK σR _ _ has_)
  | σT, σK, σR, _, _, .c_let t ha hb =>
    .c_let (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ ha)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_if ha hb hc =>
    .c_if (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRel.substAllExpr_aux σT σK σR _ _ hc)
  | σT, σK, σR, _, _, .c_seq ha hb =>
    .c_seq (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_sub t hx =>
    .c_sub (substAll σT σK σR t) (CanonRel.substAllExpr_aux σT σK σR _ _ hx)
  | σT, σK, σR, _, _, .c_tryCatch ha hb =>
    .c_tryCatch (CanonRel.substAllExpr_aux σT σK σR _ _ ha) (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
  | σT, σK, σR, _, _, .c_raise hx => .c_raise (CanonRel.substAllExpr_aux σT σK σR _ _ hx)

theorem CanonRelList.substAllExpr_aux (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (es1 es2 : List Expr),
      CanonRelList es1 es2 → CanonRelList (substAllExprList σT σK σR es1) (substAllExprList σT σK σR es2)
  | _, _, .nil => .nil
  | _, _, .cons hx hxs =>
    .cons (CanonRel.substAllExpr_aux σT σK σR _ _ hx) (CanonRelList.substAllExpr_aux σT σK σR _ _ hxs)

theorem CanonRelFields.substAllExpr_aux (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (fs1 fs2 : List (PString × Expr)),
      CanonRelFields fs1 fs2 → CanonRelFields (substAllExprFields σT σK σR fs1) (substAllExprFields σT σK σR fs2)
  | _, _, .nil => .nil
  | _, _, .cons k hx hxs =>
    .cons k (CanonRel.substAllExpr_aux σT σK σR _ _ hx) (CanonRelFields.substAllExpr_aux σT σK σR _ _ hxs)

theorem CanonRelRows.substAllExpr_aux (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (rs1 rs2 : List (List Expr)),
      CanonRelRows rs1 rs2 → CanonRelRows (substAllExprRows σT σK σR rs1) (substAllExprRows σT σK σR rs2)
  | _, _, .nil => .nil
  | _, _, .cons hr hrs =>
    .cons (CanonRelList.substAllExpr_aux σT σK σR _ _ hr) (CanonRelRows.substAllExpr_aux σT σK σR _ _ hrs)

theorem CanonRelBranches.substAllExpr_aux (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (bs1 bs2 : List (Nat × Expr)),
      CanonRelBranches bs1 bs2 →
      CanonRelBranches (substAllExprBranches σT σK σR bs1) (substAllExprBranches σT σK σR bs2)
  | _, _, .nil => .nil
  | _, _, .cons vi hb hbs =>
    .cons vi (CanonRel.substAllExpr_aux σT σK σR _ _ hb) (CanonRelBranches.substAllExpr_aux σT σK σR _ _ hbs)

theorem CanonRelOpt.substAllExpr_aux (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (o1 o2 : Option Expr),
      CanonRelOpt o1 o2 → CanonRelOpt (substAllExprOpt σT σK σR o1) (substAllExprOpt σT σK σR o2)
  | _, _, .none => .none
  | _, _, .some hx => .some (CanonRel.substAllExpr_aux σT σK σR _ _ hx)

theorem CanonRelList.substAllBodies_aux :
    ∀ (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) (bs1 bs2 : List Expr),
      CanonRelList bs1 bs2 → CanonRelList (substAllBodies sig σT σK σR bs1) (substAllBodies sig σT σK σR bs2)
  | _, _, _, _, _, _, .nil => .nil
  | [], σT, σK, σR, _, _, .cons hb hbs =>
    .cons (CanonRel.substAllExpr_aux σT σK σR _ _ hb)
      (CanonRelList.substAllBodies_aux [] σT σK σR _ _ hbs)
  | (pbs, _, _) :: ss, σT, σK, σR, _, _, .cons hb hbs =>
    .cons (CanonRel.substAllExpr_aux
      (liftAllSubstBinders σT σK σR pbs).1
      (liftAllSubstBinders σT σK σR pbs).2.1
      (liftAllSubstBinders σT σK σR pbs).2.2 _ _ hb)
      (CanonRelList.substAllBodies_aux ss σT σK σR _ _ hbs)
end

theorem CanonRel.substAllExpr (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.substAllExpr σT σK σR e1) (StaticPyret.substAllExpr σT σK σR e2) :=
  CanonRel.substAllExpr_aux σT σK σR e1 e2 h

theorem CanonRel.substTyExpr0 (u : Ty) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.substTyExpr0 u e1) (StaticPyret.substTyExpr0 u e2) :=
  h.substAllExpr _ _ _

theorem CanonRel.substKeyExpr0 (k : ColKey) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.substKeyExpr0 k e1) (StaticPyret.substKeyExpr0 k e2) :=
  h.substAllExpr _ _ _

theorem CanonRel.substRowExpr0 (s : Schema) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyret.substRowExpr0 s e1) (StaticPyret.substRowExpr0 s e2) :=
  h.substAllExpr _ _ _

theorem CanonRel.substTyListExpr (τs : List Ty) {e1 e2 : Expr} (h : CanonRel e1 e2) :
    CanonRel (StaticPyretVerify.substTyListExpr τs e1) (StaticPyretVerify.substTyListExpr τs e2) :=
  h.substAllExpr _ _ _

theorem CanonRel.applyPolyArgsExpr :
    ∀ (pbs : List PolyBinder) (pArgs : List PolyArg) {e1 e2 : Expr},
      CanonRel e1 e2 →
      CanonRel (StaticPyret.applyPolyArgsExpr pbs pArgs e1) (StaticPyret.applyPolyArgsExpr pbs pArgs e2)
  | .ty :: bs, .ty a0 :: args, _, _, h => by
    rw [StaticPyret.applyPolyArgsExpr, StaticPyret.applyPolyArgsExpr]
    exact CanonRel.applyPolyArgsExpr _ args (h.substAllExpr _ _ _)
  | .key av :: bs, .key k0 :: args, _, _, h => by
    rw [StaticPyret.applyPolyArgsExpr, StaticPyret.applyPolyArgsExpr]
    exact CanonRel.applyPolyArgsExpr _ args (h.substAllExpr _ _ _)
  | .row av :: bs, .row s0 :: args, _, _, h => by
    rw [StaticPyret.applyPolyArgsExpr, StaticPyret.applyPolyArgsExpr]
    exact CanonRel.applyPolyArgsExpr _ args (h.substAllExpr _ _ _)
  | [], _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | _ :: _, [], _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .ty :: _, .key _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .ty :: _, .row _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .key _ :: _, .ty _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .key _ :: _, .row _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .row _ :: _, .ty _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
  | .row _ :: _, .key _ :: _, _, _, h => by simp [StaticPyret.applyPolyArgsExpr]; exact h
termination_by _ pArgs => pArgs.length

private theorem liftN_canonRel (Δ : Adts) (k : Nat) {env1 env2 : Nat → Expr}
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ i, CanonRel (liftN Δ k env1 i) (liftN Δ k env2 i) := by
  intro i
  unfold liftN
  split
  · exact .c_bvar i
  · exact (henv (i - k)).rename Δ _

private theorem shiftAllSubstEnv_canonRel (dt dk dr : Nat) {env1 env2 : Nat → Expr}
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ i, CanonRel (shiftAllSubstEnv dt dk dr env1 i) (shiftAllSubstEnv dt dk dr env2 i) := by
  intro i
  unfold shiftAllSubstEnv shiftAllExpr
  exact (henv i).renameAllExpr _ _ _

private theorem shiftEnvByBinders_canonRel :
    ∀ (pbs : List PolyBinder) {env1 env2 : Nat → Expr},
      (∀ i, CanonRel (env1 i) (env2 i)) →
      ∀ i, CanonRel (shiftEnvByBinders pbs env1 i) (shiftEnvByBinders pbs env2 i)
  | [], _, _, henv => henv
  | .ty :: bs, _, _, henv => shiftEnvByBinders_canonRel bs (shiftAllSubstEnv_canonRel 1 0 0 henv)
  | .key _ :: bs, _, _, henv => shiftEnvByBinders_canonRel bs (shiftAllSubstEnv_canonRel 0 1 0 henv)
  | .row _ :: bs, _, _, henv => shiftEnvByBinders_canonRel bs (shiftAllSubstEnv_canonRel 0 0 1 henv)

mutual
theorem CanonRel.subst_aux (Δ : Adts) :
    ∀ (env1 env2 : Nat → Expr),
      (∀ i, CanonRel (env1 i) (env2 i)) →
      ∀ (e1 e2 : Expr), CanonRel e1 e2 → CanonRel (subst Δ env1 e1) (subst Δ env2 e2)
  | env1, env2, henv, _, _, .canon_if_else hc ht =>
    .canon_if_else (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ ht)
  | _, _, henv, _, _, .c_bvar i => henv i
  | _, _, _, _, _, .c_gvar i => .c_gvar i
  | _, _, _, _, _, .c_lit l => .c_lit l
  | _, _, henv, _, _, .c_lam ps hb =>
    .c_lam ps (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ ps.length henv) _ _ hb)
  | env1, env2, henv, _, _, .c_recLam s idx pas hbs =>
    .c_recLam s idx pas (CanonRelList.substBodies_aux Δ s s.length env1 env2 henv _ _ hbs)
  | env1, env2, henv, _, _, .c_letrec s hbs hb =>
    .c_letrec s (CanonRelList.substBodies_aux Δ s s.length env1 env2 henv _ _ hbs)
      (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ s.length henv) _ _ hb)
  | _, _, henv, _, _, .c_methVal st hb =>
    .c_methVal st (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ 1 henv) _ _ hb)
  | _, _, henv, _, _, .c_tyLam hb =>
    .c_tyLam (CanonRel.subst_aux Δ _ _ (shiftAllSubstEnv_canonRel 1 0 0 henv) _ _ hb)
  | env1, env2, henv, _, _, .c_tyApp t hx => .c_tyApp t (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | _, _, henv, _, _, .c_keyLam av hb =>
    .c_keyLam av (CanonRel.subst_aux Δ _ _ (shiftAllSubstEnv_canonRel 0 1 0 henv) _ _ hb)
  | env1, env2, henv, _, _, .c_keyApp k hx => .c_keyApp k (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | _, _, henv, _, _, .c_rowLam av hb =>
    .c_rowLam av (CanonRel.subst_aux Δ _ _ (shiftAllSubstEnv_canonRel 0 0 1 henv) _ _ hb)
  | env1, env2, henv, _, _, .c_rowApp s hx => .c_rowApp s (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_fold t hx => .c_fold t (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_unfold hx => .c_unfold (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tuple al hes => .c_tuple al (CanonRelList.subst_aux Δ env1 env2 henv _ _ hes)
  | env1, env2, henv, _, _, .c_tupleGet idx hx => .c_tupleGet idx (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_record al hfs => .c_record al (CanonRelFields.subst_aux Δ env1 env2 henv _ _ hfs)
  | env1, env2, henv, _, _, .c_recExtend hb hu =>
    .c_recExtend (CanonRel.subst_aux Δ env1 env2 henv _ _ hb) (CanonRelFields.subst_aux Δ env1 env2 henv _ _ hu)
  | env1, env2, henv, _, _, .c_instFields is_ hx => .c_instFields is_ (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_getField k hx => .c_getField k (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_getFieldDirect k hx => .c_getFieldDirect k (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_rowLit al hfs => .c_rowLit al (CanonRelFields.subst_aux Δ env1 env2 henv _ _ hfs)
  | env1, env2, henv, _, _, .c_rowLit1 ha hb =>
    .c_rowLit1 (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_rowGet ha hb =>
    .c_rowGet (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_rowHas ha hb =>
    .c_rowHas (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_rowColCount hx => .c_rowColCount (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_rowColNameN ha hb =>
    .c_rowColNameN (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableLit al cs ts hrs =>
    .c_tableLit al cs ts (CanonRelRows.subst_aux Δ env1 env2 henv _ _ hrs)
  | env1, env2, henv, _, _, .c_tableEmpty1 t hx => .c_tableEmpty1 t (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tableEmptyFromRow hx => .c_tableEmptyFromRow (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tableLen hx => .c_tableLen (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tableColCount hx => .c_tableColCount (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tableColNameN ha hb =>
    .c_tableColNameN (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableRowN ha hb =>
    .c_tableRowN (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableCell ha hb hc =>
    .c_tableCell (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_tableCellIndex ha hb hc =>
    .c_tableCellIndex (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_tableRow ht has_ =>
    .c_tableRow (CanonRel.subst_aux Δ env1 env2 henv _ _ ht) (CanonRelList.subst_aux Δ env1 env2 henv _ _ has_)
  | env1, env2, henv, _, _, .c_tableEmpty hx => .c_tableEmpty (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tableAddRow ha hb =>
    .c_tableAddRow (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableStack ha hb =>
    .c_tableStack (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableHConcat ha hb =>
    .c_tableHConcat (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableReplaceCol ha hb hc =>
    .c_tableReplaceCol (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_tableDrop ha hb =>
    .c_tableDrop (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_tableRename ha hb hc =>
    .c_tableRename (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_tableSelect ht hcs =>
    .c_tableSelect (CanonRel.subst_aux Δ env1 env2 henv _ _ ht) (CanonRelList.subst_aux Δ env1 env2 henv _ _ hcs)
  | _, _, _, _, _, .c_refVal l => .c_refVal l
  | env1, env2, henv, _, _, .c_allocRef t hx => .c_allocRef t (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | _, _, _, _, _, .c_allocUninit t => .c_allocUninit t
  | env1, env2, henv, _, _, .c_deref hx => .c_deref (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_setRef ha hb =>
    .c_setRef (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | _, _, _, _, _, .c_arrVal l => .c_arrVal l
  | env1, env2, henv, _, _, .c_rawArrayLit t hes =>
    .c_rawArrayLit t (CanonRelList.subst_aux Δ env1 env2 henv _ _ hes)
  | env1, env2, henv, _, _, .c_rawArrayOf t ha hb =>
    .c_rawArrayOf t (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_rawArrayGet ha hb =>
    .c_rawArrayGet (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_rawArraySet ha hb hc =>
    .c_rawArraySet (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_rawArrayLen hx => .c_rawArrayLen (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_adtCtor a v ts al hes =>
    .c_adtCtor a v ts al (CanonRelList.subst_aux Δ env1 env2 henv _ _ hes)
  | env1, env2, henv, _, _, .c_cases a ts rt hs hbs heb =>
    .c_cases a ts rt (CanonRel.subst_aux Δ env1 env2 henv _ _ hs)
      (CanonRelBranches.subst_aux Δ a env1 env2 henv _ _ hbs)
      (CanonRelOpt.subst_aux Δ env1 env2 henv _ _ heb)
  | env1, env2, henv, _, _, .c_isAdt a hx => .c_isAdt a (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_isVariant a v hx => .c_isVariant a v (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_asTag g ha hb =>
    .c_asTag g (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_app hf has_ =>
    .c_app (CanonRel.subst_aux Δ env1 env2 henv _ _ hf) (CanonRelList.subst_aux Δ env1 env2 henv _ _ has_)
  | env1, env2, henv, _, _, .c_primApp p has_ => .c_primApp p (CanonRelList.subst_aux Δ env1 env2 henv _ _ has_)
  | env1, env2, henv, _, _, .c_eqStep s r m has_ =>
    .c_eqStep s r m (CanonRelList.subst_aux Δ env1 env2 henv _ _ has_)
  | env1, env2, henv, _, _, .c_let t ha hb =>
    .c_let t (CanonRel.subst_aux Δ env1 env2 henv _ _ ha)
      (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ 1 henv) _ _ hb)
  | env1, env2, henv, _, _, .c_if ha hb hc =>
    .c_if (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
      (CanonRel.subst_aux Δ env1 env2 henv _ _ hc)
  | env1, env2, henv, _, _, .c_seq ha hb =>
    .c_seq (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_sub t hx => .c_sub t (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)
  | env1, env2, henv, _, _, .c_tryCatch ha hb =>
    .c_tryCatch (CanonRel.subst_aux Δ env1 env2 henv _ _ ha) (CanonRel.subst_aux Δ env1 env2 henv _ _ hb)
  | env1, env2, henv, _, _, .c_raise hx => .c_raise (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)

theorem CanonRelList.subst_aux (Δ : Adts) (env1 env2 : Nat → Expr)
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ (es1 es2 : List Expr), CanonRelList es1 es2 → CanonRelList (substExprs Δ env1 es1) (substExprs Δ env2 es2)
  | _, _, .nil => .nil
  | _, _, .cons hx hxs =>
    .cons (CanonRel.subst_aux Δ env1 env2 henv _ _ hx) (CanonRelList.subst_aux Δ env1 env2 henv _ _ hxs)

theorem CanonRelFields.subst_aux (Δ : Adts) (env1 env2 : Nat → Expr)
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ (fs1 fs2 : List (PString × Expr)),
      CanonRelFields fs1 fs2 → CanonRelFields (substFields Δ env1 fs1) (substFields Δ env2 fs2)
  | _, _, .nil => .nil
  | _, _, .cons k hx hxs =>
    .cons k (CanonRel.subst_aux Δ env1 env2 henv _ _ hx) (CanonRelFields.subst_aux Δ env1 env2 henv _ _ hxs)

theorem CanonRelRows.subst_aux (Δ : Adts) (env1 env2 : Nat → Expr)
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ (rs1 rs2 : List (List Expr)), CanonRelRows rs1 rs2 → CanonRelRows (substRows Δ env1 rs1) (substRows Δ env2 rs2)
  | _, _, .nil => .nil
  | _, _, .cons hr hrs =>
    .cons (CanonRelList.subst_aux Δ env1 env2 henv _ _ hr) (CanonRelRows.subst_aux Δ env1 env2 henv _ _ hrs)

theorem CanonRelBranches.subst_aux (Δ : Adts) (adtId : Nat) (env1 env2 : Nat → Expr)
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ (bs1 bs2 : List (Nat × Expr)),
      CanonRelBranches bs1 bs2 → CanonRelBranches (substBranches Δ adtId env1 bs1) (substBranches Δ adtId env2 bs2)
  | _, _, .nil => .nil
  | _, _, .cons vi hb hbs =>
    .cons vi (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ (branchArity Δ adtId vi) henv) _ _ hb)
      (CanonRelBranches.subst_aux Δ adtId env1 env2 henv _ _ hbs)

theorem CanonRelOpt.subst_aux (Δ : Adts) (env1 env2 : Nat → Expr)
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) :
    ∀ (o1 o2 : Option Expr), CanonRelOpt o1 o2 → CanonRelOpt (substOpt Δ env1 o1) (substOpt Δ env2 o2)
  | _, _, .none => .none
  | _, _, .some hx => .some (CanonRel.subst_aux Δ env1 env2 henv _ _ hx)

theorem CanonRelList.substBodies_aux (Δ : Adts) :
    ∀ (sig : List RecSig) (nRec : Nat) (env1 env2 : Nat → Expr),
      (∀ i, CanonRel (env1 i) (env2 i)) →
      ∀ (bs1 bs2 : List Expr),
        CanonRelList bs1 bs2 → CanonRelList (substBodies Δ sig nRec env1 bs1) (substBodies Δ sig nRec env2 bs2)
  | _, _, _, _, _, _, _, .nil => .nil
  | [], nRec, env1, env2, henv, _, _, .cons hb hbs =>
    .cons (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ nRec henv) _ _ hb)
      (CanonRelList.substBodies_aux Δ [] nRec env1 env2 henv _ _ hbs)
  | (pbs, ps, _) :: ss, nRec, env1, env2, henv, _, _, .cons hb hbs =>
    .cons (CanonRel.subst_aux Δ _ _ (liftN_canonRel Δ (ps.length + nRec) (shiftEnvByBinders_canonRel pbs henv)) _ _ hb)
      (CanonRelList.substBodies_aux Δ ss nRec env1 env2 henv _ _ hbs)
end

theorem CanonRel.subst (Δ : Adts) {env1 env2 : Nat → Expr}
    (henv : ∀ i, CanonRel (env1 i) (env2 i)) {e1 e2 : Expr} (he : CanonRel e1 e2) :
    CanonRel (StaticPyret.subst Δ env1 e1) (StaticPyret.subst Δ env2 e2) :=
  CanonRel.subst_aux Δ env1 env2 henv e1 e2 he

theorem CanonRelList.getElem?_rel : ∀ {es1 es2 : List Expr} (i : Nat),
    CanonRelList es1 es2 →
    ((es1[i]? = none ∧ es2[i]? = none) ∨
     (∃ x1 x2, es1[i]? = some x1 ∧ es2[i]? = some x2 ∧ CanonRel x1 x2))
  | _, _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | x1 :: _, x2 :: _, 0, .cons hx _ => Or.inr ⟨x1, x2, rfl, rfl, hx⟩
  | _ :: _, _ :: _, j + 1, .cons _ hxs => CanonRelList.getElem?_rel j hxs

theorem substEnv_canonRel {vs1 vs2 : List Expr} (hvs : CanonRelList vs1 vs2) :
    ∀ i, CanonRel (substEnv vs1 i) (substEnv vs2 i) := by
  intro i
  unfold substEnv
  have hlen := hvs.length_eq
  by_cases hlt1 : i < vs1.length
  · have hlt2 : i < vs2.length := hlen ▸ hlt1
    simp only [hlt1, hlt2, ↓reduceDIte]
    rcases hvs.getElem?_rel i with ⟨hn1, _⟩ | ⟨x1, x2, hs1, hs2, hx⟩
    · rw [List.getElem?_eq_getElem hlt1] at hn1; cases hn1
    · rw [List.getElem?_eq_getElem hlt1] at hs1
      rw [List.getElem?_eq_getElem hlt2] at hs2
      cases hs1; cases hs2; exact hx
  · have hlt2 : ¬(i < vs2.length) := hlen ▸ hlt1
    simp only [hlt1, hlt2, ↓reduceDIte]
    rw [hlen]
    exact .c_bvar _

theorem CanonRel.substList (Δ : Adts) {vs1 vs2 : List Expr} (hvs : CanonRelList vs1 vs2)
    {e1 e2 : Expr} (he : CanonRel e1 e2) :
    CanonRel (StaticPyret.substList Δ vs1 e1) (StaticPyret.substList Δ vs2 e2) :=
  he.subst Δ (substEnv_canonRel hvs)

private theorem mkRecLams_canonRel (sig : List RecSig) {bs1 bs2 : List Expr}
    (hbs : CanonRelList bs1 bs2) :
    CanonRelList (mkRecLams sig bs1) (mkRecLams sig bs2) := by
  unfold mkRecLams
  generalize List.range sig.length = idxs
  induction idxs with
  | nil => exact .nil
  | cons idx rest ih => exact .cons (.c_recLam sig idx [] hbs) ih

private theorem lookupFieldExpr_canonRel (k : PString) :
    ∀ {fs1 fs2 : List (PString × Expr)},
      CanonRelFields fs1 fs2 →
      ((lookupFieldExpr fs1 k = none ∧ lookupFieldExpr fs2 k = none) ∨
       (∃ v1 v2, lookupFieldExpr fs1 k = some v1 ∧ lookupFieldExpr fs2 k = some v2 ∧ CanonRel v1 v2))
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons fk hv hrest => by
    unfold lookupFieldExpr
    by_cases hkeq : fk == k
    · simp only [hkeq, ↓reduceIte]
      exact Or.inr ⟨_, _, rfl, rfl, hv⟩
    · simp only [hkeq, Bool.false_eq_true, ↓reduceIte]
      exact lookupFieldExpr_canonRel k hrest

private theorem findCasesBranch_canonRel (vi : Nat) :
    ∀ {bs1 bs2 : List (Nat × Expr)},
      CanonRelBranches bs1 bs2 →
      ((findCasesBranch bs1 vi = none ∧ findCasesBranch bs2 vi = none) ∨
       (∃ b1 b2, findCasesBranch bs1 vi = some b1 ∧ findCasesBranch bs2 vi = some b2 ∧ CanonRel b1 b2))
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons bk hb hrest => by
    unfold findCasesBranch
    by_cases hbeq : bk == vi
    · simp only [hbeq, ↓reduceIte]
      exact Or.inr ⟨_, _, rfl, rfl, hb⟩
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact findCasesBranch_canonRel vi hrest

private theorem wrapPolyApps_canonRel :
    ∀ (pArgs : List PolyArg) {e1 e2 : Expr},
      CanonRel e1 e2 → CanonRel (wrapPolyApps e1 pArgs) (wrapPolyApps e2 pArgs)
  | [], _, _, h => h
  | .ty t :: rest, _, _, h => wrapPolyApps_canonRel rest (.c_tyApp t h)
  | .key k :: rest, _, _, h => wrapPolyApps_canonRel rest (.c_keyApp k h)
  | .row s :: rest, _, _, h => wrapPolyApps_canonRel rest (.c_rowApp s h)

private theorem canonRel_not_methVal {fv1 fv2 : Expr} (h : CanonRel fv1 fv2)
    (hn : ∀ st b, fv1 ≠ .methVal st b) : ∀ st b, fv2 ≠ .methVal st b := by
  intro st b heq
  subst heq
  cases h with
  | c_methVal st _ => exact hn st _ rfl

private theorem applyInstFieldVal_canonRel (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty)
    {fv1 fv2 : Expr} (h : CanonRel fv1 fv2) :
    CanonRel (applyInstFieldVal Δ pArgs ps fv1) (applyInstFieldVal Δ pArgs ps fv2) := by
  by_cases hm : ∃ st b1, fv1 = .methVal st b1
  · rcases hm with ⟨st, b1, rfl⟩
    cases h with
    | c_methVal _ hb =>
      exact .c_methVal st (wrapPolyApps_canonRel pArgs hb)
  · have hn1 : ∀ st b, fv1 ≠ .methVal st b := fun st b heq => hm ⟨st, b, heq⟩
    have hn2 : ∀ st b, fv2 ≠ .methVal st b := canonRel_not_methVal h hn1
    have eq1 : applyInstFieldVal Δ pArgs ps fv1 =
        .lam ps (.app (wrapPolyApps (rename Δ (fun i => i + ps.length) fv1) pArgs)
          ((List.range ps.length).map Expr.bvar)) := by
      cases fv1 <;> first | (exfalso; exact hn1 _ _ rfl) | rfl
    have eq2 : applyInstFieldVal Δ pArgs ps fv2 =
        .lam ps (.app (wrapPolyApps (rename Δ (fun i => i + ps.length) fv2) pArgs)
          ((List.range ps.length).map Expr.bvar)) := by
      cases fv2 <;> first | (exfalso; exact hn2 _ _ rfl) | rfl
    rw [eq1, eq2]
    exact .c_lam ps (.c_app (wrapPolyApps_canonRel pArgs (h.rename Δ _)) (CanonRelList.refl _))

private theorem applyInstFields_canonRel (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs1 vfs2 : List (PString × Expr)},
      CanonRelFields vfs1 vfs2 →
      CanonRelFields (applyInstFields Δ insts vfs1) (applyInstFields Δ insts vfs2)
  | _, _, .nil => .nil
  | _, _, .cons k hfv hrest => by
    unfold applyInstFields
    refine .cons k ?_ (applyInstFields_canonRel Δ insts hrest)
    cases lookupFieldInst insts k with
    | none => exact hfv
    | some pair => exact applyInstFieldVal_canonRel Δ pair.1 pair.2 hfv

private theorem bindMethodSelf_canonRel (Δ : Adts) (selfTy : Ty)
    {rec1 rec2 b1 b2 : Expr} (hrec : CanonRel rec1 rec2) (hb : CanonRel b1 b2) :
    CanonRel (bindMethodSelf Δ rec1 selfTy b1) (bindMethodSelf Δ rec2 selfTy b2) := by
  unfold bindMethodSelf
  cases selfTy with
  | mu body => exact hb.substList Δ (.cons (.c_fold (.mu body) hrec) .nil)
  | _ => exact hb.substList Δ (.cons hrec .nil)

private theorem replaceRecExtendFields_canonRel {uvs1 uvs2 : List (PString × Expr)}
    (huvs : CanonRelFields uvs1 uvs2) :
    ∀ {vfs1 vfs2 : List (PString × Expr)},
      CanonRelFields vfs1 vfs2 →
      CanonRelFields (replaceRecExtendFields uvs1 vfs1) (replaceRecExtendFields uvs2 vfs2)
  | _, _, .nil => .nil
  | _, _, .cons k hfv hrest => by
    unfold replaceRecExtendFields
    refine .cons k ?_ (replaceRecExtendFields_canonRel huvs hrest)
    rcases lookupFieldExpr_canonRel k huvs with ⟨hn1, hn2⟩ | ⟨u1, u2, hs1, hs2, hu⟩
    · simp [hn1, hn2]; exact hfv
    · simp [hs1, hs2]; exact hu

private theorem appendRecExtendFields_canonRel {vfs1 vfs2 : List (PString × Expr)}
    (hvfs : CanonRelFields vfs1 vfs2) :
    ∀ {uvs1 uvs2 : List (PString × Expr)},
      CanonRelFields uvs1 uvs2 →
      CanonRelFields (appendRecExtendFields vfs1 uvs1) (appendRecExtendFields vfs2 uvs2)
  | _, _, .nil => .nil
  | _, _, .cons k huv hrest => by
    unfold appendRecExtendFields
    rcases lookupFieldExpr_canonRel k hvfs with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, _⟩
    · simp [hn1, hn2]; exact .cons k huv (appendRecExtendFields_canonRel hvfs hrest)
    · simp [hs1, hs2]; exact appendRecExtendFields_canonRel hvfs hrest

private theorem mergeRecExtend_canonRel {vfs1 vfs2 uvs1 uvs2 : List (PString × Expr)}
    (hvfs : CanonRelFields vfs1 vfs2) (huvs : CanonRelFields uvs1 uvs2) :
    CanonRelFields (mergeRecExtend vfs1 uvs1) (mergeRecExtend vfs2 uvs2) :=
  (replaceRecExtendFields_canonRel huvs hvfs).append (appendRecExtendFields_canonRel hvfs huvs)

private theorem isAdtMatch_canonRel (adtId : Nat) {v1 v2 : Expr} (h : CanonRel v1 v2) :
    isAdtMatch adtId v1 = isAdtMatch adtId v2 := by
  unfold isAdtMatch
  have hu := h.peelWrappers_rel
  generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
  cases hu with
  | c_adtCtor _ _ _ al _ => cases al <;> rfl
  | _ => rfl

private theorem isVariantMatch_canonRel (adtId varIdx : Nat) {v1 v2 : Expr} (h : CanonRel v1 v2) :
    isVariantMatch adtId varIdx v1 = isVariantMatch adtId varIdx v2 := by
  unfold isVariantMatch
  have hu := h.peelWrappers_rel
  generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
  cases hu with
  | c_adtCtor _ _ _ al _ => cases al <;> rfl
  | _ => rfl

private theorem extractGroundVal_canonRel (tag : GroundTag) {v1 v2 : Expr} (h : CanonRel v1 v2) :
    (extractGroundVal tag v1 = none ∧ extractGroundVal tag v2 = none) ∨
    (∃ w1 w2, extractGroundVal tag v1 = some w1 ∧ extractGroundVal tag v2 = some w2 ∧ CanonRel w1 w2) := by
  cases tag with
  | num =>
    unfold extractGroundVal
    have hu := h.peelWrappers_rel
    generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
    cases hu with
    | c_lit l => cases l <;> simp [CanonRel.c_lit]
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | str =>
    unfold extractGroundVal
    have hu := h.peelWrappers_rel
    generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
    cases hu with
    | c_lit l => cases l <;> simp [CanonRel.c_lit]
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | bool =>
    unfold extractGroundVal
    have hu := h.peelWrappers_rel
    generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
    cases hu with
    | c_lit l => cases l <;> simp [CanonRel.c_lit]
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | nothing =>
    unfold extractGroundVal
    have hu := h.peelWrappers_rel
    generalize peelWrappers v1 = u1, peelWrappers v2 = u2 at hu ⊢
    cases hu with
    | c_lit l => cases l <;> simp [CanonRel.c_lit]
    | _ => exact Or.inl ⟨rfl, rfl⟩
  | adt0 adtId =>
    unfold extractGroundVal
    have hu := h.peelFold_rel
    generalize peelFold v1 = u1, peelFold v2 = u2 at hu ⊢
    cases hu with
    | c_adtCtor a vi ts opt hes =>
      cases opt with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some id =>
        dsimp only
        by_cases ha : a == adtId
        · simp only [ha, ↓reduceIte]
          exact Or.inr ⟨_, _, rfl, rfl, .c_adtCtor a vi ts (some id) hes⟩
        · simp [ha]
    | _ => exact Or.inl ⟨rfl, rfl⟩

private theorem CanonRelFields.length_eq {fs1 fs2 : List (PString × Expr)} (h : CanonRelFields fs1 fs2) :
    fs1.length = fs2.length :=
  h.toForall2.length_eq

private theorem CanonRelFields.map_fst_eq : ∀ {fs1 fs2 : List (PString × Expr)},
    CanonRelFields fs1 fs2 → fs1.map Prod.fst = fs2.map Prod.fst
  | _, _, .nil => rfl
  | _, _, .cons k _ hrest => by simp [CanonRelFields.map_fst_eq hrest]

private theorem CanonRelFields.map_snd_rel : ∀ {fs1 fs2 : List (PString × Expr)},
    CanonRelFields fs1 fs2 → CanonRelList (fs1.map Prod.snd) (fs2.map Prod.snd)
  | _, _, .nil => .nil
  | _, _, .cons _ hx hrest => .cons hx hrest.map_snd_rel

private theorem CanonRelFields.getElem?_fst_eq : ∀ {fs1 fs2 : List (PString × Expr)} (i : Nat),
    CanonRelFields fs1 fs2 → fs1[i]?.map Prod.fst = fs2[i]?.map Prod.fst
  | _, _, _, .nil => rfl
  | _ :: _, _ :: _, 0, .cons _ _ _ => rfl
  | _ :: _, _ :: _, j + 1, .cons _ _ hrest => hrest.getElem?_fst_eq j

private theorem evalRowColNameN_canonRel {fs1 fs2 : List (PString × Expr)}
    (h : CanonRelFields fs1 fs2) (nv : NumVal) :
    evalRowColNameN fs1 nv = evalRowColNameN fs2 nv := by
  unfold evalRowColNameN
  rw [h.length_eq]
  cases checkExactIndex nv fs2.length with
  | error _ => rfl
  | ok i =>
    have hf := h.getElem?_fst_eq i
    cases h1 : fs1[i]? with
    | none =>
      rw [h1] at hf
      cases h2 : fs2[i]? with
      | none => simp [h1, h2]
      | some p2 => rw [h2] at hf; cases hf
    | some p1 =>
      rw [h1] at hf
      cases h2 : fs2[i]? with
      | none => rw [h2] at hf; cases hf
      | some p2 =>
        rw [h2] at hf
        rcases p1 with ⟨c1, _⟩
        rcases p2 with ⟨c2, _⟩
        simp at hf
        subst hf
        simp [h1, h2]

private theorem CanonRelRows.length_eq {rs1 rs2 : List (List Expr)} (h : CanonRelRows rs1 rs2) :
    rs1.length = rs2.length :=
  h.toForall2.length_eq

private theorem CanonRelRows.getElem?_rel : ∀ {rs1 rs2 : List (List Expr)} (i : Nat),
    CanonRelRows rs1 rs2 →
    ((rs1[i]? = none ∧ rs2[i]? = none) ∨
     (∃ r1 r2, rs1[i]? = some r1 ∧ rs2[i]? = some r2 ∧ CanonRelList r1 r2))
  | _, _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | r1 :: _, r2 :: _, 0, .cons hr _ => Or.inr ⟨r1, r2, rfl, rfl, hr⟩
  | _ :: _, _ :: _, j + 1, .cons _ hrs => hrs.getElem?_rel j

private theorem zipWith_canonRelFields :
    ∀ (cols : List PString) {vs1 vs2 : List Expr},
      CanonRelList vs1 vs2 →
      CanonRelFields (List.zipWith Prod.mk cols vs1) (List.zipWith Prod.mk cols vs2)
  | [], _, _, _ => .nil
  | _ :: _, _, _, .nil => .nil
  | c :: cs, _, _, .cons hx hxs => .cons c hx (zipWith_canonRelFields cs hxs)

private theorem zip_canonRelFields (cols : List PString) {vs1 vs2 : List Expr}
    (hvs : CanonRelList vs1 vs2) :
    CanonRelFields (cols.zip vs1) (cols.zip vs2) :=
  zipWith_canonRelFields cols hvs

private theorem evalTableRowN_canonRel (cols : List PString) {rows1 rows2 : List (List Expr)}
    (hrows : CanonRelRows rows1 rows2) (nv : NumVal) :
    (∃ err, evalTableRowN cols rows1 nv = .error err ∧ evalTableRowN cols rows2 nv = .error err) ∨
    (∃ fs1 fs2, evalTableRowN cols rows1 nv = .ok fs1 ∧ evalTableRowN cols rows2 nv = .ok fs2 ∧
      CanonRelFields fs1 fs2) := by
  unfold evalTableRowN
  rw [hrows.length_eq]
  cases checkExactIndex nv rows2.length with
  | error err => exact Or.inl ⟨err, rfl, rfl⟩
  | ok i =>
    rcases hrows.getElem?_rel i with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, hr⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]; exact Or.inr ⟨_, _, rfl, rfl, zip_canonRelFields cols hr⟩

private theorem evalTableCell_canonRel (cols : List PString) {rows1 rows2 : List (List Expr)}
    (hrows : CanonRelRows rows1 rows2) (nv : NumVal) (k : PString) :
    (∃ err, evalTableCell cols rows1 nv k = .error err ∧ evalTableCell cols rows2 nv k = .error err) ∨
    (∃ c1 c2, evalTableCell cols rows1 nv k = .ok c1 ∧ evalTableCell cols rows2 nv k = .ok c2 ∧
      CanonRel c1 c2) := by
  unfold evalTableCell
  rw [hrows.length_eq]
  cases checkExactIndex nv rows2.length with
  | error err => exact Or.inl ⟨err, rfl, rfl⟩
  | ok i =>
    rcases hrows.getElem?_rel i with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, hr⟩
    · cases findColIdx cols k <;> simp [hn1, hn2]
    · cases findColIdx cols k with
      | none => simp [hs1, hs2]
      | some j =>
        dsimp only
        simp only [hs1, hs2]
        rcases hr.getElem?_rel j with ⟨hcn1, hcn2⟩ | ⟨c1, c2, hcs1, hcs2, hc⟩
        · simp [hcn1, hcn2]
        · simp only [hcs1, hcs2]; exact Or.inr ⟨c1, c2, rfl, rfl, hc⟩

private theorem evalTableCellIndex_canonRel (cols : List PString) {rows1 rows2 : List (List Expr)}
    (hrows : CanonRelRows rows1 rows2) (rnv cnv : NumVal) :
    (∃ err, evalTableCellIndex cols rows1 rnv cnv = .error err ∧
      evalTableCellIndex cols rows2 rnv cnv = .error err) ∨
    (∃ c1 c2, evalTableCellIndex cols rows1 rnv cnv = .ok c1 ∧
      evalTableCellIndex cols rows2 rnv cnv = .ok c2 ∧ CanonRel c1 c2) := by
  unfold evalTableCellIndex
  rw [hrows.length_eq]
  cases checkExactIndex rnv rows2.length with
  | error err => exact Or.inl ⟨err, rfl, rfl⟩
  | ok i =>
    cases checkExactIndex cnv cols.length with
    | error err => exact Or.inl ⟨err, rfl, rfl⟩
    | ok j =>
      rcases hrows.getElem?_rel i with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, hr⟩
      · simp [hn1, hn2]
      · simp only [hs1, hs2]
        rcases hr.getElem?_rel j with ⟨hcn1, hcn2⟩ | ⟨c1, c2, hcs1, hcs2, hc⟩
        · simp [hcn1, hcn2]
        · simp only [hcs1, hcs2]; exact Or.inr ⟨c1, c2, rfl, rfl, hc⟩

private theorem evalTableRow_canonRel (cols : List PString) {vs1 vs2 : List Expr}
    (hvs : CanonRelList vs1 vs2) :
    (∃ err, evalTableRow cols vs1 = .error err ∧ evalTableRow cols vs2 = .error err) ∨
    (∃ fs1 fs2, evalTableRow cols vs1 = .ok fs1 ∧ evalTableRow cols vs2 = .ok fs2 ∧ CanonRelFields fs1 fs2) := by
  unfold evalTableRow
  rw [hvs.length_eq]
  split
  · exact Or.inr ⟨_, _, rfl, rfl, zip_canonRelFields cols hvs⟩
  · exact Or.inl ⟨.domainError, rfl, rfl⟩

private theorem evalTableAddRow_canonRel (cols : List PString)
    {rows1 rows2 : List (List Expr)} {vfs1 vfs2 : List (PString × Expr)}
    (hrows : CanonRelRows rows1 rows2) (hvfs : CanonRelFields vfs1 vfs2) :
    (∃ err, evalTableAddRow cols rows1 vfs1 = .error err ∧ evalTableAddRow cols rows2 vfs2 = .error err) ∨
    (∃ out1 out2, evalTableAddRow cols rows1 vfs1 = .ok out1 ∧ evalTableAddRow cols rows2 vfs2 = .ok out2 ∧
      CanonRelRows out1 out2) := by
  unfold evalTableAddRow
  rw [hvfs.map_fst_eq]
  split
  · exact Or.inr ⟨_, _, rfl, rfl, hrows.append (.cons hvfs.map_snd_rel .nil)⟩
  · exact Or.inl ⟨.domainError, rfl, rfl⟩

private theorem projectRow_canonRel {r1 r2 : List Expr} (hr : CanonRelList r1 r2) :
    ∀ (js : List Nat),
      (projectRow r1 js = none ∧ projectRow r2 js = none) ∨
      (∃ o1 o2, projectRow r1 js = some o1 ∧ projectRow r2 js = some o2 ∧ CanonRelList o1 o2)
  | [] => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | j :: js => by
    unfold projectRow
    rcases hr.getElem?_rel j with ⟨hn1, hn2⟩ | ⟨c1, c2, hs1, hs2, hc⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]
      rcases projectRow_canonRel hr js with ⟨hpn1, hpn2⟩ | ⟨o1, o2, hps1, hps2, ho⟩
      · simp [hpn1, hpn2]
      · simp only [hps1, hps2]; exact Or.inr ⟨_, _, rfl, rfl, .cons hc ho⟩

private theorem projectRows_canonRel (js : List Nat) :
    ∀ {rs1 rs2 : List (List Expr)},
      CanonRelRows rs1 rs2 →
      (projectRows rs1 js = none ∧ projectRows rs2 js = none) ∨
      (∃ o1 o2, projectRows rs1 js = some o1 ∧ projectRows rs2 js = some o2 ∧ CanonRelRows o1 o2)
  | _, _, .nil => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | _, _, .cons hr hrs => by
    unfold projectRows
    rcases projectRow_canonRel hr js with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]
      rcases projectRows_canonRel js hrs with ⟨hrn1, hrn2⟩ | ⟨os1, os2, hrs1, hrs2, hos⟩
      · simp [hrn1, hrn2]
      · simp only [hrs1, hrs2]; exact Or.inr ⟨_, _, rfl, rfl, .cons ho hos⟩

private theorem evalTableStack_canonRel (cols1 cols2 : List PString)
    {rows1a rows1b rows2a rows2b : List (List Expr)}
    (hr1 : CanonRelRows rows1a rows1b) (hr2 : CanonRelRows rows2a rows2b) :
    (∃ err, evalTableStack cols1 rows1a cols2 rows2a = .error err ∧
      evalTableStack cols1 rows1b cols2 rows2b = .error err) ∨
    (∃ out1 out2, evalTableStack cols1 rows1a cols2 rows2a = .ok out1 ∧
      evalTableStack cols1 rows1b cols2 rows2b = .ok out2 ∧ CanonRelRows out1 out2) := by
  unfold evalTableStack
  split
  · exact Or.inl ⟨.domainError, rfl, rfl⟩
  · cases evalTableColIdxs cols2 cols1 with
    | none => exact Or.inl ⟨.columnNotFound, rfl, rfl⟩
    | some perm =>
      rcases projectRows_canonRel perm hr2 with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
      · simp [hn1, hn2]
      · simp only [hs1, hs2]; exact Or.inr ⟨_, _, rfl, rfl, hr1.append ho⟩

private theorem hconcatRows_canonRel :
    ∀ {rs1a rs1b rs2a rs2b : List (List Expr)},
      CanonRelRows rs1a rs1b →
      CanonRelRows rs2a rs2b →
      (hconcatRows rs1a rs2a = none ∧ hconcatRows rs1b rs2b = none) ∨
      (∃ o1 o2, hconcatRows rs1a rs2a = some o1 ∧ hconcatRows rs1b rs2b = some o2 ∧ CanonRelRows o1 o2)
  | _, _, _, _, .nil, .nil => Or.inr ⟨[], [], rfl, rfl, .nil⟩
  | _, _, _, _, .nil, .cons _ _ => Or.inl ⟨rfl, rfl⟩
  | _, _, _, _, .cons _ _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, _, _, .cons hr1 hrs1, .cons hr2 hrs2 => by
    unfold hconcatRows
    rcases hconcatRows_canonRel hrs1 hrs2 with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]; exact Or.inr ⟨_, _, rfl, rfl, .cons (hr1.append hr2) ho⟩

private theorem evalTableHConcat_canonRel (cols1 cols2 : List PString)
    {rows1a rows1b rows2a rows2b : List (List Expr)}
    (hr1 : CanonRelRows rows1a rows1b) (hr2 : CanonRelRows rows2a rows2b) :
    (∃ err, evalTableHConcat cols1 rows1a cols2 rows2a = .error err ∧
      evalTableHConcat cols1 rows1b cols2 rows2b = .error err) ∨
    (∃ out1 out2, evalTableHConcat cols1 rows1a cols2 rows2a = .ok out1 ∧
      evalTableHConcat cols1 rows1b cols2 rows2b = .ok out2 ∧ CanonRelRows out1 out2) := by
  unfold evalTableHConcat
  split
  · exact Or.inl ⟨.domainError, rfl, rfl⟩
  · rcases hconcatRows_canonRel hr1 hr2 with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]; exact Or.inr ⟨_, _, rfl, rfl, ho⟩

private theorem replaceColInRow_canonRel :
    ∀ (j : Nat) {v1 v2 : Expr} {r1 r2 : List Expr},
      CanonRel v1 v2 → CanonRelList r1 r2 →
      (replaceColInRow j v1 r1 = none ∧ replaceColInRow j v2 r2 = none) ∨
      (∃ o1 o2, replaceColInRow j v1 r1 = some o1 ∧ replaceColInRow j v2 r2 = some o2 ∧ CanonRelList o1 o2)
  | 0, _, _, _, _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | 0, _, _, _, _, hv, .cons _ hrs => Or.inr ⟨_, _, rfl, rfl, .cons hv hrs⟩
  | j + 1, _, _, _, _, hv, .cons hc hrs => by
    unfold replaceColInRow
    rcases replaceColInRow_canonRel j hv hrs with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
    · simp [hn1, hn2]
    · simp only [hs1, hs2]; exact Or.inr ⟨_, _, rfl, rfl, .cons hc ho⟩

private theorem replaceColInRows_canonRel (j : Nat) :
    ∀ {rs1 rs2 vrs1 vrs2 : List (List Expr)},
      CanonRelRows rs1 rs2 → CanonRelRows vrs1 vrs2 →
      (replaceColInRows j rs1 vrs1 = none ∧ replaceColInRows j rs2 vrs2 = none) ∨
      (∃ o1 o2, replaceColInRows j rs1 vrs1 = some o1 ∧ replaceColInRows j rs2 vrs2 = some o2 ∧
        CanonRelRows o1 o2) := by
  intro rs1
  induction rs1 with
  | nil =>
    intro rs2 vrs1 vrs2 hrs hvrs
    cases hrs with
    | nil =>
      cases hvrs with
      | nil => exact Or.inr ⟨[], [], rfl, rfl, .nil⟩
      | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
  | cons r1 rs1Rest ih =>
    intro rs2 vrs1 vrs2 hrs hvrs
    cases hrs with
    | cons hr hrsRest =>
      cases hvrs with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons hvr hvrsRest =>
        cases hvr with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons hv hvrTail =>
          cases hvrTail with
          | cons _ _ => exact Or.inl ⟨rfl, rfl⟩
          | nil =>
            unfold replaceColInRows
            rcases replaceColInRow_canonRel j hv hr with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
            · simp [hn1, hn2]
            · simp only [hs1, hs2]
              rcases ih hrsRest hvrsRest with ⟨hrn1, hrn2⟩ | ⟨os1, os2, hrs1, hrs2, hos⟩
              · simp [hrn1, hrn2]
              · simp only [hrs1, hrs2]; exact Or.inr ⟨_, _, rfl, rfl, .cons ho hos⟩

private theorem evalTableReplaceCol_canonRel (cols : List PString) (hintTys : List Ty)
    {rows1 rows2 : List (List Expr)} (k : PString) (vCols : List PString) (vHints : List Ty)
    {vRows1 vRows2 : List (List Expr)}
    (hr : CanonRelRows rows1 rows2) (hvr : CanonRelRows vRows1 vRows2) :
    (∃ err, evalTableReplaceCol cols hintTys rows1 k vCols vHints vRows1 = .error err ∧
      evalTableReplaceCol cols hintTys rows2 k vCols vHints vRows2 = .error err) ∨
    (∃ outHints out1 out2,
      evalTableReplaceCol cols hintTys rows1 k vCols vHints vRows1 = .ok (outHints, out1) ∧
      evalTableReplaceCol cols hintTys rows2 k vCols vHints vRows2 = .ok (outHints, out2) ∧
      CanonRelRows out1 out2) := by
  unfold evalTableReplaceCol
  cases findColIdx cols k with
  | none => exact Or.inl ⟨.columnNotFound, rfl, rfl⟩
  | some j =>
    dsimp only
    split
    · exact Or.inl ⟨.domainError, rfl, rfl⟩
    · rcases replaceColInRows_canonRel j hr hvr with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
      · simp [hn1, hn2]
      · simp only [hs1, hs2]; exact Or.inr ⟨_, _, _, rfl, rfl, ho⟩

private theorem dropIdxList_canonRel :
    ∀ (j : Nat) {r1 r2 : List Expr},
      CanonRelList r1 r2 → CanonRelList (dropIdxList j r1) (dropIdxList j r2)
  | 0, _, _, .nil => .nil
  | _ + 1, _, _, .nil => .nil
  | 0, _, _, .cons _ hrs => hrs
  | j + 1, _, _, .cons hx hrs => .cons hx (dropIdxList_canonRel j hrs)

private theorem map_dropIdxList_canonRelRows (j : Nat) :
    ∀ {rs1 rs2 : List (List Expr)},
      CanonRelRows rs1 rs2 → CanonRelRows (rs1.map (dropIdxList j)) (rs2.map (dropIdxList j))
  | _, _, .nil => .nil
  | _, _, .cons hr hrs => .cons (dropIdxList_canonRel j hr) (map_dropIdxList_canonRelRows j hrs)

private theorem evalTableDrop_canonRel (cols : List PString) (hintTys : List Ty)
    {rows1 rows2 : List (List Expr)} (k : PString) (hr : CanonRelRows rows1 rows2) :
    (∃ err, evalTableDrop cols hintTys rows1 k = .error err ∧ evalTableDrop cols hintTys rows2 k = .error err) ∨
    (∃ outCols outHints out1 out2,
      evalTableDrop cols hintTys rows1 k = .ok (outCols, outHints, out1) ∧
      evalTableDrop cols hintTys rows2 k = .ok (outCols, outHints, out2) ∧
      CanonRelRows out1 out2) := by
  unfold evalTableDrop
  cases findColIdx cols k with
  | none => exact Or.inl ⟨.columnNotFound, rfl, rfl⟩
  | some j => exact Or.inr ⟨_, _, _, _, rfl, rfl, map_dropIdxList_canonRelRows j hr⟩

private theorem extractStrList_canonRel :
    ∀ {vs1 vs2 : List Expr}, CanonRelList vs1 vs2 → extractStrList vs1 = extractStrList vs2
  | _, _, .nil => rfl
  | x1 :: rest1, x2 :: rest2, .cons hx hxs => by
    by_cases hstr : ∃ s, x1 = .lit (.str s)
    · rcases hstr with ⟨s, rfl⟩
      cases hx with
      | c_lit _ =>
        unfold extractStrList
        rw [extractStrList_canonRel hxs]
    · have hn1 : ∀ s, x1 ≠ .lit (.str s) := fun s h => hstr ⟨s, h⟩
      have hn2 : ∀ s, x2 ≠ .lit (.str s) := by
        intro s heq; subst heq
        cases hx with | c_lit _ => exact hn1 s rfl
      have eq1 : extractStrList (x1 :: rest1) = none := by
        cases x1 with
        | lit l => cases l with | str s => exact False.elim (hn1 s rfl) | _ => rfl
        | _ => rfl
      have eq2 : extractStrList (x2 :: rest2) = none := by
        cases x2 with
        | lit l => cases l with | str s => exact False.elim (hn2 s rfl) | _ => rfl
        | _ => rfl
      rw [eq1, eq2]

private theorem evalTableSelect_canonRel (cols : List PString) (hintTys : List Ty)
    {rows1 rows2 : List (List Expr)} {vs1 vs2 : List Expr}
    (hr : CanonRelRows rows1 rows2) (hvs : CanonRelList vs1 vs2) :
    (∃ err, evalTableSelect cols hintTys rows1 vs1 = .error err ∧
      evalTableSelect cols hintTys rows2 vs2 = .error err) ∨
    (∃ outCols outHints out1 out2,
      evalTableSelect cols hintTys rows1 vs1 = .ok (outCols, outHints, out1) ∧
      evalTableSelect cols hintTys rows2 vs2 = .ok (outCols, outHints, out2) ∧
      CanonRelRows out1 out2) := by
  unfold evalTableSelect
  rw [extractStrList_canonRel hvs]
  cases extractStrList vs2 with
  | none => exact Or.inl ⟨.domainError, rfl, rfl⟩
  | some cs =>
    dsimp only
    split
    · exact Or.inl ⟨.domainError, rfl, rfl⟩
    · cases evalTableColIdxs cols cs with
      | none => exact Or.inl ⟨.columnNotFound, rfl, rfl⟩
      | some idxs =>
        rcases projectRows_canonRel idxs hr with ⟨hn1, hn2⟩ | ⟨o1, o2, hs1, hs2, ho⟩
        · simp [hn1, hn2]
        · simp only [hs1, hs2]; exact Or.inr ⟨_, _, _, _, rfl, rfl, ho⟩

def ActiveRaise (Δ : Adts) (D : Defs) (e : Expr) : Prop :=
  isVal e = false ∧
  ∀ (σ : Store) (a0 : Nat), ∃ σ1 a1 err optV,
    stepFn Δ D σ a0 e = some (σ1, a1, .err err optV)

theorem activeRaise_raise_nothing (Δ : Adts) (D : Defs) :
    ActiveRaise Δ D (.raise (.lit .nothing)) :=
  ⟨rfl, fun σ a0 => ⟨σ, a0, .userRaise, some (.lit .nothing), rfl⟩⟩

theorem not_pureRed_val_of_activeRaise {Δ : Adts} {D : Defs} {a0 aN : Nat} {e v : Expr}
    (hRaise : ActiveRaise Δ D e) (hRed : PureRed Δ D a0 e aN v) (hv : isVal v = true) :
    False := by
  cases hRed with
  | refl =>
    have hnv := hRaise.1
    rw [hv] at hnv
    cases hnv
  | head _ hstep _ =>
    obtain ⟨σ1, a1, err, optV, herr⟩ := hRaise.2 [] a0
    rw [hstep []] at herr
    cases herr

private def StepDichotomyOut (Δ : Adts) (canonDefs origDefs : Defs)
    (a0 a1 : Nat) (e1' e2 : Expr) : Prop :=
  (∃ e2', CanonRel e1' e2' ∧ ∀ σ : Store, stepFn Δ origDefs σ a0 e2 = some (σ, a1, .step e2')) ∨
  ActiveRaise Δ canonDefs e1'

private theorem lift_step_dichotomy {Δ : Adts} {canonDefs origDefs : Defs}
    {a0 a1 : Nat} {x1 x2 e1' e2 : Expr}
    (wrap1 wrap2 : Expr → Expr)
    (hWrapRel : ∀ {u1 u2}, CanonRel u1 u2 → CanonRel (wrap1 u1) (wrap2 u2))
    (hWrapNotVal : ∀ {u1}, isVal u1 = false → isVal (wrap1 u1) = false)
    (hWrapErr1 : ∀ {u1 σ a σ' a' err optV},
      isVal u1 = false →
      stepFn Δ canonDefs σ a u1 = some (σ', a', .err err optV) →
      stepFn Δ canonDefs σ a (wrap1 u1) = some (σ', a', .err err optV))
    (hWrapStep2 : ∀ {u2' σ},
      stepFn Δ origDefs σ a0 x2 = some (σ, a1, .step u2') →
      stepFn Δ origDefs σ a0 e2 = some (σ, a1, .step (wrap2 u2')))
    (hstep1 : (match stepFn Δ canonDefs [] a0 x1 with
      | some (σ', alloc', StepOutcome.step x1') => some (σ', alloc', StepOutcome.step (wrap1 x1'))
      | some (σ', alloc', StepOutcome.err err optV) => some (σ', alloc', StepOutcome.err err optV)
      | none => none) = some ([], a1, StepOutcome.step e1'))
    (ih : ∀ {u1'}, stepFn Δ canonDefs [] a0 x1 = some ([], a1, .step u1') →
      StepDichotomyOut Δ canonDefs origDefs a0 a1 u1' x2) :
    StepDichotomyOut Δ canonDefs origDefs a0 a1 e1' e2 := by
  cases hs : stepFn Δ canonDefs [] a0 x1 with
  | none => rw [hs] at hstep1; cases hstep1
  | some res =>
    rcases res with ⟨σ', a', out⟩
    cases out with
    | err err optV => rw [hs] at hstep1; cases hstep1
    | step x1' =>
      rw [hs] at hstep1
      dsimp only at hstep1
      have hInj := Option.some.inj hstep1
      have hσEq : σ' = [] := congrArg (fun p => p.1) hInj
      have haEq : a' = a1 := congrArg (fun p => p.2.1) hInj
      have houtEq : StepOutcome.step (wrap1 x1') = StepOutcome.step e1' := congrArg (fun p => p.2.2) hInj
      have heEq : wrap1 x1' = e1' := StepOutcome.step.inj houtEq
      subst hσEq; subst haEq; subst heEq
      rcases ih hs with ⟨x2', hRel', hstep2⟩ | ⟨hnv', herr'⟩
      · exact Or.inl ⟨wrap2 x2', hWrapRel hRel', fun σ => hWrapStep2 (hstep2 σ)⟩
      · refine Or.inr ⟨hWrapNotVal hnv', fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herr' σ a
        exact ⟨σ1, a2, err, optV, hWrapErr1 hnv' he⟩

private theorem activeRaise_stepArgList {Δ : Adts} {D : Defs}
    {vs1 : List Expr} {x1' : Expr} (rest1 : List Expr)
    (hvs : isValList vs1 = true) (hx : ActiveRaise Δ D x1') :
    isValList (vs1 ++ x1' :: rest1) = false ∧
    ∀ (σ : Store) (a : Nat), ∃ σ1 a2 err optV,
      stepArgList Δ D σ a (vs1 ++ x1' :: rest1) = .errored σ1 a2 err optV := by
  induction vs1 with
  | nil =>
    refine ⟨by simp [isValList, hx.1], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := hx.2 σ a
    exact ⟨σ1, a2, err, optV, by simp [stepArgList, hx.1, he]⟩
  | cons v vs ih =>
    simp only [isValList, Bool.and_eq_true] at hvs
    obtain ⟨hnv, herr⟩ := ih hvs.2
    refine ⟨by simp [isValList, hvs.1, hnv], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := herr σ a
    exact ⟨σ1, a2, err, optV, by simp [stepArgList, hvs.1, he]⟩

private theorem activeRaise_stepFieldList {Δ : Adts} {D : Defs}
    {vfs1 : List (PString × Expr)} (k : PString) {x1' : Expr} (rest1 : List (PString × Expr))
    (hvfs : isValFields vfs1 = true) (hx : ActiveRaise Δ D x1') :
    isValFields (vfs1 ++ (k, x1') :: rest1) = false ∧
    ∀ (σ : Store) (a : Nat), ∃ σ1 a2 err optV,
      stepFieldList Δ D σ a (vfs1 ++ (k, x1') :: rest1) = .errored σ1 a2 err optV := by
  induction vfs1 with
  | nil =>
    refine ⟨by simp [isValFields, hx.1], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := hx.2 σ a
    exact ⟨σ1, a2, err, optV, by simp [stepFieldList, hx.1, he]⟩
  | cons p vfs ih =>
    rcases p with ⟨fk, fv⟩
    simp only [isValFields, Bool.and_eq_true] at hvfs
    obtain ⟨hnv, herr⟩ := ih hvfs.2
    refine ⟨by simp [isValFields, hvfs.1, hnv], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := herr σ a
    exact ⟨σ1, a2, err, optV, by simp [stepFieldList, hvfs.1, he]⟩

private theorem stepArgList_allVals_of_isValList (Δ : Adts) (D : Defs) (σ : Store) (a : Nat) :
    ∀ {es : List Expr}, isValList es = true → stepArgList Δ D σ a es = .allVals
  | [], _ => rfl
  | e :: es, h => by
    simp only [isValList, Bool.and_eq_true] at h
    simp [stepArgList, h.1, stepArgList_allVals_of_isValList Δ D σ a h.2]

private theorem step_getField_nonMeth (Δ : Adts) (D : Defs) (σ : Store) (a0 id : Nat)
    (vfs : List (PString × Expr)) (k : PString) (fv : Expr)
    (hvf : isValFields vfs = true) (hlk : lookupFieldExpr vfs k = some fv)
    (hn : ∀ st b, fv ≠ .methVal st b) :
    stepFn Δ D σ a0 (.getField (.record (some id) vfs) k) = some (σ, a0, .step fv) := by
  simp only [stepFn, isVal, hvf, ↓reduceIte, hlk]

private theorem step_getFieldDirect_nonMeth (Δ : Adts) (D : Defs) (σ : Store) (a0 id : Nat)
    (vfs : List (PString × Expr)) (k : PString) (fv : Expr)
    (hvf : isValFields vfs = true) (hlk : lookupFieldExpr vfs k = some fv)
    (hn : ∀ st b, fv ≠ .methVal st b) :
    stepFn Δ D σ a0 (.getFieldDirect (.record (some id) vfs) k) = some (σ, a0, .step fv) := by
  simp only [stepFn, isVal, hvf, ↓reduceIte, hlk]

private theorem activeRaise_stepRowList {Δ : Adts} {D : Defs}
    {vrows1 : List (List Expr)} {vs1 : List Expr} {x1' : Expr}
    (restCells1 : List Expr) (restRows1 : List (List Expr))
    (hvrows : isValRows vrows1 = true) (hvs : isValList vs1 = true) (hx : ActiveRaise Δ D x1') :
    isValRows (vrows1 ++ (vs1 ++ x1' :: restCells1) :: restRows1) = false ∧
    ∀ (σ : Store) (a : Nat), ∃ σ1 a2 err optV,
      stepRowList Δ D σ a (vrows1 ++ (vs1 ++ x1' :: restCells1) :: restRows1) = .errored σ1 a2 err optV := by
  obtain ⟨hnvCell, herrCell⟩ := activeRaise_stepArgList restCells1 hvs hx
  induction vrows1 with
  | nil =>
    refine ⟨by simp [isValRows, hnvCell], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := herrCell σ a
    exact ⟨σ1, a2, err, optV, by simp [stepRowList, he]⟩
  | cons r rs ih =>
    simp only [isValRows, Bool.and_eq_true] at hvrows
    obtain ⟨hnvRows, herrRows⟩ := ih hvrows.2
    refine ⟨by simp [isValRows, hvrows.1, hnvRows], fun σ a => ?_⟩
    obtain ⟨σ1, a2, err, optV, he⟩ := herrRows σ a
    exact ⟨σ1, a2, err, optV, by
      simp [stepRowList, stepArgList_allVals_of_isValList Δ D σ a hvrows.1, he]⟩

private def ArgListDichotomySpec (Δ : Adts) (canonDefs origDefs : Defs) (a0 : Nat)
    (es1 es2 : List Expr) : ArgStepResult → Prop
  | .allVals =>
    isValList es1 = true ∧ ∀ σ : Store, stepArgList Δ origDefs σ a0 es2 = .allVals
  | .stepped _ a1 vs1 x1' rest1 =>
    (∃ vs2 x2' rest2,
      CanonRelList vs1 vs2 ∧ CanonRel x1' x2' ∧ CanonRelList rest1 rest2 ∧
      ∀ σ : Store, stepArgList Δ origDefs σ a0 es2 = .stepped σ a1 vs2 x2' rest2) ∨
    (isValList vs1 = true ∧ ActiveRaise Δ canonDefs x1')
  | _ => True

private def FieldListDichotomySpec (Δ : Adts) (canonDefs origDefs : Defs) (a0 : Nat)
    (fs1 fs2 : List (PString × Expr)) : FieldStepResult → Prop
  | .allVals =>
    isValFields fs1 = true ∧ ∀ σ : Store, stepFieldList Δ origDefs σ a0 fs2 = .allVals
  | .stepped _ a1 vfs1 k x1' rest1 =>
    (∃ vfs2 x2' rest2,
      CanonRelFields vfs1 vfs2 ∧ CanonRel x1' x2' ∧ CanonRelFields rest1 rest2 ∧
      ∀ σ : Store, stepFieldList Δ origDefs σ a0 fs2 = .stepped σ a1 vfs2 k x2' rest2) ∨
    (isValFields vfs1 = true ∧ ActiveRaise Δ canonDefs x1')
  | _ => True

private def RowListDichotomySpec (Δ : Adts) (canonDefs origDefs : Defs) (a0 : Nat)
    (rs1 rs2 : List (List Expr)) : RowStepResult → Prop
  | .allVals =>
    isValRows rs1 = true ∧ ∀ σ : Store, stepRowList Δ origDefs σ a0 rs2 = .allVals
  | .stepped _ a1 vrows1 vs1 x1' restCells1 restRows1 =>
    (∃ vrows2 vs2 x2' restCells2 restRows2,
      CanonRelRows vrows1 vrows2 ∧ CanonRelList vs1 vs2 ∧ CanonRel x1' x2' ∧
      CanonRelList restCells1 restCells2 ∧ CanonRelRows restRows1 restRows2 ∧
      ∀ σ : Store, stepRowList Δ origDefs σ a0 rs2 =
        .stepped σ a1 vrows2 vs2 x2' restCells2 restRows2) ∨
    (isValRows vrows1 = true ∧ isValList vs1 = true ∧ ActiveRaise Δ canonDefs x1')
  | _ => True

private def ExprDichotomyAt (Δ : Adts) (canonDefs origDefs : Defs) (defPure : Nat → Bool)
    (a0 : Nat) (e1 : Expr) : Prop :=
  ∀ (e2 : Expr) (a1 : Nat) (e1' : Expr),
    rtStoreFree defPure e1 = true →
    CanonRel e1 e2 →
    stepFn Δ canonDefs [] a0 e1 = some ([], a1, .step e1') →
    StepDichotomyOut Δ canonDefs origDefs a0 a1 e1' e2

private def ArgListDichotomyAt (Δ : Adts) (canonDefs origDefs : Defs) (defPure : Nat → Bool)
    (a0 : Nat) (es1 : List Expr) : Prop :=
  ∀ (es2 : List Expr),
    exprListStoreFreeParam true defPure es1 = true →
    CanonRelList es1 es2 →
    ArgListDichotomySpec Δ canonDefs origDefs a0 es1 es2 (stepArgList Δ canonDefs [] a0 es1)

private def FieldListDichotomyAt (Δ : Adts) (canonDefs origDefs : Defs) (defPure : Nat → Bool)
    (a0 : Nat) (fs1 : List (PString × Expr)) : Prop :=
  ∀ (fs2 : List (PString × Expr)),
    exprFieldsStoreFreeParam true defPure fs1 = true →
    CanonRelFields fs1 fs2 →
    FieldListDichotomySpec Δ canonDefs origDefs a0 fs1 fs2 (stepFieldList Δ canonDefs [] a0 fs1)

private def RowListDichotomyAt (Δ : Adts) (canonDefs origDefs : Defs) (defPure : Nat → Bool)
    (a0 : Nat) (rs1 : List (List Expr)) : Prop :=
  ∀ (rs2 : List (List Expr)),
    exprRowsStoreFreeParam true defPure rs1 = true →
    CanonRelRows rs1 rs2 →
    RowListDichotomySpec Δ canonDefs origDefs a0 rs1 rs2 (stepRowList Δ canonDefs [] a0 rs1)

private theorem dichotomy_gvar
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (a0 : Nat) (i : Nat) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.gvar i) := by
  intro e2 a1 e1' _hsf hRel hs
  cases hRel with
  | c_gvar _ =>
    unfold stepFn at hs
    cases hd1 : canonDefs[i]? with
    | none => simp [hd1] at hs
    | some d1 =>
      simp [hd1] at hs
      rcases hs with ⟨rfl, rfl⟩
      obtain ⟨d2, hd2, _, hbody⟩ := hDefsRel.getElem?_some hd1
      exact Or.inl ⟨d2.body, hbody, fun σ => by simp [stepFn, hd2]⟩

private theorem dichotomy_letrec
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (sig : List RecSig) (bs1 : List Expr) (b1 : Expr) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.letrec sig bs1 b1) := by
  intro e2 a1 e1' _hsf hRel hs
  cases hRel with
  | c_letrec _ hbs hb =>
    unfold stepFn at hs
    simp at hs
    rcases hs with ⟨rfl, rfl⟩
    exact Or.inl ⟨_, hb.substList Δ (mkRecLams_canonRel sig hbs), fun _ => rfl⟩

private theorem dichotomy_fold
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (muTy : Ty) (x1 : Expr)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.fold muTy x1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_fold _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · simp [hv1] at hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (Expr.fold muTy) (Expr.fold muTy)
        (CanonRel.c_fold muTy) (fun h => h)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_unfold
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.unfold x1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_unfold hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | @c_fold muTy v1 v2 hvRel =>
        have hvInner1 : isVal v1 = true := hv1
        have hvInner2 : isVal v2 = true := hv2
        simp [hvInner1] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨v2, hvRel, fun _ => by simp [stepFn, isVal, hvInner2]⟩
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.unfold Expr.unfold
        CanonRel.c_unfold (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_tyApp
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (argTy : Ty)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tyApp x1 argTy) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tyApp _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_tyLam hb =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, hb.substTyExpr0 argTy, fun _ => rfl⟩
      | c_recLam sig idx pArgs hbs =>
        cases hsig : sig[idx]? with
        | none => simp [hsig] at hs
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at hs
          by_cases hlt : pArgs.length < pbs.length
          · simp [hlt] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, .c_recLam sig idx _ hbs, fun _ => by simp [stepFn, isVal, hsig, hlt]⟩
          · simp [hlt] at hs
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tyApp u argTy) (fun u => .tyApp u argTy)
        (CanonRel.c_tyApp argTy) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_keyApp
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (k : ColKey)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.keyApp x1 k) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_keyApp _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_keyLam av hb =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, hb.substKeyExpr0 k, fun _ => rfl⟩
      | c_recLam sig idx pArgs hbs =>
        cases hsig : sig[idx]? with
        | none => simp [hsig] at hs
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at hs
          by_cases hlt : pArgs.length < pbs.length
          · simp [hlt] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, .c_recLam sig idx _ hbs, fun _ => by simp [stepFn, isVal, hsig, hlt]⟩
          · simp [hlt] at hs
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .keyApp u k) (fun u => .keyApp u k)
        (CanonRel.c_keyApp k) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_rowApp
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (sch : Schema)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowApp x1 sch) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_rowApp _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_rowLam av hb =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, hb.substRowExpr0 sch, fun _ => rfl⟩
      | c_recLam sig idx pArgs hbs =>
        cases hsig : sig[idx]? with
        | none => simp [hsig] at hs
        | some entry =>
          rcases entry with ⟨pbs, ps, rt⟩
          simp only [hsig] at hs
          by_cases hlt : pArgs.length < pbs.length
          · simp [hlt] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, .c_recLam sig idx _ hbs, fun _ => by simp [stepFn, isVal, hsig, hlt]⟩
          · simp [hlt] at hs
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .rowApp u sch) (fun u => .rowApp u sch)
        (CanonRel.c_rowApp sch) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_tuple
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (optId : Option Nat) (es1 : List Expr)
    (ih_es1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 es1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tuple optId es1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tuple _ hes =>
    have ihArgs := ih_es1 _ hsf hes
    unfold stepFn at hs
    cases harg : stepArgList Δ canonDefs [] a0 es1 with
    | allVals =>
      rw [harg] at hs ihArgs
      cases optId with
      | some _ => cases hs
      | none =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, .c_tuple (some a0) hes, fun σ => by simp [stepFn, ihArgs.2 σ]⟩
    | stepped σ' a' vs1 x1' rest1 =>
      rw [harg] at hs ihArgs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_tuple optId (hvs.append (.cons hx' hrest)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨hnvL, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
        refine Or.inr ⟨by cases optId <;> simp [isVal, hnvL], fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_tupleGet
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (idx : Nat)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tupleGet x1 idx) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tupleGet _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_tuple opt hes =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvl1 : isValList _ = true := hv1
          have hvl2 : isValList _ = true := hes.isValList_eq.symm.trans hvl1
          simp only [hvl1, ↓reduceIte] at hs
          rcases hes.getElem?_rel idx with ⟨hn1, _⟩ | ⟨v1, v2, hs1, hs2, hv⟩
          · simp [hn1] at hs
          · simp [hs1] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨v2, hv, fun _ => by simp [stepFn, isVal, hvl2, hs2]⟩
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tupleGet u idx) (fun u => .tupleGet u idx)
        (CanonRel.c_tupleGet idx) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_record
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (optId : Option Nat) (fs1 : List (PString × Expr))
    (ih_fs1 : FieldListDichotomyAt Δ canonDefs origDefs defPure a0 fs1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.record optId fs1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_record _ hfs =>
    have ihFs := ih_fs1 _ hsf hfs
    unfold stepFn at hs
    cases harg : stepFieldList Δ canonDefs [] a0 fs1 with
    | allVals =>
      rw [harg] at hs ihFs
      cases optId with
      | some _ => cases hs
      | none =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, .c_record (some a0) hfs, fun σ => by simp [stepFn, ihFs.2 σ]⟩
    | stepped σ' a' vfs1 k x1' rest1 =>
      rw [harg] at hs ihFs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihFs with ⟨vfs2, x2', rest2, hvfs, hx', hrest, hstep2⟩ | ⟨hvfsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_record optId (hvfs.append (.cons k hx' hrest)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨hnvF, herrF⟩ := activeRaise_stepFieldList k rest1 hvfsVal hRaise
        refine Or.inr ⟨by cases optId <;> simp [isVal, hnvF], fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrF σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_recExtend
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (base1 : Expr) (upd1 : List (PString × Expr))
    (ih_base1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 base1)
    (ih_upd1 : FieldListDichotomyAt Δ canonDefs origDefs defPure a0 upd1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.recExtend base1 upd1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_recExtend hb hu =>
    unfold stepFn at hs
    by_cases hv1 : isVal base1 = true
    · have hv2 : isVal _ = true := hb.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      have ihFs := ih_upd1 _ hsf.2 hu
      cases harg : stepFieldList Δ canonDefs [] a0 upd1 with
      | allVals =>
        rw [harg] at hs ihFs
        cases hb with
        | c_record opt hvfs =>
          cases opt with
          | none => cases hs
          | some id =>
            have hvf1 : isValFields _ = true := hv1
            have hvf2 : isValFields _ = true := hv2
            simp [hvf1] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, .c_record (some a0) (mergeRecExtend_canonRel hvfs hu),
              fun σ => by simp [stepFn, isVal, hvf2, ihFs.2 σ]⟩
        | _ => cases hs
      | stepped σ' a' uvs1 k x1' rest1 =>
        rw [harg] at hs ihFs
        simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
        rcases ihFs with ⟨uvs2, x2', rest2, huvs, hx', hrest, hstep2⟩ | ⟨huvsVal, hRaise⟩
        · exact Or.inl ⟨_, .c_recExtend hb (huvs.append (.cons k hx' hrest)),
            fun σ => by simp [stepFn, hv2, hstep2 σ]⟩
        · obtain ⟨_, herrF⟩ := activeRaise_stepFieldList k rest1 huvsVal hRaise
          refine Or.inr ⟨rfl, fun σ a => ?_⟩
          obtain ⟨σ1, a2, err, optV, he⟩ := herrF σ a
          exact ⟨σ1, a2, err, optV, by simp [stepFn, hv1, he]⟩
      | errored _ _ _ _ => rw [harg] at hs; cases hs
      | stuck => rw [harg] at hs; cases hs
    · have hnv1 : isVal base1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hb.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .recExtend u upd1) (fun u => .recExtend u _)
        (fun hb' => .c_recExtend hb' hu) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_base1 _ a1 _ hsf.1 hb hs')

private theorem dichotomy_instFields
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (insts : List FieldPolyInst)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.instFields x1 insts) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_instFields _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_record opt hvfs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvf1 : isValFields _ = true := hv1
          have hvf2 : isValFields _ = true := hv2
          simp [hvf1] at hs; rcases hs with ⟨rfl, rfl⟩
          exact Or.inl ⟨_, .c_record (some id) (applyInstFields_canonRel Δ insts hvfs),
            fun _ => by simp [stepFn, isVal, hvf2]⟩
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .instFields u insts) (fun u => .instFields u insts)
        (CanonRel.c_instFields insts) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_getField
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (k : PString)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.getField x1 k) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_getField _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_record opt hvfs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvf1 : isValFields _ = true := hv1
          have hvf2 : isValFields _ = true := hv2
          simp only [hvf1, ↓reduceIte] at hs
          rcases lookupFieldExpr_canonRel k hvfs with ⟨hn1, _⟩ | ⟨fv1, fv2, hs1, hs2, hfv⟩
          · simp [hn1] at hs
          · rw [hs1] at hs
            by_cases hm : ∃ st b1, fv1 = .methVal st b1
            · rcases hm with ⟨st, b1, rfl⟩
              cases hfv with
              | c_methVal _ hb =>
                simp at hs; rcases hs with ⟨rfl, rfl⟩
                exact Or.inl ⟨_, bindMethodSelf_canonRel Δ st (.c_record (some id) hvfs) hb,
                  fun _ => by simp [stepFn, isVal, hvf2, hs2]⟩
            · have hn1 : ∀ st b, fv1 ≠ .methVal st b := fun st b heq => hm ⟨st, b, heq⟩
              have hn2 : ∀ st b, fv2 ≠ .methVal st b := canonRel_not_methVal hfv hn1
              have hEq1 : a0 = a1 ∧ fv1 = e1' := by
                cases fv1 <;> first | (exfalso; exact hn1 _ _ rfl) | (simp at hs; exact hs)
              rcases hEq1 with ⟨rfl, rfl⟩
              exact Or.inl ⟨fv2, hfv, fun σ => step_getField_nonMeth Δ origDefs σ a0 id _ k fv2 hvf2 hs2 hn2⟩
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .getField u k) (fun u => .getField u k)
        (CanonRel.c_getField k) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_getFieldDirect
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (k : PString)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.getFieldDirect x1 k) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_getFieldDirect _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_record opt hvfs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvf1 : isValFields _ = true := hv1
          have hvf2 : isValFields _ = true := hv2
          simp only [hvf1, ↓reduceIte] at hs
          rcases lookupFieldExpr_canonRel k hvfs with ⟨hn1, _⟩ | ⟨fv1, fv2, hs1, hs2, hfv⟩
          · simp [hn1] at hs
          · rw [hs1] at hs
            by_cases hm : ∃ st b1, fv1 = .methVal st b1
            · rcases hm with ⟨st, b1, rfl⟩; simp at hs
            · have hn1 : ∀ st b, fv1 ≠ .methVal st b := fun st b heq => hm ⟨st, b, heq⟩
              have hn2 : ∀ st b, fv2 ≠ .methVal st b := canonRel_not_methVal hfv hn1
              have hEq1 : a0 = a1 ∧ fv1 = e1' := by
                cases fv1 <;> first | (exfalso; exact hn1 _ _ rfl) | (simp at hs; exact hs)
              rcases hEq1 with ⟨rfl, rfl⟩
              exact Or.inl ⟨fv2, hfv, fun σ => step_getFieldDirect_nonMeth Δ origDefs σ a0 id _ k fv2 hvf2 hs2 hn2⟩
      | _ => cases hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .getFieldDirect u k) (fun u => .getFieldDirect u k)
        (CanonRel.c_getFieldDirect k) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_rowLit
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (optId : Option Nat) (fs1 : List (PString × Expr))
    (ih_fs1 : FieldListDichotomyAt Δ canonDefs origDefs defPure a0 fs1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowLit optId fs1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_rowLit _ hfs =>
    have ihFs := ih_fs1 _ hsf hfs
    unfold stepFn at hs
    cases harg : stepFieldList Δ canonDefs [] a0 fs1 with
    | allVals =>
      rw [harg] at hs ihFs
      cases optId with
      | some _ => cases hs
      | none =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, .c_rowLit (some a0) hfs, fun σ => by simp [stepFn, ihFs.2 σ]⟩
    | stepped σ' a' vfs1 k x1' rest1 =>
      rw [harg] at hs ihFs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihFs with ⟨vfs2, x2', rest2, hvfs, hx', hrest, hstep2⟩ | ⟨hvfsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_rowLit optId (hvfs.append (.cons k hx' hrest)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨hnvF, herrF⟩ := activeRaise_stepFieldList k rest1 hvfsVal hRaise
        refine Or.inr ⟨by cases optId <;> simp [isVal, hnvF], fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrF σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_rowLit1
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (col1 : Expr) (val1 : Expr)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1)
    (ih_val1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 val1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowLit1 col1 val1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_rowLit1 ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal col1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal val1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_lit l =>
          cases l with
          | str s =>
            simp at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, .c_rowLit (some a0) (.cons s hb .nil),
              fun _ => by simp [stepFn, isVal, hvb2]⟩
          | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal val1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .rowLit1 col1 u) (fun u => .rowLit1 _ u)
          (CanonRel.c_rowLit1 ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_val1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal col1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .rowLit1 u val1) (fun u => .rowLit1 u _)
        (fun ha' => .c_rowLit1 ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_col1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_rowGet
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (row1 : Expr) (col1 : Expr)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowGet row1 col1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_rowGet ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal row1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal col1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_rowLit opt hvfs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit l =>
              cases l with
              | str k =>
                have hvf1 : isValFields _ = true := hva1
                have hvf2 : isValFields _ = true := hva2
                simp only [hvf1, ↓reduceIte] at hs
                rcases lookupFieldExpr_canonRel k hvfs with ⟨hn1, _⟩ | ⟨fv1, fv2, hs1, hs2, hfv⟩
                · simp [hn1] at hs
                · simp [hs1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨fv2, hfv, fun _ => by simp [stepFn, isVal, hvf2, hs2]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal col1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .rowGet row1 u) (fun u => .rowGet _ u)
          (CanonRel.c_rowGet ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_col1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal row1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .rowGet u col1) (fun u => .rowGet u _)
        (fun ha' => .c_rowGet ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_row1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_rowHas
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (row1 : Expr) (col1 : Expr)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowHas row1 col1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_rowHas ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal row1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal col1 = true
      · simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | @c_rowLit opt vfs1 vfs2 hvfs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit l =>
              cases l with
              | str k =>
                have hvf1 : isValFields vfs1 = true := hva1
                have hvf2 : isValFields vfs2 = true := hva2
                simp [hvf1] at hs; rcases hs with ⟨rfl, rfl⟩
                have hIsSome' : (lookupFieldExpr vfs1 k).isSome = (lookupFieldExpr vfs2 k).isSome := by
                  rcases lookupFieldExpr_canonRel k hvfs with ⟨hn1, hn2⟩ | ⟨_, _, hs1, hs2, _⟩
                  · simp [hn1, hn2]
                  · simp [hs1, hs2]
                rw [hIsSome']
                exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, isVal, hvf2]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal col1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .rowHas row1 u) (fun u => .rowHas _ u)
          (CanonRel.c_rowHas ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_col1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal row1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .rowHas u col1) (fun u => .rowHas u _)
        (fun ha' => .c_rowHas ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_row1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_rowColCount
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (row1 : Expr)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowColCount row1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_rowColCount hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal row1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_rowLit opt hvfs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvf1 : isValFields _ = true := hv1
          have hvf2 : isValFields _ = true := hv2
          simp [hvf1] at hs; rcases hs with ⟨rfl, rfl⟩
          rw [hvfs.length_eq]
          exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, isVal, hvf2]⟩
      | _ => cases hs
    · have hnv1 : isVal row1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.rowColCount Expr.rowColCount
        CanonRel.c_rowColCount (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_row1 _ a1 _ hsf hx hs')

private theorem dichotomy_rowColNameN
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (row1 : Expr) (idx1 : Expr)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1)
    (ih_idx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 idx1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.rowColNameN row1 idx1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_rowColNameN ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal row1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal idx1 = true
      · simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | @c_rowLit opt vfs1 vfs2 hvfs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit l =>
              cases l with
              | num nv =>
                have hvf1 : isValFields vfs1 = true := hva1
                have hvf2 : isValFields vfs2 = true := hva2
                simp only [hvf1, ↓reduceIte, evalRowColNameN_canonRel hvfs nv] at hs
                cases hres : evalRowColNameN vfs2 nv with
                | error _ => simp [hres] at hs
                | ok c =>
                  simp [hres] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_lit (.str c), fun _ => by simp [stepFn, isVal, hvf2, hres]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal idx1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .rowColNameN row1 u) (fun u => .rowColNameN _ u)
          (CanonRel.c_rowColNameN ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_idx1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal row1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .rowColNameN u idx1) (fun u => .rowColNameN u _)
        (fun ha' => .c_rowColNameN ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_row1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableLit
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (optId : Option Nat) (cols : List PString) (hintTys : List Ty) (rows1 : List (List Expr))
    (ih_rows1 : RowListDichotomyAt Δ canonDefs origDefs defPure a0 rows1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableLit optId cols hintTys rows1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableLit _ _ _ hrs =>
    have ihRs := ih_rows1 _ hsf hrs
    unfold stepFn at hs
    cases harg : stepRowList Δ canonDefs [] a0 rows1 with
    | allVals =>
      rw [harg] at hs ihRs
      cases optId with
      | some _ => cases hs
      | none =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, .c_tableLit (some a0) cols hintTys hrs, fun σ => by simp [stepFn, ihRs.2 σ]⟩
    | stepped σ' a' vrows1 vs1 x1' restCells1 restRows1 =>
      rw [harg] at hs ihRs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihRs with ⟨vrows2, vs2, x2', restCells2, restRows2, hvrows, hvs, hx', hrc, hrr, hstep2⟩ | ⟨hvrowsVal, hvsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_tableLit optId cols hintTys
          (hvrows.append (.cons (hvs.append (.cons hx' hrc)) hrr)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨hnvR, herrR⟩ := activeRaise_stepRowList restCells1 restRows1 hvrowsVal hvsVal hRaise
        refine Or.inr ⟨by cases optId <;> simp [isVal, hnvR], fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrR σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_tableEmpty1
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (col1 : Expr) (valTy : Ty)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableEmpty1 col1 valTy) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableEmpty1 _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal col1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_lit l =>
        cases l with
        | str s =>
          simp at hs; rcases hs with ⟨rfl, rfl⟩
          exact Or.inl ⟨_, .c_tableLit (some a0) [s] [valTy] .nil, fun _ => rfl⟩
        | _ => cases hs
      | _ => cases hs
    · have hnv1 : isVal col1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableEmpty1 u valTy) (fun u => .tableEmpty1 u valTy)
        (CanonRel.c_tableEmpty1 valTy) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_col1 _ a1 _ hsf hx hs')

private theorem dichotomy_tableEmptyFromRow
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (row1 : Expr)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableEmptyFromRow row1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableEmptyFromRow hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal row1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_rowLit opt hvfs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvf1 : isValFields _ = true := hv1
          have hvf2 : isValFields _ = true := hv2
          simp [hvf1] at hs; rcases hs with ⟨rfl, rfl⟩
          rw [hvfs.map_fst_eq, hvfs.length_eq]
          exact Or.inl ⟨_, .c_tableLit (some a0) _ _ .nil, fun _ => by simp [stepFn, isVal, hvf2]⟩
      | _ => cases hs
    · have hnv1 : isVal row1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.tableEmptyFromRow Expr.tableEmptyFromRow
        CanonRel.c_tableEmptyFromRow (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_row1 _ a1 _ hsf hx hs')

private theorem dichotomy_tableLen
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableLen tbl1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableLen hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal tbl1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_tableLit opt cols hint hrs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvr1 : isValRows _ = true := hv1
          have hvr2 : isValRows _ = true := hv2
          simp [hvr1] at hs; rcases hs with ⟨rfl, rfl⟩
          rw [hrs.length_eq]
          exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, isVal, hvr2]⟩
      | _ => cases hs
    · have hnv1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.tableLen Expr.tableLen
        CanonRel.c_tableLen (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf hx hs')

private theorem dichotomy_tableColCount
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableColCount tbl1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableColCount hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal tbl1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_tableLit opt cols hint hrs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvr1 : isValRows _ = true := hv1
          have hvr2 : isValRows _ = true := hv2
          simp [hvr1] at hs; rcases hs with ⟨rfl, rfl⟩
          exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, isVal, hvr2]⟩
      | _ => cases hs
    · have hnv1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.tableColCount Expr.tableColCount
        CanonRel.c_tableColCount (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf hx hs')

private theorem dichotomy_tableColNameN
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (idx1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_idx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 idx1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableColNameN tbl1 idx1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableColNameN ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal idx1 = true
      · simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit opt cols hint hrs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit l =>
              cases l with
              | num nv =>
                have hvr1 : isValRows _ = true := hva1
                have hvr2 : isValRows _ = true := hva2
                simp only [hvr1, ↓reduceIte] at hs
                cases hres : evalTableColNameN cols nv with
                | error _ => simp [hres] at hs
                | ok c =>
                  simp [hres] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_lit (.str c), fun _ => by simp [stepFn, isVal, hvr2, hres]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal idx1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableColNameN tbl1 u) (fun u => .tableColNameN _ u)
          (CanonRel.c_tableColNameN ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_idx1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableColNameN u idx1) (fun u => .tableColNameN u _)
        (fun ha' => .c_tableColNameN ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableRowN
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (idx1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_idx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 idx1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableRowN tbl1 idx1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableRowN ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal idx1 = true
      · simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit opt cols hint hrs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit l =>
              cases l with
              | num nv =>
                have hvr1 : isValRows _ = true := hva1
                have hvr2 : isValRows _ = true := hva2
                simp only [hvr1, ↓reduceIte] at hs
                rcases evalTableRowN_canonRel cols hrs nv with ⟨_, he1, _⟩ | ⟨fs1, fs2, ho1, ho2, hfs⟩
                · simp [he1] at hs
                · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_rowLit (some a0) hfs, fun _ => by simp [stepFn, isVal, hvr2, ho2]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal idx1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableRowN tbl1 u) (fun u => .tableRowN _ u)
          (CanonRel.c_tableRowN ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_idx1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableRowN u idx1) (fun u => .tableRowN u _)
        (fun ha' => .c_tableRowN ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableCell
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (rIdx1 : Expr) (col1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_rIdx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 rIdx1)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableCell tbl1 rIdx1 col1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableCell ha hb hc =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal rIdx1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        by_cases hvc1 : isVal col1 = true
        · simp only [hvc1, ↓reduceIte] at hs
          cases ha with
          | c_tableLit opt cols hint hrs =>
            cases opt with
            | none => cases hs
            | some id =>
              cases hb with
              | c_lit lb =>
                cases lb with
                | num nv =>
                  cases hc with
                  | c_lit lc =>
                    cases lc with
                    | str k =>
                      have hvr1 : isValRows _ = true := hva1
                      have hvr2 : isValRows _ = true := hva2
                      simp only [hvr1, ↓reduceIte] at hs
                      rcases evalTableCell_canonRel cols hrs nv k with ⟨_, he1, _⟩ | ⟨c1, c2, ho1, ho2, hcell⟩
                      · simp [he1] at hs
                      · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                        exact Or.inl ⟨c2, hcell, fun _ => by simp [stepFn, isVal, hvr2, ho2]⟩
                    | _ => cases hs
                  | _ => cases hs
                | _ => cases hs
              | _ => cases hs
          | _ => cases hs
        · have hnvc1 : isVal col1 = false := Bool.eq_false_iff.mpr hvc1
          have hnvc2 : isVal _ = false := hc.isVal_eq.symm.trans hnvc1
          simp only [hnvc1, Bool.false_eq_true, ↓reduceIte] at hs
          exact lift_step_dichotomy (fun u => .tableCell tbl1 rIdx1 u) (fun u => .tableCell _ _ u)
            (CanonRel.c_tableCell ha hb) (fun _ => rfl)
            (fun hnv he => by simp [stepFn, hva1, hvb1, hnv, he])
            (fun h2 => by simp [stepFn, hva2, hvb2, hnvc2, h2]) hs
            (fun hs' => ih_col1 _ a1 _ hsf.2 hc hs')
      · have hnvb1 : isVal rIdx1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableCell tbl1 u col1) (fun u => .tableCell _ u _)
          (fun hb' => .c_tableCell ha hb' hc) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_rIdx1 _ a1 _ hsf.1.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableCell u rIdx1 col1) (fun u => .tableCell u _ _)
        (fun ha' => .c_tableCell ha' hb hc) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1.1 ha hs')

private theorem dichotomy_tableCellIndex
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (rIdx1 : Expr) (cIdx1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_rIdx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 rIdx1)
    (ih_cIdx1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 cIdx1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableCellIndex tbl1 rIdx1 cIdx1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableCellIndex ha hb hc =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal rIdx1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        by_cases hvc1 : isVal cIdx1 = true
        · simp only [hvc1, ↓reduceIte] at hs
          cases ha with
          | c_tableLit opt cols hint hrs =>
            cases opt with
            | none => cases hs
            | some id =>
              cases hb with
              | c_lit lb =>
                cases lb with
                | num rnv =>
                  cases hc with
                  | c_lit lc =>
                    cases lc with
                    | num cnv =>
                      have hvr1 : isValRows _ = true := hva1
                      have hvr2 : isValRows _ = true := hva2
                      simp only [hvr1, ↓reduceIte] at hs
                      rcases evalTableCellIndex_canonRel cols hrs rnv cnv with ⟨_, he1, _⟩ | ⟨c1, c2, ho1, ho2, hcell⟩
                      · simp [he1] at hs
                      · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                        exact Or.inl ⟨c2, hcell, fun _ => by simp [stepFn, isVal, hvr2, ho2]⟩
                    | _ => cases hs
                  | _ => cases hs
                | _ => cases hs
              | _ => cases hs
          | _ => cases hs
        · have hnvc1 : isVal cIdx1 = false := Bool.eq_false_iff.mpr hvc1
          have hnvc2 : isVal _ = false := hc.isVal_eq.symm.trans hnvc1
          simp only [hnvc1, Bool.false_eq_true, ↓reduceIte] at hs
          exact lift_step_dichotomy (fun u => .tableCellIndex tbl1 rIdx1 u) (fun u => .tableCellIndex _ _ u)
            (CanonRel.c_tableCellIndex ha hb) (fun _ => rfl)
            (fun hnv he => by simp [stepFn, hva1, hvb1, hnv, he])
            (fun h2 => by simp [stepFn, hva2, hvb2, hnvc2, h2]) hs
            (fun hs' => ih_cIdx1 _ a1 _ hsf.2 hc hs')
      · have hnvb1 : isVal rIdx1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableCellIndex tbl1 u cIdx1) (fun u => .tableCellIndex _ u _)
          (fun hb' => .c_tableCellIndex ha hb' hc) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_rIdx1 _ a1 _ hsf.1.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableCellIndex u rIdx1 cIdx1) (fun u => .tableCellIndex u _ _)
        (fun ha' => .c_tableCellIndex ha' hb hc) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1.1 ha hs')

private theorem dichotomy_tableRow
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (args1 : List Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_args1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 args1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableRow tbl1 args1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableRow ht hargs =>
    unfold stepFn at hs
    by_cases hv1 : isVal tbl1 = true
    · have hv2 : isVal _ = true := ht.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      have ihArgs := ih_args1 _ hsf.2 hargs
      cases harg : stepArgList Δ canonDefs [] a0 args1 with
      | allVals =>
        rw [harg] at hs ihArgs
        cases ht with
        | c_tableLit opt cols hint hrs =>
          cases opt with
          | none => cases hs
          | some id =>
            have hvr1 : isValRows _ = true := hv1
            have hvr2 : isValRows _ = true := hv2
            simp only [hvr1, ↓reduceIte] at hs
            rcases evalTableRow_canonRel cols hargs with ⟨_, he1, _⟩ | ⟨fs1, fs2, ho1, ho2, hfs⟩
            · simp [he1] at hs
            · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
              exact Or.inl ⟨_, .c_rowLit (some a0) hfs,
                fun σ => by simp [stepFn, isVal, hvr2, ihArgs.2 σ, ho2]⟩
        | _ => cases hs
      | stepped σ' a' vs1 x1' rest1 =>
        rw [harg] at hs ihArgs
        simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
        rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
        · exact Or.inl ⟨_, .c_tableRow ht (hvs.append (.cons hx' hrest)),
            fun σ => by simp [stepFn, hv2, hstep2 σ]⟩
        · obtain ⟨_, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
          refine Or.inr ⟨rfl, fun σ a => ?_⟩
          obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
          exact ⟨σ1, a2, err, optV, by simp [stepFn, hv1, he]⟩
      | errored _ _ _ _ => rw [harg] at hs; cases hs
      | stuck => rw [harg] at hs; cases hs
    · have hnv1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := ht.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableRow u args1) (fun u => .tableRow u _)
        (fun ht' => .c_tableRow ht' hargs) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ht hs')

private theorem dichotomy_tableEmpty
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableEmpty tbl1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_tableEmpty hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal tbl1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hx with
      | c_tableLit opt cols hint hrs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvr1 : isValRows _ = true := hv1
          have hvr2 : isValRows _ = true := hv2
          simp [hvr1] at hs; rcases hs with ⟨rfl, rfl⟩
          exact Or.inl ⟨_, .c_tableLit (some a0) cols hint .nil, fun _ => by simp [stepFn, isVal, hvr2]⟩
      | _ => cases hs
    · have hnv1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.tableEmpty Expr.tableEmpty
        CanonRel.c_tableEmpty (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf hx hs')

private theorem dichotomy_tableAddRow
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (row1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_row1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 row1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableAddRow tbl1 row1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableAddRow ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal row1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit optT cols hint hrs =>
          cases optT with
          | none => cases hs
          | some idT =>
            cases hb with
            | c_rowLit optR hvfs =>
              cases optR with
              | none => cases hs
              | some idR =>
                have hvr1 : isValRows _ = true := hva1
                have hvr2 : isValRows _ = true := hva2
                have hvf1 : isValFields _ = true := hvb1
                have hvf2 : isValFields _ = true := hvb2
                simp only [hvr1, hvf1, Bool.true_and, ↓reduceIte] at hs
                rcases evalTableAddRow_canonRel cols hrs hvfs with ⟨_, he1, _⟩ | ⟨o1, o2, ho1, ho2, ho⟩
                · simp [he1] at hs
                · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_tableLit (some a0) cols hint ho,
                    fun _ => by simp [stepFn, isVal, hvr2, hvf2, ho2]⟩
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal row1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableAddRow tbl1 u) (fun u => .tableAddRow _ u)
          (CanonRel.c_tableAddRow ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_row1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableAddRow u row1) (fun u => .tableAddRow u _)
        (fun ha' => .c_tableAddRow ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableStack
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (t1a : Expr) (t2a : Expr)
    (ih_t1a : ExprDichotomyAt Δ canonDefs origDefs defPure a0 t1a)
    (ih_t2a : ExprDichotomyAt Δ canonDefs origDefs defPure a0 t2a) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableStack t1a t2a) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableStack ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal t1a = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal t2a = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit opt1 cols1 hint1 hrs1 =>
          cases opt1 with
          | none => cases hs
          | some id1 =>
            cases hb with
            | c_tableLit opt2 cols2 hint2 hrs2 =>
              cases opt2 with
              | none => cases hs
              | some id2 =>
                have hvr1 : isValRows _ = true := hva1
                have hvr1' : isValRows _ = true := hva2
                have hvr2 : isValRows _ = true := hvb1
                have hvr2' : isValRows _ = true := hvb2
                simp only [hvr1, hvr2, Bool.true_and, ↓reduceIte] at hs
                rcases evalTableStack_canonRel cols1 cols2 hrs1 hrs2 with ⟨_, he1, _⟩ | ⟨o1, o2, ho1, ho2, ho⟩
                · simp [he1] at hs
                · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_tableLit (some a0) cols1 hint1 ho,
                    fun _ => by simp [stepFn, isVal, hvr1', hvr2', ho2]⟩
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal t2a = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableStack t1a u) (fun u => .tableStack _ u)
          (CanonRel.c_tableStack ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_t2a _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal t1a = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableStack u t2a) (fun u => .tableStack u _)
        (fun ha' => .c_tableStack ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_t1a _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableHConcat
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (t1a : Expr) (t2a : Expr)
    (ih_t1a : ExprDichotomyAt Δ canonDefs origDefs defPure a0 t1a)
    (ih_t2a : ExprDichotomyAt Δ canonDefs origDefs defPure a0 t2a) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableHConcat t1a t2a) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableHConcat ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal t1a = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal t2a = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit opt1 cols1 hint1 hrs1 =>
          cases opt1 with
          | none => cases hs
          | some id1 =>
            cases hb with
            | c_tableLit opt2 cols2 hint2 hrs2 =>
              cases opt2 with
              | none => cases hs
              | some id2 =>
                have hvr1 : isValRows _ = true := hva1
                have hvr1' : isValRows _ = true := hva2
                have hvr2 : isValRows _ = true := hvb1
                have hvr2' : isValRows _ = true := hvb2
                simp only [hvr1, hvr2, Bool.true_and, ↓reduceIte] at hs
                rcases evalTableHConcat_canonRel cols1 cols2 hrs1 hrs2 with ⟨_, he1, _⟩ | ⟨o1, o2, ho1, ho2, ho⟩
                · simp [he1] at hs
                · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_tableLit (some a0) (cols1 ++ cols2) (hint1 ++ hint2) ho,
                    fun _ => by simp [stepFn, isVal, hvr1', hvr2', ho2]⟩
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal t2a = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableHConcat t1a u) (fun u => .tableHConcat _ u)
          (CanonRel.c_tableHConcat ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_t2a _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal t1a = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableHConcat u t2a) (fun u => .tableHConcat u _)
        (fun ha' => .c_tableHConcat ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_t1a _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableReplaceCol
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (col1 : Expr) (vt1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1)
    (ih_vt1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 vt1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableReplaceCol tbl1 col1 vt1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableReplaceCol ha hb hc =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal col1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        by_cases hvc1 : isVal vt1 = true
        · have hvc2 : isVal _ = true := hc.isVal_eq.symm.trans hvc1
          simp only [hvc1, ↓reduceIte] at hs
          cases ha with
          | c_tableLit opt1 cols hint hrs =>
            cases opt1 with
            | none => cases hs
            | some id1 =>
              cases hb with
              | c_lit lb =>
                cases lb with
                | str k =>
                  cases hc with
                  | c_tableLit opt2 vCols vHints hvrs =>
                    cases opt2 with
                    | none => cases hs
                    | some id2 =>
                      have hvr1 : isValRows _ = true := hva1
                      have hvr1' : isValRows _ = true := hva2
                      have hvr2 : isValRows _ = true := hvc1
                      have hvr2' : isValRows _ = true := hvc2
                      simp only [hvr1, hvr2, Bool.true_and, ↓reduceIte] at hs
                      rcases evalTableReplaceCol_canonRel cols hint k vCols vHints hrs hvrs with ⟨_, he1, _⟩ | ⟨outH, o1, o2, ho1, ho2, ho⟩
                      · simp [he1] at hs
                      · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                        exact Or.inl ⟨_, .c_tableLit (some a0) cols outH ho,
                          fun _ => by simp [stepFn, isVal, hvr1', hvr2', ho2]⟩
                  | _ => cases hs
                | _ => cases hs
              | _ => cases hs
          | _ => cases hs
        · have hnvc1 : isVal vt1 = false := Bool.eq_false_iff.mpr hvc1
          have hnvc2 : isVal _ = false := hc.isVal_eq.symm.trans hnvc1
          simp only [hnvc1, Bool.false_eq_true, ↓reduceIte] at hs
          exact lift_step_dichotomy (fun u => .tableReplaceCol tbl1 col1 u) (fun u => .tableReplaceCol _ _ u)
            (CanonRel.c_tableReplaceCol ha hb) (fun _ => rfl)
            (fun hnv he => by simp [stepFn, hva1, hvb1, hnv, he])
            (fun h2 => by simp [stepFn, hva2, hvb2, hnvc2, h2]) hs
            (fun hs' => ih_vt1 _ a1 _ hsf.2 hc hs')
      · have hnvb1 : isVal col1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableReplaceCol tbl1 u vt1) (fun u => .tableReplaceCol _ u _)
          (fun hb' => .c_tableReplaceCol ha hb' hc) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_col1 _ a1 _ hsf.1.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableReplaceCol u col1 vt1) (fun u => .tableReplaceCol u _ _)
        (fun ha' => .c_tableReplaceCol ha' hb hc) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1.1 ha hs')

private theorem dichotomy_tableDrop
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (col1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_col1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 col1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableDrop tbl1 col1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableDrop ha hb =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal col1 = true
      · simp only [hvb1, ↓reduceIte] at hs
        cases ha with
        | c_tableLit opt cols hint hrs =>
          cases opt with
          | none => cases hs
          | some id =>
            cases hb with
            | c_lit lb =>
              cases lb with
              | str k =>
                have hvr1 : isValRows _ = true := hva1
                have hvr2 : isValRows _ = true := hva2
                simp only [hvr1, ↓reduceIte] at hs
                rcases evalTableDrop_canonRel cols hint k hrs with ⟨_, he1, _⟩ | ⟨outC, outH, o1, o2, ho1, ho2, ho⟩
                · simp [he1] at hs
                · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
                  exact Or.inl ⟨_, .c_tableLit (some a0) outC outH ho,
                    fun _ => by simp [stepFn, isVal, hvr2, ho2]⟩
              | _ => cases hs
            | _ => cases hs
        | _ => cases hs
      · have hnvb1 : isVal col1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableDrop tbl1 u) (fun u => .tableDrop _ u)
          (CanonRel.c_tableDrop ha) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_col1 _ a1 _ hsf.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableDrop u col1) (fun u => .tableDrop u _)
        (fun ha' => .c_tableDrop ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ha hs')

private theorem dichotomy_tableRename
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (old1 : Expr) (new1 : Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_old1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 old1)
    (ih_new1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 new1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableRename tbl1 old1 new1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableRename ha hb hc =>
    unfold stepFn at hs
    by_cases hva1 : isVal tbl1 = true
    · have hva2 : isVal _ = true := ha.isVal_eq.symm.trans hva1
      simp only [hva1, ↓reduceIte] at hs
      by_cases hvb1 : isVal old1 = true
      · have hvb2 : isVal _ = true := hb.isVal_eq.symm.trans hvb1
        simp only [hvb1, ↓reduceIte] at hs
        by_cases hvc1 : isVal new1 = true
        · simp only [hvc1, ↓reduceIte] at hs
          cases ha with
          | c_tableLit opt cols hint hrs =>
            cases opt with
            | none => cases hs
            | some id =>
              cases hb with
              | c_lit lb =>
                cases lb with
                | str kOld =>
                  cases hc with
                  | c_lit lc =>
                    cases lc with
                    | str kNew =>
                      have hvr1 : isValRows _ = true := hva1
                      have hvr2 : isValRows _ = true := hva2
                      simp only [hvr1, ↓reduceIte] at hs
                      cases hres : evalTableRename cols kOld kNew with
                      | error _ => simp [hres] at hs
                      | ok outCols =>
                        simp [hres] at hs; rcases hs with ⟨rfl, rfl⟩
                        exact Or.inl ⟨_, .c_tableLit (some a0) outCols hint hrs,
                          fun _ => by simp [stepFn, isVal, hvr2, hres]⟩
                    | _ => cases hs
                  | _ => cases hs
                | _ => cases hs
              | _ => cases hs
          | _ => cases hs
        · have hnvc1 : isVal new1 = false := Bool.eq_false_iff.mpr hvc1
          have hnvc2 : isVal _ = false := hc.isVal_eq.symm.trans hnvc1
          simp only [hnvc1, Bool.false_eq_true, ↓reduceIte] at hs
          exact lift_step_dichotomy (fun u => .tableRename tbl1 old1 u) (fun u => .tableRename _ _ u)
            (CanonRel.c_tableRename ha hb) (fun _ => rfl)
            (fun hnv he => by simp [stepFn, hva1, hvb1, hnv, he])
            (fun h2 => by simp [stepFn, hva2, hvb2, hnvc2, h2]) hs
            (fun hs' => ih_new1 _ a1 _ hsf.2 hc hs')
      · have hnvb1 : isVal old1 = false := Bool.eq_false_iff.mpr hvb1
        have hnvb2 : isVal _ = false := hb.isVal_eq.symm.trans hnvb1
        simp only [hnvb1, Bool.false_eq_true, ↓reduceIte] at hs
        exact lift_step_dichotomy (fun u => .tableRename tbl1 u new1) (fun u => .tableRename _ u _)
          (fun hb' => .c_tableRename ha hb' hc) (fun _ => rfl)
          (fun hnv he => by simp [stepFn, hva1, hnv, he])
          (fun h2 => by simp [stepFn, hva2, hnvb2, h2]) hs
          (fun hs' => ih_old1 _ a1 _ hsf.1.2 hb hs')
    · have hnva1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hva1
      have hnva2 : isVal _ = false := ha.isVal_eq.symm.trans hnva1
      simp only [hnva1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableRename u old1 new1) (fun u => .tableRename u _ _)
        (fun ha' => .c_tableRename ha' hb hc) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnva2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1.1 ha hs')

private theorem dichotomy_tableSelect
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tbl1 : Expr) (cs1 : List Expr)
    (ih_tbl1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 tbl1)
    (ih_cs1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 cs1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.tableSelect tbl1 cs1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_tableSelect ht hcs =>
    unfold stepFn at hs
    by_cases hv1 : isVal tbl1 = true
    · have hv2 : isVal _ = true := ht.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      have ihArgs := ih_cs1 _ hsf.2 hcs
      cases harg : stepArgList Δ canonDefs [] a0 cs1 with
      | allVals =>
        rw [harg] at hs ihArgs
        cases ht with
        | c_tableLit opt cols hint hrs =>
          cases opt with
          | none => cases hs
          | some id =>
            have hvr1 : isValRows _ = true := hv1
            have hvr2 : isValRows _ = true := hv2
            simp only [hvr1, ↓reduceIte] at hs
            rcases evalTableSelect_canonRel cols hint hrs hcs with ⟨_, he1, _⟩ | ⟨outC, outH, o1, o2, ho1, ho2, ho⟩
            · simp [he1] at hs
            · simp [ho1] at hs; rcases hs with ⟨rfl, rfl⟩
              exact Or.inl ⟨_, .c_tableLit (some a0) outC outH ho,
                fun σ => by simp [stepFn, isVal, hvr2, ihArgs.2 σ, ho2]⟩
        | _ => cases hs
      | stepped σ' a' vs1 x1' rest1 =>
        rw [harg] at hs ihArgs
        simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
        rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
        · exact Or.inl ⟨_, .c_tableSelect ht (hvs.append (.cons hx' hrest)),
            fun σ => by simp [stepFn, hv2, hstep2 σ]⟩
        · obtain ⟨_, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
          refine Or.inr ⟨rfl, fun σ a => ?_⟩
          obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
          exact ⟨σ1, a2, err, optV, by simp [stepFn, hv1, he]⟩
      | errored _ _ _ _ => rw [harg] at hs; cases hs
      | stuck => rw [harg] at hs; cases hs
    · have hnv1 : isVal tbl1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := ht.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .tableSelect u cs1) (fun u => .tableSelect u _)
        (fun ht' => .c_tableSelect ht' hcs) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_tbl1 _ a1 _ hsf.1 ht hs')

private theorem dichotomy_adtCtor
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (adtId : Nat) (varIdx : Nat) (tyArgs : List Ty) (optId : Option Nat) (args1 : List Expr)
    (ih_args1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 args1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.adtCtor adtId varIdx tyArgs optId args1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_adtCtor _ _ _ _ hes =>
    have ihArgs := ih_args1 _ hsf hes
    unfold stepFn at hs
    cases harg : stepArgList Δ canonDefs [] a0 args1 with
    | allVals =>
      rw [harg] at hs ihArgs
      cases optId with
      | some _ => cases hs
      | none =>
        simp at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, .c_adtCtor adtId varIdx tyArgs (some a0) hes,
          fun σ => by simp [stepFn, ihArgs.2 σ]⟩
    | stepped σ' a' vs1 x1' rest1 =>
      rw [harg] at hs ihArgs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_adtCtor adtId varIdx tyArgs optId (hvs.append (.cons hx' hrest)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨hnvL, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
        refine Or.inr ⟨by cases optId <;> simp [isVal, hnvL], fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_cases_
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (adtId : Nat) (tyArgs : List Ty) (retTy : Ty) (scrut1 : Expr) (brs1 : List (Nat × Expr)) (eb1 : Option Expr)
    (ih_scrut1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 scrut1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.cases_ adtId tyArgs retTy scrut1 brs1 eb1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_cases _ _ _ hscrut hbrs heb =>
    unfold stepFn at hs
    by_cases hv1 : isVal scrut1 = true
    · have hv2 : isVal _ = true := hscrut.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      cases hscrut with
      | c_adtCtor a vi ts opt hvs =>
        cases opt with
        | none => cases hs
        | some id =>
          have hvl1 : isValList _ = true := hv1
          have hvl2 : isValList _ = true := hv2
          simp only [hvl1, ↓reduceIte] at hs
          rcases findCasesBranch_canonRel vi hbrs with ⟨hn1, hn2⟩ | ⟨b1, b2, hs1, hs2, hb⟩
          · simp only [hn1] at hs
            cases heb with
            | none => cases hs
            | some helse =>
              simp at hs; rcases hs with ⟨rfl, rfl⟩
              exact Or.inl ⟨_, helse, fun _ => by simp [stepFn, isVal, hvl2, hn2]⟩
          · simp [hs1] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, hb.substList Δ hvs, fun _ => by simp [stepFn, isVal, hvl2, hs2]⟩
      | _ => cases hs
    · have hnv1 : isVal scrut1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hscrut.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy
        (fun u => .cases_ adtId tyArgs retTy u brs1 eb1)
        (fun u => .cases_ adtId tyArgs retTy u _ _)
        (fun hs' => .c_cases adtId tyArgs retTy hs' hbrs heb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_scrut1 _ a1 _ hsf.1.1 hscrut hs')

private theorem dichotomy_isAdt
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (adtId : Nat) (x1 : Expr)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.isAdt adtId x1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_isAdt _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp [hv1] at hs; rcases hs with ⟨rfl, rfl⟩
      rw [isAdtMatch_canonRel adtId hx]
      exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, hv2]⟩
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (Expr.isAdt adtId) (Expr.isAdt adtId)
        (CanonRel.c_isAdt adtId) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_isVariant
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (adtId : Nat) (varIdx : Nat) (x1 : Expr)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.isVariant adtId varIdx x1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_isVariant _ _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp [hv1] at hs; rcases hs with ⟨rfl, rfl⟩
      rw [isVariantMatch_canonRel adtId varIdx hx]
      exact Or.inl ⟨_, .c_lit _, fun _ => by simp [stepFn, hv2]⟩
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (Expr.isVariant adtId varIdx) (Expr.isVariant adtId varIdx)
        (CanonRel.c_isVariant adtId varIdx) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_asTag
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (tag : GroundTag) (s1 : Expr) (else1 : Expr)
    (ih_s1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 s1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.asTag tag s1 else1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_asTag _ hsRel helse =>
    unfold stepFn at hs
    by_cases hv1 : isVal s1 = true
    · have hv2 : isVal _ = true := hsRel.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      rcases extractGroundVal_canonRel tag hsRel with ⟨hn1, hn2⟩ | ⟨w1, w2, hs1, hs2, hw⟩
      · simp [hn1] at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨_, helse, fun _ => by simp [stepFn, hv2, hn2]⟩
      · simp [hs1] at hs; rcases hs with ⟨rfl, rfl⟩
        exact Or.inl ⟨w2, hw, fun _ => by simp [stepFn, hv2, hs2]⟩
    · have hnv1 : isVal s1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hsRel.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .asTag tag u else1) (fun u => .asTag tag u _)
        (fun hs' => .c_asTag tag hs' helse) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_s1 _ a1 _ hsf.1 hsRel hs')

private theorem dichotomy_app
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (fn1 : Expr) (args1 : List Expr)
    (ih_fn1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 fn1)
    (ih_args1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 args1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.app fn1 args1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | @c_app _ fn2 _ args2 hfn hargs =>
    unfold stepFn at hs
    by_cases hv1 : isVal fn1 = true
    · have hv2 : isVal fn2 = true := hfn.isVal_eq.symm.trans hv1
      simp only [hv1, ↓reduceIte] at hs
      have ihArgs := ih_args1 args2 hsf.2 hargs
      cases harg : stepArgList Δ canonDefs [] a0 args1 with
      | allVals =>
        rw [harg] at hs ihArgs
        cases hfn with
        | c_lam ps hb =>
          dsimp only at hs
          rw [hargs.length_eq] at hs
          by_cases hlen : args2.length == ps.length
          · simp [hlen] at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, hb.substList Δ hargs,
              fun σ => by simp [stepFn, isVal, ihArgs.2 σ, hlen]⟩
          · simp [hlen] at hs
        | @c_recLam sig _ bs2 idx pArgs hbs =>
          dsimp only at hs
          rw [hbs.length_eq] at hs
          by_cases hlenS : sig.length == bs2.length
          · simp only [hlenS, ↓reduceIte] at hs
            cases hsig : sig[idx]? with
            | none => simp [hsig] at hs
            | some entry =>
              rcases entry with ⟨pbs, ps, rt⟩
              simp only [hsig] at hs
              rcases hbs.getElem?_rel idx with ⟨hn1, _⟩ | ⟨fb1, fb2, hfb1, hfb2, hfb⟩
              · simp [hn1] at hs
              · simp only [hfb1, hargs.length_eq] at hs
                by_cases hok : (pArgs.length == pbs.length && args2.length == ps.length) = true
                · simp [hok] at hs; rcases hs with ⟨rfl, rfl⟩
                  refine Or.inl ⟨_, (hfb.applyPolyArgsExpr pbs pArgs).substList Δ
                    (hargs.append (mkRecLams_canonRel sig hbs)), fun σ => ?_⟩
                  simp [stepFn, isVal, ihArgs.2 σ, hlenS, hsig, hfb2, hok]
                · simp [hok] at hs
          · simp [hlenS] at hs
        | _ => cases hs
      | stepped σ' a' vs1 x1' rest1 =>
        rw [harg] at hs ihArgs
        simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
        rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
        · exact Or.inl ⟨_, .c_app hfn (hvs.append (.cons hx' hrest)),
            fun σ => by simp [stepFn, hv2, hstep2 σ]⟩
        · obtain ⟨_, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
          refine Or.inr ⟨rfl, fun σ a => ?_⟩
          obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
          exact ⟨σ1, a2, err, optV, by simp [stepFn, hv1, he]⟩
      | errored _ _ _ _ => rw [harg] at hs; cases hs
      | stuck => rw [harg] at hs; cases hs
    · have hnv1 : isVal fn1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hfn.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .app u args1) (fun u => .app u _)
        (fun hfn' => .c_app hfn' hargs) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_fn1 _ a1 _ hsf.1 hfn hs')

private theorem dichotomy_primApp
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (p : Prim) (args1 : List Expr)
    (ih_args1 : ArgListDichotomyAt Δ canonDefs origDefs defPure a0 args1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.primApp p args1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true, Bool.not_eq_true'] at hsf
  cases hRel with
  | @c_primApp _ _ args2 hargs =>
    have ihArgs := ih_args1 args2 hsf.2 hargs
    unfold stepFn at hs
    cases harg : stepArgList Δ canonDefs [] a0 args1 with
    | allVals =>
      rw [harg] at hs ihArgs
      cases hd : δ_step Δ [] p args1 with
      | none => simp [hd] at hs
      | some r =>
        cases r with
        | error _ => simp [hd] at hs
        | ok v' =>
          simp [hd] at hs; rcases hs with ⟨rfl, rfl⟩
          obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hd
          refine Or.inl ⟨.lit l, .c_lit l, fun σ => ?_⟩
          have hd2 : δ_step Δ σ p args2 = some (.ok (.lit l)) := by
            rw [← delta_step_congr_pure canonRel_purePrimRel Δ Δ [] σ p hsf.1 hargs.toForall2]
            exact hd
          simp [stepFn, ihArgs.2 σ, hd2]
    | stepped σ' a' vs1 x1' rest1 =>
      rw [harg] at hs ihArgs
      simp at hs; rcases hs with ⟨rfl, rfl, rfl⟩
      rcases ihArgs with ⟨vs2, x2', rest2, hvs, hx', hrest, hstep2⟩ | ⟨hvsVal, hRaise⟩
      · exact Or.inl ⟨_, .c_primApp p (hvs.append (.cons hx' hrest)),
          fun σ => by simp [stepFn, hstep2 σ]⟩
      · obtain ⟨_, herrL⟩ := activeRaise_stepArgList rest1 hvsVal hRaise
        refine Or.inr ⟨rfl, fun σ a => ?_⟩
        obtain ⟨σ1, a2, err, optV, he⟩ := herrL σ a
        exact ⟨σ1, a2, err, optV, by simp [stepFn, he]⟩
    | errored _ _ _ _ => rw [harg] at hs; cases hs
    | stuck => rw [harg] at hs; cases hs

private theorem dichotomy_let_
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (ty : Ty) (val1 : Expr) (body1 : Expr)
    (ih_val1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 val1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.let_ ty val1 body1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_let _ hval hbody =>
    unfold stepFn at hs
    by_cases hv1 : isVal val1 = true
    · have hv2 : isVal _ = true := hval.isVal_eq.symm.trans hv1
      simp [hv1] at hs; rcases hs with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, hbody.substList Δ (.cons hval .nil), fun _ => by simp [stepFn, hv2]⟩
    · have hnv1 : isVal val1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hval.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .let_ ty u body1) (fun u => .let_ ty u _)
        (fun hval' => .c_let ty hval' hbody) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_val1 _ a1 _ hsf.1 hval hs')

private theorem dichotomy_if_
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (c1 : Expr) (t1 : Expr) (f1 : Expr)
    (ih_c1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 c1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.if_ c1 t1 f1) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | @canon_if_else _ c2 _ t2 f2 hc ht =>
    unfold stepFn at hs
    by_cases hv1 : isVal c1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hc with
      | c_lit l =>
        cases l with
        | bool b =>
          cases b
          · simp at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inr (activeRaise_raise_nothing Δ canonDefs)
          · simp at hs; rcases hs with ⟨rfl, rfl⟩
            exact Or.inl ⟨_, ht, fun _ => rfl⟩
        | _ => cases hs
      | _ => cases hs
    · have hnv1 : isVal c1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal c2 = false := hc.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy
        (fun u => .if_ u t1 (.raise (.lit .nothing)))
        (fun u => .if_ u t2 f2)
        (fun hc' => .canon_if_else hc' ht) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_c1 _ a1 _ hsf.1.1 hc hs')
  | c_if hc ht hf =>
    unfold stepFn at hs
    by_cases hv1 : isVal c1 = true
    · simp only [hv1, ↓reduceIte] at hs
      cases hc with
      | c_lit l =>
        cases l with
        | bool b =>
          cases b <;> (simp at hs; rcases hs with ⟨rfl, rfl⟩)
          · exact Or.inl ⟨_, hf, fun _ => rfl⟩
          · exact Or.inl ⟨_, ht, fun _ => rfl⟩
        | _ => cases hs
      | _ => cases hs
    · have hnv1 : isVal c1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hc.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .if_ u t1 f1) (fun u => .if_ u _ _)
        (fun hc' => .c_if hc' ht hf) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_c1 _ a1 _ hsf.1.1 hc hs')

private theorem dichotomy_seq
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (a1_e : Expr) (b1_e : Expr)
    (ih_a1_e : ExprDichotomyAt Δ canonDefs origDefs defPure a0 a1_e) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.seq a1_e b1_e) := by
  intro e2 a1 e1' hsf hRel hs
  simp only [exprStoreFreeParam, Bool.and_eq_true] at hsf
  cases hRel with
  | c_seq ha hb =>
    unfold stepFn at hs
    by_cases hv1 : isVal a1_e = true
    · have hv2 : isVal _ = true := ha.isVal_eq.symm.trans hv1
      simp [hv1] at hs; rcases hs with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, hb, fun _ => by simp [stepFn, hv2]⟩
    · have hnv1 : isVal a1_e = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := ha.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .seq u b1_e) (fun u => .seq u _)
        (fun ha' => .c_seq ha' hb) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_a1_e _ a1 _ hsf.1 ha hs')

private theorem dichotomy_sub
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr) (T : Ty)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.sub x1 T) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_sub _ hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
      simp [hv1] at hs; rcases hs with ⟨rfl, rfl⟩
      exact Or.inl ⟨_, hx, fun _ => by simp [stepFn, hv2]⟩
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy (fun u => .sub u T) (fun u => .sub u T)
        (CanonRel.c_sub T) (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

private theorem dichotomy_raise
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (a0 : Nat) (x1 : Expr)
    (ih_x1 : ExprDichotomyAt Δ canonDefs origDefs defPure a0 x1) :
    ExprDichotomyAt Δ canonDefs origDefs defPure a0 (.raise x1) := by
  intro e2 a1 e1' hsf hRel hs
  cases hRel with
  | c_raise hx =>
    unfold stepFn at hs
    by_cases hv1 : isVal x1 = true
    · simp [hv1] at hs
    · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
      have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
      simp only [hnv1, Bool.false_eq_true, ↓reduceIte] at hs
      exact lift_step_dichotomy Expr.raise Expr.raise
        CanonRel.c_raise (fun _ => rfl)
        (fun hnv he => by simp [stepFn, hnv, he])
        (fun h2 => by simp [stepFn, hnv2, h2]) hs
        (fun hs' => ih_x1 _ a1 _ hsf hx hs')

mutual
theorem canonRel_stepFn_dichotomy_aux
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (a0 : Nat) :
    ∀ (e1 : Expr), ExprDichotomyAt Δ canonDefs origDefs defPure a0 e1
  | .bvar _ => fun _ _ _ _ _ hs => by cases hs
  | .lit _ => fun _ _ _ _ _ hs => by cases hs
  | .lam _ _ => fun _ _ _ _ _ hs => by cases hs
  | .recLam _ _ _ _ => fun _ _ _ _ _ hs => by cases hs
  | .methVal _ _ => fun _ _ _ _ _ hs => by cases hs
  | .tyLam _ => fun _ _ _ _ _ hs => by cases hs
  | .keyLam _ _ => fun _ _ _ _ _ hs => by cases hs
  | .rowLam _ _ => fun _ _ _ _ _ hs => by cases hs
  | .refVal _ => fun _ _ _ _ _ hs => by cases hs
  | .arrVal _ => fun _ _ _ _ _ hs => by cases hs
  | .allocRef _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .allocUninit _ => fun _ _ _ hsf _ _ => by cases hsf
  | .deref _ => fun _ _ _ hsf _ _ => by cases hsf
  | .setRef _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .rawArrayLit _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .rawArrayOf _ _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .rawArrayGet _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .rawArraySet _ _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .rawArrayLen _ => fun _ _ _ hsf _ _ => by cases hsf
  | .eqStep _ _ _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .tryCatch _ _ => fun _ _ _ hsf _ _ => by cases hsf
  | .gvar i => dichotomy_gvar Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) hDefsRel a0 i
  | .letrec sig bs1 b1 => dichotomy_letrec Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 sig bs1 b1
  | .fold muTy x1 => dichotomy_fold Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 muTy x1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .unfold x1 => dichotomy_unfold Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .tyApp x1 argTy => dichotomy_tyApp Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 argTy (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .keyApp x1 k => dichotomy_keyApp Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 k (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .rowApp x1 sch => dichotomy_rowApp Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 sch (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .tuple optId es1 => dichotomy_tuple Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 optId es1 (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 es1)
  | .tupleGet x1 idx => dichotomy_tupleGet Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 idx (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .record optId fs1 => dichotomy_record Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 optId fs1 (canonRel_stepFieldList_dichotomy_aux Δ hDefsPure hDefsRel a0 fs1)
  | .recExtend base1 upd1 => dichotomy_recExtend Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 base1 upd1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 base1) (canonRel_stepFieldList_dichotomy_aux Δ hDefsPure hDefsRel a0 upd1)
  | .instFields x1 insts => dichotomy_instFields Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 insts (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .getField x1 k => dichotomy_getField Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 k (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .getFieldDirect x1 k => dichotomy_getFieldDirect Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 k (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .rowLit optId fs1 => dichotomy_rowLit Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 optId fs1 (canonRel_stepFieldList_dichotomy_aux Δ hDefsPure hDefsRel a0 fs1)
  | .rowLit1 col1 val1 => dichotomy_rowLit1 Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 col1 val1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 val1)
  | .rowGet row1 col1 => dichotomy_rowGet Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 row1 col1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1)
  | .rowHas row1 col1 => dichotomy_rowHas Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 row1 col1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1)
  | .rowColCount row1 => dichotomy_rowColCount Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 row1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1)
  | .rowColNameN row1 idx1 => dichotomy_rowColNameN Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 row1 idx1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 idx1)
  | .tableLit optId cols hintTys rows1 => dichotomy_tableLit Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 optId cols hintTys rows1 (canonRel_stepRowList_dichotomy_aux Δ hDefsPure hDefsRel a0 rows1)
  | .tableEmpty1 col1 valTy => dichotomy_tableEmpty1 Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 col1 valTy (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1)
  | .tableEmptyFromRow row1 => dichotomy_tableEmptyFromRow Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 row1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1)
  | .tableLen tbl1 => dichotomy_tableLen Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1)
  | .tableColCount tbl1 => dichotomy_tableColCount Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1)
  | .tableColNameN tbl1 idx1 => dichotomy_tableColNameN Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 idx1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 idx1)
  | .tableRowN tbl1 idx1 => dichotomy_tableRowN Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 idx1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 idx1)
  | .tableCell tbl1 rIdx1 col1 => dichotomy_tableCell Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 rIdx1 col1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 rIdx1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1)
  | .tableCellIndex tbl1 rIdx1 cIdx1 => dichotomy_tableCellIndex Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 rIdx1 cIdx1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 rIdx1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 cIdx1)
  | .tableRow tbl1 args1 => dichotomy_tableRow Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 args1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 args1)
  | .tableEmpty tbl1 => dichotomy_tableEmpty Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1)
  | .tableAddRow tbl1 row1 => dichotomy_tableAddRow Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 row1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 row1)
  | .tableStack t1a t2a => dichotomy_tableStack Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 t1a t2a (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 t1a) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 t2a)
  | .tableHConcat t1a t2a => dichotomy_tableHConcat Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 t1a t2a (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 t1a) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 t2a)
  | .tableReplaceCol tbl1 col1 vt1 => dichotomy_tableReplaceCol Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 col1 vt1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 vt1)
  | .tableDrop tbl1 col1 => dichotomy_tableDrop Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 col1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 col1)
  | .tableRename tbl1 old1 new1 => dichotomy_tableRename Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 old1 new1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 old1) (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 new1)
  | .tableSelect tbl1 cs1 => dichotomy_tableSelect Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tbl1 cs1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 tbl1) (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 cs1)
  | .adtCtor adtId varIdx tyArgs optId args1 => dichotomy_adtCtor Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 adtId varIdx tyArgs optId args1 (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 args1)
  | .cases_ adtId tyArgs retTy scrut1 brs1 eb1 => dichotomy_cases_ Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 adtId tyArgs retTy scrut1 brs1 eb1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 scrut1)
  | .isAdt adtId x1 => dichotomy_isAdt Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 adtId x1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .isVariant adtId varIdx x1 => dichotomy_isVariant Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 adtId varIdx x1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .asTag tag s1 else1 => dichotomy_asTag Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 tag s1 else1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 s1)
  | .app fn1 args1 => dichotomy_app Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 fn1 args1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 fn1) (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 args1)
  | .primApp p args1 => dichotomy_primApp Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 p args1 (canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 args1)
  | .let_ ty val1 body1 => dichotomy_let_ Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 ty val1 body1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 val1)
  | .if_ c1 t1 f1 => dichotomy_if_ Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 c1 t1 f1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 c1)
  | .seq a1_e b1_e => dichotomy_seq Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 a1_e b1_e (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 a1_e)
  | .sub x1 T => dichotomy_sub Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 T (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)
  | .raise x1 => dichotomy_raise Δ (canonDefs := canonDefs) (origDefs := origDefs) (defPure := defPure) a0 x1 (canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1)

theorem canonRel_stepArgList_dichotomy_aux
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (a0 : Nat) :
    ∀ (es1 : List Expr), ArgListDichotomyAt Δ canonDefs origDefs defPure a0 es1
  | [] => fun _ _ hRel => by cases hRel; exact ⟨rfl, fun _ => rfl⟩
  | x1 :: xs1 => fun _ hsf hRel => by
    cases hRel with
    | cons hx hxs =>
      simp only [exprListStoreFreeParam, Bool.and_eq_true] at hsf
      unfold stepArgList
      by_cases hv1 : isVal x1 = true
      · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
        simp only [hv1, ↓reduceIte]
        have ih := canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 xs1 _ hsf.2 hxs
        cases hrest : stepArgList Δ canonDefs [] a0 xs1 with
        | allVals =>
          rw [hrest] at ih
          exact ⟨by simp [isValList, hv1, ih.1], fun σ => by simp [stepArgList, hv2, ih.2 σ]⟩
        | stepped σ' a1 vs1 x1' rest1 =>
          rw [hrest] at ih
          rcases ih with ⟨vs2, x2', rest2, hvs, hx', htail, hstep2⟩ | ⟨hvsVal, hRaise⟩
          · exact Or.inl ⟨_, x2', rest2, .cons hx hvs, hx', htail,
              fun σ => by simp [stepArgList, hv2, hstep2 σ]⟩
          · exact Or.inr ⟨by simp [isValList, hv1, hvsVal], hRaise⟩
        | errored _ _ _ _ => trivial
        | stuck => trivial
      · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
        have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
        simp only [hnv1, Bool.false_eq_true, ↓reduceIte]
        cases hs : stepFn Δ canonDefs [] a0 x1 with
        | none => trivial
        | some res =>
          rcases res with ⟨σ', a1, out⟩
          cases out with
          | err _ _ => trivial
          | step x1' =>
            have hσ : σ' = [] := (rtStoreFree_stepFn_pure hDefsPure hsf.1 hs).1
            subst hσ
            rcases canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1 _ a1 x1' hsf.1 hx hs with
              ⟨x2', hx', hstep2⟩ | hRaise
            · exact Or.inl ⟨[], x2', _, .nil, hx', hxs,
                fun σ => by simp [stepArgList, hnv2, hstep2 σ]⟩
            · exact Or.inr ⟨rfl, hRaise⟩

theorem canonRel_stepFieldList_dichotomy_aux
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (a0 : Nat) :
    ∀ (fs1 : List (PString × Expr)), FieldListDichotomyAt Δ canonDefs origDefs defPure a0 fs1
  | [] => fun _ _ hRel => by cases hRel; exact ⟨rfl, fun _ => rfl⟩
  | (k, x1) :: xs1 => fun _ hsf hRel => by
    cases hRel with
    | cons _ hx hxs =>
      simp only [exprFieldsStoreFreeParam, Bool.and_eq_true] at hsf
      unfold stepFieldList
      by_cases hv1 : isVal x1 = true
      · have hv2 : isVal _ = true := hx.isVal_eq.symm.trans hv1
        simp only [hv1, ↓reduceIte]
        have ih := canonRel_stepFieldList_dichotomy_aux Δ hDefsPure hDefsRel a0 xs1 _ hsf.2 hxs
        cases hrest : stepFieldList Δ canonDefs [] a0 xs1 with
        | allVals =>
          rw [hrest] at ih
          exact ⟨by simp [isValFields, hv1, ih.1], fun σ => by simp [stepFieldList, hv2, ih.2 σ]⟩
        | stepped σ' a1 vfs1 fk x1' rest1 =>
          rw [hrest] at ih
          rcases ih with ⟨vfs2, x2', rest2, hvfs, hx', htail, hstep2⟩ | ⟨hvfsVal, hRaise⟩
          · exact Or.inl ⟨_, x2', rest2, .cons k hx hvfs, hx', htail,
              fun σ => by simp [stepFieldList, hv2, hstep2 σ]⟩
          · exact Or.inr ⟨by simp [isValFields, hv1, hvfsVal], hRaise⟩
        | errored _ _ _ _ => trivial
        | stuck => trivial
      · have hnv1 : isVal x1 = false := Bool.eq_false_iff.mpr hv1
        have hnv2 : isVal _ = false := hx.isVal_eq.symm.trans hnv1
        simp only [hnv1, Bool.false_eq_true, ↓reduceIte]
        cases hs : stepFn Δ canonDefs [] a0 x1 with
        | none => trivial
        | some res =>
          rcases res with ⟨σ', a1, out⟩
          cases out with
          | err _ _ => trivial
          | step x1' =>
            have hσ : σ' = [] := (rtStoreFree_stepFn_pure hDefsPure hsf.1 hs).1
            subst hσ
            rcases canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 x1 _ a1 x1' hsf.1 hx hs with
              ⟨x2', hx', hstep2⟩ | hRaise
            · exact Or.inl ⟨[], x2', _, .nil, hx', hxs,
                fun σ => by simp [stepFieldList, hnv2, hstep2 σ]⟩
            · exact Or.inr ⟨rfl, hRaise⟩

theorem canonRel_stepRowList_dichotomy_aux
    (Δ : Adts) {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    (a0 : Nat) :
    ∀ (rs1 : List (List Expr)), RowListDichotomyAt Δ canonDefs origDefs defPure a0 rs1
  | [] => fun _ _ hRel => by cases hRel; exact ⟨rfl, fun _ => rfl⟩
  | r1 :: rs1 => fun _ hsf hRel => by
    cases hRel with
    | cons hr hrs =>
      simp only [exprRowsStoreFreeParam, Bool.and_eq_true] at hsf
      unfold stepRowList
      have ihr := canonRel_stepArgList_dichotomy_aux Δ hDefsPure hDefsRel a0 r1 _ hsf.1 hr
      cases hsr : stepArgList Δ canonDefs [] a0 r1 with
      | allVals =>
        rw [hsr] at ihr
        have ihs := canonRel_stepRowList_dichotomy_aux Δ hDefsPure hDefsRel a0 rs1 _ hsf.2 hrs
        cases hss : stepRowList Δ canonDefs [] a0 rs1 with
        | allVals =>
          rw [hss] at ihs
          exact ⟨by simp [isValRows, ihr.1, ihs.1], fun σ => by simp [stepRowList, ihr.2 σ, ihs.2 σ]⟩
        | stepped σ' a1 vrows1 vs1 x1' restCells1 restRows1 =>
          rw [hss] at ihs
          rcases ihs with ⟨vrows2, vs2, x2', restCells2, restRows2, hvrows, hvs, hx', hrc, hrr, hstep2⟩ | ⟨hvrowsVal, hvsVal, hRaise⟩
          · exact Or.inl ⟨_, vs2, x2', restCells2, restRows2, .cons hr hvrows, hvs, hx', hrc, hrr,
              fun σ => by simp [stepRowList, ihr.2 σ, hstep2 σ]⟩
          · exact Or.inr ⟨by simp [isValRows, ihr.1, hvrowsVal], hvsVal, hRaise⟩
        | errored _ _ _ _ => trivial
        | stuck => trivial
      | stepped σ' a1 vs1 x1' restCells1 =>
        rw [hsr] at ihr
        rcases ihr with ⟨vs2, x2', restCells2, hvs, hx', hrc, hstep2⟩ | ⟨hvsVal, hRaise⟩
        · exact Or.inl ⟨[], vs2, x2', restCells2, _, .nil, hvs, hx', hrc, hrs,
            fun σ => by simp [stepRowList, hstep2 σ]⟩
        · exact Or.inr ⟨rfl, hvsVal, hRaise⟩
      | errored _ _ _ _ => trivial
      | stuck => trivial
end
theorem canonRel_stepFn_dichotomy
    {Δ : Adts} {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    {a0 a1 : Nat} {e1 e2 e1' : Expr}
    (hsf : rtStoreFree defPure e1 = true)
    (hRel : CanonRel e1 e2)
    (hstep1 : stepFn Δ canonDefs [] a0 e1 = some ([], a1, .step e1')) :
    (∃ e2', CanonRel e1' e2' ∧ ∀ σ : Store, stepFn Δ origDefs σ a0 e2 = some (σ, a1, .step e2')) ∨
    ActiveRaise Δ canonDefs e1' :=
  canonRel_stepFn_dichotomy_aux Δ hDefsPure hDefsRel a0 e1 e2 a1 e1' hsf hRel hstep1

theorem canonRel_pureRed_lift
    {Δ : Adts} {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    {a0 aN : Nat} {e1 e2 v1 : Expr}
    (hsf : rtStoreFree defPure e1 = true)
    (hRel : CanonRel e1 e2)
    (hRed : PureRed Δ canonDefs a0 e1 aN v1)
    (hv1 : isVal v1 = true) :
    ∃ v2, isVal v2 = true ∧ CanonRel v1 v2 ∧ PureRed Δ origDefs a0 e2 aN v2 := by
  induction hRed generalizing e2 with
  | refl alloc v =>
    exact ⟨e2, hRel.isVal_eq.symm.trans hv1, hRel, .refl alloc e2⟩
  | @head alloc alloc1 alloc2 e e1' v hnv1 hstep1 hrest ih =>
    have hs0 := hstep1 []
    have hsf' : rtStoreFree defPure e1' = true :=
      (rtStoreFree_stepFn_pure hDefsPure hsf hs0).2.1 e1' rfl
    rcases canonRel_stepFn_dichotomy hDefsPure hDefsRel hsf hRel hs0 with
      ⟨e2', hRel', hstep2⟩ | hRaise
    · have hnv2 : isVal e2 = false := hRel.isVal_eq.symm.trans hnv1
      obtain ⟨v2, hv2, hRelV, hRed2⟩ := ih hsf' hRel' hv1
      exact ⟨v2, hv2, hRelV, .head hnv2 hstep2 hRed2⟩
    · exact False.elim (not_pureRed_val_of_activeRaise hRaise hrest hv1)

theorem canonRel_pureRed_lit_lift
    {Δ : Adts} {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    {a0 aN : Nat} {e1 e2 : Expr} {l : Lit}
    (hsf : rtStoreFree defPure e1 = true)
    (hRel : CanonRel e1 e2)
    (hRed : PureRed Δ canonDefs a0 e1 aN (.lit l)) :
    PureRed Δ origDefs a0 e2 aN (.lit l) := by
  obtain ⟨v2, _, hRelV, hRed2⟩ := canonRel_pureRed_lift hDefsPure hDefsRel hsf hRel hRed rfl
  cases hRelV with
  | c_lit _ => exact hRed2

theorem canonRel_evalPureTrue_lift
    {Δ : Adts} {canonDefs origDefs : Defs} {defPure : Nat → Bool}
    (hDefsPure : DefsStoreFreeOn canonDefs defPure)
    (hDefsRel : CanonDefsRel canonDefs origDefs)
    {e1 e2 : Expr}
    (hsf : rtStoreFree defPure e1 = true)
    (hRel : CanonRel e1 e2)
    (hEval : EvalPureTrue Δ canonDefs e1) :
    EvalPureTrue Δ origDefs e2 := by
  intro a0
  obtain ⟨a1, hRed1⟩ := hEval a0
  exact ⟨a1, canonRel_pureRed_lit_lift hDefsPure hDefsRel hsf hRel hRed1⟩

end StaticPyretVerify
