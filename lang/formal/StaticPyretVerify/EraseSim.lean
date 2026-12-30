import StaticPyretVerify.ElisionSound

namespace StaticPyretVerify

open StaticPyret

def normOptAlloc : Option Nat → Option Nat
  | none => none
  | some _ => some 0

def normSelfTy : Ty → Ty
  | .mu _ => .mu .top
  | _ => .top

def normPolyBinder : PolyBinder → PolyBinder
  | .ty => .ty
  | .key _ => .key []
  | .row _ => .row []

def normPolyArg : PolyArg → PolyArg
  | .ty _ => .ty .top
  | .key _ => .key (.lit "")
  | .row _ => .row (.mk [] .closed false)

def normRecSig : RecSig → RecSig
  | (pbs, ps, _) => (pbs.map normPolyBinder, List.replicate ps.length .top, .top)

def normFieldInst : FieldPolyInst → FieldPolyInst
  | (k, pas, ps) => (k, pas.map normPolyArg, List.replicate ps.length .top)

mutual
def eraseToDyn : Expr → Expr
  | .bvar i => .bvar i
  | .gvar i => .gvar i
  | .lit l => .lit l
  | .lam ps body => .lam (List.replicate ps.length .top) (eraseToDyn body)
  | .recLam sig bodies idx pArgs =>
    .recLam (sig.map normRecSig) (eraseToDynList bodies) idx (pArgs.map normPolyArg)
  | .letrec sig bodies body =>
    .letrec (sig.map normRecSig) (eraseToDynList bodies) (eraseToDyn body)
  | .methVal selfTy fnBody => .methVal (normSelfTy selfTy) (eraseToDyn fnBody)
  | .tyLam body => .tyLam (eraseToDyn body)
  | .tyApp e _ => .tyApp (eraseToDyn e) .top
  | .keyLam _ body => .keyLam [] (eraseToDyn body)
  | .keyApp e _ => .keyApp (eraseToDyn e) (.lit "")
  | .rowLam _ body => .rowLam [] (eraseToDyn body)
  | .rowApp e _ => .rowApp (eraseToDyn e) (.mk [] .closed false)
  | .fold _ e => .fold .top (eraseToDyn e)
  | .unfold e => .unfold (eraseToDyn e)
  | .tuple alloc es => .tuple (normOptAlloc alloc) (eraseToDynList es)
  | .tupleGet e idx => .tupleGet (eraseToDyn e) idx
  | .record alloc fs => .record (normOptAlloc alloc) (eraseToDynFields fs)
  | .recExtend base updates => .recExtend (eraseToDyn base) (eraseToDynFields updates)
  | .instFields e insts => .instFields (eraseToDyn e) (insts.map normFieldInst)
  | .getField e k => .getField (eraseToDyn e) k
  | .getFieldDirect e k => .getFieldDirect (eraseToDyn e) k
  | .rowLit alloc fs => .rowLit (normOptAlloc alloc) (eraseToDynFields fs)
  | .rowLit1 col val => .rowLit1 (eraseToDyn col) (eraseToDyn val)
  | .rowGet row col => .rowGet (eraseToDyn row) (eraseToDyn col)
  | .rowHas row col => .rowHas (eraseToDyn row) (eraseToDyn col)
  | .rowColCount row => .rowColCount (eraseToDyn row)
  | .rowColNameN row idx => .rowColNameN (eraseToDyn row) (eraseToDyn idx)
  | .tableLit alloc cols _ rows => .tableLit (normOptAlloc alloc) cols [] (eraseToDynRows rows)
  | .tableEmpty1 col _ => .tableEmpty1 (eraseToDyn col) .top
  | .tableEmptyFromRow row => .tableEmptyFromRow (eraseToDyn row)
  | .tableLen tbl => .tableLen (eraseToDyn tbl)
  | .tableColCount tbl => .tableColCount (eraseToDyn tbl)
  | .tableColNameN tbl idx => .tableColNameN (eraseToDyn tbl) (eraseToDyn idx)
  | .tableRowN tbl idx => .tableRowN (eraseToDyn tbl) (eraseToDyn idx)
  | .tableCell tbl rowIdx col => .tableCell (eraseToDyn tbl) (eraseToDyn rowIdx) (eraseToDyn col)
  | .tableCellIndex tbl rowIdx colIdx => .tableCellIndex (eraseToDyn tbl) (eraseToDyn rowIdx) (eraseToDyn colIdx)
  | .tableRow tbl args => .tableRow (eraseToDyn tbl) (eraseToDynList args)
  | .tableEmpty tbl => .tableEmpty (eraseToDyn tbl)
  | .tableAddRow tbl row => .tableAddRow (eraseToDyn tbl) (eraseToDyn row)
  | .tableStack t1 t2 => .tableStack (eraseToDyn t1) (eraseToDyn t2)
  | .tableHConcat t1 t2 => .tableHConcat (eraseToDyn t1) (eraseToDyn t2)
  | .tableReplaceCol tbl col valsTbl => .tableReplaceCol (eraseToDyn tbl) (eraseToDyn col) (eraseToDyn valsTbl)
  | .tableDrop tbl col => .tableDrop (eraseToDyn tbl) (eraseToDyn col)
  | .tableRename tbl oldCol newCol => .tableRename (eraseToDyn tbl) (eraseToDyn oldCol) (eraseToDyn newCol)
  | .tableSelect tbl colsExprs => .tableSelect (eraseToDyn tbl) (eraseToDynList colsExprs)
  | .refVal loc => .refVal loc
  | .allocRef _ init => .allocRef .top (eraseToDyn init)
  | .allocUninit _ => .allocUninit .top
  | .deref e => .deref (eraseToDyn e)
  | .setRef r v => .setRef (eraseToDyn r) (eraseToDyn v)
  | .arrVal loc => .arrVal loc
  | .rawArrayLit _ elems => .rawArrayLit .top (eraseToDynList elems)
  | .rawArrayOf _ init count => .rawArrayOf .top (eraseToDyn init) (eraseToDyn count)
  | .rawArrayGet arr idx => .rawArrayGet (eraseToDyn arr) (eraseToDyn idx)
  | .rawArraySet arr idx val => .rawArraySet (eraseToDyn arr) (eraseToDyn idx) (eraseToDyn val)
  | .rawArrayLen arr => .rawArrayLen (eraseToDyn arr)
  | .adtCtor adtId varIdx _ alloc args => .adtCtor adtId varIdx [] (normOptAlloc alloc) (eraseToDynList args)
  | .cases_ adtId _ _ scrut branches elseBr =>
    .cases_ adtId [] .top (eraseToDyn scrut) (eraseToDynBranches branches) (eraseToDynOpt elseBr)
  | .isAdt adtId e => .isAdt adtId (eraseToDyn e)
  | .isVariant adtId varIdx e => .isVariant adtId varIdx (eraseToDyn e)
  | .asTag tag s e => .asTag tag (eraseToDyn s) (eraseToDyn e)
  | .app fn args => .app (eraseToDyn fn) (eraseToDynList args)
  | .primApp p args => .primApp p (eraseToDynList args)
  | .eqStep sId rId mId args => .eqStep sId rId mId (eraseToDynList args)
  | .let_ _ val body => .let_ .top (eraseToDyn val) (eraseToDyn body)
  | .if_ c t e => .if_ (eraseToDyn c) (eraseToDyn t) (eraseToDyn e)
  | .seq e1 e2 => .seq (eraseToDyn e1) (eraseToDyn e2)
  | .sub e _ => .sub (eraseToDyn e) .top
  | .tryCatch b h => .tryCatch (eraseToDyn b) (eraseToDyn h)
  | .raise e => .raise (eraseToDyn e)
  | .refineCast _ lbl val cond => .refineCast .top lbl (eraseToDyn val) (eraseToDyn cond)
  | .refineCheck _ lbl val cond => .refineCheck .top lbl (eraseToDyn val) (eraseToDyn cond)

def eraseToDynList : List Expr → List Expr
  | [] => []
  | e :: es => eraseToDyn e :: eraseToDynList es

def eraseToDynFields : List (PString × Expr) → List (PString × Expr)
  | [] => []
  | (k, e) :: fs => (k, eraseToDyn e) :: eraseToDynFields fs

def eraseToDynRows : List (List Expr) → List (List Expr)
  | [] => []
  | r :: rs => eraseToDynList r :: eraseToDynRows rs

def eraseToDynBranches : List (Nat × Expr) → List (Nat × Expr)
  | [] => []
  | (vi, b) :: bs => (vi, eraseToDyn b) :: eraseToDynBranches bs

def eraseToDynOpt : Option Expr → Option Expr
  | none => none
  | some e => some (eraseToDyn e)
end

def dynDefs (D : Defs) : Defs :=
  D.map (fun d => { ty := .top, body := eraseToDyn d.body })

def isNonTvarTy : Ty → Bool
  | .tvar _ => false
  | _ => true

mutual
def noTvarSelf : Expr → Bool
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => true
  | .methVal selfTy fnBody => isNonTvarTy selfTy && noTvarSelf fnBody
  | .lam _ b | .tyLam b | .keyLam _ b | .rowLam _ b | .fold _ b | .unfold b
  | .tyApp b _ | .keyApp b _ | .rowApp b _ | .tupleGet b _ | .instFields b _
  | .getField b _ | .getFieldDirect b _ | .rowColCount b | .tableEmpty1 b _
  | .tableEmptyFromRow b | .tableLen b | .tableColCount b | .tableEmpty b
  | .allocRef _ b | .deref b | .rawArrayLen b | .isAdt _ b | .isVariant _ _ b
  | .sub b _ | .raise b => noTvarSelf b
  | .recLam _ bodies _ _ => noTvarSelfList bodies
  | .letrec _ bodies body => noTvarSelfList bodies && noTvarSelf body
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    noTvarSelfList es
  | .record _ fs | .rowLit _ fs => noTvarSelfFields fs
  | .recExtend base updates => noTvarSelf base && noTvarSelfFields updates
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    noTvarSelf a && noTvarSelf b
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    noTvarSelf a && noTvarSelf b && noTvarSelf c
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    noTvarSelf tbl && noTvarSelfList args
  | .tableLit _ _ _ rows => noTvarSelfRows rows
  | .cases_ _ _ _ scrut branches elseBr =>
    noTvarSelf scrut && noTvarSelfBranches branches && noTvarSelfOpt elseBr

def noTvarSelfList : List Expr → Bool
  | [] => true
  | e :: es => noTvarSelf e && noTvarSelfList es

def noTvarSelfFields : List (PString × Expr) → Bool
  | [] => true
  | (_, e) :: fs => noTvarSelf e && noTvarSelfFields fs

def noTvarSelfRows : List (List Expr) → Bool
  | [] => true
  | r :: rs => noTvarSelfList r && noTvarSelfRows rs

def noTvarSelfBranches : List (Nat × Expr) → Bool
  | [] => true
  | (_, b) :: bs => noTvarSelf b && noTvarSelfBranches bs

def noTvarSelfOpt : Option Expr → Bool
  | none => true
  | some e => noTvarSelf e
end

def DefsNoTvarSelfOn (D : Defs) (defPure : Nat → Bool) : Prop :=
  ∀ idx, defPure idx = true → ∃ d, D[idx]? = some d ∧ noTvarSelf d.body = true

private theorem normOptAlloc_idem (o : Option Nat) : normOptAlloc (normOptAlloc o) = normOptAlloc o := by
  cases o <;> rfl

private theorem normSelfTy_idem (t : Ty) : normSelfTy (normSelfTy t) = normSelfTy t := by
  cases t <;> rfl

private theorem normPolyBinder_idem (b : PolyBinder) : normPolyBinder (normPolyBinder b) = normPolyBinder b := by
  cases b <;> rfl

private theorem normPolyArg_idem (a : PolyArg) : normPolyArg (normPolyArg a) = normPolyArg a := by
  cases a <;> rfl

private theorem normRecSig_idem (s : RecSig) : normRecSig (normRecSig s) = normRecSig s := by
  rcases s with ⟨pbs, ps, _⟩
  simp [normRecSig, List.map_map, Function.comp_def, normPolyBinder_idem]

private theorem normFieldInst_idem (fi : FieldPolyInst) : normFieldInst (normFieldInst fi) = normFieldInst fi := by
  rcases fi with ⟨k, pas, ps⟩
  simp [normFieldInst, List.map_map, Function.comp_def, normPolyArg_idem]

mutual
theorem eraseToDyn_idem : ∀ (e : Expr), eraseToDyn (eraseToDyn e) = eraseToDyn e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .lam ps b => by simp [eraseToDyn, eraseToDyn_idem b]
  | .recLam sig bs idx pas => by
    simp [eraseToDyn, List.map_map, Function.comp_def, normRecSig_idem, normPolyArg_idem, eraseToDynList_idem bs]
  | .letrec sig bs b => by
    simp [eraseToDyn, List.map_map, Function.comp_def, normRecSig_idem, eraseToDynList_idem bs, eraseToDyn_idem b]
  | .methVal st b => by simp [eraseToDyn, normSelfTy_idem, eraseToDyn_idem b]
  | .instFields x is_ => by
    simp [eraseToDyn, List.map_map, Function.comp_def, normFieldInst_idem, eraseToDyn_idem x]
  | .tyLam x | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => by simp [eraseToDyn, eraseToDyn_idem x]
  | .tuple al es => by simp [eraseToDyn, normOptAlloc_idem, eraseToDynList_idem es]
  | .adtCtor a v _ al es => by simp [eraseToDyn, normOptAlloc_idem, eraseToDynList_idem es]
  | .rawArrayLit _ es | .primApp _ es | .eqStep _ _ _ es => by simp [eraseToDyn, eraseToDynList_idem es]
  | .record al fs | .rowLit al fs => by simp [eraseToDyn, normOptAlloc_idem, eraseToDynFields_idem fs]
  | .recExtend base upd => by simp [eraseToDyn, eraseToDyn_idem base, eraseToDynFields_idem upd]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    by simp [eraseToDyn, eraseToDyn_idem a, eraseToDyn_idem b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    by simp [eraseToDyn, eraseToDyn_idem a, eraseToDyn_idem b, eraseToDyn_idem c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    by simp [eraseToDyn, eraseToDyn_idem tbl, eraseToDynList_idem args]
  | .tableLit al cs _ rs => by simp [eraseToDyn, normOptAlloc_idem, eraseToDynRows_idem rs]
  | .cases_ a _ _ s brs eb =>
    by simp [eraseToDyn, eraseToDyn_idem s, eraseToDynBranches_idem brs, eraseToDynOpt_idem eb]

theorem eraseToDynList_idem : ∀ (es : List Expr), eraseToDynList (eraseToDynList es) = eraseToDynList es
  | [] => rfl
  | e :: es => by simp [eraseToDynList, eraseToDyn_idem e, eraseToDynList_idem es]

theorem eraseToDynFields_idem : ∀ (fs : List (PString × Expr)), eraseToDynFields (eraseToDynFields fs) = eraseToDynFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [eraseToDynFields, eraseToDyn_idem e, eraseToDynFields_idem fs]

theorem eraseToDynRows_idem : ∀ (rs : List (List Expr)), eraseToDynRows (eraseToDynRows rs) = eraseToDynRows rs
  | [] => rfl
  | r :: rs => by simp [eraseToDynRows, eraseToDynList_idem r, eraseToDynRows_idem rs]

theorem eraseToDynBranches_idem : ∀ (bs : List (Nat × Expr)), eraseToDynBranches (eraseToDynBranches bs) = eraseToDynBranches bs
  | [] => rfl
  | (_, b) :: bs => by simp [eraseToDynBranches, eraseToDyn_idem b, eraseToDynBranches_idem bs]

theorem eraseToDynOpt_idem : ∀ (o : Option Expr), eraseToDynOpt (eraseToDynOpt o) = eraseToDynOpt o
  | none => rfl
  | some e => by simp [eraseToDynOpt, eraseToDyn_idem e]
end

theorem dynDefs_idem (D : Defs) : dynDefs (dynDefs D) = dynDefs D := by
  simp [dynDefs, List.map_map, Function.comp_def, eraseToDyn_idem]

theorem eraseToDynList_eq_map (es : List Expr) : eraseToDynList es = es.map eraseToDyn := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [eraseToDynList, ih]

theorem eraseToDynList_length (es : List Expr) : (eraseToDynList es).length = es.length := by
  rw [eraseToDynList_eq_map, List.length_map]

theorem eraseToDynList_append (xs ys : List Expr) :
    eraseToDynList (xs ++ ys) = eraseToDynList xs ++ eraseToDynList ys := by
  simp [eraseToDynList_eq_map]

theorem eraseToDynFields_fst (fs : List (PString × Expr)) :
    (eraseToDynFields fs).map Prod.fst = fs.map Prod.fst := by
  induction fs with
  | nil => rfl
  | cons p fs ih => rcases p with ⟨k, _⟩; simp [eraseToDynFields, ih]

theorem eraseToDynFields_snd (fs : List (PString × Expr)) :
    (eraseToDynFields fs).map Prod.snd = eraseToDynList (fs.map Prod.snd) := by
  induction fs with
  | nil => rfl
  | cons p fs ih => rcases p with ⟨_, _⟩; simp [eraseToDynFields, eraseToDynList, ih]

theorem eraseToDynFields_length (fs : List (PString × Expr)) : (eraseToDynFields fs).length = fs.length := by
  induction fs with
  | nil => rfl
  | cons _ fs ih => simp [eraseToDynFields, ih]

theorem eraseToDynFields_append (xs ys : List (PString × Expr)) :
    eraseToDynFields (xs ++ ys) = eraseToDynFields xs ++ eraseToDynFields ys := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨_, _⟩; simp [eraseToDynFields, ih]

theorem eraseToDynRows_length (rs : List (List Expr)) : (eraseToDynRows rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons _ rs ih => simp [eraseToDynRows, ih]

theorem eraseToDynRows_append (xs ys : List (List Expr)) :
    eraseToDynRows (xs ++ ys) = eraseToDynRows xs ++ eraseToDynRows ys := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp [eraseToDynRows, ih]

mutual
theorem isVal_eraseToDyn : ∀ (e : Expr), isVal (eraseToDyn e) = isVal e
  | .lit _ | .lam _ _ | .recLam _ _ _ _ | .methVal _ _ | .tyLam _ | .keyLam _ _ | .rowLam _ _
  | .refVal _ | .arrVal _ => rfl
  | .fold _ x => isVal_eraseToDyn x
  | .tuple al es => by cases al <;> simp [eraseToDyn, normOptAlloc, isVal, isValList_eraseToDyn es]
  | .record al fs | .rowLit al fs => by
    cases al <;> simp [eraseToDyn, normOptAlloc, isVal, isValFields_eraseToDyn fs]
  | .tableLit al _ _ rs => by
    cases al <;> simp [eraseToDyn, normOptAlloc, isVal, isValRows_eraseToDyn rs]
  | .adtCtor _ _ _ al es => by
    cases al <;> simp [eraseToDyn, normOptAlloc, isVal, isValList_eraseToDyn es]
  | .bvar _ | .gvar _ | .letrec _ _ _ | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _
  | .tupleGet _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _ | .tableColNameN _ _
  | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _ | .tableRow _ _ | .tableEmpty _
  | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _ | .tableReplaceCol _ _ _
  | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem isValList_eraseToDyn : ∀ (es : List Expr), isValList (eraseToDynList es) = isValList es
  | [] => rfl
  | e :: es => by simp [eraseToDynList, isValList, isVal_eraseToDyn e, isValList_eraseToDyn es]

theorem isValFields_eraseToDyn : ∀ (fs : List (PString × Expr)), isValFields (eraseToDynFields fs) = isValFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [eraseToDynFields, isValFields, isVal_eraseToDyn e, isValFields_eraseToDyn fs]

theorem isValRows_eraseToDyn : ∀ (rs : List (List Expr)), isValRows (eraseToDynRows rs) = isValRows rs
  | [] => rfl
  | r :: rs => by simp [eraseToDynRows, isValRows, isValList_eraseToDyn r, isValRows_eraseToDyn rs]
end

theorem peelWrappers_eraseToDyn : ∀ (e : Expr), peelWrappers (eraseToDyn e) = eraseToDyn (peelWrappers e)
  | .fold _ x | .tyLam x | .keyLam _ x | .rowLam _ x => peelWrappers_eraseToDyn x
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _ | .tuple _ _ | .tupleGet _ _
  | .record _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem peelFold_eraseToDyn : ∀ (e : Expr), peelFold (eraseToDyn e) = eraseToDyn (peelFold e)
  | .fold _ x => peelFold_eraseToDyn x
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyLam _ | .tyApp _ _ | .keyLam _ _ | .keyApp _ _ | .rowLam _ _ | .rowApp _ _ | .unfold _
  | .tuple _ _ | .tupleGet _ _ | .record _ _ | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit _ _ | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableLit _ _ _ _ | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .adtCtor _ _ _ _ _ | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem isFuncVal_eraseToDyn (v : Expr) : isFuncVal (eraseToDyn v) = isFuncVal v := by
  unfold isFuncVal
  rw [peelWrappers_eraseToDyn]
  cases peelWrappers v <;> rfl

theorem isMethVal_eraseToDyn (v : Expr) : isMethVal (eraseToDyn v) = isMethVal v := by
  unfold isMethVal
  rw [peelWrappers_eraseToDyn]
  cases peelWrappers v <;> rfl

mutual
theorem valDepth_eraseToDyn : ∀ (e : Expr), valDepth (eraseToDyn e) = valDepth e
  | .fold _ x | .tyLam x | .keyLam _ x | .rowLam _ x => by simp [eraseToDyn, valDepth, valDepth_eraseToDyn x]
  | .tuple _ es | .adtCtor _ _ _ _ es => by simp [eraseToDyn, valDepth, valDepthList_eraseToDyn es]
  | .record _ fs | .rowLit _ fs => by simp [eraseToDyn, valDepth, valDepthFields_eraseToDyn fs]
  | .tableLit _ _ _ rs => by simp [eraseToDyn, valDepth, valDepthRows_eraseToDyn rs]
  | .bvar _ | .gvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .letrec _ _ _ | .methVal _ _
  | .tyApp _ _ | .keyApp _ _ | .rowApp _ _ | .unfold _ | .tupleGet _ _
  | .recExtend _ _ | .instFields _ _ | .getField _ _ | .getFieldDirect _ _
  | .rowLit1 _ _ | .rowGet _ _ | .rowHas _ _ | .rowColCount _ | .rowColNameN _ _
  | .tableEmpty1 _ _ | .tableEmptyFromRow _ | .tableLen _ | .tableColCount _
  | .tableColNameN _ _ | .tableRowN _ _ | .tableCell _ _ _ | .tableCellIndex _ _ _
  | .tableRow _ _ | .tableEmpty _ | .tableAddRow _ _ | .tableStack _ _ | .tableHConcat _ _
  | .tableReplaceCol _ _ _ | .tableDrop _ _ | .tableRename _ _ _ | .tableSelect _ _
  | .refVal _ | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .arrVal _ | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .cases_ _ _ _ _ _ _ | .isAdt _ _ | .isVariant _ _ _ | .asTag _ _ _
  | .app _ _ | .primApp _ _ | .eqStep _ _ _ _ | .let_ _ _ _ | .if_ _ _ _ | .seq _ _
  | .sub _ _ | .tryCatch _ _ | .raise _ | .refineCast _ _ _ _ | .refineCheck _ _ _ _ => rfl

theorem valDepthList_eraseToDyn : ∀ (es : List Expr), valDepthList (eraseToDynList es) = valDepthList es
  | [] => rfl
  | e :: es => by simp [eraseToDynList, valDepthList, valDepth_eraseToDyn e, valDepthList_eraseToDyn es]

theorem valDepthFields_eraseToDyn : ∀ (fs : List (PString × Expr)), valDepthFields (eraseToDynFields fs) = valDepthFields fs
  | [] => rfl
  | (_, e) :: fs => by simp [eraseToDynFields, valDepthFields, valDepth_eraseToDyn e, valDepthFields_eraseToDyn fs]

theorem valDepthRows_eraseToDyn : ∀ (rs : List (List Expr)), valDepthRows (eraseToDynRows rs) = valDepthRows rs
  | [] => rfl
  | r :: rs => by simp [eraseToDynRows, valDepthRows, valDepthList_eraseToDyn r, valDepthRows_eraseToDyn rs]
end

mutual
theorem exprStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (e : Expr), exprStoreFreeParam allowLoc defPure (eraseToDyn e) = exprStoreFreeParam allowLoc defPure e
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ => rfl
  | .primApp _ es => by simp [eraseToDyn, exprStoreFreeParam, exprListStoreFreeParam_eraseToDyn allowLoc defPure es]
  | .lam _ x | .methVal _ x | .tyLam x | .keyLam _ x | .rowLam _ x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .fold _ x | .unfold x
  | .tupleGet x _ | .instFields x _ | .getField x _ | .getFieldDirect x _
  | .rowColCount x | .tableEmpty1 x _ | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .isAdt _ x | .isVariant _ _ x | .sub x _ | .raise x =>
    exprStoreFreeParam_eraseToDyn allowLoc defPure x
  | .recLam _ bs _ _ => exprListStoreFreeParam_eraseToDyn allowLoc defPure bs
  | .letrec _ bs b => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprListStoreFreeParam_eraseToDyn allowLoc defPure bs,
      exprStoreFreeParam_eraseToDyn allowLoc defPure b]
  | .tuple _ es | .adtCtor _ _ _ _ es => exprListStoreFreeParam_eraseToDyn allowLoc defPure es
  | .record _ fs | .rowLit _ fs => exprFieldsStoreFreeParam_eraseToDyn allowLoc defPure fs
  | .recExtend base upd => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure base,
      exprFieldsStoreFreeParam_eraseToDyn allowLoc defPure upd]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .asTag _ a b | .let_ _ a b | .seq a b | .refineCast _ _ a b | .refineCheck _ _ a b => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure a,
      exprStoreFreeParam_eraseToDyn allowLoc defPure b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c | .if_ a b c => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure a,
      exprStoreFreeParam_eraseToDyn allowLoc defPure b,
      exprStoreFreeParam_eraseToDyn allowLoc defPure c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure tbl,
      exprListStoreFreeParam_eraseToDyn allowLoc defPure args]
  | .tableLit _ _ _ rs => exprRowsStoreFreeParam_eraseToDyn allowLoc defPure rs
  | .cases_ _ _ _ s brs eb => by
    simp [eraseToDyn, exprStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure s,
      exprBranchesStoreFreeParam_eraseToDyn allowLoc defPure brs,
      exprOptStoreFreeParam_eraseToDyn allowLoc defPure eb]

theorem exprListStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (es : List Expr), exprListStoreFreeParam allowLoc defPure (eraseToDynList es) = exprListStoreFreeParam allowLoc defPure es
  | [] => rfl
  | e :: es => by
    simp [eraseToDynList, exprListStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure e,
      exprListStoreFreeParam_eraseToDyn allowLoc defPure es]

theorem exprFieldsStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (fs : List (PString × Expr)),
      exprFieldsStoreFreeParam allowLoc defPure (eraseToDynFields fs) = exprFieldsStoreFreeParam allowLoc defPure fs
  | [] => rfl
  | (_, e) :: fs => by
    simp [eraseToDynFields, exprFieldsStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure e,
      exprFieldsStoreFreeParam_eraseToDyn allowLoc defPure fs]

theorem exprRowsStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (rs : List (List Expr)),
      exprRowsStoreFreeParam allowLoc defPure (eraseToDynRows rs) = exprRowsStoreFreeParam allowLoc defPure rs
  | [] => rfl
  | r :: rs => by
    simp [eraseToDynRows, exprRowsStoreFreeParam,
      exprListStoreFreeParam_eraseToDyn allowLoc defPure r,
      exprRowsStoreFreeParam_eraseToDyn allowLoc defPure rs]

theorem exprBranchesStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (bs : List (Nat × Expr)),
      exprBranchesStoreFreeParam allowLoc defPure (eraseToDynBranches bs) = exprBranchesStoreFreeParam allowLoc defPure bs
  | [] => rfl
  | (_, b) :: bs => by
    simp [eraseToDynBranches, exprBranchesStoreFreeParam,
      exprStoreFreeParam_eraseToDyn allowLoc defPure b,
      exprBranchesStoreFreeParam_eraseToDyn allowLoc defPure bs]

theorem exprOptStoreFreeParam_eraseToDyn (allowLoc : Bool) (defPure : Nat → Bool) :
    ∀ (o : Option Expr),
      exprOptStoreFreeParam allowLoc defPure (eraseToDynOpt o) = exprOptStoreFreeParam allowLoc defPure o
  | none => rfl
  | some e => exprStoreFreeParam_eraseToDyn allowLoc defPure e
end

theorem exprStoreFreeGiven_eraseToDyn (defPure : Nat → Bool) (e : Expr) :
    exprStoreFreeGiven defPure (eraseToDyn e) = exprStoreFreeGiven defPure e := by
  rw [← exprStoreFreeParam_false_eq, ← exprStoreFreeParam_false_eq]
  exact exprStoreFreeParam_eraseToDyn false defPure e

theorem defsStoreFreeOn_dynDefs {D : Defs} {defPure : Nat → Bool} (h : DefsStoreFreeOn D defPure) :
    DefsStoreFreeOn (dynDefs D) defPure := by
  intro idx hIdx
  obtain ⟨d, hd, hbody⟩ := h idx hIdx
  refine ⟨{ ty := .top, body := eraseToDyn d.body }, ?_, ?_⟩
  · simp [dynDefs, hd]
  · dsimp only
    rw [exprStoreFreeGiven_eraseToDyn]
    exact hbody

mutual
theorem noTvarSelf_eraseToDyn : ∀ (e : Expr), noTvarSelf (eraseToDyn e) = true
  | .bvar _ | .gvar _ | .lit _ | .refVal _ | .arrVal _ | .allocUninit _ => rfl
  | .methVal selfTy b => by
    have hst : isNonTvarTy (normSelfTy selfTy) = true := by cases selfTy <;> rfl
    simp [eraseToDyn, noTvarSelf, hst, noTvarSelf_eraseToDyn b]
  | .lam _ x | .tyLam x | .keyLam _ x | .rowLam _ x | .fold _ x | .unfold x
  | .tyApp x _ | .keyApp x _ | .rowApp x _ | .tupleGet x _ | .instFields x _
  | .getField x _ | .getFieldDirect x _ | .rowColCount x | .tableEmpty1 x _
  | .tableEmptyFromRow x | .tableLen x | .tableColCount x | .tableEmpty x
  | .allocRef _ x | .deref x | .rawArrayLen x | .isAdt _ x | .isVariant _ _ x
  | .sub x _ | .raise x => noTvarSelf_eraseToDyn x
  | .recLam _ bs _ _ => noTvarSelfList_eraseToDyn bs
  | .letrec _ bs b => by simp [eraseToDyn, noTvarSelf, noTvarSelfList_eraseToDyn bs, noTvarSelf_eraseToDyn b]
  | .tuple _ es | .rawArrayLit _ es | .adtCtor _ _ _ _ es | .primApp _ es | .eqStep _ _ _ es =>
    noTvarSelfList_eraseToDyn es
  | .record _ fs | .rowLit _ fs => noTvarSelfFields_eraseToDyn fs
  | .recExtend base upd => by simp [eraseToDyn, noTvarSelf, noTvarSelf_eraseToDyn base, noTvarSelfFields_eraseToDyn upd]
  | .rowLit1 a b | .rowGet a b | .rowHas a b | .rowColNameN a b
  | .tableColNameN a b | .tableRowN a b | .tableAddRow a b | .tableStack a b | .tableHConcat a b
  | .tableDrop a b | .setRef a b | .rawArrayOf _ a b | .rawArrayGet a b
  | .asTag _ a b | .let_ _ a b | .seq a b | .tryCatch a b | .refineCast _ _ a b | .refineCheck _ _ a b =>
    by simp [eraseToDyn, noTvarSelf, noTvarSelf_eraseToDyn a, noTvarSelf_eraseToDyn b]
  | .tableCell a b c | .tableCellIndex a b c | .tableReplaceCol a b c | .tableRename a b c
  | .rawArraySet a b c | .if_ a b c =>
    by simp [eraseToDyn, noTvarSelf, noTvarSelf_eraseToDyn a, noTvarSelf_eraseToDyn b, noTvarSelf_eraseToDyn c]
  | .tableRow tbl args | .tableSelect tbl args | .app tbl args =>
    by simp [eraseToDyn, noTvarSelf, noTvarSelf_eraseToDyn tbl, noTvarSelfList_eraseToDyn args]
  | .tableLit _ _ _ rs => noTvarSelfRows_eraseToDyn rs
  | .cases_ _ _ _ s brs eb =>
    by simp [eraseToDyn, noTvarSelf, noTvarSelf_eraseToDyn s, noTvarSelfBranches_eraseToDyn brs, noTvarSelfOpt_eraseToDyn eb]

theorem noTvarSelfList_eraseToDyn : ∀ (es : List Expr), noTvarSelfList (eraseToDynList es) = true
  | [] => rfl
  | e :: es => by simp [eraseToDynList, noTvarSelfList, noTvarSelf_eraseToDyn e, noTvarSelfList_eraseToDyn es]

theorem noTvarSelfFields_eraseToDyn : ∀ (fs : List (PString × Expr)), noTvarSelfFields (eraseToDynFields fs) = true
  | [] => rfl
  | (_, e) :: fs => by simp [eraseToDynFields, noTvarSelfFields, noTvarSelf_eraseToDyn e, noTvarSelfFields_eraseToDyn fs]

theorem noTvarSelfRows_eraseToDyn : ∀ (rs : List (List Expr)), noTvarSelfRows (eraseToDynRows rs) = true
  | [] => rfl
  | r :: rs => by simp [eraseToDynRows, noTvarSelfRows, noTvarSelfList_eraseToDyn r, noTvarSelfRows_eraseToDyn rs]

theorem noTvarSelfBranches_eraseToDyn : ∀ (bs : List (Nat × Expr)), noTvarSelfBranches (eraseToDynBranches bs) = true
  | [] => rfl
  | (_, b) :: bs => by simp [eraseToDynBranches, noTvarSelfBranches, noTvarSelf_eraseToDyn b, noTvarSelfBranches_eraseToDyn bs]

theorem noTvarSelfOpt_eraseToDyn : ∀ (o : Option Expr), noTvarSelfOpt (eraseToDynOpt o) = true
  | none => rfl
  | some e => noTvarSelf_eraseToDyn e
end

private theorem renamePolyBinders_map_norm :
    ∀ (pbs : List PolyBinder) (ρK : Nat → Nat),
      (renamePolyBinders ρK pbs).map normPolyBinder = pbs.map normPolyBinder
  | [], _ => rfl
  | .ty :: bs, ρK => congrArg (PolyBinder.ty :: ·) (renamePolyBinders_map_norm bs ρK)
  | .key _ :: bs, ρK => congrArg (PolyBinder.key [] :: ·) (renamePolyBinders_map_norm bs (liftTyRen 1 ρK))
  | .row _ :: bs, ρK => congrArg (PolyBinder.row [] :: ·) (renamePolyBinders_map_norm bs ρK)

private theorem substPolyBinders_map_norm :
    ∀ (pbs : List PolyBinder) (σK : Nat → ColKey),
      (substPolyBinders σK pbs).map normPolyBinder = pbs.map normPolyBinder
  | [], _ => rfl
  | .ty :: bs, σK => congrArg (PolyBinder.ty :: ·) (substPolyBinders_map_norm bs σK)
  | .key _ :: bs, σK => congrArg (PolyBinder.key [] :: ·) (substPolyBinders_map_norm bs (liftKeySubstAll 1 σK))
  | .row _ :: bs, σK => congrArg (PolyBinder.row [] :: ·) (substPolyBinders_map_norm bs σK)

private theorem renameAllList_len (ρT ρK ρR : Nat → Nat) :
    ∀ (ts : List Ty), (renameAllList ρT ρK ρR ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (renameAllList_len ρT ρK ρR ts)

private theorem substAllList_len (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (ts : List Ty), (substAllList σT σK σR ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (substAllList_len σT σK σR ts)

private theorem renameAllSig_map_norm (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig), (renameAllSig ρT ρK ρR sig).map normRecSig = sig.map normRecSig
  | [] => rfl
  | (pbs, ps, rt) :: ss => by
    dsimp only [renameAllSig, List.map]
    rcases liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [normRecSig, renamePolyBinders_map_norm, renameAllList_len, renameAllSig_map_norm ρT ρK ρR ss]

private theorem substAllSig_map_norm (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (sig : List RecSig), (substAllSig σT σK σR sig).map normRecSig = sig.map normRecSig
  | [] => rfl
  | (pbs, ps, rt) :: ss => by
    dsimp only [substAllSig, List.map]
    rcases liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    simp [normRecSig, substPolyBinders_map_norm, substAllList_len, substAllSig_map_norm σT σK σR ss]

private theorem renamePolyArgs_map_norm (ρT ρK ρR : Nat → Nat) :
    ∀ (pas : List PolyArg), (renamePolyArgs ρT ρK ρR pas).map normPolyArg = pas.map normPolyArg
  | [] => rfl
  | .ty _ :: rest | .key _ :: rest | .row _ :: rest => by
    simp [renamePolyArgs, normPolyArg, renamePolyArgs_map_norm ρT ρK ρR rest]

private theorem substPolyArgs_map_norm (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (pas : List PolyArg), (substPolyArgs σT σK σR pas).map normPolyArg = pas.map normPolyArg
  | [] => rfl
  | .ty _ :: rest | .key _ :: rest | .row _ :: rest => by
    simp [substPolyArgs, normPolyArg, substPolyArgs_map_norm σT σK σR rest]

private theorem renameFieldInsts_map_norm (ρT ρK ρR : Nat → Nat) :
    ∀ (is_ : List FieldPolyInst), (renameFieldInsts ρT ρK ρR is_).map normFieldInst = is_.map normFieldInst
  | [] => rfl
  | (k, pas, ps) :: rest => by
    simp [renameFieldInsts, normFieldInst, renamePolyArgs_map_norm, renameAllList_len,
      renameFieldInsts_map_norm ρT ρK ρR rest]

private theorem substFieldInsts_map_norm (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema) :
    ∀ (is_ : List FieldPolyInst), (substFieldInsts σT σK σR is_).map normFieldInst = is_.map normFieldInst
  | [] => rfl
  | (k, pas, ps) :: rest => by
    simp [substFieldInsts, normFieldInst, substPolyArgs_map_norm, substAllList_len,
      substFieldInsts_map_norm σT σK σR rest]

private theorem normSelfTy_renameAll (ρT ρK ρR : Nat → Nat) (t : Ty) :
    normSelfTy (renameAll ρT ρK ρR t) = normSelfTy t := by
  cases t <;> rfl

private theorem isNonTvarTy_renameAll (ρT ρK ρR : Nat → Nat) (t : Ty) :
    isNonTvarTy (renameAll ρT ρK ρR t) = isNonTvarTy t := by
  cases t <;> rfl

private theorem isNonTvarTy_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    {t : Ty} (h : isNonTvarTy t = true) :
    isNonTvarTy (substAll σT σK σR t) = true := by
  cases t <;> simp [isNonTvarTy, substAll] at h ⊢

private theorem normSelfTy_substAll (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema)
    {t : Ty} (h : isNonTvarTy t = true) :
    normSelfTy (substAll σT σK σR t) = normSelfTy t := by
  cases t <;> simp [isNonTvarTy, normSelfTy, substAll] at h ⊢

mutual
theorem eraseToDyn_renameAllExpr :
    ∀ (e : Expr) (ρT ρK ρR : Nat → Nat), eraseToDyn (renameAllExpr ρT ρK ρR e) = eraseToDyn e
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lit _, _, _, _
  | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit _, _, _, _ => rfl
  | .lam ps b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, renameAllList_len, eraseToDyn_renameAllExpr b ρT ρK ρR]
  | .recLam sig bs idx pas, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, renameAllSig_map_norm, renamePolyArgs_map_norm,
      eraseToDynList_renameAllBodies bs sig ρT ρK ρR]
  | .letrec sig bs b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, renameAllSig_map_norm,
      eraseToDynList_renameAllBodies bs sig ρT ρK ρR, eraseToDyn_renameAllExpr b ρT ρK ρR]
  | .methVal st b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, normSelfTy_renameAll, eraseToDyn_renameAllExpr b ρT ρK ρR]
  | .tyLam b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr b (liftTyRen 1 ρT) ρK ρR]
  | .keyLam _ b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr b ρT (liftTyRen 1 ρK) ρR]
  | .rowLam _ b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr b ρT ρK (liftTyRen 1 ρR)]
  | .instFields x is_, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, renameFieldInsts_map_norm, eraseToDyn_renameAllExpr x ρT ρK ρR]
  | .tyApp x _, ρT, ρK, ρR | .keyApp x _, ρT, ρK, ρR | .rowApp x _, ρT, ρK, ρR
  | .fold _ x, ρT, ρK, ρR | .unfold x, ρT, ρK, ρR | .tupleGet x _, ρT, ρK, ρR
  | .getField x _, ρT, ρK, ρR | .getFieldDirect x _, ρT, ρK, ρR | .rowColCount x, ρT, ρK, ρR
  | .tableEmpty1 x _, ρT, ρK, ρR | .tableEmptyFromRow x, ρT, ρK, ρR | .tableLen x, ρT, ρK, ρR
  | .tableColCount x, ρT, ρK, ρR | .tableEmpty x, ρT, ρK, ρR | .allocRef _ x, ρT, ρK, ρR
  | .deref x, ρT, ρK, ρR | .rawArrayLen x, ρT, ρK, ρR | .isAdt _ x, ρT, ρK, ρR
  | .isVariant _ _ x, ρT, ρK, ρR | .sub x _, ρT, ρK, ρR | .raise x, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr x ρT ρK ρR]
  | .tuple _ es, ρT, ρK, ρR | .rawArrayLit _ es, ρT, ρK, ρR | .adtCtor _ _ _ _ es, ρT, ρK, ρR
  | .primApp _ es, ρT, ρK, ρR | .eqStep _ _ _ es, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDynList_renameAllExprList es ρT ρK ρR]
  | .record _ fs, ρT, ρK, ρR | .rowLit _ fs, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDynFields_renameAllExprFields fs ρT ρK ρR]
  | .recExtend base upd, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr base ρT ρK ρR,
      eraseToDynFields_renameAllExprFields upd ρT ρK ρR]
  | .rowLit1 a b, ρT, ρK, ρR | .rowGet a b, ρT, ρK, ρR | .rowHas a b, ρT, ρK, ρR
  | .rowColNameN a b, ρT, ρK, ρR | .tableColNameN a b, ρT, ρK, ρR | .tableRowN a b, ρT, ρK, ρR
  | .tableAddRow a b, ρT, ρK, ρR | .tableStack a b, ρT, ρK, ρR | .tableHConcat a b, ρT, ρK, ρR
  | .tableDrop a b, ρT, ρK, ρR | .setRef a b, ρT, ρK, ρR | .rawArrayOf _ a b, ρT, ρK, ρR
  | .rawArrayGet a b, ρT, ρK, ρR | .asTag _ a b, ρT, ρK, ρR | .let_ _ a b, ρT, ρK, ρR
  | .seq a b, ρT, ρK, ρR | .tryCatch a b, ρT, ρK, ρR
  | .refineCast _ _ a b, ρT, ρK, ρR | .refineCheck _ _ a b, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr a ρT ρK ρR, eraseToDyn_renameAllExpr b ρT ρK ρR]
  | .tableCell a b c, ρT, ρK, ρR | .tableCellIndex a b c, ρT, ρK, ρR | .tableReplaceCol a b c, ρT, ρK, ρR
  | .tableRename a b c, ρT, ρK, ρR | .rawArraySet a b c, ρT, ρK, ρR | .if_ a b c, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr a ρT ρK ρR,
      eraseToDyn_renameAllExpr b ρT ρK ρR, eraseToDyn_renameAllExpr c ρT ρK ρR]
  | .tableRow tbl args, ρT, ρK, ρR | .tableSelect tbl args, ρT, ρK, ρR | .app tbl args, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr tbl ρT ρK ρR,
      eraseToDynList_renameAllExprList args ρT ρK ρR]
  | .tableLit _ _ _ rs, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDynRows_renameAllExprRows rs ρT ρK ρR]
  | .cases_ _ _ _ s brs eb, ρT, ρK, ρR => by
    simp [renameAllExpr, eraseToDyn, eraseToDyn_renameAllExpr s ρT ρK ρR,
      eraseToDynBranches_renameAllExprBranches brs ρT ρK ρR,
      eraseToDynOpt_renameAllExprOpt eb ρT ρK ρR]

theorem eraseToDynList_renameAllExprList :
    ∀ (es : List Expr) (ρT ρK ρR : Nat → Nat),
      eraseToDynList (renameAllExprList ρT ρK ρR es) = eraseToDynList es
  | [], _, _, _ => rfl
  | e :: es, ρT, ρK, ρR => by
    simp [renameAllExprList, eraseToDynList, eraseToDyn_renameAllExpr e ρT ρK ρR,
      eraseToDynList_renameAllExprList es ρT ρK ρR]

theorem eraseToDynFields_renameAllExprFields :
    ∀ (fs : List (PString × Expr)) (ρT ρK ρR : Nat → Nat),
      eraseToDynFields (renameAllExprFields ρT ρK ρR fs) = eraseToDynFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, ρT, ρK, ρR => by
    simp [renameAllExprFields, eraseToDynFields, eraseToDyn_renameAllExpr e ρT ρK ρR,
      eraseToDynFields_renameAllExprFields fs ρT ρK ρR]

theorem eraseToDynRows_renameAllExprRows :
    ∀ (rs : List (List Expr)) (ρT ρK ρR : Nat → Nat),
      eraseToDynRows (renameAllExprRows ρT ρK ρR rs) = eraseToDynRows rs
  | [], _, _, _ => rfl
  | r :: rs, ρT, ρK, ρR => by
    simp [renameAllExprRows, eraseToDynRows, eraseToDynList_renameAllExprList r ρT ρK ρR,
      eraseToDynRows_renameAllExprRows rs ρT ρK ρR]

theorem eraseToDynBranches_renameAllExprBranches :
    ∀ (bs : List (Nat × Expr)) (ρT ρK ρR : Nat → Nat),
      eraseToDynBranches (renameAllExprBranches ρT ρK ρR bs) = eraseToDynBranches bs
  | [], _, _, _ => rfl
  | (_, b) :: bs, ρT, ρK, ρR => by
    simp [renameAllExprBranches, eraseToDynBranches, eraseToDyn_renameAllExpr b ρT ρK ρR,
      eraseToDynBranches_renameAllExprBranches bs ρT ρK ρR]

theorem eraseToDynOpt_renameAllExprOpt :
    ∀ (o : Option Expr) (ρT ρK ρR : Nat → Nat),
      eraseToDynOpt (renameAllExprOpt ρT ρK ρR o) = eraseToDynOpt o
  | none, _, _, _ => rfl
  | some e, ρT, ρK, ρR => by simp [renameAllExprOpt, eraseToDynOpt, eraseToDyn_renameAllExpr e ρT ρK ρR]

theorem eraseToDynList_renameAllBodies :
    ∀ (bs : List Expr) (sig : List RecSig) (ρT ρK ρR : Nat → Nat),
      eraseToDynList (renameAllBodies sig ρT ρK ρR bs) = eraseToDynList bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], ρT, ρK, ρR => by
    simp [renameAllBodies, eraseToDynList, eraseToDyn_renameAllExpr b ρT ρK ρR,
      eraseToDynList_renameAllBodies bs [] ρT ρK ρR]
  | b :: bs, (pbs, _, _) :: ss, ρT, ρK, ρR => by
    dsimp only [renameAllBodies, eraseToDynList]
    rcases liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [eraseToDyn_renameAllExpr b ρT' ρK' ρR', eraseToDynList_renameAllBodies bs ss ρT ρK ρR]
end

mutual
theorem noTvarSelf_renameAllExpr :
    ∀ (e : Expr) (ρT ρK ρR : Nat → Nat), noTvarSelf (renameAllExpr ρT ρK ρR e) = noTvarSelf e
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lit _, _, _, _
  | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit _, _, _, _ => rfl
  | .methVal st b, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, isNonTvarTy_renameAll, noTvarSelf_renameAllExpr b ρT ρK ρR]
  | .tyLam b, ρT, ρK, ρR => noTvarSelf_renameAllExpr b (liftTyRen 1 ρT) ρK ρR
  | .keyLam _ b, ρT, ρK, ρR => noTvarSelf_renameAllExpr b ρT (liftTyRen 1 ρK) ρR
  | .rowLam _ b, ρT, ρK, ρR => noTvarSelf_renameAllExpr b ρT ρK (liftTyRen 1 ρR)
  | .lam _ x, ρT, ρK, ρR | .fold _ x, ρT, ρK, ρR | .unfold x, ρT, ρK, ρR
  | .tyApp x _, ρT, ρK, ρR | .keyApp x _, ρT, ρK, ρR | .rowApp x _, ρT, ρK, ρR
  | .tupleGet x _, ρT, ρK, ρR | .instFields x _, ρT, ρK, ρR
  | .getField x _, ρT, ρK, ρR | .getFieldDirect x _, ρT, ρK, ρR | .rowColCount x, ρT, ρK, ρR
  | .tableEmpty1 x _, ρT, ρK, ρR | .tableEmptyFromRow x, ρT, ρK, ρR | .tableLen x, ρT, ρK, ρR
  | .tableColCount x, ρT, ρK, ρR | .tableEmpty x, ρT, ρK, ρR | .allocRef _ x, ρT, ρK, ρR
  | .deref x, ρT, ρK, ρR | .rawArrayLen x, ρT, ρK, ρR | .isAdt _ x, ρT, ρK, ρR
  | .isVariant _ _ x, ρT, ρK, ρR | .sub x _, ρT, ρK, ρR | .raise x, ρT, ρK, ρR =>
    noTvarSelf_renameAllExpr x ρT ρK ρR
  | .recLam sig bs _ _, ρT, ρK, ρR => noTvarSelfList_renameAllBodies bs sig ρT ρK ρR
  | .letrec sig bs b, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelfList_renameAllBodies bs sig ρT ρK ρR,
      noTvarSelf_renameAllExpr b ρT ρK ρR]
  | .tuple _ es, ρT, ρK, ρR | .rawArrayLit _ es, ρT, ρK, ρR | .adtCtor _ _ _ _ es, ρT, ρK, ρR
  | .primApp _ es, ρT, ρK, ρR | .eqStep _ _ _ es, ρT, ρK, ρR =>
    noTvarSelfList_renameAllExprList es ρT ρK ρR
  | .record _ fs, ρT, ρK, ρR | .rowLit _ fs, ρT, ρK, ρR =>
    noTvarSelfFields_renameAllExprFields fs ρT ρK ρR
  | .recExtend base upd, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelf_renameAllExpr base ρT ρK ρR,
      noTvarSelfFields_renameAllExprFields upd ρT ρK ρR]
  | .rowLit1 a b, ρT, ρK, ρR | .rowGet a b, ρT, ρK, ρR | .rowHas a b, ρT, ρK, ρR
  | .rowColNameN a b, ρT, ρK, ρR | .tableColNameN a b, ρT, ρK, ρR | .tableRowN a b, ρT, ρK, ρR
  | .tableAddRow a b, ρT, ρK, ρR | .tableStack a b, ρT, ρK, ρR | .tableHConcat a b, ρT, ρK, ρR
  | .tableDrop a b, ρT, ρK, ρR | .setRef a b, ρT, ρK, ρR | .rawArrayOf _ a b, ρT, ρK, ρR
  | .rawArrayGet a b, ρT, ρK, ρR | .asTag _ a b, ρT, ρK, ρR | .let_ _ a b, ρT, ρK, ρR
  | .seq a b, ρT, ρK, ρR | .tryCatch a b, ρT, ρK, ρR
  | .refineCast _ _ a b, ρT, ρK, ρR | .refineCheck _ _ a b, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelf_renameAllExpr a ρT ρK ρR, noTvarSelf_renameAllExpr b ρT ρK ρR]
  | .tableCell a b c, ρT, ρK, ρR | .tableCellIndex a b c, ρT, ρK, ρR | .tableReplaceCol a b c, ρT, ρK, ρR
  | .tableRename a b c, ρT, ρK, ρR | .rawArraySet a b c, ρT, ρK, ρR | .if_ a b c, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelf_renameAllExpr a ρT ρK ρR,
      noTvarSelf_renameAllExpr b ρT ρK ρR, noTvarSelf_renameAllExpr c ρT ρK ρR]
  | .tableRow tbl args, ρT, ρK, ρR | .tableSelect tbl args, ρT, ρK, ρR | .app tbl args, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelf_renameAllExpr tbl ρT ρK ρR,
      noTvarSelfList_renameAllExprList args ρT ρK ρR]
  | .tableLit _ _ _ rs, ρT, ρK, ρR => noTvarSelfRows_renameAllExprRows rs ρT ρK ρR
  | .cases_ _ _ _ s brs eb, ρT, ρK, ρR => by
    simp [renameAllExpr, noTvarSelf, noTvarSelf_renameAllExpr s ρT ρK ρR,
      noTvarSelfBranches_renameAllExprBranches brs ρT ρK ρR,
      noTvarSelfOpt_renameAllExprOpt eb ρT ρK ρR]

theorem noTvarSelfList_renameAllExprList :
    ∀ (es : List Expr) (ρT ρK ρR : Nat → Nat),
      noTvarSelfList (renameAllExprList ρT ρK ρR es) = noTvarSelfList es
  | [], _, _, _ => rfl
  | e :: es, ρT, ρK, ρR => by
    simp [renameAllExprList, noTvarSelfList, noTvarSelf_renameAllExpr e ρT ρK ρR,
      noTvarSelfList_renameAllExprList es ρT ρK ρR]

theorem noTvarSelfFields_renameAllExprFields :
    ∀ (fs : List (PString × Expr)) (ρT ρK ρR : Nat → Nat),
      noTvarSelfFields (renameAllExprFields ρT ρK ρR fs) = noTvarSelfFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, ρT, ρK, ρR => by
    simp [renameAllExprFields, noTvarSelfFields, noTvarSelf_renameAllExpr e ρT ρK ρR,
      noTvarSelfFields_renameAllExprFields fs ρT ρK ρR]

theorem noTvarSelfRows_renameAllExprRows :
    ∀ (rs : List (List Expr)) (ρT ρK ρR : Nat → Nat),
      noTvarSelfRows (renameAllExprRows ρT ρK ρR rs) = noTvarSelfRows rs
  | [], _, _, _ => rfl
  | r :: rs, ρT, ρK, ρR => by
    simp [renameAllExprRows, noTvarSelfRows, noTvarSelfList_renameAllExprList r ρT ρK ρR,
      noTvarSelfRows_renameAllExprRows rs ρT ρK ρR]

theorem noTvarSelfBranches_renameAllExprBranches :
    ∀ (bs : List (Nat × Expr)) (ρT ρK ρR : Nat → Nat),
      noTvarSelfBranches (renameAllExprBranches ρT ρK ρR bs) = noTvarSelfBranches bs
  | [], _, _, _ => rfl
  | (_, b) :: bs, ρT, ρK, ρR => by
    simp [renameAllExprBranches, noTvarSelfBranches, noTvarSelf_renameAllExpr b ρT ρK ρR,
      noTvarSelfBranches_renameAllExprBranches bs ρT ρK ρR]

theorem noTvarSelfOpt_renameAllExprOpt :
    ∀ (o : Option Expr) (ρT ρK ρR : Nat → Nat),
      noTvarSelfOpt (renameAllExprOpt ρT ρK ρR o) = noTvarSelfOpt o
  | none, _, _, _ => rfl
  | some e, ρT, ρK, ρR => noTvarSelf_renameAllExpr e ρT ρK ρR

theorem noTvarSelfList_renameAllBodies :
    ∀ (bs : List Expr) (sig : List RecSig) (ρT ρK ρR : Nat → Nat),
      noTvarSelfList (renameAllBodies sig ρT ρK ρR bs) = noTvarSelfList bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], ρT, ρK, ρR => by
    simp [renameAllBodies, noTvarSelfList, noTvarSelf_renameAllExpr b ρT ρK ρR,
      noTvarSelfList_renameAllBodies bs [] ρT ρK ρR]
  | b :: bs, (pbs, _, _) :: ss, ρT, ρK, ρR => by
    dsimp only [renameAllBodies, noTvarSelfList]
    rcases liftAllRenBinders ρT ρK ρR pbs with ⟨ρT', ρK', ρR'⟩
    simp [noTvarSelf_renameAllExpr b ρT' ρK' ρR', noTvarSelfList_renameAllBodies bs ss ρT ρK ρR]
end

private theorem renameAllList_rep_top (ρT ρK ρR : Nat → Nat) :
    ∀ (n : Nat), renameAllList ρT ρK ρR (List.replicate n .top) = List.replicate n .top
  | 0 => rfl
  | n + 1 => congrArg (Ty.top :: ·) (renameAllList_rep_top ρT ρK ρR n)

private theorem renamePolyBinders_norm_id :
    ∀ (pbs : List PolyBinder) (ρK : Nat → Nat),
      renamePolyBinders ρK (pbs.map normPolyBinder) = pbs.map normPolyBinder
  | [], _ => rfl
  | .ty :: bs, ρK => congrArg (PolyBinder.ty :: ·) (renamePolyBinders_norm_id bs ρK)
  | .key _ :: bs, ρK => congrArg (PolyBinder.key [] :: ·) (renamePolyBinders_norm_id bs (liftTyRen 1 ρK))
  | .row _ :: bs, ρK => congrArg (PolyBinder.row [] :: ·) (renamePolyBinders_norm_id bs ρK)

private theorem renameAllSig_norm_id (ρT ρK ρR : Nat → Nat) :
    ∀ (sig : List RecSig), renameAllSig ρT ρK ρR (sig.map normRecSig) = sig.map normRecSig
  | [] => rfl
  | (pbs, ps, _) :: ss => by
    dsimp only [List.map, normRecSig, renameAllSig]
    rcases liftAllRenBinders ρT ρK ρR (pbs.map normPolyBinder) with ⟨ρT', ρK', ρR'⟩
    simp [renamePolyBinders_norm_id, renameAllList_rep_top, renameAll, renameAllSig_norm_id ρT ρK ρR ss]

private theorem renamePolyArgs_norm_id (ρT ρK ρR : Nat → Nat) :
    ∀ (pas : List PolyArg), renamePolyArgs ρT ρK ρR (pas.map normPolyArg) = pas.map normPolyArg
  | [] => rfl
  | .ty _ :: rest | .key _ :: rest | .row _ :: rest => by
    simp [normPolyArg, renamePolyArgs, renameAll, renameColKey, renameAllSchema,
      renameAllKeyFields, renameAllRowTail, renamePolyArgs_norm_id ρT ρK ρR rest]

private theorem renameFieldInsts_norm_id (ρT ρK ρR : Nat → Nat) :
    ∀ (is_ : List FieldPolyInst), renameFieldInsts ρT ρK ρR (is_.map normFieldInst) = is_.map normFieldInst
  | [] => rfl
  | (k, pas, ps) :: rest => by
    simp [normFieldInst, renameFieldInsts, renamePolyArgs_norm_id, renameAllList_rep_top,
      renameFieldInsts_norm_id ρT ρK ρR rest]

private theorem renameAll_normSelfTy_id (ρT ρK ρR : Nat → Nat) (t : Ty) :
    renameAll ρT ρK ρR (normSelfTy t) = normSelfTy t := by
  cases t <;> rfl

mutual
theorem renameAllExpr_eraseToDyn_id :
    ∀ (e : Expr) (ρT ρK ρR : Nat → Nat), renameAllExpr ρT ρK ρR (eraseToDyn e) = eraseToDyn e
  | .bvar _, _, _, _ | .gvar _, _, _, _ | .lit _, _, _, _
  | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit _, _, _, _ => rfl
  | .lam ps b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllList_rep_top, renameAllExpr_eraseToDyn_id b ρT ρK ρR]
  | .recLam sig bs idx pas, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllSig_norm_id, renamePolyArgs_norm_id,
      renameAllBodies_eraseToDynList_id bs sig ρT ρK ρR]
  | .letrec sig bs b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllSig_norm_id,
      renameAllBodies_eraseToDynList_id bs sig ρT ρK ρR, renameAllExpr_eraseToDyn_id b ρT ρK ρR]
  | .methVal st b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAll_normSelfTy_id, renameAllExpr_eraseToDyn_id b ρT ρK ρR]
  | .tyLam b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllExpr_eraseToDyn_id b (liftTyRen 1 ρT) ρK ρR]
  | .keyLam _ b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameColKeyList, renameAllExpr_eraseToDyn_id b ρT (liftTyRen 1 ρK) ρR]
  | .rowLam _ b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameColKeyList, renameAllExpr_eraseToDyn_id b ρT ρK (liftTyRen 1 ρR)]
  | .instFields x is_, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameFieldInsts_norm_id, renameAllExpr_eraseToDyn_id x ρT ρK ρR]
  | .tyApp x _, ρT, ρK, ρR | .fold _ x, ρT, ρK, ρR | .unfold x, ρT, ρK, ρR
  | .tupleGet x _, ρT, ρK, ρR | .getField x _, ρT, ρK, ρR | .getFieldDirect x _, ρT, ρK, ρR
  | .rowColCount x, ρT, ρK, ρR | .tableEmpty1 x _, ρT, ρK, ρR | .tableEmptyFromRow x, ρT, ρK, ρR
  | .tableLen x, ρT, ρK, ρR | .tableColCount x, ρT, ρK, ρR | .tableEmpty x, ρT, ρK, ρR
  | .allocRef _ x, ρT, ρK, ρR | .deref x, ρT, ρK, ρR | .rawArrayLen x, ρT, ρK, ρR
  | .isAdt _ x, ρT, ρK, ρR | .isVariant _ _ x, ρT, ρK, ρR | .sub x _, ρT, ρK, ρR | .raise x, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAll, renameAllExpr_eraseToDyn_id x ρT ρK ρR]
  | .keyApp x _, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameColKey, renameAllExpr_eraseToDyn_id x ρT ρK ρR]
  | .rowApp x _, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllSchema, renameAllKeyFields, renameAllRowTail,
      renameAllExpr_eraseToDyn_id x ρT ρK ρR]
  | .tuple _ es, ρT, ρK, ρR | .rawArrayLit _ es, ρT, ρK, ρR | .adtCtor _ _ _ _ es, ρT, ρK, ρR
  | .primApp _ es, ρT, ρK, ρR | .eqStep _ _ _ es, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAll, renameAllList, renameAllExprList_eraseToDynList_id es ρT ρK ρR]
  | .record _ fs, ρT, ρK, ρR | .rowLit _ fs, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllExprFields_eraseToDynFields_id fs ρT ρK ρR]
  | .recExtend base upd, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllExpr_eraseToDyn_id base ρT ρK ρR,
      renameAllExprFields_eraseToDynFields_id upd ρT ρK ρR]
  | .rowLit1 a b, ρT, ρK, ρR | .rowGet a b, ρT, ρK, ρR | .rowHas a b, ρT, ρK, ρR
  | .rowColNameN a b, ρT, ρK, ρR | .tableColNameN a b, ρT, ρK, ρR | .tableRowN a b, ρT, ρK, ρR
  | .tableAddRow a b, ρT, ρK, ρR | .tableStack a b, ρT, ρK, ρR | .tableHConcat a b, ρT, ρK, ρR
  | .tableDrop a b, ρT, ρK, ρR | .setRef a b, ρT, ρK, ρR | .rawArrayOf _ a b, ρT, ρK, ρR
  | .rawArrayGet a b, ρT, ρK, ρR | .asTag _ a b, ρT, ρK, ρR | .let_ _ a b, ρT, ρK, ρR
  | .seq a b, ρT, ρK, ρR | .tryCatch a b, ρT, ρK, ρR
  | .refineCast _ _ a b, ρT, ρK, ρR | .refineCheck _ _ a b, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAll,
      renameAllExpr_eraseToDyn_id a ρT ρK ρR, renameAllExpr_eraseToDyn_id b ρT ρK ρR]
  | .tableCell a b c, ρT, ρK, ρR | .tableCellIndex a b c, ρT, ρK, ρR | .tableReplaceCol a b c, ρT, ρK, ρR
  | .tableRename a b c, ρT, ρK, ρR | .rawArraySet a b c, ρT, ρK, ρR | .if_ a b c, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllExpr_eraseToDyn_id a ρT ρK ρR,
      renameAllExpr_eraseToDyn_id b ρT ρK ρR, renameAllExpr_eraseToDyn_id c ρT ρK ρR]
  | .tableRow tbl args, ρT, ρK, ρR | .tableSelect tbl args, ρT, ρK, ρR | .app tbl args, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllExpr_eraseToDyn_id tbl ρT ρK ρR,
      renameAllExprList_eraseToDynList_id args ρT ρK ρR]
  | .tableLit _ _ _ rs, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAllList, renameAllExprRows_eraseToDynRows_id rs ρT ρK ρR]
  | .cases_ _ _ _ s brs eb, ρT, ρK, ρR => by
    simp [eraseToDyn, renameAllExpr, renameAll, renameAllList,
      renameAllExpr_eraseToDyn_id s ρT ρK ρR,
      renameAllExprBranches_eraseToDynBranches_id brs ρT ρK ρR,
      renameAllExprOpt_eraseToDynOpt_id eb ρT ρK ρR]

theorem renameAllExprList_eraseToDynList_id :
    ∀ (es : List Expr) (ρT ρK ρR : Nat → Nat),
      renameAllExprList ρT ρK ρR (eraseToDynList es) = eraseToDynList es
  | [], _, _, _ => rfl
  | e :: es, ρT, ρK, ρR => by
    simp [eraseToDynList, renameAllExprList, renameAllExpr_eraseToDyn_id e ρT ρK ρR,
      renameAllExprList_eraseToDynList_id es ρT ρK ρR]

theorem renameAllExprFields_eraseToDynFields_id :
    ∀ (fs : List (PString × Expr)) (ρT ρK ρR : Nat → Nat),
      renameAllExprFields ρT ρK ρR (eraseToDynFields fs) = eraseToDynFields fs
  | [], _, _, _ => rfl
  | (_, e) :: fs, ρT, ρK, ρR => by
    simp [eraseToDynFields, renameAllExprFields, renameAllExpr_eraseToDyn_id e ρT ρK ρR,
      renameAllExprFields_eraseToDynFields_id fs ρT ρK ρR]

theorem renameAllExprRows_eraseToDynRows_id :
    ∀ (rs : List (List Expr)) (ρT ρK ρR : Nat → Nat),
      renameAllExprRows ρT ρK ρR (eraseToDynRows rs) = eraseToDynRows rs
  | [], _, _, _ => rfl
  | r :: rs, ρT, ρK, ρR => by
    simp [eraseToDynRows, renameAllExprRows, renameAllExprList_eraseToDynList_id r ρT ρK ρR,
      renameAllExprRows_eraseToDynRows_id rs ρT ρK ρR]

theorem renameAllExprBranches_eraseToDynBranches_id :
    ∀ (bs : List (Nat × Expr)) (ρT ρK ρR : Nat → Nat),
      renameAllExprBranches ρT ρK ρR (eraseToDynBranches bs) = eraseToDynBranches bs
  | [], _, _, _ => rfl
  | (_, b) :: bs, ρT, ρK, ρR => by
    simp [eraseToDynBranches, renameAllExprBranches, renameAllExpr_eraseToDyn_id b ρT ρK ρR,
      renameAllExprBranches_eraseToDynBranches_id bs ρT ρK ρR]

theorem renameAllExprOpt_eraseToDynOpt_id :
    ∀ (o : Option Expr) (ρT ρK ρR : Nat → Nat),
      renameAllExprOpt ρT ρK ρR (eraseToDynOpt o) = eraseToDynOpt o
  | none, _, _, _ => rfl
  | some e, ρT, ρK, ρR => by simp [eraseToDynOpt, renameAllExprOpt, renameAllExpr_eraseToDyn_id e ρT ρK ρR]

theorem renameAllBodies_eraseToDynList_id :
    ∀ (bs : List Expr) (sig : List RecSig) (ρT ρK ρR : Nat → Nat),
      renameAllBodies (sig.map normRecSig) ρT ρK ρR (eraseToDynList bs) = eraseToDynList bs
  | [], _, _, _, _ => rfl
  | b :: bs, [], ρT, ρK, ρR => by
    dsimp only [List.map, eraseToDynList, renameAllBodies]
    rw [renameAllExpr_eraseToDyn_id b ρT ρK ρR]
    exact congrArg (eraseToDyn b :: ·) (renameAllBodies_eraseToDynList_id bs [] ρT ρK ρR)
  | b :: bs, (pbs, _, _) :: ss, ρT, ρK, ρR => by
    dsimp only [List.map, normRecSig, eraseToDynList, renameAllBodies]
    rcases liftAllRenBinders ρT ρK ρR (pbs.map normPolyBinder) with ⟨ρT', ρK', ρR'⟩
    simp [renameAllExpr_eraseToDyn_id b ρT' ρK' ρR', renameAllBodies_eraseToDynList_id bs ss ρT ρK ρR]
end

mutual
theorem noTvarSelf_substAllExpr :
    ∀ (e : Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelf e = true → noTvarSelf (substAllExpr σT σK σR e) = true
  | .bvar _, _, _, _, _ | .gvar _, _, _, _, _ | .lit _, _, _, _, _
  | .refVal _, _, _, _, _ | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .methVal st b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, isNonTvarTy_substAll σT σK σR h.1, noTvarSelf_substAllExpr b σT σK σR h.2]
  | .tyLam b, σT, σK, σR, h =>
    noTvarSelf_substAllExpr b (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) h
  | .keyLam _ b, σT, σK, σR, h =>
    noTvarSelf_substAllExpr b (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) h
  | .rowLam _ b, σT, σK, σR, h =>
    noTvarSelf_substAllExpr b (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) h
  | .lam _ x, σT, σK, σR, h | .fold _ x, σT, σK, σR, h | .unfold x, σT, σK, σR, h
  | .tyApp x _, σT, σK, σR, h | .keyApp x _, σT, σK, σR, h | .rowApp x _, σT, σK, σR, h
  | .tupleGet x _, σT, σK, σR, h | .instFields x _, σT, σK, σR, h
  | .getField x _, σT, σK, σR, h | .getFieldDirect x _, σT, σK, σR, h | .rowColCount x, σT, σK, σR, h
  | .tableEmpty1 x _, σT, σK, σR, h | .tableEmptyFromRow x, σT, σK, σR, h | .tableLen x, σT, σK, σR, h
  | .tableColCount x, σT, σK, σR, h | .tableEmpty x, σT, σK, σR, h | .allocRef _ x, σT, σK, σR, h
  | .deref x, σT, σK, σR, h | .rawArrayLen x, σT, σK, σR, h | .isAdt _ x, σT, σK, σR, h
  | .isVariant _ _ x, σT, σK, σR, h | .sub x _, σT, σK, σR, h | .raise x, σT, σK, σR, h =>
    noTvarSelf_substAllExpr x σT σK σR h
  | .recLam sig bs _ _, σT, σK, σR, h => noTvarSelfList_substAllBodies bs sig σT σK σR h
  | .letrec sig bs b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelfList_substAllBodies bs sig σT σK σR h.1,
      noTvarSelf_substAllExpr b σT σK σR h.2]
  | .tuple _ es, σT, σK, σR, h | .rawArrayLit _ es, σT, σK, σR, h | .adtCtor _ _ _ _ es, σT, σK, σR, h
  | .primApp _ es, σT, σK, σR, h | .eqStep _ _ _ es, σT, σK, σR, h =>
    noTvarSelfList_substAllExprList es σT σK σR h
  | .record _ fs, σT, σK, σR, h | .rowLit _ fs, σT, σK, σR, h =>
    noTvarSelfFields_substAllExprFields fs σT σK σR h
  | .recExtend base upd, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelf_substAllExpr base σT σK σR h.1,
      noTvarSelfFields_substAllExprFields upd σT σK σR h.2]
  | .rowLit1 a b, σT, σK, σR, h | .rowGet a b, σT, σK, σR, h | .rowHas a b, σT, σK, σR, h
  | .rowColNameN a b, σT, σK, σR, h | .tableColNameN a b, σT, σK, σR, h | .tableRowN a b, σT, σK, σR, h
  | .tableAddRow a b, σT, σK, σR, h | .tableStack a b, σT, σK, σR, h | .tableHConcat a b, σT, σK, σR, h
  | .tableDrop a b, σT, σK, σR, h | .setRef a b, σT, σK, σR, h | .rawArrayOf _ a b, σT, σK, σR, h
  | .rawArrayGet a b, σT, σK, σR, h | .asTag _ a b, σT, σK, σR, h | .let_ _ a b, σT, σK, σR, h
  | .seq a b, σT, σK, σR, h | .tryCatch a b, σT, σK, σR, h
  | .refineCast _ _ a b, σT, σK, σR, h | .refineCheck _ _ a b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelf_substAllExpr a σT σK σR h.1, noTvarSelf_substAllExpr b σT σK σR h.2]
  | .tableCell a b c, σT, σK, σR, h | .tableCellIndex a b c, σT, σK, σR, h | .tableReplaceCol a b c, σT, σK, σR, h
  | .tableRename a b c, σT, σK, σR, h | .rawArraySet a b c, σT, σK, σR, h | .if_ a b c, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelf_substAllExpr a σT σK σR h.1.1,
      noTvarSelf_substAllExpr b σT σK σR h.1.2, noTvarSelf_substAllExpr c σT σK σR h.2]
  | .tableRow tbl args, σT, σK, σR, h | .tableSelect tbl args, σT, σK, σR, h | .app tbl args, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelf_substAllExpr tbl σT σK σR h.1,
      noTvarSelfList_substAllExprList args σT σK σR h.2]
  | .tableLit _ _ _ rs, σT, σK, σR, h => noTvarSelfRows_substAllExprRows rs σT σK σR h
  | .cases_ _ _ _ s brs eb, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, noTvarSelf, noTvarSelf_substAllExpr s σT σK σR h.1.1,
      noTvarSelfBranches_substAllExprBranches brs σT σK σR h.1.2,
      noTvarSelfOpt_substAllExprOpt eb σT σK σR h.2]

theorem noTvarSelfList_substAllExprList :
    ∀ (es : List Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfList es = true → noTvarSelfList (substAllExprList σT σK σR es) = true
  | [], _, _, _, _ => rfl
  | e :: es, σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substAllExprList, noTvarSelfList, noTvarSelf_substAllExpr e σT σK σR h.1,
      noTvarSelfList_substAllExprList es σT σK σR h.2]

theorem noTvarSelfFields_substAllExprFields :
    ∀ (fs : List (PString × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfFields fs = true → noTvarSelfFields (substAllExprFields σT σK σR fs) = true
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, σT, σK, σR, h => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at h
    simp [substAllExprFields, noTvarSelfFields, noTvarSelf_substAllExpr e σT σK σR h.1,
      noTvarSelfFields_substAllExprFields fs σT σK σR h.2]

theorem noTvarSelfRows_substAllExprRows :
    ∀ (rs : List (List Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfRows rs = true → noTvarSelfRows (substAllExprRows σT σK σR rs) = true
  | [], _, _, _, _ => rfl
  | r :: rs, σT, σK, σR, h => by
    simp only [noTvarSelfRows, Bool.and_eq_true] at h
    simp [substAllExprRows, noTvarSelfRows, noTvarSelfList_substAllExprList r σT σK σR h.1,
      noTvarSelfRows_substAllExprRows rs σT σK σR h.2]

theorem noTvarSelfBranches_substAllExprBranches :
    ∀ (bs : List (Nat × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfBranches bs = true → noTvarSelfBranches (substAllExprBranches σT σK σR bs) = true
  | [], _, _, _, _ => rfl
  | (_, b) :: bs, σT, σK, σR, h => by
    simp only [noTvarSelfBranches, Bool.and_eq_true] at h
    simp [substAllExprBranches, noTvarSelfBranches, noTvarSelf_substAllExpr b σT σK σR h.1,
      noTvarSelfBranches_substAllExprBranches bs σT σK σR h.2]

theorem noTvarSelfOpt_substAllExprOpt :
    ∀ (o : Option Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfOpt o = true → noTvarSelfOpt (substAllExprOpt σT σK σR o) = true
  | none, _, _, _, _ => rfl
  | some e, σT, σK, σR, h => noTvarSelf_substAllExpr e σT σK σR h

theorem noTvarSelfList_substAllBodies :
    ∀ (bs : List Expr) (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfList bs = true → noTvarSelfList (substAllBodies sig σT σK σR bs) = true
  | [], _, _, _, _, _ => rfl
  | b :: bs, [], σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substAllBodies, noTvarSelfList, noTvarSelf_substAllExpr b σT σK σR h.1,
      noTvarSelfList_substAllBodies bs [] σT σK σR h.2]
  | b :: bs, (pbs, _, _) :: ss, σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    dsimp only [substAllBodies, noTvarSelfList]
    rcases liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    simp [noTvarSelf_substAllExpr b σT' σK' σR' h.1, noTvarSelfList_substAllBodies bs ss σT σK σR h.2]
end

mutual
theorem eraseToDyn_substAllExpr :
    ∀ (e : Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelf e = true → eraseToDyn (substAllExpr σT σK σR e) = eraseToDyn e
  | .bvar _, _, _, _, _ | .gvar _, _, _, _, _ | .lit _, _, _, _, _
  | .refVal _, _, _, _, _ | .arrVal _, _, _, _, _ | .allocUninit _, _, _, _, _ => rfl
  | .lam ps b, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, substAllList_len, eraseToDyn_substAllExpr b σT σK σR h]
  | .recLam sig bs idx pas, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, substAllSig_map_norm, substPolyArgs_map_norm,
      eraseToDynList_substAllBodies bs sig σT σK σR h]
  | .letrec sig bs b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, substAllSig_map_norm,
      eraseToDynList_substAllBodies bs sig σT σK σR h.1, eraseToDyn_substAllExpr b σT σK σR h.2]
  | .methVal st b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, normSelfTy_substAll σT σK σR h.1, eraseToDyn_substAllExpr b σT σK σR h.2]
  | .tyLam b, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn,
      eraseToDyn_substAllExpr b (liftTySubstAll 1 0 0 σT) σK (liftRowSubstAll 1 0 0 σR) h]
  | .keyLam _ b, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn,
      eraseToDyn_substAllExpr b (liftTySubstAll 0 1 0 σT) (liftKeySubstAll 1 σK) (liftRowSubstAll 0 1 0 σR) h]
  | .rowLam _ b, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn,
      eraseToDyn_substAllExpr b (liftTySubstAll 0 0 1 σT) σK (liftRowSubstAll 0 0 1 σR) h]
  | .instFields x is_, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, substFieldInsts_map_norm, eraseToDyn_substAllExpr x σT σK σR h]
  | .tyApp x _, σT, σK, σR, h | .keyApp x _, σT, σK, σR, h | .rowApp x _, σT, σK, σR, h
  | .fold _ x, σT, σK, σR, h | .unfold x, σT, σK, σR, h | .tupleGet x _, σT, σK, σR, h
  | .getField x _, σT, σK, σR, h | .getFieldDirect x _, σT, σK, σR, h | .rowColCount x, σT, σK, σR, h
  | .tableEmpty1 x _, σT, σK, σR, h | .tableEmptyFromRow x, σT, σK, σR, h | .tableLen x, σT, σK, σR, h
  | .tableColCount x, σT, σK, σR, h | .tableEmpty x, σT, σK, σR, h | .allocRef _ x, σT, σK, σR, h
  | .deref x, σT, σK, σR, h | .rawArrayLen x, σT, σK, σR, h | .isAdt _ x, σT, σK, σR, h
  | .isVariant _ _ x, σT, σK, σR, h | .sub x _, σT, σK, σR, h | .raise x, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr x σT σK σR h]
  | .tuple _ es, σT, σK, σR, h | .rawArrayLit _ es, σT, σK, σR, h | .adtCtor _ _ _ _ es, σT, σK, σR, h
  | .primApp _ es, σT, σK, σR, h | .eqStep _ _ _ es, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, eraseToDynList_substAllExprList es σT σK σR h]
  | .record _ fs, σT, σK, σR, h | .rowLit _ fs, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, eraseToDynFields_substAllExprFields fs σT σK σR h]
  | .recExtend base upd, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr base σT σK σR h.1,
      eraseToDynFields_substAllExprFields upd σT σK σR h.2]
  | .rowLit1 a b, σT, σK, σR, h | .rowGet a b, σT, σK, σR, h | .rowHas a b, σT, σK, σR, h
  | .rowColNameN a b, σT, σK, σR, h | .tableColNameN a b, σT, σK, σR, h | .tableRowN a b, σT, σK, σR, h
  | .tableAddRow a b, σT, σK, σR, h | .tableStack a b, σT, σK, σR, h | .tableHConcat a b, σT, σK, σR, h
  | .tableDrop a b, σT, σK, σR, h | .setRef a b, σT, σK, σR, h | .rawArrayOf _ a b, σT, σK, σR, h
  | .rawArrayGet a b, σT, σK, σR, h | .asTag _ a b, σT, σK, σR, h | .let_ _ a b, σT, σK, σR, h
  | .seq a b, σT, σK, σR, h | .tryCatch a b, σT, σK, σR, h
  | .refineCast _ _ a b, σT, σK, σR, h | .refineCheck _ _ a b, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr a σT σK σR h.1, eraseToDyn_substAllExpr b σT σK σR h.2]
  | .tableCell a b c, σT, σK, σR, h | .tableCellIndex a b c, σT, σK, σR, h | .tableReplaceCol a b c, σT, σK, σR, h
  | .tableRename a b c, σT, σK, σR, h | .rawArraySet a b c, σT, σK, σR, h | .if_ a b c, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr a σT σK σR h.1.1,
      eraseToDyn_substAllExpr b σT σK σR h.1.2, eraseToDyn_substAllExpr c σT σK σR h.2]
  | .tableRow tbl args, σT, σK, σR, h | .tableSelect tbl args, σT, σK, σR, h | .app tbl args, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr tbl σT σK σR h.1,
      eraseToDynList_substAllExprList args σT σK σR h.2]
  | .tableLit _ _ _ rs, σT, σK, σR, h => by
    simp [substAllExpr, eraseToDyn, eraseToDynRows_substAllExprRows rs σT σK σR h]
  | .cases_ _ _ _ s brs eb, σT, σK, σR, h => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [substAllExpr, eraseToDyn, eraseToDyn_substAllExpr s σT σK σR h.1.1,
      eraseToDynBranches_substAllExprBranches brs σT σK σR h.1.2,
      eraseToDynOpt_substAllExprOpt eb σT σK σR h.2]

theorem eraseToDynList_substAllExprList :
    ∀ (es : List Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfList es = true → eraseToDynList (substAllExprList σT σK σR es) = eraseToDynList es
  | [], _, _, _, _ => rfl
  | e :: es, σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substAllExprList, eraseToDynList, eraseToDyn_substAllExpr e σT σK σR h.1,
      eraseToDynList_substAllExprList es σT σK σR h.2]

theorem eraseToDynFields_substAllExprFields :
    ∀ (fs : List (PString × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfFields fs = true → eraseToDynFields (substAllExprFields σT σK σR fs) = eraseToDynFields fs
  | [], _, _, _, _ => rfl
  | (_, e) :: fs, σT, σK, σR, h => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at h
    simp [substAllExprFields, eraseToDynFields, eraseToDyn_substAllExpr e σT σK σR h.1,
      eraseToDynFields_substAllExprFields fs σT σK σR h.2]

theorem eraseToDynRows_substAllExprRows :
    ∀ (rs : List (List Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfRows rs = true → eraseToDynRows (substAllExprRows σT σK σR rs) = eraseToDynRows rs
  | [], _, _, _, _ => rfl
  | r :: rs, σT, σK, σR, h => by
    simp only [noTvarSelfRows, Bool.and_eq_true] at h
    simp [substAllExprRows, eraseToDynRows, eraseToDynList_substAllExprList r σT σK σR h.1,
      eraseToDynRows_substAllExprRows rs σT σK σR h.2]

theorem eraseToDynBranches_substAllExprBranches :
    ∀ (bs : List (Nat × Expr)) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfBranches bs = true → eraseToDynBranches (substAllExprBranches σT σK σR bs) = eraseToDynBranches bs
  | [], _, _, _, _ => rfl
  | (_, b) :: bs, σT, σK, σR, h => by
    simp only [noTvarSelfBranches, Bool.and_eq_true] at h
    simp [substAllExprBranches, eraseToDynBranches, eraseToDyn_substAllExpr b σT σK σR h.1,
      eraseToDynBranches_substAllExprBranches bs σT σK σR h.2]

theorem eraseToDynOpt_substAllExprOpt :
    ∀ (o : Option Expr) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfOpt o = true → eraseToDynOpt (substAllExprOpt σT σK σR o) = eraseToDynOpt o
  | none, _, _, _, _ => rfl
  | some e, σT, σK, σR, h => by simp [substAllExprOpt, eraseToDynOpt, eraseToDyn_substAllExpr e σT σK σR h]

theorem eraseToDynList_substAllBodies :
    ∀ (bs : List Expr) (sig : List RecSig) (σT : Nat → Ty) (σK : Nat → ColKey) (σR : Nat → Schema),
      noTvarSelfList bs = true → eraseToDynList (substAllBodies sig σT σK σR bs) = eraseToDynList bs
  | [], _, _, _, _, _ => rfl
  | b :: bs, [], σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substAllBodies, eraseToDynList, eraseToDyn_substAllExpr b σT σK σR h.1,
      eraseToDynList_substAllBodies bs [] σT σK σR h.2]
  | b :: bs, (pbs, _, _) :: ss, σT, σK, σR, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    dsimp only [substAllBodies, eraseToDynList]
    rcases liftAllSubstBinders σT σK σR pbs with ⟨σT', σK', σR'⟩
    simp [eraseToDyn_substAllExpr b σT' σK' σR' h.1, eraseToDynList_substAllBodies bs ss σT σK σR h.2]
end

theorem noTvarSelf_applyPolyArgsExpr :
    ∀ (pbs : List PolyBinder) (pas : List PolyArg) (e : Expr),
      noTvarSelf e = true → noTvarSelf (applyPolyArgsExpr pbs pas e) = true
  | .ty :: bs, .ty a0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT', σK', σR'⟩
    exact noTvarSelf_applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h)
  | .key _ :: bs, .key k0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT', σK', σR'⟩
    exact noTvarSelf_applyPolyArgsExpr (substPolyBinders (substKeyEnv0 k0) bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h)
  | .row _ :: bs, .row s0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT', σK', σR'⟩
    exact noTvarSelf_applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h)
  | [], _, _, h => by simp [applyPolyArgsExpr]; exact h
  | _ :: _, [], _, h => by simp [applyPolyArgsExpr]; exact h
  | .ty :: _, .key _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
  | .ty :: _, .row _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
  | .key _ :: _, .ty _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
  | .key _ :: _, .row _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
  | .row _ :: _, .ty _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
  | .row _ :: _, .key _ :: _, _, h => by simp [applyPolyArgsExpr]; exact h
termination_by _ pas _ _ => pas.length

theorem eraseToDyn_applyPolyArgsExpr :
    ∀ (pbs : List PolyBinder) (pas : List PolyArg) (e : Expr),
      noTvarSelf e = true → eraseToDyn (applyPolyArgsExpr pbs pas e) = eraseToDyn e
  | .ty :: bs, .ty a0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders (substTyEnv0 a0) ColKey.kvar idRowSubst bs with ⟨σT', σK', σR'⟩
    rw [eraseToDyn_applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h), eraseToDyn_substAllExpr e σT' σK' σR' h]
  | .key _ :: bs, .key k0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders Ty.tvar (substKeyEnv0 k0) idRowSubst bs with ⟨σT', σK', σR'⟩
    rw [eraseToDyn_applyPolyArgsExpr (substPolyBinders (substKeyEnv0 k0) bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h), eraseToDyn_substAllExpr e σT' σK' σR' h]
  | .row _ :: bs, .row s0 :: args, e, h => by
    unfold applyPolyArgsExpr
    rcases h3 : liftAllSubstBinders Ty.tvar ColKey.kvar (substRowEnv0 s0) bs with ⟨σT', σK', σR'⟩
    rw [eraseToDyn_applyPolyArgsExpr (substPolyBinders ColKey.kvar bs) args _
      (noTvarSelf_substAllExpr e σT' σK' σR' h), eraseToDyn_substAllExpr e σT' σK' σR' h]
  | [], _, _, _ => by simp [applyPolyArgsExpr]
  | _ :: _, [], _, _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .key _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .ty :: _, .row _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .ty _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .key _ :: _, .row _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .ty _ :: _, _, _ => by simp [applyPolyArgsExpr]
  | .row _ :: _, .key _ :: _, _, _ => by simp [applyPolyArgsExpr]
termination_by _ pas _ _ => pas.length

mutual
theorem eraseToDyn_rename (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat), eraseToDyn (rename Δ ρ e) = rename Δ ρ (eraseToDyn e)
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .lam ps b, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ b (liftRen ps.length ρ)]
  | .recLam sig bs idx pas, ρ => by
    simp [rename, eraseToDyn, eraseToDynList_renameBodies Δ bs sig sig.length ρ]
  | .letrec sig bs b, ρ => by
    simp [rename, eraseToDyn, eraseToDynList_renameBodies Δ bs sig sig.length ρ,
      eraseToDyn_rename Δ b (liftRen sig.length ρ)]
  | .methVal st b, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ b (liftRen 1 ρ)]
  | .tyLam x, ρ | .keyLam _ x, ρ | .rowLam _ x, ρ | .fold _ x, ρ | .unfold x, ρ
  | .tyApp x _, ρ | .keyApp x _, ρ | .rowApp x _, ρ | .tupleGet x _, ρ | .instFields x _, ρ
  | .getField x _, ρ | .getFieldDirect x _, ρ | .rowColCount x, ρ | .tableEmpty1 x _, ρ
  | .tableEmptyFromRow x, ρ | .tableLen x, ρ | .tableColCount x, ρ | .tableEmpty x, ρ
  | .allocRef _ x, ρ | .deref x, ρ | .rawArrayLen x, ρ | .isAdt _ x, ρ | .isVariant _ _ x, ρ
  | .sub x _, ρ | .raise x, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ x ρ]
  | .tuple _ es, ρ | .rawArrayLit _ es, ρ | .adtCtor _ _ _ _ es, ρ | .primApp _ es, ρ | .eqStep _ _ _ es, ρ => by
    simp [rename, eraseToDyn, eraseToDynList_renameExprs Δ es ρ]
  | .record _ fs, ρ | .rowLit _ fs, ρ => by
    simp [rename, eraseToDyn, eraseToDynFields_renameFields Δ fs ρ]
  | .recExtend base upd, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ base ρ, eraseToDynFields_renameFields Δ upd ρ]
  | .rowLit1 a b, ρ | .rowGet a b, ρ | .rowHas a b, ρ | .rowColNameN a b, ρ
  | .tableColNameN a b, ρ | .tableRowN a b, ρ | .tableAddRow a b, ρ | .tableStack a b, ρ | .tableHConcat a b, ρ
  | .tableDrop a b, ρ | .setRef a b, ρ | .rawArrayOf _ a b, ρ | .rawArrayGet a b, ρ
  | .asTag _ a b, ρ | .seq a b, ρ | .tryCatch a b, ρ | .refineCheck _ _ a b, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ a ρ, eraseToDyn_rename Δ b ρ]
  | .let_ _ a b, ρ | .refineCast _ _ a b, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ a ρ, eraseToDyn_rename Δ b (liftRen 1 ρ)]
  | .tableCell a b c, ρ | .tableCellIndex a b c, ρ | .tableReplaceCol a b c, ρ | .tableRename a b c, ρ
  | .rawArraySet a b c, ρ | .if_ a b c, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ a ρ, eraseToDyn_rename Δ b ρ, eraseToDyn_rename Δ c ρ]
  | .tableRow tbl args, ρ | .tableSelect tbl args, ρ | .app tbl args, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ tbl ρ, eraseToDynList_renameExprs Δ args ρ]
  | .tableLit _ _ _ rs, ρ => by
    simp [rename, eraseToDyn, eraseToDynRows_renameRows Δ rs ρ]
  | .cases_ a _ _ s brs eb, ρ => by
    simp [rename, eraseToDyn, eraseToDyn_rename Δ s ρ,
      eraseToDynBranches_renameBranches Δ a brs ρ, eraseToDynOpt_renameOpt Δ eb ρ]

theorem eraseToDynList_renameExprs (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat), eraseToDynList (renameExprs Δ ρ es) = renameExprs Δ ρ (eraseToDynList es)
  | [], _ => rfl
  | e :: es, ρ => by simp [renameExprs, eraseToDynList, eraseToDyn_rename Δ e ρ, eraseToDynList_renameExprs Δ es ρ]

theorem eraseToDynFields_renameFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat),
      eraseToDynFields (renameFields Δ ρ fs) = renameFields Δ ρ (eraseToDynFields fs)
  | [], _ => rfl
  | (_, e) :: fs, ρ => by
    simp [renameFields, eraseToDynFields, eraseToDyn_rename Δ e ρ, eraseToDynFields_renameFields Δ fs ρ]

theorem eraseToDynRows_renameRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat), eraseToDynRows (renameRows Δ ρ rs) = renameRows Δ ρ (eraseToDynRows rs)
  | [], _ => rfl
  | r :: rs, ρ => by
    simp [renameRows, eraseToDynRows, eraseToDynList_renameExprs Δ r ρ, eraseToDynRows_renameRows Δ rs ρ]

theorem eraseToDynBranches_renameBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (ρ : Nat → Nat),
      eraseToDynBranches (renameBranches Δ adtId ρ bs) = renameBranches Δ adtId ρ (eraseToDynBranches bs)
  | [], _ => rfl
  | (vi, b) :: bs, ρ => by
    simp [renameBranches, eraseToDynBranches, eraseToDyn_rename Δ b (liftRen (branchArity Δ adtId vi) ρ),
      eraseToDynBranches_renameBranches Δ adtId bs ρ]

theorem eraseToDynOpt_renameOpt (Δ : Adts) :
    ∀ (o : Option Expr) (ρ : Nat → Nat), eraseToDynOpt (renameOpt Δ ρ o) = renameOpt Δ ρ (eraseToDynOpt o)
  | none, _ => rfl
  | some e, ρ => by simp [renameOpt, eraseToDynOpt, eraseToDyn_rename Δ e ρ]

theorem eraseToDynList_renameBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat),
      eraseToDynList (renameBodies Δ sig nRec ρ bs) = renameBodies Δ (sig.map normRecSig) nRec ρ (eraseToDynList bs)
  | [], _, _, _ => rfl
  | b :: bs, [], nRec, ρ => by
    simp [renameBodies, eraseToDynList, eraseToDyn_rename Δ b (liftRen nRec ρ),
      eraseToDynList_renameBodies Δ bs [] nRec ρ]
  | b :: bs, (_, ps, _) :: ss, nRec, ρ => by
    simp [renameBodies, normRecSig, eraseToDynList, eraseToDyn_rename Δ b (liftRen (ps.length + nRec) ρ),
      eraseToDynList_renameBodies Δ bs ss nRec ρ]
end

mutual
theorem noTvarSelf_rename (Δ : Adts) :
    ∀ (e : Expr) (ρ : Nat → Nat), noTvarSelf (rename Δ ρ e) = noTvarSelf e
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .methVal _ b, ρ => by simp [rename, noTvarSelf, noTvarSelf_rename Δ b (liftRen 1 ρ)]
  | .lam ps b, ρ => noTvarSelf_rename Δ b (liftRen ps.length ρ)
  | .recLam sig bs _ _, ρ => noTvarSelfList_renameBodies Δ bs sig sig.length ρ
  | .letrec sig bs b, ρ => by
    simp [rename, noTvarSelf, noTvarSelfList_renameBodies Δ bs sig sig.length ρ,
      noTvarSelf_rename Δ b (liftRen sig.length ρ)]
  | .tyLam x, ρ | .keyLam _ x, ρ | .rowLam _ x, ρ | .fold _ x, ρ | .unfold x, ρ
  | .tyApp x _, ρ | .keyApp x _, ρ | .rowApp x _, ρ | .tupleGet x _, ρ | .instFields x _, ρ
  | .getField x _, ρ | .getFieldDirect x _, ρ | .rowColCount x, ρ | .tableEmpty1 x _, ρ
  | .tableEmptyFromRow x, ρ | .tableLen x, ρ | .tableColCount x, ρ | .tableEmpty x, ρ
  | .allocRef _ x, ρ | .deref x, ρ | .rawArrayLen x, ρ | .isAdt _ x, ρ | .isVariant _ _ x, ρ
  | .sub x _, ρ | .raise x, ρ => noTvarSelf_rename Δ x ρ
  | .tuple _ es, ρ | .rawArrayLit _ es, ρ | .adtCtor _ _ _ _ es, ρ | .primApp _ es, ρ | .eqStep _ _ _ es, ρ =>
    noTvarSelfList_renameExprs Δ es ρ
  | .record _ fs, ρ | .rowLit _ fs, ρ => noTvarSelfFields_renameFields Δ fs ρ
  | .recExtend base upd, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ base ρ, noTvarSelfFields_renameFields Δ upd ρ]
  | .rowLit1 a b, ρ | .rowGet a b, ρ | .rowHas a b, ρ | .rowColNameN a b, ρ
  | .tableColNameN a b, ρ | .tableRowN a b, ρ | .tableAddRow a b, ρ | .tableStack a b, ρ | .tableHConcat a b, ρ
  | .tableDrop a b, ρ | .setRef a b, ρ | .rawArrayOf _ a b, ρ | .rawArrayGet a b, ρ
  | .asTag _ a b, ρ | .seq a b, ρ | .tryCatch a b, ρ | .refineCheck _ _ a b, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ a ρ, noTvarSelf_rename Δ b ρ]
  | .let_ _ a b, ρ | .refineCast _ _ a b, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ a ρ, noTvarSelf_rename Δ b (liftRen 1 ρ)]
  | .tableCell a b c, ρ | .tableCellIndex a b c, ρ | .tableReplaceCol a b c, ρ | .tableRename a b c, ρ
  | .rawArraySet a b c, ρ | .if_ a b c, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ a ρ, noTvarSelf_rename Δ b ρ, noTvarSelf_rename Δ c ρ]
  | .tableRow tbl args, ρ | .tableSelect tbl args, ρ | .app tbl args, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ tbl ρ, noTvarSelfList_renameExprs Δ args ρ]
  | .tableLit _ _ _ rs, ρ => noTvarSelfRows_renameRows Δ rs ρ
  | .cases_ a _ _ s brs eb, ρ => by
    simp [rename, noTvarSelf, noTvarSelf_rename Δ s ρ,
      noTvarSelfBranches_renameBranches Δ a brs ρ, noTvarSelfOpt_renameOpt Δ eb ρ]

theorem noTvarSelfList_renameExprs (Δ : Adts) :
    ∀ (es : List Expr) (ρ : Nat → Nat), noTvarSelfList (renameExprs Δ ρ es) = noTvarSelfList es
  | [], _ => rfl
  | e :: es, ρ => by simp [renameExprs, noTvarSelfList, noTvarSelf_rename Δ e ρ, noTvarSelfList_renameExprs Δ es ρ]

theorem noTvarSelfFields_renameFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (ρ : Nat → Nat), noTvarSelfFields (renameFields Δ ρ fs) = noTvarSelfFields fs
  | [], _ => rfl
  | (_, e) :: fs, ρ => by
    simp [renameFields, noTvarSelfFields, noTvarSelf_rename Δ e ρ, noTvarSelfFields_renameFields Δ fs ρ]

theorem noTvarSelfRows_renameRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (ρ : Nat → Nat), noTvarSelfRows (renameRows Δ ρ rs) = noTvarSelfRows rs
  | [], _ => rfl
  | r :: rs, ρ => by
    simp [renameRows, noTvarSelfRows, noTvarSelfList_renameExprs Δ r ρ, noTvarSelfRows_renameRows Δ rs ρ]

theorem noTvarSelfBranches_renameBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (ρ : Nat → Nat),
      noTvarSelfBranches (renameBranches Δ adtId ρ bs) = noTvarSelfBranches bs
  | [], _ => rfl
  | (vi, b) :: bs, ρ => by
    simp [renameBranches, noTvarSelfBranches, noTvarSelf_rename Δ b (liftRen (branchArity Δ adtId vi) ρ),
      noTvarSelfBranches_renameBranches Δ adtId bs ρ]

theorem noTvarSelfOpt_renameOpt (Δ : Adts) :
    ∀ (o : Option Expr) (ρ : Nat → Nat), noTvarSelfOpt (renameOpt Δ ρ o) = noTvarSelfOpt o
  | none, _ => rfl
  | some e, ρ => noTvarSelf_rename Δ e ρ

theorem noTvarSelfList_renameBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (ρ : Nat → Nat),
      noTvarSelfList (renameBodies Δ sig nRec ρ bs) = noTvarSelfList bs
  | [], _, _, _ => rfl
  | b :: bs, [], nRec, ρ => by
    simp [renameBodies, noTvarSelfList, noTvarSelf_rename Δ b (liftRen nRec ρ),
      noTvarSelfList_renameBodies Δ bs [] nRec ρ]
  | b :: bs, (_, ps, _) :: ss, nRec, ρ => by
    simp [renameBodies, noTvarSelfList, noTvarSelf_rename Δ b (liftRen (ps.length + nRec) ρ),
      noTvarSelfList_renameBodies Δ bs ss nRec ρ]
end

private theorem eraseToDyn_liftN (Δ : Adts) (k : Nat) (σ : Nat → Expr) :
    (fun i => eraseToDyn (liftN Δ k σ i)) = liftN Δ k (fun i => eraseToDyn (σ i)) := by
  funext i
  unfold liftN
  split
  · rfl
  · exact eraseToDyn_rename Δ (σ (i - k)) (fun j => j + k)

private theorem eraseToDyn_shiftAllSubstEnv (dt dk dr : Nat) (σ : Nat → Expr) :
    (fun i => eraseToDyn (shiftAllSubstEnv dt dk dr σ i)) = fun i => eraseToDyn (σ i) := by
  funext i
  exact eraseToDyn_renameAllExpr (σ i) (fun j => j + dt) (fun j => j + dk) (fun j => j + dr)

private theorem shiftAllSubstEnv_eraseToDyn (dt dk dr : Nat) (σ : Nat → Expr) :
    shiftAllSubstEnv dt dk dr (fun i => eraseToDyn (σ i)) = fun i => eraseToDyn (σ i) := by
  funext i
  exact renameAllExpr_eraseToDyn_id (σ i) (fun j => j + dt) (fun j => j + dk) (fun j => j + dr)

private theorem eraseToDyn_shiftEnvByBinders :
    ∀ (pbs : List PolyBinder) (σ : Nat → Expr),
      (fun i => eraseToDyn (shiftEnvByBinders pbs σ i)) = fun i => eraseToDyn (σ i)
  | [], _ => rfl
  | .ty :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [eraseToDyn_shiftEnvByBinders bs, eraseToDyn_shiftAllSubstEnv]
  | .key _ :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [eraseToDyn_shiftEnvByBinders bs, eraseToDyn_shiftAllSubstEnv]
  | .row _ :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [eraseToDyn_shiftEnvByBinders bs, eraseToDyn_shiftAllSubstEnv]

private theorem shiftEnvByBinders_eraseToDyn :
    ∀ (pbs : List PolyBinder) (σ : Nat → Expr),
      shiftEnvByBinders pbs (fun i => eraseToDyn (σ i)) = fun i => eraseToDyn (σ i)
  | [], _ => rfl
  | .ty :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [shiftAllSubstEnv_eraseToDyn, shiftEnvByBinders_eraseToDyn bs]
  | .key _ :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [shiftAllSubstEnv_eraseToDyn, shiftEnvByBinders_eraseToDyn bs]
  | .row _ :: bs, σ => by
    dsimp only [shiftEnvByBinders]
    rw [shiftAllSubstEnv_eraseToDyn, shiftEnvByBinders_eraseToDyn bs]

mutual
theorem eraseToDyn_subst (Δ : Adts) :
    ∀ (e : Expr) (σ : Nat → Expr),
      eraseToDyn (subst Δ σ e) = subst Δ (fun i => eraseToDyn (σ i)) (eraseToDyn e)
  | .bvar _, _ | .gvar _, _ | .lit _, _ | .refVal _, _ | .arrVal _, _ | .allocUninit _, _ => rfl
  | .lam ps b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ b (liftN Δ ps.length σ), eraseToDyn_liftN]
  | .recLam sig bs idx pas, σ => by
    simp [subst, eraseToDyn, eraseToDynList_substBodies Δ bs sig sig.length σ]
  | .letrec sig bs b, σ => by
    simp [subst, eraseToDyn, eraseToDynList_substBodies Δ bs sig sig.length σ,
      eraseToDyn_subst Δ b (liftN Δ sig.length σ), eraseToDyn_liftN]
  | .methVal st b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ b (liftN Δ 1 σ), eraseToDyn_liftN]
  | .tyLam b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ b (shiftAllSubstEnv 1 0 0 σ),
      eraseToDyn_shiftAllSubstEnv, shiftAllSubstEnv_eraseToDyn]
  | .keyLam _ b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ b (shiftAllSubstEnv 0 1 0 σ),
      eraseToDyn_shiftAllSubstEnv, shiftAllSubstEnv_eraseToDyn]
  | .rowLam _ b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ b (shiftAllSubstEnv 0 0 1 σ),
      eraseToDyn_shiftAllSubstEnv, shiftAllSubstEnv_eraseToDyn]
  | .fold _ x, σ | .unfold x, σ | .tyApp x _, σ | .keyApp x _, σ | .rowApp x _, σ
  | .tupleGet x _, σ | .instFields x _, σ | .getField x _, σ | .getFieldDirect x _, σ
  | .rowColCount x, σ | .tableEmpty1 x _, σ | .tableEmptyFromRow x, σ | .tableLen x, σ
  | .tableColCount x, σ | .tableEmpty x, σ | .allocRef _ x, σ | .deref x, σ
  | .rawArrayLen x, σ | .isAdt _ x, σ | .isVariant _ _ x, σ | .sub x _, σ | .raise x, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ x σ]
  | .tuple _ es, σ | .rawArrayLit _ es, σ | .adtCtor _ _ _ _ es, σ | .primApp _ es, σ | .eqStep _ _ _ es, σ => by
    simp [subst, eraseToDyn, eraseToDynList_substExprs Δ es σ]
  | .record _ fs, σ | .rowLit _ fs, σ => by
    simp [subst, eraseToDyn, eraseToDynFields_substFields Δ fs σ]
  | .recExtend base upd, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ base σ, eraseToDynFields_substFields Δ upd σ]
  | .rowLit1 a b, σ | .rowGet a b, σ | .rowHas a b, σ | .rowColNameN a b, σ
  | .tableColNameN a b, σ | .tableRowN a b, σ | .tableAddRow a b, σ | .tableStack a b, σ | .tableHConcat a b, σ
  | .tableDrop a b, σ | .setRef a b, σ | .rawArrayOf _ a b, σ | .rawArrayGet a b, σ
  | .asTag _ a b, σ | .seq a b, σ | .tryCatch a b, σ | .refineCheck _ _ a b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ a σ, eraseToDyn_subst Δ b σ]
  | .let_ _ a b, σ | .refineCast _ _ a b, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ a σ, eraseToDyn_subst Δ b (liftN Δ 1 σ), eraseToDyn_liftN]
  | .tableCell a b c, σ | .tableCellIndex a b c, σ | .tableReplaceCol a b c, σ | .tableRename a b c, σ
  | .rawArraySet a b c, σ | .if_ a b c, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ a σ, eraseToDyn_subst Δ b σ, eraseToDyn_subst Δ c σ]
  | .tableRow tbl args, σ | .tableSelect tbl args, σ | .app tbl args, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ tbl σ, eraseToDynList_substExprs Δ args σ]
  | .tableLit _ _ _ rs, σ => by
    simp [subst, eraseToDyn, eraseToDynRows_substRows Δ rs σ]
  | .cases_ a _ _ s brs eb, σ => by
    simp [subst, eraseToDyn, eraseToDyn_subst Δ s σ,
      eraseToDynBranches_substBranches Δ a brs σ, eraseToDynOpt_substOpt Δ eb σ]

theorem eraseToDynList_substExprs (Δ : Adts) :
    ∀ (es : List Expr) (σ : Nat → Expr),
      eraseToDynList (substExprs Δ σ es) = substExprs Δ (fun i => eraseToDyn (σ i)) (eraseToDynList es)
  | [], _ => rfl
  | e :: es, σ => by simp [substExprs, eraseToDynList, eraseToDyn_subst Δ e σ, eraseToDynList_substExprs Δ es σ]

theorem eraseToDynFields_substFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) (σ : Nat → Expr),
      eraseToDynFields (substFields Δ σ fs) = substFields Δ (fun i => eraseToDyn (σ i)) (eraseToDynFields fs)
  | [], _ => rfl
  | (_, e) :: fs, σ => by
    simp [substFields, eraseToDynFields, eraseToDyn_subst Δ e σ, eraseToDynFields_substFields Δ fs σ]

theorem eraseToDynRows_substRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) (σ : Nat → Expr),
      eraseToDynRows (substRows Δ σ rs) = substRows Δ (fun i => eraseToDyn (σ i)) (eraseToDynRows rs)
  | [], _ => rfl
  | r :: rs, σ => by
    simp [substRows, eraseToDynRows, eraseToDynList_substExprs Δ r σ, eraseToDynRows_substRows Δ rs σ]

theorem eraseToDynBranches_substBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) (σ : Nat → Expr),
      eraseToDynBranches (substBranches Δ adtId σ bs) =
        substBranches Δ adtId (fun i => eraseToDyn (σ i)) (eraseToDynBranches bs)
  | [], _ => rfl
  | (vi, b) :: bs, σ => by
    simp [substBranches, eraseToDynBranches,
      eraseToDyn_subst Δ b (liftN Δ (branchArity Δ adtId vi) σ), eraseToDyn_liftN,
      eraseToDynBranches_substBranches Δ adtId bs σ]

theorem eraseToDynOpt_substOpt (Δ : Adts) :
    ∀ (o : Option Expr) (σ : Nat → Expr),
      eraseToDynOpt (substOpt Δ σ o) = substOpt Δ (fun i => eraseToDyn (σ i)) (eraseToDynOpt o)
  | none, _ => rfl
  | some e, σ => by simp [substOpt, eraseToDynOpt, eraseToDyn_subst Δ e σ]

theorem eraseToDynList_substBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) (σ : Nat → Expr),
      eraseToDynList (substBodies Δ sig nRec σ bs) =
        substBodies Δ (sig.map normRecSig) nRec (fun i => eraseToDyn (σ i)) (eraseToDynList bs)
  | [], _, _, _ => rfl
  | b :: bs, [], nRec, σ => by
    simp [substBodies, eraseToDynList, eraseToDyn_subst Δ b (liftN Δ nRec σ), eraseToDyn_liftN,
      eraseToDynList_substBodies Δ bs [] nRec σ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, σ => by
    dsimp only [substBodies, List.map, normRecSig, eraseToDynList]
    rw [eraseToDyn_subst Δ b (liftN Δ (ps.length + nRec) (shiftEnvByBinders pbs σ)),
      eraseToDyn_liftN, eraseToDyn_shiftEnvByBinders,
      List.length_replicate, shiftEnvByBinders_eraseToDyn,
      eraseToDynList_substBodies Δ bs ss nRec σ]
end

private theorem noTvarSelf_liftN (Δ : Adts) (k : Nat) {σ : Nat → Expr}
    (hσ : ∀ i, noTvarSelf (σ i) = true) (i : Nat) :
    noTvarSelf (liftN Δ k σ i) = true := by
  unfold liftN
  split
  · rfl
  · rw [noTvarSelf_rename]; exact hσ (i - k)

private theorem noTvarSelf_shiftAllSubstEnv (dt dk dr : Nat) {σ : Nat → Expr}
    (hσ : ∀ i, noTvarSelf (σ i) = true) (i : Nat) :
    noTvarSelf (shiftAllSubstEnv dt dk dr σ i) = true := by
  unfold shiftAllSubstEnv shiftAllExpr
  rw [noTvarSelf_renameAllExpr]
  exact hσ i

private theorem noTvarSelf_shiftEnvByBinders :
    ∀ (pbs : List PolyBinder) {σ : Nat → Expr},
      (∀ i, noTvarSelf (σ i) = true) → ∀ i, noTvarSelf (shiftEnvByBinders pbs σ i) = true
  | [], _, hσ => hσ
  | .ty :: bs, _, hσ => noTvarSelf_shiftEnvByBinders bs (noTvarSelf_shiftAllSubstEnv 1 0 0 hσ)
  | .key _ :: bs, _, hσ => noTvarSelf_shiftEnvByBinders bs (noTvarSelf_shiftAllSubstEnv 0 1 0 hσ)
  | .row _ :: bs, _, hσ => noTvarSelf_shiftEnvByBinders bs (noTvarSelf_shiftAllSubstEnv 0 0 1 hσ)

mutual
theorem noTvarSelf_subst (Δ : Adts) :
    ∀ (e : Expr) {σ : Nat → Expr},
      noTvarSelf e = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelf (subst Δ σ e) = true
  | .bvar i, _, _, hσ => hσ i
  | .gvar _, _, _, _ | .lit _, _, _, _ | .refVal _, _, _, _ | .arrVal _, _, _, _ | .allocUninit _, _, _, _ => rfl
  | .methVal _ b, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, h.1, noTvarSelf_subst Δ b h.2 (noTvarSelf_liftN Δ 1 hσ)]
  | .lam ps b, _, h, hσ => noTvarSelf_subst Δ b h (noTvarSelf_liftN Δ ps.length hσ)
  | .recLam sig bs _ _, _, h, hσ => noTvarSelfList_substBodies Δ bs sig sig.length h hσ
  | .letrec sig bs b, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelfList_substBodies Δ bs sig sig.length h.1 hσ,
      noTvarSelf_subst Δ b h.2 (noTvarSelf_liftN Δ sig.length hσ)]
  | .tyLam b, _, h, hσ => noTvarSelf_subst Δ b h (noTvarSelf_shiftAllSubstEnv 1 0 0 hσ)
  | .keyLam _ b, _, h, hσ => noTvarSelf_subst Δ b h (noTvarSelf_shiftAllSubstEnv 0 1 0 hσ)
  | .rowLam _ b, _, h, hσ => noTvarSelf_subst Δ b h (noTvarSelf_shiftAllSubstEnv 0 0 1 hσ)
  | .fold _ x, _, h, hσ | .unfold x, _, h, hσ | .tyApp x _, _, h, hσ | .keyApp x _, _, h, hσ | .rowApp x _, _, h, hσ
  | .tupleGet x _, _, h, hσ | .instFields x _, _, h, hσ | .getField x _, _, h, hσ | .getFieldDirect x _, _, h, hσ
  | .rowColCount x, _, h, hσ | .tableEmpty1 x _, _, h, hσ | .tableEmptyFromRow x, _, h, hσ | .tableLen x, _, h, hσ
  | .tableColCount x, _, h, hσ | .tableEmpty x, _, h, hσ | .allocRef _ x, _, h, hσ | .deref x, _, h, hσ
  | .rawArrayLen x, _, h, hσ | .isAdt _ x, _, h, hσ | .isVariant _ _ x, _, h, hσ | .sub x _, _, h, hσ | .raise x, _, h, hσ =>
    noTvarSelf_subst Δ x h hσ
  | .tuple _ es, _, h, hσ | .rawArrayLit _ es, _, h, hσ | .adtCtor _ _ _ _ es, _, h, hσ
  | .primApp _ es, _, h, hσ | .eqStep _ _ _ es, _, h, hσ =>
    noTvarSelfList_substExprs Δ es h hσ
  | .record _ fs, _, h, hσ | .rowLit _ fs, _, h, hσ => noTvarSelfFields_substFields Δ fs h hσ
  | .recExtend base upd, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ base h.1 hσ, noTvarSelfFields_substFields Δ upd h.2 hσ]
  | .rowLit1 a b, _, h, hσ | .rowGet a b, _, h, hσ | .rowHas a b, _, h, hσ | .rowColNameN a b, _, h, hσ
  | .tableColNameN a b, _, h, hσ | .tableRowN a b, _, h, hσ | .tableAddRow a b, _, h, hσ
  | .tableStack a b, _, h, hσ | .tableHConcat a b, _, h, hσ | .tableDrop a b, _, h, hσ
  | .setRef a b, _, h, hσ | .rawArrayOf _ a b, _, h, hσ | .rawArrayGet a b, _, h, hσ
  | .asTag _ a b, _, h, hσ | .seq a b, _, h, hσ | .tryCatch a b, _, h, hσ | .refineCheck _ _ a b, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ a h.1 hσ, noTvarSelf_subst Δ b h.2 hσ]
  | .let_ _ a b, _, h, hσ | .refineCast _ _ a b, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ a h.1 hσ, noTvarSelf_subst Δ b h.2 (noTvarSelf_liftN Δ 1 hσ)]
  | .tableCell a b c, _, h, hσ | .tableCellIndex a b c, _, h, hσ | .tableReplaceCol a b c, _, h, hσ
  | .tableRename a b c, _, h, hσ | .rawArraySet a b c, _, h, hσ | .if_ a b c, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ a h.1.1 hσ,
      noTvarSelf_subst Δ b h.1.2 hσ, noTvarSelf_subst Δ c h.2 hσ]
  | .tableRow tbl args, _, h, hσ | .tableSelect tbl args, _, h, hσ | .app tbl args, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ tbl h.1 hσ, noTvarSelfList_substExprs Δ args h.2 hσ]
  | .tableLit _ _ _ rs, _, h, hσ => noTvarSelfRows_substRows Δ rs h hσ
  | .cases_ a _ _ s brs eb, _, h, hσ => by
    simp only [noTvarSelf, Bool.and_eq_true] at h
    simp [subst, noTvarSelf, noTvarSelf_subst Δ s h.1.1 hσ,
      noTvarSelfBranches_substBranches Δ a brs h.1.2 hσ, noTvarSelfOpt_substOpt Δ eb h.2 hσ]

theorem noTvarSelfList_substExprs (Δ : Adts) :
    ∀ (es : List Expr) {σ : Nat → Expr},
      noTvarSelfList es = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelfList (substExprs Δ σ es) = true
  | [], _, _, _ => rfl
  | e :: es, _, h, hσ => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substExprs, noTvarSelfList, noTvarSelf_subst Δ e h.1 hσ, noTvarSelfList_substExprs Δ es h.2 hσ]

theorem noTvarSelfFields_substFields (Δ : Adts) :
    ∀ (fs : List (PString × Expr)) {σ : Nat → Expr},
      noTvarSelfFields fs = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelfFields (substFields Δ σ fs) = true
  | [], _, _, _ => rfl
  | (_, e) :: fs, _, h, hσ => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at h
    simp [substFields, noTvarSelfFields, noTvarSelf_subst Δ e h.1 hσ, noTvarSelfFields_substFields Δ fs h.2 hσ]

theorem noTvarSelfRows_substRows (Δ : Adts) :
    ∀ (rs : List (List Expr)) {σ : Nat → Expr},
      noTvarSelfRows rs = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelfRows (substRows Δ σ rs) = true
  | [], _, _, _ => rfl
  | r :: rs, _, h, hσ => by
    simp only [noTvarSelfRows, Bool.and_eq_true] at h
    simp [substRows, noTvarSelfRows, noTvarSelfList_substExprs Δ r h.1 hσ, noTvarSelfRows_substRows Δ rs h.2 hσ]

theorem noTvarSelfBranches_substBranches (Δ : Adts) (adtId : Nat) :
    ∀ (bs : List (Nat × Expr)) {σ : Nat → Expr},
      noTvarSelfBranches bs = true → (∀ i, noTvarSelf (σ i) = true) →
      noTvarSelfBranches (substBranches Δ adtId σ bs) = true
  | [], _, _, _ => rfl
  | (vi, b) :: bs, _, h, hσ => by
    simp only [noTvarSelfBranches, Bool.and_eq_true] at h
    simp [substBranches, noTvarSelfBranches,
      noTvarSelf_subst Δ b h.1 (noTvarSelf_liftN Δ (branchArity Δ adtId vi) hσ),
      noTvarSelfBranches_substBranches Δ adtId bs h.2 hσ]

theorem noTvarSelfOpt_substOpt (Δ : Adts) :
    ∀ (o : Option Expr) {σ : Nat → Expr},
      noTvarSelfOpt o = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelfOpt (substOpt Δ σ o) = true
  | none, _, _, _ => rfl
  | some e, _, h, hσ => noTvarSelf_subst Δ e h hσ

theorem noTvarSelfList_substBodies (Δ : Adts) :
    ∀ (bs : List Expr) (sig : List RecSig) (nRec : Nat) {σ : Nat → Expr},
      noTvarSelfList bs = true → (∀ i, noTvarSelf (σ i) = true) → noTvarSelfList (substBodies Δ sig nRec σ bs) = true
  | [], _, _, _, _, _ => rfl
  | b :: bs, [], nRec, _, h, hσ => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substBodies, noTvarSelfList, noTvarSelf_subst Δ b h.1 (noTvarSelf_liftN Δ nRec hσ),
      noTvarSelfList_substBodies Δ bs [] nRec h.2 hσ]
  | b :: bs, (pbs, ps, _) :: ss, nRec, _, h, hσ => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [substBodies, noTvarSelfList,
      noTvarSelf_subst Δ b h.1 (noTvarSelf_liftN Δ (ps.length + nRec) (noTvarSelf_shiftEnvByBinders pbs hσ)),
      noTvarSelfList_substBodies Δ bs ss nRec h.2 hσ]
end

theorem eraseToDyn_substList (Δ : Adts) (vs : List Expr) (e : Expr) :
    eraseToDyn (substList Δ vs e) = substList Δ (eraseToDynList vs) (eraseToDyn e) := by
  unfold substList
  rw [eraseToDyn_subst]
  congr 1
  funext i
  unfold substEnv
  split
  · rename_i hi
    have hi' : i < (eraseToDynList vs).length := by rw [eraseToDynList_length]; exact hi
    split
    · simp only [eraseToDynList_eq_map, List.getElem_map]
    · rename_i hni'; exact False.elim (hni' hi')
  · rename_i hni
    have hni' : ¬ i < (eraseToDynList vs).length := by rw [eraseToDynList_length]; exact hni
    split
    · rename_i hi'; exact False.elim (hni' hi')
    · simp only [eraseToDynList_length, eraseToDyn]

theorem noTvarSelfList_forall {vs : List Expr} :
    noTvarSelfList vs = true ↔ ∀ v ∈ vs, noTvarSelf v = true := by
  induction vs with
  | nil => simp [noTvarSelfList]
  | cons v vs ih => simp [noTvarSelfList, ih]

theorem noTvarSelfFields_forall {fs : List (PString × Expr)} :
    noTvarSelfFields fs = true ↔ ∀ p ∈ fs, noTvarSelf p.2 = true := by
  induction fs with
  | nil => simp [noTvarSelfFields]
  | cons p fs ih => rcases p with ⟨_, _⟩; simp [noTvarSelfFields, ih]

theorem noTvarSelfRows_forall {rs : List (List Expr)} :
    noTvarSelfRows rs = true ↔ ∀ r ∈ rs, noTvarSelfList r = true := by
  induction rs with
  | nil => simp [noTvarSelfRows]
  | cons r rs ih => simp [noTvarSelfRows, ih]

theorem noTvarSelfList_append {xs ys : List Expr}
    (hx : noTvarSelfList xs = true) (hy : noTvarSelfList ys = true) :
    noTvarSelfList (xs ++ ys) = true := by
  rw [noTvarSelfList_forall] at hx hy ⊢
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact hx v h
  · exact hy v h

theorem noTvarSelfFields_append {xs ys : List (PString × Expr)}
    (hx : noTvarSelfFields xs = true) (hy : noTvarSelfFields ys = true) :
    noTvarSelfFields (xs ++ ys) = true := by
  rw [noTvarSelfFields_forall] at hx hy ⊢
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hx p h
  · exact hy p h

theorem noTvarSelfRows_append {xs ys : List (List Expr)}
    (hx : noTvarSelfRows xs = true) (hy : noTvarSelfRows ys = true) :
    noTvarSelfRows (xs ++ ys) = true := by
  rw [noTvarSelfRows_forall] at hx hy ⊢
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact hx r h
  · exact hy r h

theorem noTvarSelf_substList (Δ : Adts) {vs : List Expr} {e : Expr}
    (hvs : noTvarSelfList vs = true) (he : noTvarSelf e = true) :
    noTvarSelf (substList Δ vs e) = true := by
  refine noTvarSelf_subst Δ e he (fun i => ?_)
  unfold substEnv
  by_cases hi : i < vs.length
  · simp only [hi, ↓reduceDIte]
    exact noTvarSelfList_forall.mp hvs vs[i] (List.getElem_mem hi)
  · simp only [hi, ↓reduceDIte, noTvarSelf]

theorem eraseToDyn_mkRecLams (sig : List RecSig) (bodies : List Expr) :
    eraseToDynList (mkRecLams sig bodies) = mkRecLams (sig.map normRecSig) (eraseToDynList bodies) := by
  rw [eraseToDynList_eq_map]
  simp [mkRecLams, eraseToDyn]

theorem noTvarSelfList_mkRecLams (sig : List RecSig) {bodies : List Expr}
    (hb : noTvarSelfList bodies = true) :
    noTvarSelfList (mkRecLams sig bodies) = true := by
  rw [noTvarSelfList_forall]
  intro v hv
  unfold mkRecLams at hv
  rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
  exact hb

theorem eraseToDyn_bindMethodSelf (Δ : Adts) (recVal : Expr) (selfTy : Ty) (fnBody : Expr) :
    eraseToDyn (bindMethodSelf Δ (eraseToDyn recVal) (normSelfTy selfTy) (eraseToDyn fnBody)) =
      eraseToDyn (bindMethodSelf Δ recVal selfTy fnBody) := by
  cases selfTy <;>
    simp [bindMethodSelf, normSelfTy, eraseToDyn_substList, eraseToDynList, eraseToDyn, eraseToDyn_idem]

theorem noTvarSelf_bindMethodSelf (Δ : Adts) {recVal : Expr} (selfTy : Ty) {fnBody : Expr}
    (hr : noTvarSelf recVal = true) (hb : noTvarSelf fnBody = true) :
    noTvarSelf (bindMethodSelf Δ recVal selfTy fnBody) = true := by
  cases selfTy <;> exact noTvarSelf_substList Δ (by simp [noTvarSelfList, noTvarSelf, hr]) hb

theorem eraseToDyn_wrapPolyApps :
    ∀ (pas : List PolyArg) (e : Expr),
      eraseToDyn (wrapPolyApps e pas) = wrapPolyApps (eraseToDyn e) (pas.map normPolyArg)
  | [], _ => rfl
  | .ty _ :: rest, e | .key _ :: rest, e | .row _ :: rest, e => by
    simp [wrapPolyApps, normPolyArg, eraseToDyn_wrapPolyApps rest, eraseToDyn]

theorem noTvarSelf_wrapPolyApps :
    ∀ (pas : List PolyArg) {e : Expr}, noTvarSelf e = true → noTvarSelf (wrapPolyApps e pas) = true
  | [], _, h => h
  | .ty _ :: rest, _, h | .key _ :: rest, _, h | .row _ :: rest, _, h =>
    noTvarSelf_wrapPolyApps rest h

theorem lookupFieldInst_map_normFieldInst :
    ∀ (insts : List FieldPolyInst) (k : PString),
      lookupFieldInst (insts.map normFieldInst) k =
        (lookupFieldInst insts k).map (fun (pas, ps) => (pas.map normPolyArg, List.replicate ps.length .top))
  | [], _ => rfl
  | (k', pas, ps) :: rest, k => by
    dsimp only [List.map, normFieldInst, lookupFieldInst]
    by_cases hkeq : k' == k
    · simp [hkeq]
    · simp [hkeq, lookupFieldInst_map_normFieldInst rest k]

private theorem map_bvar_eraseToDyn (n : Nat) :
    eraseToDynList ((List.range n).map Expr.bvar) = (List.range n).map Expr.bvar := by
  rw [eraseToDynList_eq_map, List.map_map]
  exact List.map_congr_left (fun _ _ => rfl)

private theorem map_bvar_noTvarSelf (n : Nat) :
    noTvarSelfList ((List.range n).map Expr.bvar) = true := by
  rw [noTvarSelfList_forall]
  intro v hv
  rcases List.mem_map.mp hv with ⟨_, _, rfl⟩
  rfl

theorem eraseToDyn_applyInstFieldVal (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty) (fv : Expr) :
    eraseToDyn (applyInstFieldVal Δ pArgs ps fv) =
      applyInstFieldVal Δ (pArgs.map normPolyArg) (List.replicate ps.length .top) (eraseToDyn fv) := by
  cases fv <;>
    simp [applyInstFieldVal, eraseToDyn, eraseToDyn_wrapPolyApps, eraseToDyn_rename, map_bvar_eraseToDyn]

theorem noTvarSelf_applyInstFieldVal (Δ : Adts) (pArgs : List PolyArg) (ps : List Ty) {fv : Expr}
    (hfv : noTvarSelf fv = true) :
    noTvarSelf (applyInstFieldVal Δ pArgs ps fv) = true := by
  have hren : noTvarSelf (wrapPolyApps (rename Δ (fun i => i + ps.length) fv) pArgs) = true :=
    noTvarSelf_wrapPolyApps pArgs (by rw [noTvarSelf_rename Δ fv (fun i => i + ps.length)]; exact hfv)
  cases fv with
  | methVal st b =>
    simp only [noTvarSelf, Bool.and_eq_true] at hfv
    simp [applyInstFieldVal, noTvarSelf, hfv.1, noTvarSelf_wrapPolyApps pArgs hfv.2]
  | _ =>
    simp [applyInstFieldVal, noTvarSelf, map_bvar_noTvarSelf, hren]

theorem eraseToDynFields_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ (vfs : List (PString × Expr)),
      eraseToDynFields (applyInstFields Δ insts vfs) =
        applyInstFields Δ (insts.map normFieldInst) (eraseToDynFields vfs)
  | [] => rfl
  | (k, fv) :: rest => by
    dsimp only [applyInstFields, eraseToDynFields]
    rw [lookupFieldInst_map_normFieldInst, eraseToDynFields_applyInstFields Δ insts rest]
    cases lookupFieldInst insts k with
    | none => rfl
    | some pair => rcases pair with ⟨pas, ps⟩; simp [eraseToDyn_applyInstFieldVal]

theorem noTvarSelfFields_applyInstFields (Δ : Adts) (insts : List FieldPolyInst) :
    ∀ {vfs : List (PString × Expr)},
      noTvarSelfFields vfs = true → noTvarSelfFields (applyInstFields Δ insts vfs) = true
  | [], _ => rfl
  | (k, fv) :: rest, h => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at h
    dsimp only [applyInstFields, noTvarSelfFields]
    rw [noTvarSelfFields_applyInstFields Δ insts h.2, Bool.and_true]
    cases lookupFieldInst insts k with
    | none => exact h.1
    | some pair => rcases pair with ⟨pas, ps⟩; exact noTvarSelf_applyInstFieldVal Δ pas ps h.1

theorem lookupFieldExpr_eraseToDynFields :
    ∀ (vfs : List (PString × Expr)) (k : PString),
      lookupFieldExpr (eraseToDynFields vfs) k = (lookupFieldExpr vfs k).map eraseToDyn
  | [], _ => rfl
  | (k', fv) :: rest, k => by
    dsimp only [eraseToDynFields, lookupFieldExpr]
    by_cases hk : k' == k
    · simp [hk]
    · simp [hk, lookupFieldExpr_eraseToDynFields rest k]

theorem noTvarSelf_of_lookupFieldExpr :
    ∀ {vfs : List (PString × Expr)} {k : PString} {fv : Expr},
      noTvarSelfFields vfs = true → lookupFieldExpr vfs k = some fv → noTvarSelf fv = true
  | [], _, _, _, h => by cases h
  | (k', v) :: rest, k, fv, hfs, hlk => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at hfs
    unfold lookupFieldExpr at hlk
    by_cases hk : k' == k
    · simp [hk] at hlk; subst hlk; exact hfs.1
    · simp [hk] at hlk; exact noTvarSelf_of_lookupFieldExpr hfs.2 hlk

theorem eraseToDynFields_mergeRecExtend (vfs uvs : List (PString × Expr)) :
    eraseToDynFields (mergeRecExtend vfs uvs) = mergeRecExtend (eraseToDynFields vfs) (eraseToDynFields uvs) := by
  have hrep : ∀ (l : List (PString × Expr)),
      eraseToDynFields (replaceRecExtendFields uvs l) =
        replaceRecExtendFields (eraseToDynFields uvs) (eraseToDynFields l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, fv⟩
      dsimp only [replaceRecExtendFields, eraseToDynFields]
      rw [lookupFieldExpr_eraseToDynFields, ih]
      cases lookupFieldExpr uvs k <;> rfl
  have happ : ∀ (l : List (PString × Expr)),
      eraseToDynFields (appendRecExtendFields vfs l) =
        appendRecExtendFields (eraseToDynFields vfs) (eraseToDynFields l) := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, uv⟩
      dsimp only [appendRecExtendFields, eraseToDynFields]
      rw [lookupFieldExpr_eraseToDynFields]
      cases lookupFieldExpr vfs k <;> simp [eraseToDynFields, ih]
  unfold mergeRecExtend
  rw [eraseToDynFields_append, hrep, happ]

theorem noTvarSelfFields_mergeRecExtend {vfs uvs : List (PString × Expr)}
    (hv : noTvarSelfFields vfs = true) (hu : noTvarSelfFields uvs = true) :
    noTvarSelfFields (mergeRecExtend vfs uvs) = true := by
  have hrep : ∀ {l : List (PString × Expr)},
      noTvarSelfFields l = true → noTvarSelfFields (replaceRecExtendFields uvs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, fv⟩
      simp only [noTvarSelfFields, Bool.and_eq_true] at hl
      dsimp only [replaceRecExtendFields, noTvarSelfFields]
      rw [ih hl.2, Bool.and_true]
      cases hlk : lookupFieldExpr uvs k with
      | none => exact hl.1
      | some uv => exact noTvarSelf_of_lookupFieldExpr hu hlk
  have happ : ∀ {l : List (PString × Expr)},
      noTvarSelfFields l = true → noTvarSelfFields (appendRecExtendFields vfs l) = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, uv⟩
      simp only [noTvarSelfFields, Bool.and_eq_true] at hl
      dsimp only [appendRecExtendFields]
      cases lookupFieldExpr vfs k with
      | some _ => exact ih hl.2
      | none => simp [noTvarSelfFields, hl.1, ih hl.2]
  exact noTvarSelfFields_append (hrep hv) (happ hu)


theorem eraseToDyn_eq_lit_iff {e : Expr} {l : Lit} :
    eraseToDyn e = .lit l ↔ e = .lit l := by
  cases e <;> simp [eraseToDyn]

private theorem zip_valOrderCmpLoop_eraseToDyn {fuel : Nat}
    (ih : ∀ a b, valOrderCmpLoop fuel (eraseToDyn a) (eraseToDyn b) = valOrderCmpLoop fuel a b) :
    ∀ (es1 es2 : List Expr) (acc : Ordering),
      ((eraseToDynList es1).zip (eraseToDynList es2)).foldlM
        (fun a (x, y) => do let r ← valOrderCmpLoop fuel x y; pure (if a == Ordering.eq then r else a)) acc =
      (es1.zip es2).foldlM
        (fun a (x, y) => do let r ← valOrderCmpLoop fuel x y; pure (if a == Ordering.eq then r else a)) acc
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, acc => by
    dsimp only [eraseToDynList, List.zip_cons_cons, List.foldlM]
    rw [ih x y]
    exact congrArg (Bind.bind _) (funext fun r => zip_valOrderCmpLoop_eraseToDyn ih xs ys _)

theorem valOrderCmpLoop_eraseToDyn :
    ∀ (fuel : Nat) (v1 v2 : Expr),
      valOrderCmpLoop fuel (eraseToDyn v1) (eraseToDyn v2) = valOrderCmpLoop fuel v1 v2
  | 0, _, _ => rfl
  | fuel + 1, v1, v2 => by
    unfold valOrderCmpLoop
    rw [peelWrappers_eraseToDyn, peelWrappers_eraseToDyn]
    generalize peelWrappers v1 = u1, peelWrappers v2 = u2
    cases u1 with
    | lit l1 =>
      cases l1 <;> (cases u2 with | lit l2 => cases l2 <;> rfl | _ => rfl)
    | tuple _ es1 =>
      cases u2 with
      | tuple _ es2 =>
        dsimp only [eraseToDyn]
        rw [eraseToDynList_length, eraseToDynList_length]
        by_cases hlen : (es1.length != es2.length) = true
        · simp only [hlen, ↓reduceIte]
        · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
          exact zip_valOrderCmpLoop_eraseToDyn (valOrderCmpLoop_eraseToDyn fuel) es1 es2 Ordering.eq
      | _ => rfl
    | _ => rfl

theorem valLtFn_eraseToDyn (v1 v2 : Expr) :
    valLtFn (eraseToDyn v1) (eraseToDyn v2) = valLtFn v1 v2 := by
  unfold valLtFn
  rw [valDepth_eraseToDyn, valDepth_eraseToDyn, valOrderCmpLoop_eraseToDyn]

theorem valGtFn_eraseToDyn (v1 v2 : Expr) :
    valGtFn (eraseToDyn v1) (eraseToDyn v2) = valGtFn v1 v2 := by
  unfold valGtFn
  rw [valDepth_eraseToDyn, valDepth_eraseToDyn, valOrderCmpLoop_eraseToDyn]

private theorem unaryTopBool_eraseToDyn {f : Expr → Except DynErr Bool}
    (hf : ∀ v, f (eraseToDyn v) = f v) :
    ∀ (args : List Expr), unaryTopBool f (eraseToDynList args) = unaryTopBool f args
  | [] => rfl
  | [v] => by simp [eraseToDynList, unaryTopBool, isVal_eraseToDyn, hf]
  | _ :: _ :: _ => rfl

private theorem binTopBool_eraseToDyn {f : Expr → Expr → Except DynErr Bool}
    (hf : ∀ v1 v2, f (eraseToDyn v1) (eraseToDyn v2) = f v1 v2) :
    ∀ (args : List Expr), binTopBool f (eraseToDynList args) = binTopBool f args
  | [] => rfl
  | [_] => rfl
  | [v1, v2] => by simp [eraseToDynList, binTopBool, isVal_eraseToDyn, hf]
  | _ :: _ :: _ :: _ => rfl

private theorem any_key_eraseToDynFields (k : PString) :
    ∀ (fs : List (PString × Expr)),
      (eraseToDynFields fs).any (fun (fk, _) => fk == k) = fs.any (fun (fk, _) => fk == k)
  | [] => rfl
  | (fk, _) :: rest => by simp [eraseToDynFields, any_key_eraseToDynFields k rest]

private theorem hasField_eraseToDyn :
    ∀ (args : List Expr),
      recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) (eraseToDynList args) =
      recStrBool (fun fs k => .ok (fs.any (fun (fk, _) => fk == k))) args
  | [] => rfl
  | [_] => rfl
  | [v, k] => by
    cases k with
    | lit lk =>
      cases lk with
      | str s =>
        dsimp only [eraseToDynList, eraseToDyn, recStrBool]
        rw [peelWrappers_eraseToDyn, isVal_eraseToDyn]
        generalize peelWrappers v = u
        cases u with
        | record al fs =>
          cases al <;> simp [eraseToDyn, normOptAlloc, any_key_eraseToDynFields]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | v :: k :: _ :: _ => by
    dsimp only [eraseToDynList, recStrBool]
    cases k with
    | lit lk => cases lk <;> rfl
    | _ => rfl

private theorem unaryNum_eraseToDyn {α : Type} (wrap : Except DynErr α → Except DynErr Expr)
    (fn : (NumVal → Except DynErr α) → List Expr → Option (Except DynErr Expr))
    (f : NumVal → Except DynErr α)
    (hdef : ∀ xs, fn f xs = match xs with | [.lit (.num a)] => some (wrap (f a)) | _ => none)
    (args : List Expr) :
    fn f (eraseToDynList args) = fn f args := by
  rw [hdef, hdef]
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => cases a <;> rfl
    | cons _ _ =>
      dsimp only [eraseToDynList]
      cases a with
      | lit l => cases l <;> rfl
      | _ => rfl

private theorem unaryStr_eraseToDyn {α : Type} (wrap : Except DynErr α → Except DynErr Expr)
    (fn : (PString → Except DynErr α) → List Expr → Option (Except DynErr Expr))
    (f : PString → Except DynErr α)
    (hdef : ∀ xs, fn f xs = match xs with | [.lit (.str a)] => some (wrap (f a)) | _ => none)
    (args : List Expr) :
    fn f (eraseToDynList args) = fn f args := by
  rw [hdef, hdef]
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => cases a <;> rfl
    | cons _ _ =>
      dsimp only [eraseToDynList]
      cases a with
      | lit l => cases l <;> rfl
      | _ => rfl

private theorem unaryBoolBool_eraseToDyn (f : Bool → Except DynErr Bool) :
    ∀ (args : List Expr), unaryBoolBool f (eraseToDynList args) = unaryBoolBool f args
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: _ :: _ => by
    dsimp only [eraseToDynList, unaryBoolBool]
    cases a with
    | lit l => cases l <;> rfl
    | _ => rfl

private theorem raiseFieldNotFoundStep_eraseToDyn :
    ∀ (args : List Expr), raiseFieldNotFoundStep (eraseToDynList args) = raiseFieldNotFoundStep args
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: _ :: _ => by
    dsimp only [eraseToDynList, raiseFieldNotFoundStep]
    cases a with
    | lit l => cases l <;> rfl
    | _ => rfl

private theorem raiseEqualityFailureStep_eraseToDyn :
    ∀ (args : List Expr), raiseEqualityFailureStep (eraseToDynList args) = raiseEqualityFailureStep args
  | [] => rfl
  | [a] => by cases a <;> rfl
  | a :: _ :: _ => by
    dsimp only [eraseToDynList, raiseEqualityFailureStep]
    cases a with
    | lit l => cases l <;> rfl
    | _ => rfl

private theorem binNum_eraseToDyn {α : Type} (wrap : Except DynErr α → Except DynErr Expr)
    (fn : (NumVal → NumVal → Except DynErr α) → List Expr → Option (Except DynErr Expr))
    (f : NumVal → NumVal → Except DynErr α)
    (hdef : ∀ xs, fn f xs = match xs with | [.lit (.num a), .lit (.num b)] => some (wrap (f a b)) | _ => none)
    (args : List Expr) :
    fn f (eraseToDynList args) = fn f args := by
  rw [hdef, hdef]
  cases args with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil =>
      dsimp only [eraseToDynList]
      cases a with | lit l => cases l <;> rfl | _ => rfl
    | cons b r2 =>
      cases r2 with
      | nil =>
        dsimp only [eraseToDynList]
        cases a with
        | lit la => cases la <;> (cases b <;> rfl)
        | _ => rfl
      | cons _ _ =>
        dsimp only [eraseToDynList]
        cases a with
        | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)
        | _ => rfl

private theorem binStr_eraseToDyn {α : Type} (wrap : Except DynErr α → Except DynErr Expr)
    (fn : (PString → PString → Except DynErr α) → List Expr → Option (Except DynErr Expr))
    (f : PString → PString → Except DynErr α)
    (hdef : ∀ xs, fn f xs = match xs with | [.lit (.str a), .lit (.str b)] => some (wrap (f a b)) | _ => none)
    (args : List Expr) :
    fn f (eraseToDynList args) = fn f args := by
  rw [hdef, hdef]
  cases args with
  | nil => rfl
  | cons a r1 =>
    cases r1 with
    | nil =>
      dsimp only [eraseToDynList]
      cases a with | lit l => cases l <;> rfl | _ => rfl
    | cons b r2 =>
      cases r2 with
      | nil =>
        dsimp only [eraseToDynList]
        cases a with
        | lit la => cases la <;> (cases b <;> rfl)
        | _ => rfl
      | cons _ _ =>
        dsimp only [eraseToDynList]
        cases a with
        | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)
        | _ => rfl

private theorem strNumStr_eraseToDyn (f : PString → NumVal → Except DynErr PString) :
    ∀ (args : List Expr), strNumStr f (eraseToDynList args) = strNumStr f args
  | [] => rfl
  | [a] => by dsimp only [eraseToDynList, strNumStr]; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [a, b] => by
    dsimp only [eraseToDynList, strNumStr]
    cases a with | lit la => (cases la <;> cases b <;> rfl) | _ => rfl
  | a :: b :: _ :: _ => by
    dsimp only [eraseToDynList, strNumStr]
    cases a with
    | lit la => cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)
    | _ => rfl

private theorem triNumBool_eraseToDyn (f : NumVal → NumVal → NumVal → Except DynErr Bool) :
    ∀ (args : List Expr), triNumBool f (eraseToDynList args) = triNumBool f args
  | [] => rfl
  | [a] => by dsimp only [eraseToDynList, triNumBool]; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [a, b] => by
    dsimp only [eraseToDynList, triNumBool]
    cases a with | lit la => (cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)) | _ => rfl
  | [a, b, c] => by
    dsimp only [eraseToDynList, triNumBool]
    cases a with
    | lit la => cases la <;> (cases b with | lit lb => (cases lb <;> cases c <;> rfl) | _ => rfl)
    | _ => rfl
  | a :: b :: c :: _ :: _ => by
    dsimp only [eraseToDynList, triNumBool]
    cases a with
    | lit la =>
      cases la <;> (cases b with
        | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl)
        | _ => rfl)
    | _ => rfl

private theorem triStrStr_eraseToDyn (f : PString → PString → PString → Except DynErr PString) :
    ∀ (args : List Expr), triStrStr f (eraseToDynList args) = triStrStr f args
  | [] => rfl
  | [a] => by dsimp only [eraseToDynList, triStrStr]; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [a, b] => by
    dsimp only [eraseToDynList, triStrStr]
    cases a with | lit la => (cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)) | _ => rfl
  | [a, b, c] => by
    dsimp only [eraseToDynList, triStrStr]
    cases a with
    | lit la => cases la <;> (cases b with | lit lb => (cases lb <;> cases c <;> rfl) | _ => rfl)
    | _ => rfl
  | a :: b :: c :: _ :: _ => by
    dsimp only [eraseToDynList, triStrStr]
    cases a with
    | lit la =>
      cases la <;> (cases b with
        | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl)
        | _ => rfl)
    | _ => rfl

private theorem strNumNumStr_eraseToDyn (f : PString → NumVal → NumVal → Except DynErr PString) :
    ∀ (args : List Expr), strNumNumStr f (eraseToDynList args) = strNumNumStr f args
  | [] => rfl
  | [a] => by dsimp only [eraseToDynList, strNumNumStr]; cases a with | lit l => cases l <;> rfl | _ => rfl
  | [a, b] => by
    dsimp only [eraseToDynList, strNumNumStr]
    cases a with | lit la => (cases la <;> (cases b with | lit lb => cases lb <;> rfl | _ => rfl)) | _ => rfl
  | [a, b, c] => by
    dsimp only [eraseToDynList, strNumNumStr]
    cases a with
    | lit la => cases la <;> (cases b with | lit lb => (cases lb <;> cases c <;> rfl) | _ => rfl)
    | _ => rfl
  | a :: b :: c :: _ :: _ => by
    dsimp only [eraseToDynList, strNumNumStr]
    cases a with
    | lit la =>
      cases la <;> (cases b with
        | lit lb => cases lb <;> (cases c with | lit lc => cases lc <;> rfl | _ => rfl)
        | _ => rfl)
    | _ => rfl

private theorem tag_peel_eraseToDyn (v : Expr) :
    (match peelWrappers (eraseToDyn v) with | .lit (.bool _) => true | _ => false) =
      (match peelWrappers v with | .lit (.bool _) => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .lit (.num _) => true | _ => false) =
      (match peelWrappers v with | .lit (.num _) => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .lit (.str _) => true | _ => false) =
      (match peelWrappers v with | .lit (.str _) => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .lit .nothing => true | _ => false) =
      (match peelWrappers v with | .lit .nothing => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .tuple (some _) _ => true | _ => false) =
      (match peelWrappers v with | .tuple (some _) _ => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false) =
      (match peelWrappers v with | .record (some _) _ => true | .adtCtor _ _ _ (some _) _ => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .tableLit (some _) _ _ _ => true | _ => false) =
      (match peelWrappers v with | .tableLit (some _) _ _ _ => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .rowLit (some _) _ => true | _ => false) =
      (match peelWrappers v with | .rowLit (some _) _ => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .arrVal _ => true | _ => false) =
      (match peelWrappers v with | .arrVal _ => true | _ => false) ∧
    (match peelWrappers (eraseToDyn v) with | .refVal _ => true | _ => false) =
      (match peelWrappers v with | .refVal _ => true | _ => false) := by
  rw [peelWrappers_eraseToDyn]
  generalize peelWrappers v = u
  cases u with
  | lit l => cases l <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | tuple al _ => cases al <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | record al _ => cases al <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | rowLit al _ => cases al <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | tableLit al _ _ _ => cases al <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | adtCtor _ _ _ al _ => cases al <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem delta_step_eraseToDyn {Δ : Adts} {σ : Store} {p : Prim}
    (hp : isEffectfulPrim p = false) (args : List Expr) :
    δ_step Δ [] p (eraseToDynList args) = δ_step Δ σ p args := by
  cases p <;> try contradiction
  all_goals dsimp only [δ_step]
  all_goals
    first
    | exact unaryNum_eraseToDyn wrapNum unaryNumNum _ (fun _ => rfl) args
    | exact binNum_eraseToDyn wrapNum binNumNum _ (fun _ => rfl) args
    | exact unaryNum_eraseToDyn wrapBool unaryNumBool _ (fun _ => rfl) args
    | exact binNum_eraseToDyn wrapBool binNumBool _ (fun _ => rfl) args
    | exact triNumBool_eraseToDyn _ args
    | exact unaryNum_eraseToDyn wrapStr unaryNumStr _ (fun _ => rfl) args
    | exact binNum_eraseToDyn wrapStr binNumStr _ (fun _ => rfl) args
    | exact unaryStr_eraseToDyn wrapStr unaryStrStr _ (fun _ => rfl) args
    | exact binStr_eraseToDyn wrapStr binStrStr _ (fun _ => rfl) args
    | exact triStrStr_eraseToDyn _ args
    | exact unaryStr_eraseToDyn wrapNum unaryStrNum _ (fun _ => rfl) args
    | exact binStr_eraseToDyn wrapNum binStrNum _ (fun _ => rfl) args
    | exact unaryStr_eraseToDyn wrapBool unaryStrBool _ (fun _ => rfl) args
    | exact binStr_eraseToDyn wrapBool binStrBool _ (fun _ => rfl) args
    | exact strNumStr_eraseToDyn _ args
    | exact strNumNumStr_eraseToDyn _ args
    | exact unaryBoolBool_eraseToDyn _ args
    | exact raiseFieldNotFoundStep_eraseToDyn args
    | exact raiseEqualityFailureStep_eraseToDyn args
    | exact binTopBool_eraseToDyn valLtFn_eraseToDyn args
    | exact binTopBool_eraseToDyn valGtFn_eraseToDyn args
    | exact hasField_eraseToDyn args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (isFuncVal_eraseToDyn v)) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.2.2.2.2.1) args
    | exact unaryTopBool_eraseToDyn (fun v => congrArg Except.ok (tag_peel_eraseToDyn v).2.2.2.2.2.2.2.2.2) args

private theorem getElem?_eraseToDynList (es : List Expr) (i : Nat) :
    (eraseToDynList es)[i]? = (es[i]?).map eraseToDyn := by
  rw [eraseToDynList_eq_map, List.getElem?_map]

private theorem getElem?_eraseToDynFields :
    ∀ (fs : List (PString × Expr)) (i : Nat),
      (eraseToDynFields fs)[i]? = (fs[i]?).map (fun (k, v) => (k, eraseToDyn v))
  | [], _ => rfl
  | (_, _) :: _, 0 => rfl
  | (_, _) :: rest, i + 1 => getElem?_eraseToDynFields rest i

private theorem getElem?_eraseToDynRows :
    ∀ (rs : List (List Expr)) (i : Nat),
      (eraseToDynRows rs)[i]? = (rs[i]?).map eraseToDynList
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => getElem?_eraseToDynRows rest i

private theorem noTvarSelf_of_getElem? {es : List Expr} {i : Nat} {v : Expr}
    (hes : noTvarSelfList es = true) (hget : es[i]? = some v) :
    noTvarSelf v = true :=
  noTvarSelfList_forall.mp hes v (List.mem_of_getElem? hget)

private theorem noTvarSelfList_of_rows_getElem? {rs : List (List Expr)} {i : Nat} {r : List Expr}
    (hrs : noTvarSelfRows rs = true) (hget : rs[i]? = some r) :
    noTvarSelfList r = true :=
  noTvarSelfRows_forall.mp hrs r (List.mem_of_getElem? hget)

private theorem zip_eraseToDynList :
    ∀ (cols : List PString) (vs : List Expr),
      cols.zip (eraseToDynList vs) = eraseToDynFields (cols.zip vs)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, v :: vs => by simp [eraseToDynList, eraseToDynFields, zip_eraseToDynList cs vs]

private theorem noTvarSelfFields_zip :
    ∀ (cols : List PString) {vs : List Expr},
      noTvarSelfList vs = true → noTvarSelfFields (cols.zip vs) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: cs, _ :: vs, h => by
    simp only [noTvarSelfList, Bool.and_eq_true] at h
    simp [noTvarSelfFields, h.1, noTvarSelfFields_zip cs h.2]

private theorem evalRowColNameN_eraseToDyn (vfs : List (PString × Expr)) (nv : NumVal) :
    evalRowColNameN (eraseToDynFields vfs) nv = evalRowColNameN vfs nv := by
  unfold evalRowColNameN
  rw [eraseToDynFields_length]
  cases checkExactIndex nv vfs.length with
  | error _ => rfl
  | ok i =>
    dsimp only
    rw [getElem?_eraseToDynFields]
    cases vfs[i]? with
    | none => rfl
    | some p => cases p; rfl

private theorem evalTableRowN_eraseToDyn (cols : List PString) (rows : List (List Expr)) (nv : NumVal) :
    evalTableRowN cols (eraseToDynRows rows) nv =
      (evalTableRowN cols rows nv).map eraseToDynFields ∧
    (∀ outFs, noTvarSelfRows rows = true →
      evalTableRowN cols rows nv = .ok outFs → noTvarSelfFields outFs = true) := by
  unfold evalTableRowN
  rw [eraseToDynRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_eraseToDynRows]
    cases hr : rows[i]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r =>
      dsimp only [Option.map, Except.map]
      rw [zip_eraseToDynList]
      exact ⟨rfl, fun _ hrows hok => by
        cases hok
        exact noTvarSelfFields_zip cols (noTvarSelfList_of_rows_getElem? hrows hr)⟩

private theorem evalTableCell_eraseToDyn (cols : List PString) (rows : List (List Expr)) (nv : NumVal) (k : PString) :
    evalTableCell cols (eraseToDynRows rows) nv k =
      (evalTableCell cols rows nv k).map eraseToDyn ∧
    (∀ cell, noTvarSelfRows rows = true →
      evalTableCell cols rows nv k = .ok cell → noTvarSelf cell = true) := by
  unfold evalTableCell
  rw [eraseToDynRows_length]
  cases checkExactIndex nv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    dsimp only
    rw [getElem?_eraseToDynRows]
    cases findColIdx cols k with
    | none => cases rows[i]? <;> exact ⟨rfl, fun _ _ h => by cases h⟩
    | some j =>
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_eraseToDynList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          exact ⟨rfl, fun _ hrows hok => by
            cases hok
            exact noTvarSelf_of_getElem? (noTvarSelfList_of_rows_getElem? hrows hr) hcell⟩

private theorem evalTableCellIndex_eraseToDyn (cols : List PString) (rows : List (List Expr)) (rnv cnv : NumVal) :
    evalTableCellIndex cols (eraseToDynRows rows) rnv cnv =
      (evalTableCellIndex cols rows rnv cnv).map eraseToDyn ∧
    (∀ cell, noTvarSelfRows rows = true →
      evalTableCellIndex cols rows rnv cnv = .ok cell → noTvarSelf cell = true) := by
  unfold evalTableCellIndex
  rw [eraseToDynRows_length]
  cases checkExactIndex rnv rows.length with
  | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | ok i =>
    cases checkExactIndex cnv cols.length with
    | error _ => exact ⟨rfl, fun _ _ h => by cases h⟩
    | ok j =>
      dsimp only
      rw [getElem?_eraseToDynRows]
      cases hr : rows[i]? with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some r =>
        dsimp only [Option.map]
        rw [getElem?_eraseToDynList]
        cases hcell : r[j]? with
        | none => exact ⟨rfl, fun _ _ h => by cases h⟩
        | some cell =>
          exact ⟨rfl, fun _ hrows hok => by
            cases hok
            exact noTvarSelf_of_getElem? (noTvarSelfList_of_rows_getElem? hrows hr) hcell⟩

private theorem evalTableRow_eraseToDyn (cols : List PString) (vs : List Expr) :
    evalTableRow cols (eraseToDynList vs) =
      (evalTableRow cols vs).map eraseToDynFields ∧
    (∀ outFs, noTvarSelfList vs = true →
      evalTableRow cols vs = .ok outFs → noTvarSelfFields outFs = true) := by
  unfold evalTableRow
  rw [eraseToDynList_length]
  by_cases hlen : (cols.length == vs.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    rw [zip_eraseToDynList]
    exact ⟨rfl, fun _ hvs hok => by cases hok; exact noTvarSelfFields_zip cols hvs⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ h => by cases h⟩

private theorem noTvarSelfList_map_snd :
    ∀ {vfs : List (PString × Expr)},
      noTvarSelfFields vfs = true → noTvarSelfList (vfs.map Prod.snd) = true
  | [], _ => rfl
  | (_, _) :: rest, h => by
    simp only [noTvarSelfFields, Bool.and_eq_true] at h
    simp [noTvarSelfList, h.1, noTvarSelfList_map_snd h.2]

private theorem evalTableAddRow_eraseToDyn
    (cols : List PString) (rows : List (List Expr)) (vfs : List (PString × Expr)) :
    evalTableAddRow cols (eraseToDynRows rows) (eraseToDynFields vfs) =
      (evalTableAddRow cols rows vfs).map eraseToDynRows ∧
    (∀ outRows, noTvarSelfRows rows = true → noTvarSelfFields vfs = true →
      evalTableAddRow cols rows vfs = .ok outRows → noTvarSelfRows outRows = true) := by
  unfold evalTableAddRow
  rw [eraseToDynFields_fst, eraseToDynFields_snd]
  by_cases hcond : (vfs.map Prod.fst == cols) = true
  · simp only [hcond, ↓reduceIte, Except.map]
    rw [eraseToDynRows_append, eraseToDynRows]
    exact ⟨rfl, fun _ hrows hvfs hok => by
      cases hok
      exact noTvarSelfRows_append hrows (by simp [noTvarSelfRows, noTvarSelfList_map_snd hvfs])⟩
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩

private theorem projectRow_eraseToDyn (row : List Expr) :
    ∀ (js : List Nat),
      projectRow (eraseToDynList row) js = (projectRow row js).map eraseToDynList ∧
      (∀ r', noTvarSelfList row = true → projectRow row js = some r' → noTvarSelfList r' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | j :: js => by
    have ⟨ih1, ih2⟩ := projectRow_eraseToDyn row js
    dsimp only [projectRow]
    rw [getElem?_eraseToDynList, ih1]
    cases hj : row[j]? with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some cell =>
      cases hp : projectRow row js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some cells =>
        exact ⟨rfl, fun _ hrow hsome => by
          cases hsome
          simp [noTvarSelfList, noTvarSelf_of_getElem? hrow hj, ih2 cells hrow hp]⟩

private theorem projectRows_eraseToDyn (js : List Nat) :
    ∀ (rows : List (List Expr)),
      projectRows (eraseToDynRows rows) js = (projectRows rows js).map eraseToDynRows ∧
      (∀ rs', noTvarSelfRows rows = true → projectRows rows js = some rs' → noTvarSelfRows rs' = true)
  | [] => ⟨rfl, fun _ _ h => by cases h; rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := projectRow_eraseToDyn r js
    have ⟨ihs1, ihs2⟩ := projectRows_eraseToDyn js rs
    dsimp only [eraseToDynRows, projectRows]
    rw [ihr1, ihs1]
    cases hpr : projectRow r js with
    | none => exact ⟨rfl, fun _ _ h => by cases h⟩
    | some r' =>
      cases hps : projectRows rs js with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some rs' =>
        exact ⟨rfl, fun _ hrows hsome => by
          cases hsome
          simp only [noTvarSelfRows, Bool.and_eq_true] at hrows ⊢
          exact ⟨ihr2 r' hrows.1 hpr, ihs2 rs' hrows.2 hps⟩⟩

private theorem evalTableStack_eraseToDyn
    (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) :
    evalTableStack cols1 (eraseToDynRows rows1) cols2 (eraseToDynRows rows2) =
      (evalTableStack cols1 rows1 cols2 rows2).map eraseToDynRows ∧
    (∀ outRows, noTvarSelfRows rows1 = true → noTvarSelfRows rows2 = true →
      evalTableStack cols1 rows1 cols2 rows2 = .ok outRows → noTvarSelfRows outRows = true) := by
  unfold evalTableStack
  by_cases hlen : (cols1.length != cols2.length) = true
  · simp only [hlen, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    cases evalTableColIdxs cols2 cols1 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some perm =>
      dsimp only
      have ⟨hp1, hp2⟩ := projectRows_eraseToDyn perm rows2
      rw [hp1]
      cases hpr : projectRows rows2 perm with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rows2' =>
        dsimp only [Option.map, Except.map]
        rw [eraseToDynRows_append]
        exact ⟨rfl, fun _ hr1 hr2 hok => by
          cases hok
          exact noTvarSelfRows_append hr1 (hp2 rows2' hr2 hpr)⟩

private theorem hconcatRows_eraseToDyn :
    ∀ (rs1 rs2 : List (List Expr)),
      hconcatRows (eraseToDynRows rs1) (eraseToDynRows rs2) =
        (hconcatRows rs1 rs2).map eraseToDynRows ∧
      (∀ outRows, noTvarSelfRows rs1 = true → noTvarSelfRows rs2 = true →
        hconcatRows rs1 rs2 = some outRows → noTvarSelfRows outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r1 :: rs1, r2 :: rs2 => by
    have ⟨ih1, ih2⟩ := hconcatRows_eraseToDyn rs1 rs2
    dsimp only [eraseToDynRows, hconcatRows]
    rw [ih1]
    cases hhc : hconcatRows rs1 rs2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some rest =>
      dsimp only [Option.map, eraseToDynRows]
      rw [eraseToDynList_append]
      exact ⟨rfl, fun _ hr1 hr2 hsome => by
        cases hsome
        simp only [noTvarSelfRows, Bool.and_eq_true] at hr1 hr2 ⊢
        exact ⟨noTvarSelfList_append hr1.1 hr2.1, ih2 rest hr1.2 hr2.2 hhc⟩⟩

private theorem evalTableHConcat_eraseToDyn
    (cols1 : List PString) (rows1 : List (List Expr))
    (cols2 : List PString) (rows2 : List (List Expr)) :
    evalTableHConcat cols1 (eraseToDynRows rows1) cols2 (eraseToDynRows rows2) =
      (evalTableHConcat cols1 rows1 cols2 rows2).map eraseToDynRows ∧
    (∀ outRows, noTvarSelfRows rows1 = true → noTvarSelfRows rows2 = true →
      evalTableHConcat cols1 rows1 cols2 rows2 = .ok outRows → noTvarSelfRows outRows = true) := by
  unfold evalTableHConcat
  by_cases hdisj : (!(cols2.all (fun c => !(cols1.contains c)))) = true
  · simp only [hdisj, ↓reduceIte, Except.map]
    exact ⟨trivial, fun _ _ _ h => by cases h⟩
  · simp only [hdisj, Bool.false_eq_true, ↓reduceIte]
    have ⟨hh1, hh2⟩ := hconcatRows_eraseToDyn rows1 rows2
    rw [hh1]
    cases hhc : hconcatRows rows1 rows2 with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some outRows =>
      exact ⟨rfl, fun _ hr1 hr2 hok => by cases hok; exact hh2 _ hr1 hr2 hhc⟩

private theorem replaceColInRow_eraseToDyn :
    ∀ (j : Nat) (v : Expr) (r : List Expr),
      replaceColInRow j (eraseToDyn v) (eraseToDynList r) =
        (replaceColInRow j v r).map eraseToDynList ∧
      (∀ r', noTvarSelf v = true → noTvarSelfList r = true →
        replaceColInRow j v r = some r' → noTvarSelfList r' = true)
  | j, _, [] => by cases j <;> exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | 0, _, _ :: cs => ⟨rfl, fun _ hv hcs hsome => by
      cases hsome
      simp only [noTvarSelfList, Bool.and_eq_true] at hcs ⊢
      exact ⟨hv, hcs.2⟩⟩
  | j + 1, v, c :: cs => by
    have ⟨ih1, ih2⟩ := replaceColInRow_eraseToDyn j v cs
    dsimp only [eraseToDynList, replaceColInRow]
    rw [ih1]
    cases hrep : replaceColInRow j v cs with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some cs' =>
      exact ⟨rfl, fun _ hv hcs hsome => by
        cases hsome
        simp only [noTvarSelfList, Bool.and_eq_true] at hcs ⊢
        exact ⟨hcs.1, ih2 cs' hv hcs.2 hrep⟩⟩

private theorem replaceColInRows_eraseToDyn (j : Nat) :
    ∀ (rows vRows : List (List Expr)),
      replaceColInRows j (eraseToDynRows rows) (eraseToDynRows vRows) =
        (replaceColInRows j rows vRows).map eraseToDynRows ∧
      (∀ outRows, noTvarSelfRows rows = true → noTvarSelfRows vRows = true →
        replaceColInRows j rows vRows = some outRows → noTvarSelfRows outRows = true)
  | [], [] => ⟨rfl, fun _ _ _ h => by cases h; rfl⟩
  | [], _ :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, [] :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | _ :: _, (_ :: _ :: _) :: _ => ⟨rfl, fun _ _ _ h => by cases h⟩
  | r :: rs, [v] :: vrs => by
    have ⟨ihr1, ihr2⟩ := replaceColInRow_eraseToDyn j v r
    have ⟨ihs1, ihs2⟩ := replaceColInRows_eraseToDyn j rs vrs
    dsimp only [eraseToDynRows, eraseToDynList, replaceColInRows]
    rw [ihr1, ihs1]
    cases hpr : replaceColInRow j v r with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some r' =>
      cases hps : replaceColInRows j rs vrs with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some rs' =>
        exact ⟨rfl, fun _ hrows hvrows hsome => by
          cases hsome
          simp only [noTvarSelfRows, noTvarSelfList, Bool.and_true, Bool.and_eq_true] at hrows hvrows ⊢
          exact ⟨ihr2 r' hvrows.1 hrows.1 hpr, ihs2 rs' hrows.2 hvrows.2 hps⟩⟩

private theorem evalTableReplaceCol_eraseToDyn
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString)
    (vCols : List PString) (vHints : List Ty) (vRows : List (List Expr)) :
    (evalTableReplaceCol cols [] (eraseToDynRows rows) k vCols [] (eraseToDynRows vRows)).map Prod.snd =
      (evalTableReplaceCol cols hintTys rows k vCols vHints vRows).map (eraseToDynRows ∘ Prod.snd) ∧
    (∀ outH outR, noTvarSelfRows rows = true → noTvarSelfRows vRows = true →
      evalTableReplaceCol cols hintTys rows k vCols vHints vRows = .ok (outH, outR) →
      noTvarSelfRows outR = true) := by
  unfold evalTableReplaceCol
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some j =>
    by_cases hvc : (vCols.length != 1) = true
    · simp only [hvc, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      have ⟨hr1, hr2⟩ := replaceColInRows_eraseToDyn j rows vRows
      rw [hr1]
      cases hrep : replaceColInRows j rows vRows with
      | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
      | some outRows =>
        exact ⟨rfl, fun _ _ hrows hvrows hok => by cases hok; exact hr2 _ hrows hvrows hrep⟩

private theorem dropIdxList_eraseToDynList :
    ∀ (j : Nat) (es : List Expr),
      dropIdxList j (eraseToDynList es) = eraseToDynList (dropIdxList j es) ∧
      (noTvarSelfList es = true → noTvarSelfList (dropIdxList j es) = true)
  | j, [] => by cases j <;> exact ⟨rfl, fun _ => rfl⟩
  | 0, _ :: xs => ⟨rfl, fun h => by simp only [noTvarSelfList, Bool.and_eq_true] at h; exact h.2⟩
  | j + 1, x :: xs => by
    have ⟨ih1, ih2⟩ := dropIdxList_eraseToDynList j xs
    dsimp only [eraseToDynList, dropIdxList]
    rw [ih1]
    exact ⟨rfl, fun h => by
      simp only [noTvarSelfList, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih2 h.2⟩⟩

private theorem map_dropIdxList_eraseToDynRows (j : Nat) :
    ∀ (rows : List (List Expr)),
      (eraseToDynRows rows).map (dropIdxList j) = eraseToDynRows (rows.map (dropIdxList j)) ∧
      (noTvarSelfRows rows = true → noTvarSelfRows (rows.map (dropIdxList j)) = true)
  | [] => ⟨rfl, fun _ => rfl⟩
  | r :: rs => by
    have ⟨ihr1, ihr2⟩ := dropIdxList_eraseToDynList j r
    have ⟨ihs1, ihs2⟩ := map_dropIdxList_eraseToDynRows j rs
    dsimp only [eraseToDynRows, List.map]
    rw [ihr1, ihs1]
    exact ⟨rfl, fun h => by
      simp only [noTvarSelfRows, Bool.and_eq_true] at h ⊢
      exact ⟨ihr2 h.1, ihs2 h.2⟩⟩

private theorem evalTableDrop_eraseToDyn
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (k : PString) :
    (evalTableDrop cols [] (eraseToDynRows rows) k).map (fun (cs, _, rs) => (cs, rs)) =
      (evalTableDrop cols hintTys rows k).map (fun (cs, _, rs) => (cs, eraseToDynRows rs)) ∧
    (∀ outC outH outR, noTvarSelfRows rows = true →
      evalTableDrop cols hintTys rows k = .ok (outC, outH, outR) →
      noTvarSelfRows outR = true) := by
  unfold evalTableDrop
  cases findColIdx cols k with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some j =>
    dsimp only [Except.map]
    have ⟨hm1, hm2⟩ := map_dropIdxList_eraseToDynRows j rows
    rw [hm1]
    exact ⟨rfl, fun _ _ _ hrows hok => by cases hok; exact hm2 hrows⟩

private theorem extractStrList_eraseToDynList :
    ∀ (es : List Expr), extractStrList (eraseToDynList es) = extractStrList es
  | [] => rfl
  | x :: xs => by
    cases x with
    | lit l =>
      cases l with
      | str s => dsimp only [eraseToDynList, eraseToDyn, extractStrList]; rw [extractStrList_eraseToDynList xs]
      | _ => rfl
    | _ => rfl

private theorem evalTableSelect_eraseToDyn
    (cols : List PString) (hintTys : List Ty) (rows : List (List Expr)) (vs : List Expr) :
    (evalTableSelect cols [] (eraseToDynRows rows) (eraseToDynList vs)).map (fun (cs, _, rs) => (cs, rs)) =
      (evalTableSelect cols hintTys rows vs).map (fun (cs, _, rs) => (cs, eraseToDynRows rs)) ∧
    (∀ outC outH outR, noTvarSelfRows rows = true →
      evalTableSelect cols hintTys rows vs = .ok (outC, outH, outR) →
      noTvarSelfRows outR = true) := by
  unfold evalTableSelect
  rw [extractStrList_eraseToDynList]
  cases extractStrList vs with
  | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
  | some cs =>
    by_cases hbad : (cs.isEmpty || !(distinctStrings cs)) = true
    · simp only [hbad, ↓reduceIte, Except.map]
      exact ⟨trivial, fun _ _ _ _ h => by cases h⟩
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases evalTableColIdxs cols cs with
      | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
      | some idxs =>
        have ⟨hp1, hp2⟩ := projectRows_eraseToDyn idxs rows
        dsimp only
        rw [hp1]
        cases hpr : projectRows rows idxs with
        | none => exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
        | some outRows =>
          exact ⟨rfl, fun _ _ _ hrows hok => by cases hok; exact hp2 _ hrows hpr⟩

private theorem findCasesBranch_eraseToDyn (target : Nat) :
    ∀ (brs : List (Nat × Expr)),
      findCasesBranch (eraseToDynBranches brs) target =
        (findCasesBranch brs target).map eraseToDyn ∧
      (∀ body, noTvarSelfBranches brs = true →
        findCasesBranch brs target = some body → noTvarSelf body = true)
  | [] => ⟨rfl, fun _ _ h => by cases h⟩
  | (vi, b) :: rest => by
    have ⟨ih1, ih2⟩ := findCasesBranch_eraseToDyn target rest
    dsimp only [eraseToDynBranches, findCasesBranch]
    by_cases hvi : (vi == target) = true
    · simp only [hvi, ↓reduceIte]
      exact ⟨rfl, fun _ hbrs hsome => by
        cases hsome
        simp only [noTvarSelfBranches, Bool.and_eq_true] at hbrs
        exact hbrs.1⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact ⟨ih1, fun body hbrs hsome => by
        simp only [noTvarSelfBranches, Bool.and_eq_true] at hbrs
        exact ih2 body hbrs.2 hsome⟩

private theorem isAdtMatch_eraseToDyn (adtId : Nat) (v : Expr) :
    isAdtMatch adtId (eraseToDyn v) = isAdtMatch adtId v := by
  unfold isAdtMatch
  rw [peelWrappers_eraseToDyn]
  generalize peelWrappers v = u
  cases u with
  | adtCtor _ _ _ al _ => cases al <;> rfl
  | _ => rfl

private theorem isVariantMatch_eraseToDyn (adtId varIdx : Nat) (v : Expr) :
    isVariantMatch adtId varIdx (eraseToDyn v) = isVariantMatch adtId varIdx v := by
  unfold isVariantMatch
  rw [peelWrappers_eraseToDyn]
  generalize peelWrappers v = u
  cases u with
  | adtCtor _ _ _ al _ => cases al <;> rfl
  | _ => rfl

private theorem noTvarSelf_peelFold :
    ∀ (e : Expr), noTvarSelf e = true → noTvarSelf (peelFold e) = true
  | .fold _ x, h => noTvarSelf_peelFold x h
  | .bvar _, h | .gvar _, h | .lit _, h | .lam _ _, h | .recLam _ _ _ _, h | .letrec _ _ _, h
  | .methVal _ _, h | .tyLam _, h | .tyApp _ _, h | .keyLam _ _, h | .keyApp _ _, h
  | .rowLam _ _, h | .rowApp _ _, h | .unfold _, h | .tuple _ _, h | .tupleGet _ _, h
  | .record _ _, h | .recExtend _ _, h | .instFields _ _, h | .getField _ _, h | .getFieldDirect _ _, h
  | .rowLit _ _, h | .rowLit1 _ _, h | .rowGet _ _, h | .rowHas _ _, h | .rowColCount _, h | .rowColNameN _ _, h
  | .tableLit _ _ _ _, h | .tableEmpty1 _ _, h | .tableEmptyFromRow _, h | .tableLen _, h | .tableColCount _, h
  | .tableColNameN _ _, h | .tableRowN _ _, h | .tableCell _ _ _, h | .tableCellIndex _ _ _, h
  | .tableRow _ _, h | .tableEmpty _, h | .tableAddRow _ _, h | .tableStack _ _, h | .tableHConcat _ _, h
  | .tableReplaceCol _ _ _, h | .tableDrop _ _, h | .tableRename _ _ _, h | .tableSelect _ _, h
  | .refVal _, h | .allocRef _ _, h | .allocUninit _, h | .deref _, h | .setRef _ _, h
  | .arrVal _, h | .rawArrayLit _ _, h | .rawArrayOf _ _ _, h | .rawArrayGet _ _, h
  | .rawArraySet _ _ _, h | .rawArrayLen _, h | .adtCtor _ _ _ _ _, h | .cases_ _ _ _ _ _ _, h
  | .isAdt _ _, h | .isVariant _ _ _, h | .asTag _ _ _, h | .app _ _, h | .primApp _ _, h
  | .eqStep _ _ _ _, h | .let_ _ _ _, h | .if_ _ _ _, h | .seq _ _, h | .sub _ _, h
  | .tryCatch _ _, h | .raise _, h | .refineCast _ _ _ _, h | .refineCheck _ _ _ _, h => h

private theorem extractGroundVal_eraseToDyn (tag : GroundTag) (s : Expr) :
    extractGroundVal tag (eraseToDyn s) = (extractGroundVal tag s).map eraseToDyn ∧
    (∀ w, noTvarSelf s = true → extractGroundVal tag s = some w → noTvarSelf w = true) := by
  cases tag with
  | num | str | bool | nothing =>
    dsimp only [extractGroundVal]
    rw [peelWrappers_eraseToDyn]
    generalize peelWrappers s = u
    cases u with
    | lit l => cases l <;> exact ⟨rfl, fun _ _ h => by cases h <;> rfl⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩
  | adt0 adtId =>
    dsimp only [extractGroundVal]
    rw [peelFold_eraseToDyn]
    have hpf := noTvarSelf_peelFold s
    generalize peelFold s = u at hpf ⊢
    cases u with
    | adtCtor a varIdx tyArgs al vs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ h => by cases h⟩
      | some id =>
        dsimp only [eraseToDyn, normOptAlloc]
        by_cases hm : (a == adtId) = true
        · simp only [hm, ↓reduceIte]
          exact ⟨rfl, fun _ hs hsome => by cases hsome; exact hpf hs⟩
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          exact ⟨rfl, fun _ _ h => by cases h⟩
    | _ => exact ⟨rfl, fun _ _ h => by cases h⟩

def dynStepOut : Option (Store × Nat × StepOutcome) → Option StepOutcome
  | some (_, _, .step e') => some (.step (eraseToDyn e'))
  | some (_, _, .err err optV) => some (.err err (eraseToDynOpt optV))
  | none => none

def DynArgStepRel : ArgStepResult → ArgStepResult → Prop
  | .allVals, .allVals => True
  | .stepped _ _ vs1 e1 rest1, .stepped _ _ vs2 e2 rest2 =>
    vs1 = eraseToDynList vs2 ∧ eraseToDyn e1 = eraseToDyn e2 ∧ rest1 = eraseToDynList rest2
  | .errored _ _ err1 opt1, .errored _ _ err2 opt2 =>
    err1 = err2 ∧ eraseToDynOpt opt1 = eraseToDynOpt opt2
  | .stuck, .stuck => True
  | _, _ => False

def DynFieldStepRel : FieldStepResult → FieldStepResult → Prop
  | .allVals, .allVals => True
  | .stepped _ _ vfs1 k1 e1 rest1, .stepped _ _ vfs2 k2 e2 rest2 =>
    vfs1 = eraseToDynFields vfs2 ∧ k1 = k2 ∧ eraseToDyn e1 = eraseToDyn e2 ∧ rest1 = eraseToDynFields rest2
  | .errored _ _ err1 opt1, .errored _ _ err2 opt2 =>
    err1 = err2 ∧ eraseToDynOpt opt1 = eraseToDynOpt opt2
  | .stuck, .stuck => True
  | _, _ => False

def DynRowStepRel : RowStepResult → RowStepResult → Prop
  | .allVals, .allVals => True
  | .stepped _ _ vr1 vs1 e1 rc1 rr1, .stepped _ _ vr2 vs2 e2 rc2 rr2 =>
    vr1 = eraseToDynRows vr2 ∧ vs1 = eraseToDynList vs2 ∧ eraseToDyn e1 = eraseToDyn e2 ∧
    rc1 = eraseToDynList rc2 ∧ rr1 = eraseToDynRows rr2
  | .errored _ _ err1 opt1, .errored _ _ err2 opt2 =>
    err1 = err2 ∧ eraseToDynOpt opt1 = eraseToDynOpt opt2
  | .stuck, .stuck => True
  | _, _ => False

def DynStepSpec (Δ : Adts) (D : Defs) (defPure : Nat → Bool) (σ : Store) (a0 : Nat) (e : Expr) : Prop :=
  rtStoreFree defPure e = true →
  noTvarSelf e = true →
  dynStepOut (stepFn Δ (dynDefs D) [] 0 (eraseToDyn e)) = dynStepOut (stepFn Δ D σ a0 e) ∧
  ∀ σ' a1 e', stepFn Δ D σ a0 e = some (σ', a1, .step e') → noTvarSelf e' = true

def DynArgStepSpec (Δ : Adts) (D : Defs) (defPure : Nat → Bool) (σ : Store) (a0 : Nat) (es : List Expr) : Prop :=
  exprListStoreFreeParam true defPure es = true →
  noTvarSelfList es = true →
  DynArgStepRel (stepArgList Δ (dynDefs D) [] 0 (eraseToDynList es)) (stepArgList Δ D σ a0 es) ∧
  ∀ σ' a1 vs e' rest,
    stepArgList Δ D σ a0 es = .stepped σ' a1 vs e' rest →
    noTvarSelfList (vs ++ e' :: rest) = true

def DynFieldStepSpec (Δ : Adts) (D : Defs) (defPure : Nat → Bool)
    (σ : Store) (a0 : Nat) (fs : List (PString × Expr)) : Prop :=
  exprFieldsStoreFreeParam true defPure fs = true →
  noTvarSelfFields fs = true →
  DynFieldStepRel (stepFieldList Δ (dynDefs D) [] 0 (eraseToDynFields fs)) (stepFieldList Δ D σ a0 fs) ∧
  ∀ σ' a1 vfs k e' rest,
    stepFieldList Δ D σ a0 fs = .stepped σ' a1 vfs k e' rest →
    noTvarSelfFields (vfs ++ (k, e') :: rest) = true

def DynRowStepSpec (Δ : Adts) (D : Defs) (defPure : Nat → Bool)
    (σ : Store) (a0 : Nat) (rs : List (List Expr)) : Prop :=
  exprRowsStoreFreeParam true defPure rs = true →
  noTvarSelfRows rs = true →
  DynRowStepRel (stepRowList Δ (dynDefs D) [] 0 (eraseToDynRows rs)) (stepRowList Δ D σ a0 rs) ∧
  ∀ σ' a1 vrows vs e' restCells restRows,
    stepRowList Δ D σ a0 rs = .stepped σ' a1 vrows vs e' restCells restRows →
    noTvarSelfRows (vrows ++ (vs ++ e' :: restCells) :: restRows) = true

private theorem lift_dynStep_ctx
    {Δ : Adts} {D : Defs} {σ : Store} {a0 : Nat} {x : Expr}
    (Fd F : Expr → Expr)
    (hF : ∀ u1 u2, eraseToDyn u1 = eraseToDyn u2 → eraseToDyn (Fd u1) = eraseToDyn (F u2))
    (hntF : ∀ u, noTvarSelf u = true → noTvarSelf (F u) = true)
    (ih : dynStepOut (stepFn Δ (dynDefs D) [] 0 (eraseToDyn x)) = dynStepOut (stepFn Δ D σ a0 x) ∧
      ∀ σ' a1 x', stepFn Δ D σ a0 x = some (σ', a1, .step x') → noTvarSelf x' = true) :
    dynStepOut
      (match stepFn Δ (dynDefs D) [] 0 (eraseToDyn x) with
       | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (Fd u))
       | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
       | none => none) =
    dynStepOut
      (match stepFn Δ D σ a0 x with
       | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (F u))
       | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
       | none => none) ∧
    ∀ σ' a1 e',
      (match stepFn Δ D σ a0 x with
       | some (σ', a1, StepOutcome.step u) => some (σ', a1, StepOutcome.step (F u))
       | some (σ', a1, StepOutcome.err err optV) => some (σ', a1, StepOutcome.err err optV)
       | none => none) = some (σ', a1, StepOutcome.step e') →
      noTvarSelf e' = true := by
  rcases ih with ⟨heq, hnt⟩
  cases hL : stepFn Δ (dynDefs D) [] 0 (eraseToDyn x) with
  | none =>
    rw [hL] at heq
    cases hR : stepFn Δ D σ a0 x with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some trip => rcases trip with ⟨_, _, out⟩; rw [hR] at heq; cases out <;> cases heq
  | some tripL =>
    rcases tripL with ⟨σL, aL, outL⟩
    rw [hL] at heq
    cases hR : stepFn Δ D σ a0 x with
    | none => rw [hR] at heq; cases outL <;> cases heq
    | some tripR =>
      rcases tripR with ⟨σR, aR, outR⟩
      rw [hR] at heq
      cases outL with
      | step u1 =>
        cases outR with
        | err _ _ => cases heq
        | step u2 =>
          dsimp only [dynStepOut] at heq ⊢
          have hu : eraseToDyn u1 = eraseToDyn u2 := by injection heq with h1; injection h1
          rw [hF u1 u2 hu]
          exact ⟨rfl, fun _ _ _ hs => by cases hs; exact hntF u2 (hnt σR aR u2 hR)⟩
      | err err1 opt1 =>
        cases outR with
        | step _ => cases heq
        | err err2 opt2 =>
          exact ⟨heq, fun _ _ _ hs => by cases hs⟩


private theorem dynStep_gvar {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsNoTvarSelfOn D defPure) (σ : Store) (a0 i : Nat) :
    DynStepSpec Δ D defPure σ a0 (.gvar i) := by
  intro hsf _
  obtain ⟨d, hd, hnt⟩ := hDefs i hsf
  have hdd : (dynDefs D)[i]? = some { ty := .top, body := eraseToDyn d.body } := by
    simp [dynDefs, hd]
  simp [eraseToDyn, stepFn, hd, hdd, dynStepOut, eraseToDyn_idem]
  exact hnt

private theorem dynStep_letrec {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (sig : List RecSig) (bodies : List Expr) (body : Expr) :
    DynStepSpec Δ D defPure σ a0 (.letrec sig bodies body) := by
  intro _ hnt
  simp only [noTvarSelf, Bool.and_eq_true] at hnt
  dsimp only [eraseToDyn, stepFn, dynStepOut]
  rw [← eraseToDyn_mkRecLams, ← eraseToDyn_substList, eraseToDyn_idem]
  exact ⟨rfl, fun _ _ _ hs => by
    cases hs
    exact noTvarSelf_substList Δ (noTvarSelfList_mkRecLams sig hnt.1) hnt.2⟩

private theorem map_normRecSig_idem (sig : List RecSig) :
    (sig.map normRecSig).map normRecSig = sig.map normRecSig := by
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => normRecSig_idem x)

private theorem map_normPolyArg_idem (pas : List PolyArg) :
    (pas.map normPolyArg).map normPolyArg = pas.map normPolyArg := by
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => normPolyArg_idem x)

private theorem dynStep_fold {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (muTy : Ty) (x : Expr)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.fold muTy x) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp [hv, dynStepOut]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (Expr.fold .top) (Expr.fold muTy)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_unfold {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.unfold x) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | fold _ v =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn]
      rw [isVal_eraseToDyn]
      by_cases hvv : isVal v = true
      · refine ⟨by simp only [hvv, ↓reduceIte, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
        simp only [hvv, ↓reduceIte] at hs; cases hs; exact hnt
      · simp [hvv, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.unfold Expr.unfold
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_tyApp {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (argTy : Ty)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.tyApp x argTy) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | tyLam body =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn, dynStepOut]
      unfold substTyExpr0
      rw [eraseToDyn_substAllExpr _ _ _ _ (noTvarSelf_eraseToDyn body), eraseToDyn_idem,
          eraseToDyn_substAllExpr body _ _ _ hnt]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact noTvarSelf_substAllExpr body _ _ _ hnt⟩
    | recLam sig bodies idx pArgs =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn]
      rw [List.getElem?_map, List.length_map]
      cases hsig : sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, normRecSig]
        rw [List.length_map]
        by_cases hlt : pArgs.length < pbs.length
        · refine ⟨by simp only [hlt, ↓reduceIte, dynStepOut, eraseToDyn, List.map_append,
            map_normRecSig_idem, eraseToDynList_idem, map_normPolyArg_idem, List.map, normPolyArg],
            fun _ _ _ hs => ?_⟩
          simp only [hlt, ↓reduceIte] at hs; cases hs; simp [noTvarSelf, hnt]
        · simp [hlt, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tyApp u .top) (fun u => .tyApp u argTy)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_keyApp {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (k : ColKey)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.keyApp x k) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | keyLam _ body =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn, dynStepOut]
      unfold substKeyExpr0
      rw [eraseToDyn_substAllExpr _ _ _ _ (noTvarSelf_eraseToDyn body), eraseToDyn_idem,
          eraseToDyn_substAllExpr body _ _ _ hnt]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact noTvarSelf_substAllExpr body _ _ _ hnt⟩
    | recLam sig bodies idx pArgs =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn]
      rw [List.getElem?_map, List.length_map]
      cases hsig : sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, normRecSig]
        rw [List.length_map]
        by_cases hlt : pArgs.length < pbs.length
        · refine ⟨by simp only [hlt, ↓reduceIte, dynStepOut, eraseToDyn, List.map_append,
            map_normRecSig_idem, eraseToDynList_idem, map_normPolyArg_idem, List.map, normPolyArg],
            fun _ _ _ hs => ?_⟩
          simp only [hlt, ↓reduceIte] at hs; cases hs; simp [noTvarSelf, hnt]
        · simp [hlt, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .keyApp u (.lit "")) (fun u => .keyApp u k)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_rowApp {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (sch : Schema)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.rowApp x sch) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | rowLam _ body =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn, dynStepOut]
      unfold substRowExpr0
      rw [eraseToDyn_substAllExpr _ _ _ _ (noTvarSelf_eraseToDyn body), eraseToDyn_idem,
          eraseToDyn_substAllExpr body _ _ _ hnt]
      exact ⟨rfl, fun _ _ _ hs => by cases hs; exact noTvarSelf_substAllExpr body _ _ _ hnt⟩
    | recLam sig bodies idx pArgs =>
      simp only [noTvarSelf] at hnt
      dsimp only [eraseToDyn]
      rw [List.getElem?_map, List.length_map]
      cases hsig : sig[idx]? with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some entry =>
        rcases entry with ⟨pbs, ps, rt⟩
        dsimp only [Option.map, normRecSig]
        rw [List.length_map]
        by_cases hlt : pArgs.length < pbs.length
        · refine ⟨by simp only [hlt, ↓reduceIte, dynStepOut, eraseToDyn, List.map_append,
            map_normRecSig_idem, eraseToDynList_idem, map_normPolyArg_idem, List.map, normPolyArg],
            fun _ _ _ hs => ?_⟩
          simp only [hlt, ↓reduceIte] at hs; cases hs; simp [noTvarSelf, hnt]
        · simp [hlt, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .rowApp u (.mk [] .closed false)) (fun u => .rowApp u sch)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_tuple {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (es : List Expr)
    (ih_es : DynArgStepSpec Δ D defPure σ a0 es) :
    DynStepSpec Δ D defPure σ a0 (.tuple optId es) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_es hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList es) <;>
    cases hR : stepArgList Δ D σ a0 es <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · cases optId with
    | none =>
      refine ⟨by simp only [normOptAlloc, dynStepOut, eraseToDyn, eraseToDynList_idem], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt]
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, he12, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc_idem, eraseToDynList_append,
      eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_tupleGet {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (idx : Nat)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.tupleGet x idx) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | tuple al vs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        simp only [noTvarSelf] at hnt
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValList_eraseToDyn, getElem?_eraseToDynList]
        by_cases hvs : isValList vs = true
        · simp only [hvs, ↓reduceIte]
          cases hget : vs[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some v =>
            refine ⟨by simp only [Option.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
            cases hs; exact noTvarSelf_of_getElem? hnt hget
        · simp [hvs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tupleGet u idx) (fun u => .tupleGet u idx)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_record {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (fs : List (PString × Expr))
    (ih_fs : DynFieldStepSpec Δ D defPure σ a0 fs) :
    DynStepSpec Δ D defPure σ a0 (.record optId fs) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_fs hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepFieldList Δ (dynDefs D) [] 0 (eraseToDynFields fs) <;>
    cases hR : stepFieldList Δ D σ a0 fs <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · cases optId with
    | none =>
      refine ⟨by simp only [normOptAlloc, dynStepOut, eraseToDyn, eraseToDynFields_idem], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt]
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, rfl, he12, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc_idem, eraseToDynFields_append,
      eraseToDynFields, eraseToDynFields_idem, he12], fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_recExtend {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (base : Expr) (updates : List (PString × Expr))
    (ih_base : DynStepSpec Δ D defPure σ a0 base)
    (ih_upd : DynFieldStepSpec Δ D defPure σ a0 updates) :
    DynStepSpec Δ D defPure σ a0 (.recExtend base updates) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvb : isVal base = true
  · simp only [hvb, ↓reduceIte]
    have ⟨hrel, hpr⟩ := ih_upd hsf.2 hnt.2
    cases hL : stepFieldList Δ (dynDefs D) [] 0 (eraseToDynFields updates) <;>
      cases hR : stepFieldList Δ D σ a0 updates <;>
      rw [hL, hR] at hrel <;> try exact False.elim hrel
    · cases base with
      | record al vfs =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          have hnt1 := hnt.1
          simp only [noTvarSelf] at hnt1
          dsimp only [eraseToDyn, normOptAlloc]
          rw [isValFields_eraseToDyn]
          by_cases hvfs : isValFields vfs = true
          · refine ⟨by simp only [hvfs, ↓reduceIte, dynStepOut, eraseToDyn, normOptAlloc,
              ← eraseToDynFields_mergeRecExtend, eraseToDynFields_idem], fun _ _ _ hs => ?_⟩
            simp only [hvfs, ↓reduceIte] at hs; cases hs
            simp [noTvarSelf, noTvarSelfFields_mergeRecExtend hnt1 hnt.2]
          · simp [hvfs, dynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · rcases hrel with ⟨rfl, rfl, he12, rfl⟩
      refine ⟨by simp only [dynStepOut, eraseToDyn, eraseToDyn_idem, eraseToDynFields_append,
        eraseToDynFields, eraseToDynFields_idem, he12], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt.1, hpr _ _ _ _ _ _ hR]
    · rcases hrel with ⟨rfl, hopt⟩
      exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
    · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .recExtend u (eraseToDynFields updates)) (fun u => .recExtend u updates)
      (fun _ _ hu => by simp [eraseToDyn, hu, eraseToDynFields_idem])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_base hsf.1 hnt.1)

private theorem dynStep_instFields {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (insts : List FieldPolyInst)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.instFields x insts) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record al vfs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        simp only [noTvarSelf] at hnt
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValFields_eraseToDyn]
        by_cases hvfs : isValFields vfs = true
        · refine ⟨by simp only [hvfs, ↓reduceIte, dynStepOut, eraseToDyn, normOptAlloc,
            ← eraseToDynFields_applyInstFields, eraseToDynFields_idem], fun _ _ _ hs => ?_⟩
          simp only [hvfs, ↓reduceIte] at hs; cases hs
          simp [noTvarSelf, noTvarSelfFields_applyInstFields Δ insts hnt]
        · simp [hvfs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .instFields u (insts.map normFieldInst)) (fun u => .instFields u insts)
      (fun _ _ hu => by simp [eraseToDyn, hu, List.map_map, Function.comp_def, normFieldInst_idem])
      (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_getField {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (k : PString)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.getField x k) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record al vfs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some id =>
        simp only [noTvarSelf] at hnt
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValFields_eraseToDyn, lookupFieldExpr_eraseToDynFields]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          cases hlk : lookupFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hntFv := noTvarSelf_of_lookupFieldExpr hnt hlk
            have hntRec : noTvarSelf (.record (some id) vfs) = true := by simp [noTvarSelf, hnt]
            by_cases hm : ∃ s b, fv = .methVal s b
            · rcases hm with ⟨selfTy, fnBody, rfl⟩
              dsimp only [Option.map, eraseToDyn, dynStepOut]
              have hb := eraseToDyn_bindMethodSelf Δ (.record (some id) vfs) selfTy fnBody
              dsimp only [eraseToDyn, normOptAlloc] at hb
              rw [hb]
              simp only [noTvarSelf, Bool.and_eq_true] at hntFv
              exact ⟨rfl, fun _ _ _ hs => by cases hs; exact noTvarSelf_bindMethodSelf Δ selfTy hntRec hntFv.2⟩
            · refine ⟨?_, fun _ _ _ hs => ?_⟩
              · dsimp only [Option.map]
                cases fv <;> first
                  | exact False.elim (hm ⟨_, _, rfl⟩)
                  | exact congrArg (fun z => some (StepOutcome.step z)) (eraseToDyn_idem _)
              · cases fv <;> first
                  | exact False.elim (hm ⟨_, _, rfl⟩)
                  | (dsimp only [Option.map] at hs; cases hs; exact hntFv)
        · simp [hvfs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .getField u k) (fun u => .getField u k)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_getFieldDirect {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (k : PString)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.getFieldDirect x k) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · simp only [hv, ↓reduceIte]
    cases x with
    | record al vfs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        simp only [noTvarSelf] at hnt
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValFields_eraseToDyn, lookupFieldExpr_eraseToDynFields]
        by_cases hvfs : isValFields vfs = true
        · simp only [hvfs, ↓reduceIte]
          cases hlk : lookupFieldExpr vfs k with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some fv =>
            have hntFv := noTvarSelf_of_lookupFieldExpr hnt hlk
            by_cases hm : ∃ s b, fv = .methVal s b
            · rcases hm with ⟨_, _, rfl⟩
              exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            · refine ⟨?_, fun _ _ _ hs => ?_⟩
              · dsimp only [Option.map]
                cases fv <;> first
                  | exact False.elim (hm ⟨_, _, rfl⟩)
                  | exact congrArg (fun z => some (StepOutcome.step z)) (eraseToDyn_idem _)
              · cases fv <;> first
                  | exact False.elim (hm ⟨_, _, rfl⟩)
                  | (dsimp only [Option.map] at hs; cases hs; exact hntFv)
        · simp [hvfs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .getFieldDirect u k) (fun u => .getFieldDirect u k)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_rowLit {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (fs : List (PString × Expr))
    (ih_fs : DynFieldStepSpec Δ D defPure σ a0 fs) :
    DynStepSpec Δ D defPure σ a0 (.rowLit optId fs) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_fs hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepFieldList Δ (dynDefs D) [] 0 (eraseToDynFields fs) <;>
    cases hR : stepFieldList Δ D σ a0 fs <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · cases optId with
    | none =>
      refine ⟨by simp only [normOptAlloc, dynStepOut, eraseToDyn, eraseToDynFields_idem], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt]
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, rfl, he12, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc_idem, eraseToDynFields_append,
      eraseToDynFields, eraseToDynFields_idem, he12], fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_rowLit1 {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (col val : Expr)
    (ih_col : DynStepSpec Δ D defPure σ a0 col)
    (ih_val : DynStepSpec Δ D defPure σ a0 val) :
    DynStepSpec Δ D defPure σ a0 (.rowLit1 col val) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvc : isVal col = true
  · simp only [hvc, ↓reduceIte]
    by_cases hvv : isVal val = true
    · simp only [hvv, ↓reduceIte]
      cases col with
      | lit l =>
        cases l with
        | str s =>
          refine ⟨by simp only [eraseToDyn, dynStepOut, normOptAlloc, eraseToDynFields, eraseToDyn_idem],
            fun _ _ _ hs => ?_⟩
          cases hs; simp [noTvarSelf, noTvarSelfFields, hnt.2]
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.rowLit1 (eraseToDyn col)) (Expr.rowLit1 col)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_val hsf.2 hnt.2)
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .rowLit1 u (eraseToDyn val)) (fun u => .rowLit1 u val)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_col hsf.1 hnt.1)

private theorem dynStep_rowGet {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (row col : Expr)
    (ih_row : DynStepSpec Δ D defPure σ a0 row)
    (ih_col : DynStepSpec Δ D defPure σ a0 col) :
    DynStepSpec Δ D defPure σ a0 (.rowGet row col) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases row with
      | rowLit al vfs =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              have hnt1 := hnt.1
              simp only [noTvarSelf] at hnt1
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValFields_eraseToDyn, lookupFieldExpr_eraseToDynFields]
              by_cases hvfs : isValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                cases hlk : lookupFieldExpr vfs k with
                | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | some fv =>
                  refine ⟨by simp only [Option.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
                  cases hs; exact noTvarSelf_of_lookupFieldExpr hnt1 hlk
              · simp [hvfs, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.rowGet (eraseToDyn row)) (Expr.rowGet row)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_col hsf.2 hnt.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .rowGet u (eraseToDyn col)) (fun u => .rowGet u col)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_row hsf.1 hnt.1)

private theorem dynStep_rowHas {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (row col : Expr)
    (ih_row : DynStepSpec Δ D defPure σ a0 row)
    (ih_col : DynStepSpec Δ D defPure σ a0 col) :
    DynStepSpec Δ D defPure σ a0 (.rowHas row col) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases row with
      | rowLit al vfs =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit l =>
            cases l with
            | str k =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValFields_eraseToDyn, lookupFieldExpr_eraseToDynFields]
              by_cases hvfs : isValFields vfs = true
              · refine ⟨by simp only [hvfs, ↓reduceIte, Option.isSome_map, dynStepOut, eraseToDyn],
                  fun _ _ _ hs => ?_⟩
                simp only [hvfs, ↓reduceIte] at hs; cases hs; rfl
              · simp [hvfs, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.rowHas (eraseToDyn row)) (Expr.rowHas row)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_col hsf.2 hnt.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .rowHas u (eraseToDyn col)) (fun u => .rowHas u col)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_row hsf.1 hnt.1)

private theorem dynStep_rowColCount {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (row : Expr)
    (ih_row : DynStepSpec Δ D defPure σ a0 row) :
    DynStepSpec Δ D defPure σ a0 (.rowColCount row) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit al vfs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValFields_eraseToDyn, eraseToDynFields_length]
        by_cases hvfs : isValFields vfs = true
        · refine ⟨by simp only [hvfs, ↓reduceIte, dynStepOut, eraseToDyn], fun _ _ _ hs => ?_⟩
          simp only [hvfs, ↓reduceIte] at hs; cases hs; rfl
        · simp [hvfs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.rowColCount Expr.rowColCount
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_row hsf hnt)

private theorem dynStep_rowColNameN {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (row idx : Expr)
    (ih_row : DynStepSpec Δ D defPure σ a0 row)
    (ih_idx : DynStepSpec Δ D defPure σ a0 idx) :
    DynStepSpec Δ D defPure σ a0 (.rowColNameN row idx) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases row with
      | rowLit al vfs =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValFields_eraseToDyn, evalRowColNameN_eraseToDyn]
              by_cases hvfs : isValFields vfs = true
              · simp only [hvfs, ↓reduceIte]
                cases evalRowColNameN vfs nv with
                | ok _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hvfs, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.rowColNameN (eraseToDyn row)) (Expr.rowColNameN row)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_idx hsf.2 hnt.2)
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .rowColNameN u (eraseToDyn idx)) (fun u => .rowColNameN u idx)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_row hsf.1 hnt.1)

private theorem dynStep_tableLit {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (optId : Option Nat) (cols : List PString) (hintTys : List Ty) (rows : List (List Expr))
    (ih_rows : DynRowStepSpec Δ D defPure σ a0 rows) :
    DynStepSpec Δ D defPure σ a0 (.tableLit optId cols hintTys rows) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_rows hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepRowList Δ (dynDefs D) [] 0 (eraseToDynRows rows) <;>
    cases hR : stepRowList Δ D σ a0 rows <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · cases optId with
    | none =>
      refine ⟨by simp only [normOptAlloc, dynStepOut, eraseToDyn, eraseToDynRows_idem], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt]
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, rfl, he12, rfl, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc_idem, eraseToDynRows_append,
      eraseToDynRows, eraseToDynRows_idem, eraseToDynList_append, eraseToDynList, eraseToDynList_idem, he12],
      fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_tableEmpty1 {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (col : Expr) (valTy : Ty)
    (ih_col : DynStepSpec Δ D defPure σ a0 col) :
    DynStepSpec Δ D defPure σ a0 (.tableEmpty1 col valTy) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvc : isVal col = true
  · simp only [hvc, ↓reduceIte]
    cases col with
    | lit l =>
      cases l with
      | str _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableEmpty1 u .top) (fun u => .tableEmpty1 u valTy)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_col hsf hnt)

private theorem dynStep_tableEmptyFromRow {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (row : Expr)
    (ih_row : DynStepSpec Δ D defPure σ a0 row) :
    DynStepSpec Δ D defPure σ a0 (.tableEmptyFromRow row) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvr : isVal row = true
  · simp only [hvr, ↓reduceIte]
    cases row with
    | rowLit al vfs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValFields_eraseToDyn, eraseToDynFields_fst]
        by_cases hvfs : isValFields vfs = true
        · refine ⟨by simp only [hvfs, ↓reduceIte, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows],
            fun _ _ _ hs => ?_⟩
          simp only [hvfs, ↓reduceIte] at hs; cases hs; rfl
        · simp [hvfs, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.tableEmptyFromRow Expr.tableEmptyFromRow
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_row hsf hnt)

private theorem dynStep_tableLen {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl) :
    DynStepSpec Δ D defPure σ a0 (.tableLen tbl) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit al _ _ rows =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValRows_eraseToDyn, eraseToDynRows_length]
        by_cases hrows : isValRows rows = true
        · refine ⟨by simp only [hrows, ↓reduceIte, dynStepOut, eraseToDyn], fun _ _ _ hs => ?_⟩
          simp only [hrows, ↓reduceIte] at hs; cases hs; rfl
        · simp [hrows, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.tableLen Expr.tableLen
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_tbl hsf hnt)

private theorem dynStep_tableColCount {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl) :
    DynStepSpec Δ D defPure σ a0 (.tableColCount tbl) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit al _ _ rows =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValRows_eraseToDyn]
        by_cases hrows : isValRows rows = true
        · refine ⟨by simp only [hrows, ↓reduceIte, dynStepOut, eraseToDyn], fun _ _ _ hs => ?_⟩
          simp only [hrows, ↓reduceIte] at hs; cases hs; rfl
        · simp [hrows, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.tableColCount Expr.tableColCount
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_tbl hsf hnt)

private theorem dynStep_tableColNameN {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl idx : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_idx : DynStepSpec Δ D defPure σ a0 idx) :
    DynStepSpec Δ D defPure σ a0 (.tableColNameN tbl idx) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit al cols _ rows =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                cases evalTableColNameN cols nv with
                | ok _ => exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableColNameN (eraseToDyn tbl)) (Expr.tableColNameN tbl)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_idx hsf.2 hnt.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableColNameN u (eraseToDyn idx)) (fun u => .tableColNameN u idx)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_tableRowN {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl idx : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_idx : DynStepSpec Δ D defPure σ a0 idx) :
    DynStepSpec Δ D defPure σ a0 (.tableRowN tbl idx) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvi : isVal idx = true
    · simp only [hvi, ↓reduceIte]
      cases tbl with
      | tableLit al cols _ rows =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases idx with
          | lit l =>
            cases l with
            | num nv =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hr1, hr2⟩ := evalTableRowN_eraseToDyn cols rows nv
                rw [hr1]
                cases hev : evalTableRowN cols rows nv with
                | ok outFs =>
                  have hnt1 := hnt.1
                  simp only [noTvarSelf] at hnt1
                  refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynFields_idem],
                    fun _ _ _ hs => ?_⟩
                  cases hs; simp [noTvarSelf, hr2 outFs hnt1 hev]
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hrows, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvi, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableRowN (eraseToDyn tbl)) (Expr.tableRowN tbl)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_idx hsf.2 hnt.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableRowN u (eraseToDyn idx)) (fun u => .tableRowN u idx)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_tableCell {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl rIdx col : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_rIdx : DynStepSpec Δ D defPure σ a0 rIdx)
    (ih_col : DynStepSpec Δ D defPure σ a0 col) :
    DynStepSpec Δ D defPure σ a0 (.tableCell tbl rIdx col) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal col = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit al cols _ rows =>
          cases al with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases rIdx with
            | lit lr =>
              cases lr with
              | num nv =>
                cases col with
                | lit lc =>
                  cases lc with
                  | str k =>
                    dsimp only [eraseToDyn, normOptAlloc]
                    rw [isValRows_eraseToDyn]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalTableCell_eraseToDyn cols rows nv k
                      rw [hc1]
                      cases hev : evalTableCell cols rows nv k with
                      | ok cell =>
                        have hnt1 := hnt.1.1
                        simp only [noTvarSelf] at hnt1
                        refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
                        cases hs; exact hc2 cell hnt1 hev
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, dynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_dynStep_ctx (Expr.tableCell (eraseToDyn tbl) (eraseToDyn rIdx)) (Expr.tableCell tbl rIdx)
          (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
          (fun _ h => by simp [noTvarSelf, hnt.1.1, hnt.1.2, h]) (ih_col hsf.2 hnt.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (fun u => .tableCell (eraseToDyn tbl) u (eraseToDyn col))
        (fun u => .tableCell tbl u col)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1.1, h, hnt.2]) (ih_rIdx hsf.1.2 hnt.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableCell u (eraseToDyn rIdx) (eraseToDyn col))
      (fun u => .tableCell u rIdx col)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_tbl hsf.1.1 hnt.1.1)

private theorem dynStep_tableCellIndex {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl rIdx cIdx : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_rIdx : DynStepSpec Δ D defPure σ a0 rIdx)
    (ih_cIdx : DynStepSpec Δ D defPure σ a0 cIdx) :
    DynStepSpec Δ D defPure σ a0 (.tableCellIndex tbl rIdx cIdx) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal rIdx = true
    · simp only [hvr, ↓reduceIte]
      by_cases hvc : isVal cIdx = true
      · simp only [hvc, ↓reduceIte]
        cases tbl with
        | tableLit al cols _ rows =>
          cases al with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases rIdx with
            | lit lr =>
              cases lr with
              | num rnv =>
                cases cIdx with
                | lit lc =>
                  cases lc with
                  | num cnv =>
                    dsimp only [eraseToDyn, normOptAlloc]
                    rw [isValRows_eraseToDyn]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      have ⟨hc1, hc2⟩ := evalTableCellIndex_eraseToDyn cols rows rnv cnv
                      rw [hc1]
                      cases hev : evalTableCellIndex cols rows rnv cnv with
                      | ok cell =>
                        have hnt1 := hnt.1.1
                        simp only [noTvarSelf] at hnt1
                        refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
                        cases hs; exact hc2 cell hnt1 hev
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, dynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
        exact lift_dynStep_ctx (Expr.tableCellIndex (eraseToDyn tbl) (eraseToDyn rIdx)) (Expr.tableCellIndex tbl rIdx)
          (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
          (fun _ h => by simp [noTvarSelf, hnt.1.1, hnt.1.2, h]) (ih_cIdx hsf.2 hnt.2)
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (fun u => .tableCellIndex (eraseToDyn tbl) u (eraseToDyn cIdx))
        (fun u => .tableCellIndex tbl u cIdx)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1.1, h, hnt.2]) (ih_rIdx hsf.1.2 hnt.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableCellIndex u (eraseToDyn rIdx) (eraseToDyn cIdx))
      (fun u => .tableCellIndex u rIdx cIdx)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_tbl hsf.1.1 hnt.1.1)

private theorem dynStep_tableRow {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl : Expr) (args : List Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_args : DynArgStepSpec Δ D defPure σ a0 args) :
    DynStepSpec Δ D defPure σ a0 (.tableRow tbl args) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨hrel, hpr⟩ := ih_args hsf.2 hnt.2
    cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList args) <;>
      cases hR : stepArgList Δ D σ a0 args <;>
      rw [hL, hR] at hrel <;> try exact False.elim hrel
    · cases tbl with
      | tableLit al cols _ rows =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [eraseToDyn, normOptAlloc]
          rw [isValRows_eraseToDyn]
          by_cases hrows : isValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hr1, hr2⟩ := evalTableRow_eraseToDyn cols args
            rw [hr1]
            cases hev : evalTableRow cols args with
            | ok outFs =>
              refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynFields_idem],
                fun _ _ _ hs => ?_⟩
              cases hs; simp [noTvarSelf, hr2 outFs hnt.2 hev]
            | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · simp [hrows, dynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · rcases hrel with ⟨rfl, he12, rfl⟩
      refine ⟨by simp only [dynStepOut, eraseToDyn, eraseToDyn_idem, eraseToDynList_append,
        eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt.1, hpr _ _ _ _ _ hR]
    · rcases hrel with ⟨rfl, hopt⟩
      exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
    · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableRow u (eraseToDynList args)) (fun u => .tableRow u args)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDynList_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_tableEmpty {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl) :
    DynStepSpec Δ D defPure σ a0 (.tableEmpty tbl) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    cases tbl with
    | tableLit al cols hintTys rows =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValRows_eraseToDyn]
        by_cases hrows : isValRows rows = true
        · refine ⟨by simp only [hrows, ↓reduceIte, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows],
            fun _ _ _ hs => ?_⟩
          simp only [hrows, ↓reduceIte] at hs; cases hs; rfl
        · simp [hrows, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.tableEmpty Expr.tableEmpty
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_tbl hsf hnt)

private theorem dynStep_tableAddRow {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl row : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_row : DynStepSpec Δ D defPure σ a0 row) :
    DynStepSpec Δ D defPure σ a0 (.tableAddRow tbl row) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvr : isVal row = true
    · simp only [hvr, ↓reduceIte]
      cases tbl with
      | tableLit alT cols hintTys rows =>
        cases alT with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases row with
          | rowLit alR vfs =>
            cases alR with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn, isValFields_eraseToDyn]
              by_cases hcond : (isValRows rows && isValFields vfs) = true
              · simp only [hcond, ↓reduceIte]
                have ⟨ha1, ha2⟩ := evalTableAddRow_eraseToDyn cols rows vfs
                rw [ha1]
                cases hev : evalTableAddRow cols rows vfs with
                | ok outRows =>
                  have hnt1 := hnt.1; have hnt2 := hnt.2
                  simp only [noTvarSelf] at hnt1 hnt2
                  refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                    fun _ _ _ hs => ?_⟩
                  cases hs; simp [noTvarSelf, ha2 outRows hnt1 hnt2 hev]
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hcond, dynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableAddRow (eraseToDyn tbl)) (Expr.tableAddRow tbl)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_row hsf.2 hnt.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableAddRow u (eraseToDyn row)) (fun u => .tableAddRow u row)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_tableStack {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (t1 t2 : Expr)
    (ih_t1 : DynStepSpec Δ D defPure σ a0 t1)
    (ih_t2 : DynStepSpec Δ D defPure σ a0 t2) :
    DynStepSpec Δ D defPure σ a0 (.tableStack t1 t2) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hv1 : isVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit al1 cols1 hint1 rows1 =>
        cases al1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit al2 cols2 _ rows2 =>
            cases al2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn, isValRows_eraseToDyn]
              by_cases hcond : (isValRows rows1 && isValRows rows2) = true
              · simp only [hcond, ↓reduceIte]
                have ⟨hs1, hs2⟩ := evalTableStack_eraseToDyn cols1 rows1 cols2 rows2
                rw [hs1]
                cases hev : evalTableStack cols1 rows1 cols2 rows2 with
                | ok outRows =>
                  have hnt1 := hnt.1; have hnt2 := hnt.2
                  simp only [noTvarSelf] at hnt1 hnt2
                  refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                    fun _ _ _ hs => ?_⟩
                  cases hs; simp [noTvarSelf, hs2 outRows hnt1 hnt2 hev]
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hcond, dynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableStack (eraseToDyn t1)) (Expr.tableStack t1)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_t2 hsf.2 hnt.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableStack u (eraseToDyn t2)) (fun u => .tableStack u t2)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_t1 hsf.1 hnt.1)

private theorem dynStep_tableHConcat {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (t1 t2 : Expr)
    (ih_t1 : DynStepSpec Δ D defPure σ a0 t1)
    (ih_t2 : DynStepSpec Δ D defPure σ a0 t2) :
    DynStepSpec Δ D defPure σ a0 (.tableHConcat t1 t2) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hv1 : isVal t1 = true
  · simp only [hv1, ↓reduceIte]
    by_cases hv2 : isVal t2 = true
    · simp only [hv2, ↓reduceIte]
      cases t1 with
      | tableLit al1 cols1 hint1 rows1 =>
        cases al1 with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases t2 with
          | tableLit al2 cols2 hint2 rows2 =>
            cases al2 with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some _ =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn, isValRows_eraseToDyn]
              by_cases hcond : (isValRows rows1 && isValRows rows2) = true
              · simp only [hcond, ↓reduceIte]
                have ⟨hh1, hh2⟩ := evalTableHConcat_eraseToDyn cols1 rows1 cols2 rows2
                rw [hh1]
                cases hev : evalTableHConcat cols1 rows1 cols2 rows2 with
                | ok outRows =>
                  have hnt1 := hnt.1; have hnt2 := hnt.2
                  simp only [noTvarSelf] at hnt1 hnt2
                  refine ⟨by simp only [Except.map, dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                    fun _ _ _ hs => ?_⟩
                  cases hs; simp [noTvarSelf, hh2 outRows hnt1 hnt2 hev]
                | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              · simp [hcond, dynStepOut]
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hv2, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableHConcat (eraseToDyn t1)) (Expr.tableHConcat t1)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_t2 hsf.2 hnt.2)
  · simp only [hv1, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableHConcat u (eraseToDyn t2)) (fun u => .tableHConcat u t2)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_t1 hsf.1 hnt.1)

private theorem dynStep_tableReplaceCol {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl col valsTbl : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_col : DynStepSpec Δ D defPure σ a0 col)
    (ih_vals : DynStepSpec Δ D defPure σ a0 valsTbl) :
    DynStepSpec Δ D defPure σ a0 (.tableReplaceCol tbl col valsTbl) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      by_cases hvv : isVal valsTbl = true
      · simp only [hvv, ↓reduceIte]
        cases tbl with
        | tableLit alT cols hintTys rows =>
          cases alT with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases col with
            | lit lc =>
              cases lc with
              | str k =>
                cases valsTbl with
                | tableLit alV vCols vHints vRows =>
                  cases alV with
                  | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                  | some _ =>
                    dsimp only [eraseToDyn, normOptAlloc]
                    rw [isValRows_eraseToDyn, isValRows_eraseToDyn]
                    by_cases hcond : (isValRows rows && isValRows vRows) = true
                    · simp only [hcond, ↓reduceIte]
                      have ⟨hr1, hr2⟩ := evalTableReplaceCol_eraseToDyn cols hintTys rows k vCols vHints vRows
                      cases hL : evalTableReplaceCol cols [] (eraseToDynRows rows) k vCols [] (eraseToDynRows vRows) <;>
                        cases hR : evalTableReplaceCol cols hintTys rows k vCols vHints vRows <;>
                        rw [hL, hR] at hr1
                      · dsimp only [Except.map] at hr1
                        injection hr1 with herr
                        subst herr
                        exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                      · cases hr1
                      · cases hr1
                      · rename_i pL pR
                        rcases pL with ⟨outHL, outRL⟩
                        rcases pR with ⟨outHR, outRR⟩
                        dsimp only [Except.map, Function.comp_def] at hr1
                        have hRowsEq : outRL = eraseToDynRows outRR := by injection hr1
                        subst hRowsEq
                        have hnt1 := hnt.1.1; have hnt2 := hnt.2
                        simp only [noTvarSelf] at hnt1 hnt2
                        refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                          fun _ _ _ hs => ?_⟩
                        cases hs; simp [noTvarSelf, hr2 outHR outRR hnt1 hnt2 hR]
                    · simp [hcond, dynStepOut]
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvv, Bool.false_eq_true, ↓reduceIte]
        exact lift_dynStep_ctx (Expr.tableReplaceCol (eraseToDyn tbl) (eraseToDyn col))
          (Expr.tableReplaceCol tbl col)
          (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
          (fun _ h => by simp [noTvarSelf, hnt.1.1, hnt.1.2, h]) (ih_vals hsf.2 hnt.2)
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (fun u => .tableReplaceCol (eraseToDyn tbl) u (eraseToDyn valsTbl))
        (fun u => .tableReplaceCol tbl u valsTbl)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1.1, h, hnt.2]) (ih_col hsf.1.2 hnt.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableReplaceCol u (eraseToDyn col) (eraseToDyn valsTbl))
      (fun u => .tableReplaceCol u col valsTbl)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_tbl hsf.1.1 hnt.1.1)

private theorem dynStep_tableDrop {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl col : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_col : DynStepSpec Δ D defPure σ a0 col) :
    DynStepSpec Δ D defPure σ a0 (.tableDrop tbl col) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvc : isVal col = true
    · simp only [hvc, ↓reduceIte]
      cases tbl with
      | tableLit al cols hintTys rows =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          cases col with
          | lit lc =>
            cases lc with
            | str k =>
              dsimp only [eraseToDyn, normOptAlloc]
              rw [isValRows_eraseToDyn]
              by_cases hrows : isValRows rows = true
              · simp only [hrows, ↓reduceIte]
                have ⟨hd1, hd2⟩ := evalTableDrop_eraseToDyn cols hintTys rows k
                cases hL : evalTableDrop cols [] (eraseToDynRows rows) k <;>
                  cases hR : evalTableDrop cols hintTys rows k <;>
                  rw [hL, hR] at hd1
                · dsimp only [Except.map] at hd1
                  injection hd1 with herr
                  subst herr
                  exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                · cases hd1
                · cases hd1
                · rename_i tL tR
                  rcases tL with ⟨cL, _, rL⟩
                  rcases tR with ⟨cR, hR0, rR⟩
                  dsimp only [Except.map] at hd1
                  have hpair : (cL, rL) = (cR, eraseToDynRows rR) := by injection hd1
                  rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
                  have hnt1 := hnt.1
                  simp only [noTvarSelf] at hnt1
                  refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                    fun _ _ _ hs => ?_⟩
                  cases hs; simp [noTvarSelf, hd2 cL hR0 rR hnt1 hR]
              · simp [hrows, dynStepOut]
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (Expr.tableDrop (eraseToDyn tbl)) (Expr.tableDrop tbl)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_col hsf.2 hnt.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableDrop u (eraseToDyn col)) (fun u => .tableDrop u col)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_tableRename {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl oldCol newCol : Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_old : DynStepSpec Δ D defPure σ a0 oldCol)
    (ih_new : DynStepSpec Δ D defPure σ a0 newCol) :
    DynStepSpec Δ D defPure σ a0 (.tableRename tbl oldCol newCol) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn, isVal_eraseToDyn, isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    by_cases hvo : isVal oldCol = true
    · simp only [hvo, ↓reduceIte]
      by_cases hvn : isVal newCol = true
      · simp only [hvn, ↓reduceIte]
        cases tbl with
        | tableLit al cols hintTys rows =>
          cases al with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some _ =>
            cases oldCol with
            | lit lo =>
              cases lo with
              | str kOld =>
                cases newCol with
                | lit ln =>
                  cases ln with
                  | str kNew =>
                    dsimp only [eraseToDyn, normOptAlloc]
                    rw [isValRows_eraseToDyn]
                    by_cases hrows : isValRows rows = true
                    · simp only [hrows, ↓reduceIte]
                      cases evalTableRename cols kOld kNew with
                      | ok outCols =>
                        have hnt1 := hnt.1.1
                        simp only [noTvarSelf] at hnt1
                        refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                          fun _ _ _ hs => ?_⟩
                        cases hs; simp [noTvarSelf, hnt1]
                      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                    · simp [hrows, dynStepOut]
                  | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
                | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
              | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      · simp only [hvn, Bool.false_eq_true, ↓reduceIte]
        exact lift_dynStep_ctx (Expr.tableRename (eraseToDyn tbl) (eraseToDyn oldCol))
          (Expr.tableRename tbl oldCol)
          (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
          (fun _ h => by simp [noTvarSelf, hnt.1.1, hnt.1.2, h]) (ih_new hsf.2 hnt.2)
    · simp only [hvo, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx (fun u => .tableRename (eraseToDyn tbl) u (eraseToDyn newCol))
        (fun u => .tableRename tbl u newCol)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1.1, h, hnt.2]) (ih_old hsf.1.2 hnt.1.2)
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableRename u (eraseToDyn oldCol) (eraseToDyn newCol))
      (fun u => .tableRename u oldCol newCol)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_tbl hsf.1.1 hnt.1.1)

private theorem dynStep_tableSelect {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tbl : Expr) (colsExprs : List Expr)
    (ih_tbl : DynStepSpec Δ D defPure σ a0 tbl)
    (ih_cs : DynArgStepSpec Δ D defPure σ a0 colsExprs) :
    DynStepSpec Δ D defPure σ a0 (.tableSelect tbl colsExprs) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvt : isVal tbl = true
  · simp only [hvt, ↓reduceIte]
    have ⟨hrel, hpr⟩ := ih_cs hsf.2 hnt.2
    cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList colsExprs) <;>
      cases hR : stepArgList Δ D σ a0 colsExprs <;>
      rw [hL, hR] at hrel <;> try exact False.elim hrel
    · cases tbl with
      | tableLit al cols hintTys rows =>
        cases al with
        | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
        | some _ =>
          dsimp only [eraseToDyn, normOptAlloc]
          rw [isValRows_eraseToDyn]
          by_cases hrows : isValRows rows = true
          · simp only [hrows, ↓reduceIte]
            have ⟨hs1, hs2⟩ := evalTableSelect_eraseToDyn cols hintTys rows colsExprs
            cases heL : evalTableSelect cols [] (eraseToDynRows rows) (eraseToDynList colsExprs) <;>
              cases heR : evalTableSelect cols hintTys rows colsExprs <;>
              rw [heL, heR] at hs1
            · dsimp only [Except.map] at hs1
              injection hs1 with herr
              subst herr
              exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            · cases hs1
            · cases hs1
            · rename_i tL tR
              rcases tL with ⟨cL, _, rL⟩
              rcases tR with ⟨cR, hR0, rR⟩
              dsimp only [Except.map] at hs1
              have hpair : (cL, rL) = (cR, eraseToDynRows rR) := by injection hs1
              rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
              have hnt1 := hnt.1
              simp only [noTvarSelf] at hnt1
              refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc, eraseToDynRows_idem],
                fun _ _ _ hs => ?_⟩
              cases hs; simp [noTvarSelf, hs2 cL hR0 rR hnt1 heR]
          · simp [hrows, dynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · rcases hrel with ⟨rfl, he12, rfl⟩
      refine ⟨by simp only [dynStepOut, eraseToDyn, eraseToDyn_idem, eraseToDynList_append,
        eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt.1, hpr _ _ _ _ _ hR]
    · rcases hrel with ⟨rfl, hopt⟩
      exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
    · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvt, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .tableSelect u (eraseToDynList colsExprs)) (fun u => .tableSelect u colsExprs)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDynList_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_tbl hsf.1 hnt.1)

private theorem dynStep_adtCtor {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 adtId varIdx : Nat) (tyArgs : List Ty) (optId : Option Nat) (args : List Expr)
    (ih_args : DynArgStepSpec Δ D defPure σ a0 args) :
    DynStepSpec Δ D defPure σ a0 (.adtCtor adtId varIdx tyArgs optId args) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_args hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList args) <;>
    cases hR : stepArgList Δ D σ a0 args <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · cases optId with
    | none =>
      refine ⟨by simp only [normOptAlloc, dynStepOut, eraseToDyn, eraseToDynList_idem], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt]
    | some _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, he12, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, normOptAlloc_idem, eraseToDynList_append,
      eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_cases_ {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 adtId : Nat) (tyArgs : List Ty) (retTy : Ty)
    (scrut : Expr) (branches : List (Nat × Expr)) (elseBr : Option Expr)
    (ih_scrut : DynStepSpec Δ D defPure σ a0 scrut) :
    DynStepSpec Δ D defPure σ a0 (.cases_ adtId tyArgs retTy scrut branches elseBr) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvs : isVal scrut = true
  · simp only [hvs, ↓reduceIte]
    cases scrut with
    | adtCtor _ varIdx _ al vs =>
      cases al with
      | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | some _ =>
        have hntVs := hnt.1.1
        simp only [noTvarSelf] at hntVs
        dsimp only [eraseToDyn, normOptAlloc]
        rw [isValList_eraseToDyn]
        by_cases hvl : isValList vs = true
        · simp only [hvl, ↓reduceIte]
          have ⟨hfb1, hfb2⟩ := findCasesBranch_eraseToDyn varIdx branches
          rw [hfb1]
          cases hbr : findCasesBranch branches varIdx with
          | some body =>
            refine ⟨by simp only [Option.map, dynStepOut, ← eraseToDyn_substList, eraseToDyn_idem],
              fun _ _ _ hs => ?_⟩
            cases hs; exact noTvarSelf_substList Δ hntVs (hfb2 body hnt.1.2 hbr)
          | none =>
            cases elseBr with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some elseE =>
              have hntElse := hnt.2
              simp only [noTvarSelfOpt] at hntElse
              refine ⟨by simp only [Option.map, eraseToDynOpt, dynStepOut, eraseToDyn_idem],
                fun _ _ _ hs => ?_⟩
              cases hs; exact hntElse
        · simp [hvl, dynStepOut]
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx
      (fun u => .cases_ adtId [] .top u (eraseToDynBranches branches) (eraseToDynOpt elseBr))
      (fun u => .cases_ adtId tyArgs retTy u branches elseBr)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDynBranches_idem, eraseToDynOpt_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_scrut hsf.1.1 hnt.1.1)

private theorem dynStep_isAdt {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 adtId : Nat) (x : Expr)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.isAdt adtId x) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · refine ⟨by simp only [hv, ↓reduceIte, dynStepOut, eraseToDyn, isAdtMatch_eraseToDyn], fun _ _ _ hs => ?_⟩
    simp only [hv, ↓reduceIte] at hs; cases hs; rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (Expr.isAdt adtId) (Expr.isAdt adtId)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_isVariant {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 adtId varIdx : Nat) (x : Expr)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.isVariant adtId varIdx x) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · refine ⟨by simp only [hv, ↓reduceIte, dynStepOut, eraseToDyn, isVariantMatch_eraseToDyn], fun _ _ _ hs => ?_⟩
    simp only [hv, ↓reduceIte] at hs; cases hs; rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (Expr.isVariant adtId varIdx) (Expr.isVariant adtId varIdx)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_asTag {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (tag : GroundTag) (s elseE : Expr)
    (ih_s : DynStepSpec Δ D defPure σ a0 s) :
    DynStepSpec Δ D defPure σ a0 (.asTag tag s elseE) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvs : isVal s = true
  · simp only [hvs, ↓reduceIte]
    have ⟨hex1, hex2⟩ := extractGroundVal_eraseToDyn tag s
    rw [hex1]
    cases hext : extractGroundVal tag s with
    | some w =>
      refine ⟨by simp only [Option.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
      cases hs; exact hex2 w hnt.1 hext
    | none =>
      refine ⟨by simp only [Option.map, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
      cases hs; exact hnt.2
  · simp only [hvs, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .asTag tag u (eraseToDyn elseE)) (fun u => .asTag tag u elseE)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_s hsf.1 hnt.1)

private theorem dynStep_app {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (fn : Expr) (args : List Expr)
    (ih_fn : DynStepSpec Δ D defPure σ a0 fn)
    (ih_args : DynArgStepSpec Δ D defPure σ a0 args) :
    DynStepSpec Δ D defPure σ a0 (.app fn args) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvf : isVal fn = true
  · simp only [hvf, ↓reduceIte]
    have ⟨hrel, hpr⟩ := ih_args hsf.2 hnt.2
    cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList args) <;>
      cases hR : stepArgList Δ D σ a0 args <;>
      rw [hL, hR] at hrel <;> try exact False.elim hrel
    · cases fn with
      | lam ps body =>
        have hnt1 := hnt.1
        simp only [noTvarSelf] at hnt1
        dsimp only [eraseToDyn]
        rw [eraseToDynList_length, List.length_replicate]
        by_cases hlen : (args.length == ps.length) = true
        · refine ⟨by simp only [hlen, ↓reduceIte, dynStepOut, ← eraseToDyn_substList, eraseToDyn_idem],
            fun _ _ _ hs => ?_⟩
          simp only [hlen, ↓reduceIte] at hs; cases hs; exact noTvarSelf_substList Δ hnt.2 hnt1
        · simp [hlen, dynStepOut]
      | recLam sig bodies idx pArgs =>
        have hnt1 := hnt.1
        simp only [noTvarSelf] at hnt1
        dsimp only [eraseToDyn]
        rw [List.length_map, eraseToDynList_length, List.getElem?_map, getElem?_eraseToDynList, List.length_map]
        by_cases hsb : (sig.length == bodies.length) = true
        · simp only [hsb, ↓reduceIte]
          cases hsig : sig[idx]? with
          | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          | some entry =>
            rcases entry with ⟨pbs, ps, rt⟩
            cases hbod : bodies[idx]? with
            | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
            | some fbody =>
              dsimp only [Option.map, normRecSig]
              rw [List.length_map, eraseToDynList_length, List.length_replicate]
              by_cases hcond : (pArgs.length == pbs.length && args.length == ps.length) = true
              · simp only [hcond, ↓reduceIte, dynStepOut]
                have hfbNt : noTvarSelf fbody = true := noTvarSelf_of_getElem? hnt1 hbod
                rw [eraseToDyn_substList, eraseToDynList_append, eraseToDynList_idem,
                    ← eraseToDyn_mkRecLams, eraseToDynList_idem, ← eraseToDynList_append,
                    eraseToDyn_applyPolyArgsExpr _ _ _ (noTvarSelf_eraseToDyn fbody),
                    eraseToDyn_idem,
                    ← eraseToDyn_applyPolyArgsExpr pbs pArgs fbody hfbNt,
                    ← eraseToDyn_substList]
                exact ⟨rfl, fun _ _ _ hs => by
                  cases hs
                  exact noTvarSelf_substList Δ
                    (noTvarSelfList_append hnt.2 (noTvarSelfList_mkRecLams sig hnt1))
                    (noTvarSelf_applyPolyArgsExpr pbs pArgs fbody hfbNt)⟩
              · simp [hcond, dynStepOut]
        · simp [hsb, dynStepOut]
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · rcases hrel with ⟨rfl, he12, rfl⟩
      refine ⟨by simp only [dynStepOut, eraseToDyn, eraseToDyn_idem, eraseToDynList_append,
        eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
      cases hs; simp [noTvarSelf, hnt.1, hpr _ _ _ _ _ hR]
    · rcases hrel with ⟨rfl, hopt⟩
      exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
    · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hvf, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .app u (eraseToDynList args)) (fun u => .app u args)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDynList_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_fn hsf.1 hnt.1)

private theorem dynStep_primApp {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (p : Prim) (args : List Expr)
    (ih_args : DynArgStepSpec Δ D defPure σ a0 args) :
    DynStepSpec Δ D defPure σ a0 (.primApp p args) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true, Bool.not_eq_true'] at hsf hnt
  have ⟨hrel, hpr⟩ := ih_args hsf.2 hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList args) <;>
    cases hR : stepArgList Δ D σ a0 args <;>
    rw [hL, hR] at hrel <;> try exact False.elim hrel
  · rw [delta_step_eraseToDyn (σ := σ) hsf.1 args]
    cases hds : δ_step Δ σ p args with
    | none => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | some r =>
      cases r with
      | ok v' =>
        obtain ⟨l, rfl⟩ := delta_step_ok_is_lit hds
        exact ⟨rfl, fun _ _ _ hs => by cases hs; rfl⟩
      | error _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · rcases hrel with ⟨rfl, he12, rfl⟩
    refine ⟨by simp only [dynStepOut, eraseToDyn, eraseToDynList_append,
      eraseToDynList, eraseToDynList_idem, he12], fun _ _ _ hs => ?_⟩
    cases hs; simp [noTvarSelf, hpr _ _ _ _ _ hR]
  · rcases hrel with ⟨rfl, hopt⟩
    exact ⟨by simp only [dynStepOut, hopt], fun _ _ _ hs => by cases hs⟩
  · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩

private theorem dynStep_let_ {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (ty : Ty) (val body : Expr)
    (ih_val : DynStepSpec Δ D defPure σ a0 val) :
    DynStepSpec Δ D defPure σ a0 (.let_ ty val body) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal val = true
  · simp only [hv, ↓reduceIte, dynStepOut]
    have hsub := eraseToDyn_substList Δ [val] body
    dsimp only [eraseToDynList] at hsub
    rw [← hsub, eraseToDyn_idem]
    exact ⟨rfl, fun _ _ _ hs => by
      cases hs
      exact noTvarSelf_substList Δ (by simp [noTvarSelfList, hnt.1]) hnt.2⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .let_ .top u (eraseToDyn body)) (fun u => .let_ ty u body)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_val hsf.1 hnt.1)

private theorem dynStep_if_ {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (cond tBr eBr : Expr)
    (ih_cond : DynStepSpec Δ D defPure σ a0 cond) :
    DynStepSpec Δ D defPure σ a0 (.if_ cond tBr eBr) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal cond = true
  · simp only [hv, ↓reduceIte]
    cases cond with
    | lit l =>
      cases l with
      | bool b =>
        cases b
        · refine ⟨by simp only [eraseToDyn, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
          cases hs; exact hnt.2
        · refine ⟨by simp only [eraseToDyn, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
          cases hs; exact hnt.1.2
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .if_ u (eraseToDyn tBr) (eraseToDyn eBr)) (fun u => .if_ u tBr eBr)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.1.2, hnt.2]) (ih_cond hsf.1.1 hnt.1.1)

private theorem dynStep_seq {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (e1 e2 : Expr)
    (ih_e1 : DynStepSpec Δ D defPure σ a0 e1) :
    DynStepSpec Δ D defPure σ a0 (.seq e1 e2) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal e1 = true
  · refine ⟨by simp only [hv, ↓reduceIte, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
    simp only [hv, ↓reduceIte] at hs; cases hs; exact hnt.2
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .seq u (eraseToDyn e2)) (fun u => .seq u e2)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_e1 hsf.1 hnt.1)

private theorem dynStep_sub {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr) (T : Ty)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.sub x T) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · refine ⟨by simp only [hv, ↓reduceIte, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
    simp only [hv, ↓reduceIte] at hs; cases hs; exact hnt
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx (fun u => .sub u .top) (fun u => .sub u T)
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_raise {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (x : Expr)
    (ih_x : DynStepSpec Δ D defPure σ a0 x) :
    DynStepSpec Δ D defPure σ a0 (.raise x) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal x = true
  · refine ⟨by simp only [hv, ↓reduceIte, dynStepOut, eraseToDynOpt, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
    simp only [hv, ↓reduceIte] at hs; cases hs
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx Expr.raise Expr.raise
      (fun _ _ hu => by simp [eraseToDyn, hu]) (fun _ h => by simp [noTvarSelf, h]) (ih_x hsf hnt)

private theorem dynStep_refineCast {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (ty : Ty) (lbl : PString) (val cond : Expr)
    (ih_val : DynStepSpec Δ D defPure σ a0 val) :
    DynStepSpec Δ D defPure σ a0 (.refineCast ty lbl val cond) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hv : isVal val = true
  · dsimp only [dynStepOut]
    simp only [hv, ↓reduceIte, eraseToDyn, eraseToDyn_idem]
    have hsub := eraseToDyn_substList Δ [val] cond
    dsimp only [eraseToDynList] at hsub
    rw [← hsub, eraseToDyn_idem]
    exact ⟨rfl, fun _ _ _ hs => by
      cases hs
      simp only [noTvarSelf, Bool.and_eq_true]
      exact ⟨hnt.1, noTvarSelf_substList Δ (vs := [val]) (by simp [noTvarSelfList, hnt.1]) hnt.2⟩⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact lift_dynStep_ctx
      (fun u => .refineCast .top lbl u (eraseToDyn cond))
      (fun u => .refineCast ty lbl u cond)
      (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
      (fun _ h => by simp [noTvarSelf, h, hnt.2]) (ih_val hsf.1 hnt.1)

private theorem dynStep_refineCheck {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (σ : Store) (a0 : Nat) (ty : Ty) (lbl : PString) (v cond : Expr)
    (ih_cond : DynStepSpec Δ D defPure σ a0 cond) :
    DynStepSpec Δ D defPure σ a0 (.refineCheck ty lbl v cond) := by
  intro hsf hnt
  simp only [exprStoreFreeParam, noTvarSelf, Bool.and_eq_true] at hsf hnt
  dsimp only [eraseToDyn]
  unfold stepFn
  rw [isVal_eraseToDyn]
  by_cases hvv : isVal v = true
  · simp only [hvv, ↓reduceIte]
    rw [isVal_eraseToDyn]
    by_cases hvc : isVal cond = true
    · simp only [hvc, ↓reduceIte]
      cases cond with
      | lit l =>
        cases l with
        | bool b =>
          cases b
          · exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
          · refine ⟨by simp only [eraseToDyn, dynStepOut, eraseToDyn_idem], fun _ _ _ hs => ?_⟩
            cases hs; exact hnt.1
        | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
      | _ => exact ⟨rfl, fun _ _ _ hs => by cases hs⟩
    · simp only [hvc, Bool.false_eq_true, ↓reduceIte]
      exact lift_dynStep_ctx
        (fun u => .refineCheck .top lbl (eraseToDyn v) u)
        (fun u => .refineCheck ty lbl v u)
        (fun _ _ hu => by simp [eraseToDyn, eraseToDyn_idem, hu])
        (fun _ h => by simp [noTvarSelf, hnt.1, h]) (ih_cond hsf.2 hnt.2)
  · simp [hvv, dynStepOut]

mutual
theorem stepFn_eraseToDyn_sim
    (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsNoTvarSelfOn D defPure) (σ : Store) (a0 : Nat) :
    ∀ (e : Expr), DynStepSpec Δ D defPure σ a0 e
  | .bvar _ | .lit _ | .lam _ _ | .recLam _ _ _ _ | .methVal _ _
  | .tyLam _ | .keyLam _ _ | .rowLam _ _ | .refVal _ | .arrVal _ =>
    fun _ _ => ⟨rfl, fun _ _ _ hs => by cases hs⟩
  | .allocRef _ _ | .allocUninit _ | .deref _ | .setRef _ _
  | .rawArrayLit _ _ | .rawArrayOf _ _ _ | .rawArrayGet _ _ | .rawArraySet _ _ _ | .rawArrayLen _
  | .eqStep _ _ _ _ | .tryCatch _ _ =>
    fun hsf _ => by cases hsf
  | .gvar i => dynStep_gvar hDefs σ a0 i
  | .letrec sig bs b => dynStep_letrec σ a0 sig bs b
  | .fold muTy x => dynStep_fold σ a0 muTy x (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .unfold x => dynStep_unfold σ a0 x (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .tyApp x t => dynStep_tyApp σ a0 x t (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .keyApp x k => dynStep_keyApp σ a0 x k (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .rowApp x s => dynStep_rowApp σ a0 x s (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .tuple opt es => dynStep_tuple σ a0 opt es (stepArgList_eraseToDyn_sim Δ hDefs σ a0 es)
  | .tupleGet x idx => dynStep_tupleGet σ a0 x idx (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .record opt fs => dynStep_record σ a0 opt fs (stepFieldList_eraseToDyn_sim Δ hDefs σ a0 fs)
  | .recExtend b u =>
    dynStep_recExtend σ a0 b u (stepFn_eraseToDyn_sim Δ hDefs σ a0 b) (stepFieldList_eraseToDyn_sim Δ hDefs σ a0 u)
  | .instFields x is_ => dynStep_instFields σ a0 x is_ (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .getField x k => dynStep_getField σ a0 x k (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .getFieldDirect x k => dynStep_getFieldDirect σ a0 x k (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .rowLit opt fs => dynStep_rowLit σ a0 opt fs (stepFieldList_eraseToDyn_sim Δ hDefs σ a0 fs)
  | .rowLit1 c v =>
    dynStep_rowLit1 σ a0 c v (stepFn_eraseToDyn_sim Δ hDefs σ a0 c) (stepFn_eraseToDyn_sim Δ hDefs σ a0 v)
  | .rowGet r c =>
    dynStep_rowGet σ a0 r c (stepFn_eraseToDyn_sim Δ hDefs σ a0 r) (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .rowHas r c =>
    dynStep_rowHas σ a0 r c (stepFn_eraseToDyn_sim Δ hDefs σ a0 r) (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .rowColCount r => dynStep_rowColCount σ a0 r (stepFn_eraseToDyn_sim Δ hDefs σ a0 r)
  | .rowColNameN r i =>
    dynStep_rowColNameN σ a0 r i (stepFn_eraseToDyn_sim Δ hDefs σ a0 r) (stepFn_eraseToDyn_sim Δ hDefs σ a0 i)
  | .tableLit opt cs ts rs => dynStep_tableLit σ a0 opt cs ts rs (stepRowList_eraseToDyn_sim Δ hDefs σ a0 rs)
  | .tableEmpty1 c vt => dynStep_tableEmpty1 σ a0 c vt (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .tableEmptyFromRow r => dynStep_tableEmptyFromRow σ a0 r (stepFn_eraseToDyn_sim Δ hDefs σ a0 r)
  | .tableLen t => dynStep_tableLen σ a0 t (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
  | .tableColCount t => dynStep_tableColCount σ a0 t (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
  | .tableColNameN t i =>
    dynStep_tableColNameN σ a0 t i (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepFn_eraseToDyn_sim Δ hDefs σ a0 i)
  | .tableRowN t i =>
    dynStep_tableRowN σ a0 t i (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepFn_eraseToDyn_sim Δ hDefs σ a0 i)
  | .tableCell t r c =>
    dynStep_tableCell σ a0 t r c (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
      (stepFn_eraseToDyn_sim Δ hDefs σ a0 r) (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .tableCellIndex t r c =>
    dynStep_tableCellIndex σ a0 t r c (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
      (stepFn_eraseToDyn_sim Δ hDefs σ a0 r) (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .tableRow t as_ =>
    dynStep_tableRow σ a0 t as_ (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepArgList_eraseToDyn_sim Δ hDefs σ a0 as_)
  | .tableEmpty t => dynStep_tableEmpty σ a0 t (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
  | .tableAddRow t r =>
    dynStep_tableAddRow σ a0 t r (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepFn_eraseToDyn_sim Δ hDefs σ a0 r)
  | .tableStack t1 t2 =>
    dynStep_tableStack σ a0 t1 t2 (stepFn_eraseToDyn_sim Δ hDefs σ a0 t1) (stepFn_eraseToDyn_sim Δ hDefs σ a0 t2)
  | .tableHConcat t1 t2 =>
    dynStep_tableHConcat σ a0 t1 t2 (stepFn_eraseToDyn_sim Δ hDefs σ a0 t1) (stepFn_eraseToDyn_sim Δ hDefs σ a0 t2)
  | .tableReplaceCol t c v =>
    dynStep_tableReplaceCol σ a0 t c v (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
      (stepFn_eraseToDyn_sim Δ hDefs σ a0 c) (stepFn_eraseToDyn_sim Δ hDefs σ a0 v)
  | .tableDrop t c =>
    dynStep_tableDrop σ a0 t c (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .tableRename t o n =>
    dynStep_tableRename σ a0 t o n (stepFn_eraseToDyn_sim Δ hDefs σ a0 t)
      (stepFn_eraseToDyn_sim Δ hDefs σ a0 o) (stepFn_eraseToDyn_sim Δ hDefs σ a0 n)
  | .tableSelect t cs =>
    dynStep_tableSelect σ a0 t cs (stepFn_eraseToDyn_sim Δ hDefs σ a0 t) (stepArgList_eraseToDyn_sim Δ hDefs σ a0 cs)
  | .adtCtor a v ts opt as_ => dynStep_adtCtor σ a0 a v ts opt as_ (stepArgList_eraseToDyn_sim Δ hDefs σ a0 as_)
  | .cases_ a ts rt s brs eb => dynStep_cases_ σ a0 a ts rt s brs eb (stepFn_eraseToDyn_sim Δ hDefs σ a0 s)
  | .isAdt a x => dynStep_isAdt σ a0 a x (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .isVariant a v x => dynStep_isVariant σ a0 a v x (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .asTag g s eb => dynStep_asTag σ a0 g s eb (stepFn_eraseToDyn_sim Δ hDefs σ a0 s)
  | .app fn as_ =>
    dynStep_app σ a0 fn as_ (stepFn_eraseToDyn_sim Δ hDefs σ a0 fn) (stepArgList_eraseToDyn_sim Δ hDefs σ a0 as_)
  | .primApp p as_ => dynStep_primApp σ a0 p as_ (stepArgList_eraseToDyn_sim Δ hDefs σ a0 as_)
  | .let_ t v b => dynStep_let_ σ a0 t v b (stepFn_eraseToDyn_sim Δ hDefs σ a0 v)
  | .if_ c t e => dynStep_if_ σ a0 c t e (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)
  | .seq e1 e2 => dynStep_seq σ a0 e1 e2 (stepFn_eraseToDyn_sim Δ hDefs σ a0 e1)
  | .sub x t => dynStep_sub σ a0 x t (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .raise x => dynStep_raise σ a0 x (stepFn_eraseToDyn_sim Δ hDefs σ a0 x)
  | .refineCast t l v c => dynStep_refineCast σ a0 t l v c (stepFn_eraseToDyn_sim Δ hDefs σ a0 v)
  | .refineCheck t l v c => dynStep_refineCheck σ a0 t l v c (stepFn_eraseToDyn_sim Δ hDefs σ a0 c)

theorem stepArgList_eraseToDyn_sim
    (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsNoTvarSelfOn D defPure) (σ : Store) (a0 : Nat) :
    ∀ (es : List Expr), DynArgStepSpec Δ D defPure σ a0 es
  | [] => fun _ _ => ⟨trivial, fun _ _ _ _ _ h => by cases h⟩
  | e :: rest => by
    intro hsf hnt
    simp only [exprListStoreFreeParam, noTvarSelfList, Bool.and_eq_true] at hsf hnt
    dsimp only [eraseToDynList]
    unfold stepArgList
    rw [isVal_eraseToDyn]
    by_cases hv : isVal e = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepArgList_eraseToDyn_sim Δ hDefs σ a0 rest hsf.2 hnt.2
      cases hL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList rest) <;>
        cases hR : stepArgList Δ D σ a0 rest <;>
        rw [hL, hR] at ih1 <;> try exact False.elim ih1
      · exact ⟨trivial, fun _ _ _ _ _ h => by cases h⟩
      · rcases ih1 with ⟨rfl, he12, rfl⟩
        exact ⟨⟨rfl, he12, rfl⟩, fun _ _ _ _ _ h => by
          cases h
          simp [noTvarSelfList, hnt.1, ih2 _ _ _ _ _ hR]⟩
      · exact ⟨ih1, fun _ _ _ _ _ h => by cases h⟩
      · exact ⟨trivial, fun _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨heq, hntE⟩ := stepFn_eraseToDyn_sim Δ hDefs σ a0 e hsf.1 hnt.1
      cases hL : stepFn Δ (dynDefs D) [] 0 (eraseToDyn e) with
      | none =>
        rw [hL] at heq
        cases hR : stepFn Δ D σ a0 e with
        | none => exact ⟨trivial, fun _ _ _ _ _ h => by cases h⟩
        | some tR => rcases tR with ⟨_, _, outR⟩; rw [hR] at heq; cases outR <;> cases heq
      | some tL =>
        rcases tL with ⟨_, _, outL⟩
        rw [hL] at heq
        cases hR : stepFn Δ D σ a0 e with
        | none => rw [hR] at heq; cases outL <;> cases heq
        | some tR =>
          rcases tR with ⟨σR, aR, outR⟩
          rw [hR] at heq
          cases outL with
          | step u1 =>
            cases outR with
            | err _ _ => cases heq
            | step u2 =>
              have hu : eraseToDyn u1 = eraseToDyn u2 := by
                dsimp only [dynStepOut] at heq; injection heq with h1; injection h1
              exact ⟨⟨rfl, hu, rfl⟩, fun _ _ _ _ _ h => by
                cases h
                simp [noTvarSelfList, hntE σR aR u2 hR, hnt.2]⟩
          | err err1 opt1 =>
            cases outR with
            | step _ => cases heq
            | err err2 opt2 =>
              dsimp only [dynStepOut] at heq
              have hpair : StepOutcome.err err1 (eraseToDynOpt opt1) = StepOutcome.err err2 (eraseToDynOpt opt2) := by
                injection heq
              injection hpair with herr hopt
              exact ⟨⟨herr, hopt⟩, fun _ _ _ _ _ h => by cases h⟩

theorem stepFieldList_eraseToDyn_sim
    (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsNoTvarSelfOn D defPure) (σ : Store) (a0 : Nat) :
    ∀ (fs : List (PString × Expr)), DynFieldStepSpec Δ D defPure σ a0 fs
  | [] => fun _ _ => ⟨trivial, fun _ _ _ _ _ _ h => by cases h⟩
  | (k, e) :: rest => by
    intro hsf hnt
    simp only [exprFieldsStoreFreeParam, noTvarSelfFields, Bool.and_eq_true] at hsf hnt
    dsimp only [eraseToDynFields]
    unfold stepFieldList
    rw [isVal_eraseToDyn]
    by_cases hv : isVal e = true
    · simp only [hv, ↓reduceIte]
      have ⟨ih1, ih2⟩ := stepFieldList_eraseToDyn_sim Δ hDefs σ a0 rest hsf.2 hnt.2
      cases hL : stepFieldList Δ (dynDefs D) [] 0 (eraseToDynFields rest) <;>
        cases hR : stepFieldList Δ D σ a0 rest <;>
        rw [hL, hR] at ih1 <;> try exact False.elim ih1
      · exact ⟨trivial, fun _ _ _ _ _ _ h => by cases h⟩
      · rcases ih1 with ⟨rfl, rfl, he12, rfl⟩
        exact ⟨⟨rfl, rfl, he12, rfl⟩, fun _ _ _ _ _ _ h => by
          cases h
          simp [noTvarSelfFields, hnt.1, ih2 _ _ _ _ _ _ hR]⟩
      · exact ⟨ih1, fun _ _ _ _ _ _ h => by cases h⟩
      · exact ⟨trivial, fun _ _ _ _ _ _ h => by cases h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have ⟨heq, hntE⟩ := stepFn_eraseToDyn_sim Δ hDefs σ a0 e hsf.1 hnt.1
      cases hL : stepFn Δ (dynDefs D) [] 0 (eraseToDyn e) with
      | none =>
        rw [hL] at heq
        cases hR : stepFn Δ D σ a0 e with
        | none => exact ⟨trivial, fun _ _ _ _ _ _ h => by cases h⟩
        | some tR => rcases tR with ⟨_, _, outR⟩; rw [hR] at heq; cases outR <;> cases heq
      | some tL =>
        rcases tL with ⟨_, _, outL⟩
        rw [hL] at heq
        cases hR : stepFn Δ D σ a0 e with
        | none => rw [hR] at heq; cases outL <;> cases heq
        | some tR =>
          rcases tR with ⟨σR, aR, outR⟩
          rw [hR] at heq
          cases outL with
          | step u1 =>
            cases outR with
            | err _ _ => cases heq
            | step u2 =>
              have hu : eraseToDyn u1 = eraseToDyn u2 := by
                dsimp only [dynStepOut] at heq; injection heq with h1; injection h1
              exact ⟨⟨rfl, rfl, hu, rfl⟩, fun _ _ _ _ _ _ h => by
                cases h
                simp [noTvarSelfFields, hntE σR aR u2 hR, hnt.2]⟩
          | err err1 opt1 =>
            cases outR with
            | step _ => cases heq
            | err err2 opt2 =>
              dsimp only [dynStepOut] at heq
              have hpair : StepOutcome.err err1 (eraseToDynOpt opt1) = StepOutcome.err err2 (eraseToDynOpt opt2) := by
                injection heq
              injection hpair with herr hopt
              exact ⟨⟨herr, hopt⟩, fun _ _ _ _ _ _ h => by cases h⟩

theorem stepRowList_eraseToDyn_sim
    (Δ : Adts) {D : Defs} {defPure : Nat → Bool}
    (hDefs : DefsNoTvarSelfOn D defPure) (σ : Store) (a0 : Nat) :
    ∀ (rs : List (List Expr)), DynRowStepSpec Δ D defPure σ a0 rs
  | [] => fun _ _ => ⟨trivial, fun _ _ _ _ _ _ _ h => by cases h⟩
  | r :: rs => by
    intro hsf hnt
    simp only [exprRowsStoreFreeParam, noTvarSelfRows, Bool.and_eq_true] at hsf hnt
    dsimp only [eraseToDynRows]
    unfold stepRowList
    have ⟨ihr1, ihr2⟩ := stepArgList_eraseToDyn_sim Δ hDefs σ a0 r hsf.1 hnt.1
    cases hrL : stepArgList Δ (dynDefs D) [] 0 (eraseToDynList r) <;>
      cases hrR : stepArgList Δ D σ a0 r <;>
      rw [hrL, hrR] at ihr1 <;> try exact False.elim ihr1
    · have ⟨ihs1, ihs2⟩ := stepRowList_eraseToDyn_sim Δ hDefs σ a0 rs hsf.2 hnt.2
      cases hsL : stepRowList Δ (dynDefs D) [] 0 (eraseToDynRows rs) <;>
        cases hsR : stepRowList Δ D σ a0 rs <;>
        rw [hsL, hsR] at ihs1 <;> try exact False.elim ihs1
      · exact ⟨trivial, fun _ _ _ _ _ _ _ h => by cases h⟩
      · rcases ihs1 with ⟨rfl, rfl, he12, rfl, rfl⟩
        exact ⟨⟨rfl, rfl, he12, rfl, rfl⟩, fun _ _ _ _ _ _ _ h => by
          cases h
          simp [noTvarSelfRows, hnt.1, ihs2 _ _ _ _ _ _ _ hsR]⟩
      · exact ⟨ihs1, fun _ _ _ _ _ _ _ h => by cases h⟩
      · exact ⟨trivial, fun _ _ _ _ _ _ _ h => by cases h⟩
    · rcases ihr1 with ⟨rfl, he12, rfl⟩
      exact ⟨⟨rfl, rfl, he12, rfl, rfl⟩, fun _ _ _ _ _ _ _ h => by
        cases h
        simp [noTvarSelfRows, ihr2 _ _ _ _ _ hrR, hnt.2]⟩
    · exact ⟨ihr1, fun _ _ _ _ _ _ _ h => by cases h⟩
    · exact ⟨trivial, fun _ _ _ _ _ _ _ h => by cases h⟩
end

theorem pureRed_congr_eraseToDyn {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {a1 a1' : Nat} {e1 v1 : Expr}
    (hred : PureRed Δ D a1 e1 a1' v1) :
    ∀ {e2 : Expr} (a2 : Nat),
      rtStoreFree defPure e1 = true →
      noTvarSelf e1 = true →
      rtStoreFree defPure e2 = true →
      noTvarSelf e2 = true →
      eraseToDyn e2 = eraseToDyn e1 →
      ∃ a2' v2, PureRed Δ D a2 e2 a2' v2 ∧ eraseToDyn v2 = eraseToDyn v1 := by
  induction hred with
  | refl alloc e =>
    intro e2 a2 _ _ _ _ heq
    exact ⟨a2, e2, .refl a2 e2, heq⟩
  | @head alloc alloc1 alloc2 e e1' v1 hnv1 hstep1 _ ih =>
    intro e2 a2 hsf1 hnt1 hsf2 hnt2 heq
    have hnv2 : isVal e2 = false := by
      rw [← isVal_eraseToDyn, heq, isVal_eraseToDyn]; exact hnv1
    have hs1 := hstep1 []
    obtain ⟨_, hsf1', _⟩ := rtStoreFree_stepFn_pure hDefsSF hsf1 hs1
    have ⟨hsim1, hnt1_fn⟩ := stepFn_eraseToDyn_sim Δ hDefsNT [] alloc e hsf1 hnt1
    have hnt1' : noTvarSelf e1' = true := hnt1_fn [] alloc1 e1' hs1
    have ⟨hsim2, hnt2_fn⟩ := stepFn_eraseToDyn_sim Δ hDefsNT [] a2 e2 hsf2 hnt2
    have houtEq : dynStepOut (stepFn Δ D [] a2 e2) = some (.step (eraseToDyn e1')) := by
      rw [← hsim2, heq, hsim1, hs1]; rfl
    cases hs2 : stepFn Δ D [] a2 e2 with
    | none => rw [hs2] at houtEq; cases houtEq
    | some trip2 =>
      rcases trip2 with ⟨σ2, a2_mid, out2⟩
      rw [hs2] at houtEq
      cases out2 with
      | err _ _ => cases houtEq
      | step e2' =>
        have heq' : eraseToDyn e2' = eraseToDyn e1' := by
          dsimp only [dynStepOut] at houtEq; injection houtEq with h1; injection h1
        obtain ⟨_, hsf2', hall2⟩ := rtStoreFree_stepFn_pure hDefsSF hsf2 hs2
        have hnt2' : noTvarSelf e2' = true := hnt2_fn σ2 a2_mid e2' hs2
        obtain ⟨a2', v2, hred2, hvEq⟩ := ih a2_mid (hsf1' e1' rfl) hnt1' (hsf2' e2' rfl) hnt2' heq'
        exact ⟨a2', v2, .head hnv2 hall2 hred2, hvEq⟩

theorem pureRed_lit_alloc_indep {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {a1 a1' : Nat} {e : Expr} {l : Lit}
    (hsf : rtStoreFree defPure e = true)
    (hnt : noTvarSelf e = true)
    (hred : PureRed Δ D a1 e a1' (.lit l))
    (a0 : Nat) :
    ∃ a0', PureRed Δ D a0 e a0' (.lit l) := by
  obtain ⟨a0', v2, hred0, hvEq⟩ := pureRed_congr_eraseToDyn hDefsSF hDefsNT hred a0 hsf hnt hsf hnt rfl
  rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hvEq
  subst hvEq
  exact ⟨a0', hred0⟩

theorem evalPureBool_congr_eraseToDyn {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {e1 e2 : Expr} {b : Bool}
    (hsf1 : rtStoreFree defPure e1 = true) (hnt1 : noTvarSelf e1 = true)
    (hsf2 : rtStoreFree defPure e2 = true) (hnt2 : noTvarSelf e2 = true)
    (heq : eraseToDyn e1 = eraseToDyn e2) :
    EvalPureBool Δ D e1 b ↔ EvalPureBool Δ D e2 b := by
  constructor
  · intro h a0
    obtain ⟨a1, hr1⟩ := h a0
    obtain ⟨a2, v2, hr2, hv⟩ := pureRed_congr_eraseToDyn hDefsSF hDefsNT hr1 a0 hsf1 hnt1 hsf2 hnt2 heq.symm
    rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hv
    subst hv
    exact ⟨a2, hr2⟩
  · intro h a0
    obtain ⟨a2, hr2⟩ := h a0
    obtain ⟨a1, v1, hr1, hv⟩ := pureRed_congr_eraseToDyn hDefsSF hDefsNT hr2 a0 hsf2 hnt2 hsf1 hnt1 heq
    rw [eraseToDyn, eraseToDyn_eq_lit_iff] at hv
    subst hv
    exact ⟨a1, hr1⟩

theorem evalPureTrue_congr_eraseToDyn {Δ : Adts} {D : Defs} {defPure : Nat → Bool}
    (hDefsSF : DefsStoreFreeOn D defPure)
    (hDefsNT : DefsNoTvarSelfOn D defPure)
    {e1 e2 : Expr}
    (hsf1 : rtStoreFree defPure e1 = true) (hnt1 : noTvarSelf e1 = true)
    (hsf2 : rtStoreFree defPure e2 = true) (hnt2 : noTvarSelf e2 = true)
    (heq : eraseToDyn e1 = eraseToDyn e2) :
    EvalPureTrue Δ D e1 ↔ EvalPureTrue Δ D e2 :=
  evalPureBool_congr_eraseToDyn hDefsSF hDefsNT hsf1 hnt1 hsf2 hnt2 heq


end StaticPyretVerify
