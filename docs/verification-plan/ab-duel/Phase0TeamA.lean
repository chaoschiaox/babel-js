import Std.Tactic.BVDecide

/-
  Phase 0 Team A Mechanized Verification Suite (Core Lean 4 + BVDecide, Zero Proof Holes)
  =======================================================================================
  True-Positive & Precondition-Non-Vacuity Prover for Phase 0:
    1. Parametric `NumOps α` Core IR supporting both `Int` and IEEE-754 `Float` (without
       `DecidableEq Float`), with `+`, `-`, `*`, fallible `divChecked`, `eq`, `ite`,
       distinct `letDecl` vs mutable `assign`, `seq`, `ifStmt`, and early `ret`.
    2. Universal soundness of bottom-up Constant Folding (`constFoldStmt_sound`) and
       static-type monotonicity (`constFoldStmt_preserves_checkStmt`).
    3. Universal operational soundness (`dceOpt_sound`, `dceHardened_sound`,
       `optimizeMirPhase0_sound`) AND syntactic `verify_mir_local_decls` scope preservation
       (`dceFull_preserves_scoped`, `dceHardened_preserves_scoped`) for `assigned_after`-aware
       backward-liveness pure DCE:
         - `letDecl` bindings needed by surviving `assign` mutations are never orphaned;
         - dead pure `letDecl` and `assign` nodes are eliminated across left-nested `seq`s;
         - fallible `divChecked` traps are never erased.
    4. Universal operational soundness (`seqFromVec_sound`, `cleanSkips_sound`,
       `cleanSkips_float_sound`) and canonical normal-form proofs (`cleanSkips_isCanonicalLeftSpine`,
       `dceHardened_isCanonicalLeftSpine`) for `opt::clean_skips` + `lower::seq_from_vec`
       (flattening/left-associating `Seq`, removing `Skip`, and pruning statements after a
       definite exit such as `ret` or two-branch exiting `ifStmt`).
    5. Bit-precise 32-bit `BitVec` ECMA-262 / `Z3_T03` / `Z3_T04` theorems via `bv_decide`.
    6. Explicit `∃` Non-Vacuity witness theorems + `#print axioms` verification.
-/

namespace FableP0TeamA

abbrev VarId := Nat
abbrev VarSet := VarId → Bool

def setEmpty : VarSet := fun _ => false
def setInsert (x : VarId) (s : VarSet) : VarSet := fun y => (y == x) || s y
def setKill (x : VarId) (s : VarSet) : VarSet := fun y => !(y == x) && s y
def setUnion (s1 s2 : VarSet) : VarSet := fun y => s1 y || s2 y

inductive Val (α : Type) where
  | num (n : α)
  | bool (b : Bool)
  deriving DecidableEq, Repr

inductive Outcome (β : Type) where
  | ok (val : β)
  | trap
  deriving DecidableEq, Repr

@[simp]
def Outcome.bind (x : Outcome β) (f : β → Outcome γ) : Outcome γ :=
  match x with
  | .ok v => f v
  | .trap => .trap

structure NumOps (α : Type) where
  add : α → α → α
  sub : α → α → α
  mul : α → α → α
  divChecked : α → α → Option α
  numEq : α → α → Bool

inductive StaticTy where
  | num
  | bool
  deriving DecidableEq, Repr

abbrev Env (α : Type) := VarId → Option (Val α)
abbrev TyEnv := VarId → Option StaticTy

def Env.empty : Env α := fun _ => none
def Env.set (env : Env α) (x : VarId) (v : Val α) : Env α :=
  fun y => if y == x then some v else env y

def TyEnv.empty : TyEnv := fun _ => none
def TyEnv.insert (γ : TyEnv) (x : VarId) (t : StaticTy) : TyEnv :=
  fun y => if y == x then some t else γ y

def tyInter (γ1 γ2 : TyEnv) : TyEnv :=
  fun x =>
    match γ1 x, γ2 x with
    | some t1, some t2 => if t1 == t2 then some t1 else none
    | _, _ => none

inductive Expr (α : Type) where
  | numLit (n : α)
  | boolLit (b : Bool)
  | var (x : VarId)
  | add (e1 e2 : Expr α)
  | sub (e1 e2 : Expr α)
  | mul (e1 e2 : Expr α)
  | divChecked (e1 e2 : Expr α)
  | eq (e1 e2 : Expr α)
  | ite (c t e : Expr α)
  deriving DecidableEq, Repr

inductive Stmt (α : Type) where
  | skip
  | letDecl (x : VarId) (init : Expr α)
  | assign (x : VarId) (rhs : Expr α)
  | seq (s1 s2 : Stmt α)
  | ifStmt (cond : Expr α) (thenS elseS : Stmt α)
  | ret (e : Expr α)
  deriving DecidableEq, Repr

def eval (ops : NumOps α) (env : Env α) : Expr α → Outcome (Val α)
  | .numLit n => .ok (.num n)
  | .boolLit b => .ok (.bool b)
  | .var x =>
    match env x with
    | some v => .ok v
    | none => .trap
  | .add e1 e2 =>
    Outcome.bind (eval ops env e1) (fun v1 =>
      Outcome.bind (eval ops env e2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.add n1 n2))
        | _, _ => .trap))
  | .sub e1 e2 =>
    Outcome.bind (eval ops env e1) (fun v1 =>
      Outcome.bind (eval ops env e2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.sub n1 n2))
        | _, _ => .trap))
  | .mul e1 e2 =>
    Outcome.bind (eval ops env e1) (fun v1 =>
      Outcome.bind (eval ops env e2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.mul n1 n2))
        | _, _ => .trap))
  | .divChecked e1 e2 =>
    Outcome.bind (eval ops env e1) (fun v1 =>
      Outcome.bind (eval ops env e2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 =>
          match ops.divChecked n1 n2 with
          | some q => .ok (.num q)
          | none => .trap
        | _, _ => .trap))
  | .eq e1 e2 =>
    Outcome.bind (eval ops env e1) (fun v1 =>
      Outcome.bind (eval ops env e2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.bool (ops.numEq n1 n2))
        | .bool b1, .bool b2 => .ok (.bool (b1 == b2))
        | _, _ => .trap))
  | .ite c t e =>
    Outcome.bind (eval ops env c) (fun vc =>
      match vc with
      | .bool true => eval ops env t
      | .bool false => eval ops env e
      | .num _ => .trap)

/-- `assign x rhs` requires `x` to be declared in `env` (`some _`), trapping on orphan `assign`! -/
def exec (ops : NumOps α) (env : Env α) : Stmt α → Outcome (Env α × Option (Val α))
  | .skip => .ok (env, none)
  | .letDecl x init =>
    Outcome.bind (eval ops env init) (fun v => .ok (env.set x v, none))
  | .assign x rhs =>
    Outcome.bind (eval ops env rhs) (fun v =>
      match env x with
      | some _ => .ok (env.set x v, none)
      | none => .trap)
  | .seq s1 s2 =>
    Outcome.bind (exec ops env s1) (fun (env1, r1) =>
      match r1 with
      | some rv => .ok (env1, some rv)
      | none => exec ops env1 s2)
  | .ifStmt c ts es =>
    Outcome.bind (eval ops env c) (fun vc =>
      match vc with
      | .bool true => exec ops env ts
      | .bool false => exec ops env es
      | .num _ => .trap)
  | .ret e =>
    Outcome.bind (eval ops env e) (fun v => .ok (env, some v))

def runStmtIn (ops : NumOps α) (env : Env α) (s : Stmt α) : Outcome (Option (Val α)) :=
  Outcome.bind (exec ops env s) (fun (_, r) => .ok r)

def runClosed (ops : NumOps α) (s : Stmt α) : Outcome (Option (Val α)) :=
  runStmtIn ops Env.empty s

/-! ## Part 1: Universal Bottom-Up Constant Folding (`Int` & IEEE-754 `Float`) -/

def constFoldExpr (ops : NumOps α) : Expr α → Expr α
  | .numLit n => .numLit n
  | .boolLit b => .boolLit b
  | .var x => .var x
  | .add e1 e2 =>
    match constFoldExpr ops e1, constFoldExpr ops e2 with
    | .numLit n1, .numLit n2 => .numLit (ops.add n1 n2)
    | f1, f2 => .add f1 f2
  | .sub e1 e2 =>
    match constFoldExpr ops e1, constFoldExpr ops e2 with
    | .numLit n1, .numLit n2 => .numLit (ops.sub n1 n2)
    | f1, f2 => .sub f1 f2
  | .mul e1 e2 =>
    match constFoldExpr ops e1, constFoldExpr ops e2 with
    | .numLit n1, .numLit n2 => .numLit (ops.mul n1 n2)
    | f1, f2 => .mul f1 f2
  | .divChecked e1 e2 =>
    match constFoldExpr ops e1, constFoldExpr ops e2 with
    | .numLit n1, .numLit n2 =>
      match ops.divChecked n1 n2 with
      | some q => .numLit q
      | none => .divChecked (.numLit n1) (.numLit n2)
    | f1, f2 => .divChecked f1 f2
  | .eq e1 e2 =>
    match constFoldExpr ops e1, constFoldExpr ops e2 with
    | .numLit n1, .numLit n2 => .boolLit (ops.numEq n1 n2)
    | .boolLit b1, .boolLit b2 => .boolLit (b1 == b2)
    | f1, f2 => .eq f1 f2
  | .ite c t e =>
    match constFoldExpr ops c with
    | .boolLit true => constFoldExpr ops t
    | .boolLit false => constFoldExpr ops e
    | fc => .ite fc (constFoldExpr ops t) (constFoldExpr ops e)

def constFoldStmt (ops : NumOps α) : Stmt α → Stmt α
  | .skip => .skip
  | .letDecl x init => .letDecl x (constFoldExpr ops init)
  | .assign x rhs => .assign x (constFoldExpr ops rhs)
  | .seq s1 s2 => .seq (constFoldStmt ops s1) (constFoldStmt ops s2)
  | .ifStmt c ts es =>
    match constFoldExpr ops c with
    | .boolLit true => constFoldStmt ops ts
    | .boolLit false => constFoldStmt ops es
    | fc => .ifStmt fc (constFoldStmt ops ts) (constFoldStmt ops es)
  | .ret e => .ret (constFoldExpr ops e)

theorem fold_add_step (ops : NumOps α) (env : Env α) (f1 f2 : Expr α) :
    eval ops env (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.add n1 n2)
      | a, b => .add a b) =
    Outcome.bind (eval ops env f1) (fun v1 =>
      Outcome.bind (eval ops env f2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.add n1 n2))
        | _, _ => .trap)) := by
  cases f1 <;> cases f2 <;> rfl

theorem fold_sub_step (ops : NumOps α) (env : Env α) (f1 f2 : Expr α) :
    eval ops env (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.sub n1 n2)
      | a, b => .sub a b) =
    Outcome.bind (eval ops env f1) (fun v1 =>
      Outcome.bind (eval ops env f2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.sub n1 n2))
        | _, _ => .trap)) := by
  cases f1 <;> cases f2 <;> rfl

theorem fold_mul_step (ops : NumOps α) (env : Env α) (f1 f2 : Expr α) :
    eval ops env (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.mul n1 n2)
      | a, b => .mul a b) =
    Outcome.bind (eval ops env f1) (fun v1 =>
      Outcome.bind (eval ops env f2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.num (ops.mul n1 n2))
        | _, _ => .trap)) := by
  cases f1 <;> cases f2 <;> rfl

theorem fold_div_step (ops : NumOps α) (env : Env α) (f1 f2 : Expr α) :
    eval ops env (match f1, f2 with
      | .numLit n1, .numLit n2 =>
        match ops.divChecked n1 n2 with
        | some q => .numLit q
        | none => .divChecked (.numLit n1) (.numLit n2)
      | a, b => .divChecked a b) =
    Outcome.bind (eval ops env f1) (fun v1 =>
      Outcome.bind (eval ops env f2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 =>
          match ops.divChecked n1 n2 with
          | some q => .ok (.num q)
          | none => .trap
        | _, _ => .trap)) := by
  cases f1 with
  | numLit n1 =>
    cases f2 with
    | numLit n2 =>
      cases h : ops.divChecked n1 n2 <;> simp [eval, h]
    | _ => rfl
  | _ => cases f2 <;> rfl

theorem fold_eq_step (ops : NumOps α) (env : Env α) (f1 f2 : Expr α) :
    eval ops env (match f1, f2 with
      | .numLit n1, .numLit n2 => .boolLit (ops.numEq n1 n2)
      | .boolLit b1, .boolLit b2 => .boolLit (b1 == b2)
      | a, b => .eq a b) =
    Outcome.bind (eval ops env f1) (fun v1 =>
      Outcome.bind (eval ops env f2) (fun v2 =>
        match v1, v2 with
        | .num n1, .num n2 => .ok (.bool (ops.numEq n1 n2))
        | .bool b1, .bool b2 => .ok (.bool (b1 == b2))
        | _, _ => .trap)) := by
  cases f1 <;> cases f2 <;> rfl

theorem fold_ite_step (ops : NumOps α) (env : Env α) (fc ft fe : Expr α) :
    eval ops env (match fc with
      | .boolLit true => ft
      | .boolLit false => fe
      | c => .ite c ft fe) =
    Outcome.bind (eval ops env fc) (fun vc =>
      match vc with
      | .bool true => eval ops env ft
      | .bool false => eval ops env fe
      | .num _ => .trap) := by
  cases fc with
  | boolLit b => cases b <;> rfl
  | _ => rfl

theorem constFoldExpr_sound (ops : NumOps α) (env : Env α) (e : Expr α) :
    eval ops env (constFoldExpr ops e) = eval ops env e := by
  induction e with
  | numLit _ | boolLit _ | var _ => rfl
  | add e1 e2 ih1 ih2 => simp only [constFoldExpr, eval, fold_add_step, ih1, ih2]
  | sub e1 e2 ih1 ih2 => simp only [constFoldExpr, eval, fold_sub_step, ih1, ih2]
  | mul e1 e2 ih1 ih2 => simp only [constFoldExpr, eval, fold_mul_step, ih1, ih2]
  | divChecked e1 e2 ih1 ih2 => simp only [constFoldExpr, eval, fold_div_step, ih1, ih2]
  | eq e1 e2 ih1 ih2 => simp only [constFoldExpr, eval, fold_eq_step, ih1, ih2]
  | ite c t e ihc iht ihe => simp only [constFoldExpr, eval, fold_ite_step, ihc, iht, ihe]

theorem fold_ifStmt_step (ops : NumOps α) (env : Env α) (fc : Expr α) (ts es : Stmt α) :
    exec ops env (match fc with
      | .boolLit true => ts
      | .boolLit false => es
      | c => .ifStmt c ts es) =
    Outcome.bind (eval ops env fc) (fun vc =>
      match vc with
      | .bool true => exec ops env ts
      | .bool false => exec ops env es
      | .num _ => .trap) := by
  cases fc with
  | boolLit b => cases b <;> rfl
  | _ => rfl

theorem constFoldStmt_sound (ops : NumOps α) (env : Env α) (s : Stmt α) :
    exec ops env (constFoldStmt ops s) = exec ops env s := by
  induction s generalizing env with
  | skip => rfl
  | letDecl x init => simp only [constFoldStmt, exec, constFoldExpr_sound]
  | assign x rhs => simp only [constFoldStmt, exec, constFoldExpr_sound]
  | seq s1 s2 ih1 ih2 =>
    simp only [constFoldStmt, exec, ih1]
    cases exec ops env s1 with
    | trap => rfl
    | ok pair =>
      rcases pair with ⟨env1, r1⟩
      cases r1 with
      | some _ => rfl
      | none => exact ih2 env1
  | ifStmt c ts es iht ihe =>
    simp only [constFoldStmt, exec]
    rw [fold_ifStmt_step, constFoldExpr_sound]
    cases eval ops env c with
    | trap => rfl
    | ok vc =>
      cases vc with
      | num _ => rfl
      | bool b => cases b <;> simp only [iht, ihe]
  | ret e => simp only [constFoldStmt, exec, constFoldExpr_sound]

/-- IEEE-754 `Float` instantiation (typechecks cleanly with zero `DecidableEq Float` use). -/
def floatOps : NumOps Float where
  add := Float.add
  sub := Float.sub
  mul := Float.mul
  divChecked := fun a b => if b == 0.0 then none else some (Float.div a b)
  numEq := Float.beq

theorem constFoldStmt_float_sound (env : Env Float) (s : Stmt Float) :
    exec floatOps env (constFoldStmt floatOps s) = exec floatOps env s :=
  constFoldStmt_sound floatOps env s

/-- Exact `Int` instantiation for kernel-reducible `rfl` / `decide` witness checking. -/
def intOps : NumOps Int where
  add := Int.add
  sub := Int.sub
  mul := Int.mul
  divChecked := fun a b => if b == 0 then none else some (a / b)
  numEq := fun a b => a == b

/-! ## Part 2: `assigned_after`-Aware Backward-Liveness Pure DCE & Scope Preservation -/

def isPureExpr : Expr α → Bool
  | .numLit _ | .boolLit _ | .var _ => true
  | .add a b | .sub a b | .mul a b | .eq a b => isPureExpr a && isPureExpr b
  | .divChecked _ _ => false
  | .ite c t e => isPureExpr c && isPureExpr t && isPureExpr e

def usedInExpr : Expr α → VarSet
  | .numLit _ | .boolLit _ => setEmpty
  | .var x => fun y => y == x
  | .add a b | .sub a b | .mul a b | .divChecked a b | .eq a b =>
    setUnion (usedInExpr a) (usedInExpr b)
  | .ite c t e =>
    setUnion (usedInExpr c) (setUnion (usedInExpr t) (usedInExpr e))

def liveAssign (x : VarId) (e : Expr α) (liveAfter : VarSet) : VarSet :=
  setUnion (usedInExpr e) (setKill x liveAfter)

def definitelyReturns : Stmt α → Bool
  | .skip | .letDecl _ _ | .assign _ _ => false
  | .ret _ => true
  | .seq s1 s2 => definitelyReturns s1 || definitelyReturns s2
  | .ifStmt _ ts es => definitelyReturns ts && definitelyReturns es

def pruneAfterRet : Stmt α → Stmt α
  | .skip => .skip
  | .letDecl x e => .letDecl x e
  | .assign x e => .assign x e
  | .ret e => .ret e
  | .seq s1 s2 =>
    let p1 := pruneAfterRet s1
    if definitelyReturns p1 then p1 else .seq p1 (pruneAfterRet s2)
  | .ifStmt c ts es => .ifStmt c (pruneAfterRet ts) (pruneAfterRet es)

def dceStmt : Stmt α → VarSet → VarSet → Stmt α × VarSet × VarSet
  | .skip, live, ass => (.skip, live, ass)
  | .letDecl x init, live, ass =>
    if !live x && !ass x && isPureExpr init then
      (.skip, live, ass)
    else
      (.letDecl x init, liveAssign x init live, setKill x ass)
  | .assign x rhs, live, ass =>
    if !live x && isPureExpr rhs then
      (.skip, live, ass)
    else
      (.assign x rhs, liveAssign x rhs live, setInsert x ass)
  | .seq s1 s2, live, ass =>
    let (s2', liveMid, assMid) := dceStmt s2 live ass
    let (s1', liveBefore, assBefore) := dceStmt s1 liveMid assMid
    (.seq s1' s2', liveBefore, assBefore)
  | .ifStmt c ts es, live, ass =>
    let (ts', lt, atSet) := dceStmt ts live ass
    let (es', le, aeSet) := dceStmt es live ass
    (.ifStmt c ts' es',
     setUnion (usedInExpr c) (setUnion lt le),
     setUnion atSet aeSet)
  | .ret e, _, _ =>
    (.ret e, usedInExpr e, setEmpty)

def simplifySkips : Stmt α → Stmt α
  | .seq s1 s2 =>
    match simplifySkips s1, simplifySkips s2 with
    | .skip, b => b
    | a, .skip => a
    | a, b => .seq a b
  | .ifStmt c ts es => .ifStmt c (simplifySkips ts) (simplifySkips es)
  | other => other

def dceFull (s : Stmt α) : Stmt α :=
  simplifySkips (dceStmt (pruneAfterRet s) setEmpty setEmpty).1

def optimizePhase0 (ops : NumOps α) (s : Stmt α) : Stmt α :=
  dceFull (constFoldStmt ops s)

/-! ### Static Type Checker (`CheckStmt`) & Syntactic Local Scope Checker (`ScopedStmt`) -/

def inferTy (γ : TyEnv) : Expr α → Option StaticTy
  | .numLit _ => some .num
  | .boolLit _ => some .bool
  | .var x => γ x
  | .add a b | .sub a b | .mul a b | .divChecked a b =>
    match inferTy γ a, inferTy γ b with
    | some .num, some .num => some .num
    | _, _ => none
  | .eq a b =>
    match inferTy γ a, inferTy γ b with
    | some ta, some tb => if ta == tb then some .bool else none
    | _, _ => none
  | .ite c t e =>
    match inferTy γ c, inferTy γ t, inferTy γ e with
    | some .bool, some tt, some te => if tt == te then some tt else none
    | _, _, _ => none

def CheckStmt (γ : TyEnv) : Stmt α → Option TyEnv
  | .skip => some γ
  | .letDecl x init =>
    match inferTy γ init with
    | some ty => some (γ.insert x ty)
    | none => none
  | .assign x rhs =>
    match γ x, inferTy γ rhs with
    | some ty, some rty => if ty == rty then some γ else none
    | _, _ => none
  | .seq s1 s2 =>
    match CheckStmt γ s1 with
    | some γ1 => CheckStmt γ1 s2
    | none => none
  | .ifStmt c ts es =>
    match inferTy γ c, CheckStmt γ ts, CheckStmt γ es with
    | some .bool, some γt, some γe => some (tyInter γt γe)
    | _, _, _ => none
  | .ret e =>
    match inferTy γ e with
    | some _ => some γ
    | none => none

/-- Exact model of `verify_mir_local_decls` (`z3_smt.rs`) with block-scoped `ifStmt`
    and alpha-unique `letDecl` (`!decls x`). -/
def exprVarsDeclared (decls : VarSet) : Expr α → Bool
  | .numLit _ | .boolLit _ => true
  | .var x => decls x
  | .add a b | .sub a b | .mul a b | .divChecked a b | .eq a b =>
    exprVarsDeclared decls a && exprVarsDeclared decls b
  | .ite c t e =>
    exprVarsDeclared decls c && exprVarsDeclared decls t && exprVarsDeclared decls e

def ScopedStmt (decls : VarSet) : Stmt α → Option VarSet
  | .skip => some decls
  | .letDecl x init =>
    if !decls x && exprVarsDeclared decls init then some (setInsert x decls) else none
  | .assign x rhs =>
    if decls x && exprVarsDeclared decls rhs then some decls else none
  | .seq s1 s2 =>
    match ScopedStmt decls s1 with
    | some d1 => ScopedStmt d1 s2
    | none => none
  | .ifStmt c ts es =>
    if exprVarsDeclared decls c then
      match ScopedStmt decls ts, ScopedStmt decls es with
      | some _, some _ => some decls
      | _, _ => none
    else none
  | .ret e =>
    if exprVarsDeclared decls e then some decls else none

def ValHasTy : Val α → StaticTy → Prop
  | .num _, .num => True
  | .bool _, .bool => True
  | _, _ => False

def TypedEnv (γ : TyEnv) (env : Env α) : Prop :=
  ∀ x ty, γ x = some ty → ∃ v, env x = some v ∧ ValHasTy v ty

def TySub (γ1 γ2 : TyEnv) : Prop :=
  ∀ x ty, γ1 x = some ty → γ2 x = some ty

def LiveAgree (live : VarSet) (env1 env2 : Env α) : Prop :=
  ∀ y, live y = true → env1 y = env2 y

def DeclAgree (ass : VarSet) (env1 env2 : Env α) : Prop :=
  ∀ y, ass y = true → (env1 y).isSome = (env2 y).isSome

/-- Relational post-condition of `dceStmt`:
    either both trap, or both return early with identical value `some rv`,
    or both fall through normally preserving `LiveAgree` and `DeclAgree`. -/
def ExecSim (live : VarSet) (ass : VarSet)
    (out1 out2 : Outcome (Env α × Option (Val α))) : Prop :=
  match out1, out2 with
  | .trap, .trap => True
  | .ok (_, some rv1), .ok (_, some rv2) => rv1 = rv2
  | .ok (e1, none), .ok (e2, none) => LiveAgree live e1 e2 ∧ DeclAgree ass e1 e2
  | _, _ => False

/-! ### Part 2A: Pruning, Skip-Simplification, and Typing Preservation Lemmas -/

theorem definitelyReturns_no_fallthrough (ops : NumOps α) (s : Stmt α) (env env' : Env α)
    (hRet : definitelyReturns s = true) :
    exec ops env s ≠ .ok (env', none) := by
  induction s generalizing env env' with
  | skip | letDecl _ _ | assign _ _ => contradiction
  | ret e =>
    simp only [exec]
    cases eval ops env e <;> simp
  | seq s1 s2 ih1 ih2 =>
    simp only [definitelyReturns, Bool.or_eq_true] at hRet
    simp only [exec]
    cases h1 : exec ops env s1 with
    | trap => simp
    | ok pair =>
      rcases pair with ⟨midEnv, r1⟩
      cases r1 with
      | some _ => simp
      | none =>
        rcases hRet with hr1 | hr2
        · exact False.elim (ih1 env midEnv hr1 h1)
        · exact ih2 midEnv env' hr2
  | ifStmt c ts es iht ihe =>
    simp only [definitelyReturns, Bool.and_eq_true] at hRet
    simp only [exec]
    cases eval ops env c with
    | trap => simp
    | ok vc =>
      cases vc with
      | num _ => simp
      | bool b =>
        cases b
        · exact ihe env env' hRet.2
        · exact iht env env' hRet.1

theorem exec_pruneAfterRet_eq (ops : NumOps α) (env : Env α) (s : Stmt α) :
    exec ops env (pruneAfterRet s) = exec ops env s := by
  induction s generalizing env with
  | skip | letDecl _ _ | assign _ _ | ret _ => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [pruneAfterRet]
    by_cases hRet : definitelyReturns (pruneAfterRet s1) = true
    · simp only [hRet, ↓reduceIte, exec, ← ih1 env]
      cases hExec : exec ops env (pruneAfterRet s1) with
      | trap => rfl
      | ok pair =>
        rcases pair with ⟨env1, r1⟩
        cases r1 with
        | some _ => rfl
        | none => exact False.elim (definitelyReturns_no_fallthrough ops _ env env1 hRet hExec)
    · simp only [hRet, Bool.false_eq_true, ↓reduceIte, exec, ih1 env]
      cases exec ops env s1 with
      | trap => rfl
      | ok pair =>
        rcases pair with ⟨env1, r1⟩
        cases r1 with
        | some _ => rfl
        | none => exact ih2 env1
  | ifStmt c ts es iht ihe =>
    simp only [pruneAfterRet, exec]
    cases eval ops env c with
    | trap => rfl
    | ok vc =>
      cases vc with
      | num _ => rfl
      | bool b => cases b <;> simp only [iht, ihe]

theorem exec_seq_skip_right (ops : NumOps α) (env : Env α) (a : Stmt α) :
    exec ops env (.seq a .skip) = exec ops env a := by
  conv => lhs; unfold exec
  cases exec ops env a with
  | trap => rfl
  | ok p => rcases p with ⟨_, r⟩; cases r <;> rfl

theorem exec_simplifySkips_step (ops : NumOps α) (env : Env α) (a b : Stmt α) :
    exec ops env (match a, b with
      | .skip, y => y
      | x, .skip => x
      | x, y => .seq x y) = exec ops env (.seq a b) := by
  cases a <;> cases b <;> first | rfl | exact (exec_seq_skip_right ops env _).symm

theorem exec_simplifySkips_eq (ops : NumOps α) (env : Env α) (s : Stmt α) :
    exec ops env (simplifySkips s) = exec ops env s := by
  induction s generalizing env with
  | skip | letDecl _ _ | assign _ _ | ret _ => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [simplifySkips]
    rw [exec_simplifySkips_step]
    simp only [exec, ih1 env]
    cases exec ops env s1 with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 with
      | some _ => rfl
      | none => exact ih2 env1
  | ifStmt c ts es iht ihe =>
    simp only [simplifySkips, exec]
    cases eval ops env c with
    | trap => rfl
    | ok vc =>
      cases vc with
      | num _ => rfl
      | bool b => cases b <;> simp only [iht, ihe]

theorem inferTy_mono {γ1 γ2 : TyEnv} (hSub : TySub γ1 γ2) (e : Expr α) (ty : StaticTy)
    (hTy : inferTy γ1 e = some ty) :
    inferTy γ2 e = some ty := by
  induction e generalizing ty with
  | numLit _ | boolLit _ => exact hTy
  | var x => exact hSub x ty hTy
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | divChecked a b iha ihb =>
    simp only [inferTy] at hTy ⊢
    cases ha : inferTy γ1 a <;> cases hb : inferTy γ1 b <;> simp [ha, hb] at hTy
    rename_i ta tb
    cases ta <;> cases tb <;> simp at hTy
    subst hTy
    rw [iha .num ha, ihb .num hb]
  | eq a b iha ihb =>
    simp only [inferTy] at hTy ⊢
    cases ha : inferTy γ1 a with
    | none => simp [ha] at hTy
    | some ta =>
      cases hb : inferTy γ1 b with
      | none => simp [ha, hb] at hTy
      | some tb =>
        rw [iha ta ha, ihb tb hb]
        simpa [ha, hb] using hTy
  | ite c t e ihc iht ihe =>
    simp only [inferTy] at hTy ⊢
    cases hc : inferTy γ1 c with
    | none => simp [hc] at hTy
    | some tc =>
      cases tc with
      | num => simp [hc] at hTy
      | bool =>
        cases ht : inferTy γ1 t with
        | none => simp [hc, ht] at hTy
        | some tt =>
          cases he : inferTy γ1 e with
          | none => simp [hc, ht, he] at hTy
          | some te =>
            rw [ihc .bool hc, iht tt ht, ihe te he]
            simpa [hc, ht, he] using hTy

theorem fold_add_ty (ops : NumOps α) (γ : TyEnv) (f1 f2 : Expr α)
    (h1 : inferTy γ f1 = some .num) (h2 : inferTy γ f2 = some .num) :
    inferTy γ (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.add n1 n2)
      | a, b => .add a b) = some .num := by
  cases f1 <;> cases f2 <;> first | rfl | (conv => lhs; unfold inferTy); rw [h1, h2]

theorem fold_sub_ty (ops : NumOps α) (γ : TyEnv) (f1 f2 : Expr α)
    (h1 : inferTy γ f1 = some .num) (h2 : inferTy γ f2 = some .num) :
    inferTy γ (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.sub n1 n2)
      | a, b => .sub a b) = some .num := by
  cases f1 <;> cases f2 <;> first | rfl | (conv => lhs; unfold inferTy); rw [h1, h2]

theorem fold_mul_ty (ops : NumOps α) (γ : TyEnv) (f1 f2 : Expr α)
    (h1 : inferTy γ f1 = some .num) (h2 : inferTy γ f2 = some .num) :
    inferTy γ (match f1, f2 with
      | .numLit n1, .numLit n2 => .numLit (ops.mul n1 n2)
      | a, b => .mul a b) = some .num := by
  cases f1 <;> cases f2 <;> first | rfl | (conv => lhs; unfold inferTy); rw [h1, h2]

theorem fold_div_ty (ops : NumOps α) (γ : TyEnv) (f1 f2 : Expr α)
    (h1 : inferTy γ f1 = some .num) (h2 : inferTy γ f2 = some .num) :
    inferTy γ (match f1, f2 with
      | .numLit n1, .numLit n2 =>
        match ops.divChecked n1 n2 with
        | some q => .numLit q
        | none => .divChecked (.numLit n1) (.numLit n2)
      | a, b => .divChecked a b) = some .num := by
  cases f1 with
  | numLit n1 =>
    cases f2 with
    | numLit n2 => dsimp only; cases ops.divChecked n1 n2 <;> rfl
    | _ => (conv => lhs; unfold inferTy); rw [h1, h2]
  | _ => cases f2 <;> ((conv => lhs; unfold inferTy); rw [h1, h2])

theorem fold_eq_ty (ops : NumOps α) (γ : TyEnv) (f1 f2 : Expr α) (ta : StaticTy)
    (h1 : inferTy γ f1 = some ta) (h2 : inferTy γ f2 = some ta) :
    inferTy γ (match f1, f2 with
      | .numLit n1, .numLit n2 => .boolLit (ops.numEq n1 n2)
      | .boolLit b1, .boolLit b2 => .boolLit (b1 == b2)
      | a, b => .eq a b) = some .bool := by
  cases f1 <;> cases f2 <;> first | rfl | ((conv => lhs; unfold inferTy); rw [h1, h2]; simp)

theorem fold_ite_ty (γ : TyEnv) (fc ft fe : Expr α) (tt : StaticTy)
    (hc : inferTy γ fc = some .bool) (ht : inferTy γ ft = some tt) (he : inferTy γ fe = some tt) :
    inferTy γ (match fc with
      | .boolLit true => ft
      | .boolLit false => fe
      | c => .ite c ft fe) = some tt := by
  cases fc with
  | boolLit b => cases b <;> assumption
  | _ => (conv => lhs; unfold inferTy); rw [hc, ht, he]; simp

theorem constFoldExpr_preserves_inferTy (ops : NumOps α) (γ : TyEnv) (e : Expr α) (ty : StaticTy)
    (hTy : inferTy γ e = some ty) :
    inferTy γ (constFoldExpr ops e) = some ty := by
  induction e generalizing ty with
  | numLit _ | boolLit _ | var _ => exact hTy
  | add a b iha ihb =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    exact fold_add_ty ops γ _ _ (iha .num ha) (ihb .num hb)
  | sub a b iha ihb =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    exact fold_sub_ty ops γ _ _ (iha .num ha) (ihb .num hb)
  | mul a b iha ihb =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    exact fold_mul_ty ops γ _ _ (iha .num ha) (ihb .num hb)
  | divChecked a b iha ihb =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    exact fold_div_ty ops γ _ _ (iha .num ha) (ihb .num hb)
  | eq a b iha ihb =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; rcases hTy with ⟨hEq, hBool⟩; subst hEq; subst hBool
    exact fold_eq_ty ops γ _ _ ta (iha ta ha) (ihb ta hb)
  | ite c t e ihc iht ihe =>
    simp only [inferTy] at hTy
    cases hc : inferTy γ c with
    | none => simp [hc] at hTy
    | some tc =>
      cases tc with
      | num => simp [hc] at hTy
      | bool =>
        cases ht : inferTy γ t <;> cases he : inferTy γ e <;> simp [hc, ht, he] at hTy
        rename_i tt te; rcases hTy with ⟨hEq, hOut⟩; subst hEq; subst hOut
        exact fold_ite_ty γ _ _ _ tt (ihc .bool hc) (iht tt ht) (ihe tt he)

theorem tySub_insert {γ1 γ2 : TyEnv} (hSub : TySub γ1 γ2) (x : VarId) (t : StaticTy) :
    TySub (γ1.insert x t) (γ2.insert x t) := by
  intro y ty hy
  simp only [TyEnv.insert] at hy ⊢
  by_cases hEq : y == x
  · simp [hEq] at hy ⊢; exact hy
  · simp [hEq] at hy ⊢; exact hSub y ty hy

theorem tySub_inter {γ1t γ2t γ1e γ2e : TyEnv}
    (ht : TySub γ1t γ2t) (he : TySub γ1e γ2e) :
    TySub (tyInter γ1t γ1e) (tyInter γ2t γ2e) := by
  intro x ty hx
  simp only [tyInter] at hx ⊢
  cases h1t : γ1t x <;> simp [h1t] at hx
  rename_i t1
  cases h1e : γ1e x <;> simp [h1e] at hx
  rename_i t2
  by_cases hEq : t1 = t2
  · subst hEq; simp at hx; subst hx
    rw [ht x t1 h1t, he x t1 h1e]; simp
  · simp [hEq] at hx

theorem tySub_inter_left (γt γe : TyEnv) : TySub (tyInter γt γe) γt := by
  intro x ty hx
  simp only [tyInter] at hx
  cases ht : γt x <;> simp [ht] at hx
  rename_i t1
  cases he : γe x <;> simp [he] at hx
  rename_i t2
  by_cases hEq : t1 = t2
  · subst hEq; simp at hx; subst hx; rfl
  · simp [hEq] at hx

theorem tySub_inter_right (γt γe : TyEnv) : TySub (tyInter γt γe) γe := by
  intro x ty hx
  simp only [tyInter] at hx
  cases ht : γt x <;> simp [ht] at hx
  rename_i t1
  cases he : γe x <;> simp [he] at hx
  rename_i t2
  by_cases hEq : t1 = t2
  · subst hEq; simp at hx; subst hx; rfl
  · simp [hEq] at hx

theorem tySub_trans {γ1 γ2 γ3 : TyEnv} (h12 : TySub γ1 γ2) (h23 : TySub γ2 γ3) :
    TySub γ1 γ3 := fun x ty hx => h23 x ty (h12 x ty hx)

theorem checkStmt_mono {γ1 γ2 : TyEnv} (s : Stmt α) (γ1' : TyEnv)
    (hSub : TySub γ1 γ2) (hChk : CheckStmt γ1 s = some γ1') :
    ∃ γ2', CheckStmt γ2 s = some γ2' ∧ TySub γ1' γ2' := by
  induction s generalizing γ1 γ2 γ1' with
  | skip =>
    simp only [CheckStmt, Option.some.injEq] at hChk; subst hChk
    exact ⟨γ2, rfl, hSub⟩
  | letDecl x init =>
    simp only [CheckStmt] at hChk ⊢
    cases hTy : inferTy γ1 init <;> simp [hTy] at hChk
    rename_i ty; subst hChk
    rw [inferTy_mono hSub init ty hTy]
    exact ⟨γ2.insert x ty, rfl, tySub_insert hSub x ty⟩
  | assign x rhs =>
    simp only [CheckStmt] at hChk ⊢
    cases hx : γ1 x <;> simp [hx] at hChk
    rename_i ty
    cases hr : inferTy γ1 rhs <;> simp [hr] at hChk
    rename_i rty
    by_cases hEq : ty = rty
    · subst hEq; simp at hChk; subst hChk
      rw [hSub x ty hx, inferTy_mono hSub rhs ty hr]; simp
      exact hSub
    · simp [hEq] at hChk
  | seq s1 s2 ih1 ih2 =>
    simp only [CheckStmt] at hChk ⊢
    cases h1 : CheckStmt γ1 s1 <;> simp [h1] at hChk
    rename_i γMid1
    obtain ⟨γMid2, hMid2, hSubMid⟩ := ih1 γMid1 hSub h1
    rw [hMid2]
    exact ih2 γ1' hSubMid hChk
  | ifStmt c ts es iht ihe =>
    simp only [CheckStmt] at hChk ⊢
    cases hc : inferTy γ1 c with
    | none => simp [hc] at hChk
    | some tc =>
      cases tc with
      | num => simp [hc] at hChk
      | bool =>
        cases ht : CheckStmt γ1 ts <;> cases he : CheckStmt γ1 es <;> simp [hc, ht, he] at hChk
        rename_i γ1t γ1e
        subst hChk
        obtain ⟨γ2t, h2t, hSubT⟩ := iht γ1t hSub ht
        obtain ⟨γ2e, h2e, hSubE⟩ := ihe γ1e hSub he
        rw [inferTy_mono hSub c .bool hc, h2t, h2e]
        exact ⟨tyInter γ2t γ2e, rfl, tySub_inter hSubT hSubE⟩
  | ret e =>
    simp only [CheckStmt] at hChk ⊢
    cases he : inferTy γ1 e <;> simp [he] at hChk
    rename_i ty; subst hChk
    rw [inferTy_mono hSub e ty he]
    exact ⟨γ2, rfl, hSub⟩

theorem constFoldStmt_preserves_checkStmt (ops : NumOps α) {γ1 γ2 : TyEnv} (s : Stmt α) (γ1' : TyEnv)
    (hSub : TySub γ1 γ2) (hChk : CheckStmt γ1 s = some γ1') :
    ∃ γ2', CheckStmt γ2 (constFoldStmt ops s) = some γ2' ∧ TySub γ1' γ2' := by
  induction s generalizing γ1 γ2 γ1' with
  | skip =>
    simp only [CheckStmt, Option.some.injEq] at hChk; subst hChk
    exact ⟨γ2, rfl, hSub⟩
  | letDecl x init =>
    simp only [CheckStmt] at hChk
    cases hTy : inferTy γ1 init <;> simp [hTy] at hChk
    rename_i ty; subst hChk
    have hTy2 := constFoldExpr_preserves_inferTy ops γ2 init ty (inferTy_mono hSub init ty hTy)
    exact ⟨γ2.insert x ty, by simp [constFoldStmt, CheckStmt, hTy2], tySub_insert hSub x ty⟩
  | assign x rhs =>
    simp only [CheckStmt] at hChk
    cases hx : γ1 x <;> simp [hx] at hChk
    rename_i ty
    cases hr : inferTy γ1 rhs <;> simp [hr] at hChk
    rename_i rty
    by_cases hEq : ty = rty
    · subst hEq; simp at hChk; subst hChk
      have hr2 := constFoldExpr_preserves_inferTy ops γ2 rhs ty (inferTy_mono hSub rhs ty hr)
      exact ⟨γ2, by simp [constFoldStmt, CheckStmt, hSub x ty hx, hr2], hSub⟩
    · simp [hEq] at hChk
  | seq s1 s2 ih1 ih2 =>
    simp only [CheckStmt] at hChk
    cases h1 : CheckStmt γ1 s1 <;> simp [h1] at hChk
    rename_i γMid1
    obtain ⟨γMid2, hMid2, hSubMid⟩ := ih1 γMid1 hSub h1
    obtain ⟨γ2', h2, hSub2⟩ := ih2 γ1' hSubMid hChk
    exact ⟨γ2', by simp [constFoldStmt, CheckStmt, hMid2, h2], hSub2⟩
  | ifStmt c ts es iht ihe =>
    simp only [CheckStmt] at hChk
    cases hc : inferTy γ1 c with
    | none => simp [hc] at hChk
    | some tc =>
      cases tc with
      | num => simp [hc] at hChk
      | bool =>
        cases ht : CheckStmt γ1 ts <;> cases he : CheckStmt γ1 es <;> simp [hc, ht, he] at hChk
        rename_i γ1t γ1e
        subst hChk
        obtain ⟨γ2t, h2t, hSubT⟩ := iht γ1t hSub ht
        obtain ⟨γ2e, h2e, hSubE⟩ := ihe γ1e hSub he
        have hfc := constFoldExpr_preserves_inferTy ops γ2 c .bool (inferTy_mono hSub c .bool hc)
        simp only [constFoldStmt]
        cases hFoldC : constFoldExpr ops c with
        | boolLit b =>
          cases b
          · exact ⟨γ2e, h2e, tySub_trans (tySub_inter_right γ1t γ1e) hSubE⟩
          · exact ⟨γ2t, h2t, tySub_trans (tySub_inter_left γ1t γ1e) hSubT⟩
        | _ =>
          simp only [hFoldC] at hfc
          exact ⟨tyInter γ2t γ2e, by simp [CheckStmt, hfc, h2t, h2e], tySub_inter hSubT hSubE⟩
  | ret e =>
    simp only [CheckStmt] at hChk
    cases he : inferTy γ1 e <;> simp [he] at hChk
    rename_i ty; subst hChk
    have he2 := constFoldExpr_preserves_inferTy ops γ2 e ty (inferTy_mono hSub e ty he)
    exact ⟨γ2, by simp [constFoldStmt, CheckStmt, he2], hSub⟩

/-! ### Part 2B: Operational Soundness of `dceStmt`, `dceOpt`, and `optimizePhase0` -/

theorem eval_agree_used (ops : NumOps α) (e : Expr α) (env1 env2 : Env α)
    (hAg : LiveAgree (usedInExpr e) env1 env2) :
    eval ops env1 e = eval ops env2 e := by
  induction e with
  | numLit _ | boolLit _ => rfl
  | var x =>
    simp only [eval]
    rw [hAg x (by simp [usedInExpr])]
  | add a b iha ihb =>
    have ha : LiveAgree (usedInExpr a) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have hb : LiveAgree (usedInExpr b) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, iha ha, ihb hb]
  | sub a b iha ihb =>
    have ha : LiveAgree (usedInExpr a) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have hb : LiveAgree (usedInExpr b) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, iha ha, ihb hb]
  | mul a b iha ihb =>
    have ha : LiveAgree (usedInExpr a) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have hb : LiveAgree (usedInExpr b) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, iha ha, ihb hb]
  | divChecked a b iha ihb =>
    have ha : LiveAgree (usedInExpr a) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have hb : LiveAgree (usedInExpr b) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, iha ha, ihb hb]
  | eq a b iha ihb =>
    have ha : LiveAgree (usedInExpr a) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have hb : LiveAgree (usedInExpr b) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, iha ha, ihb hb]
  | ite c t e ihc iht ihe =>
    have hc : LiveAgree (usedInExpr c) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have ht : LiveAgree (usedInExpr t) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    have he : LiveAgree (usedInExpr e) env1 env2 := fun y hy => hAg y (by simp [usedInExpr, setUnion, hy])
    simp only [eval, ihc hc, iht ht, ihe he]

theorem pure_inferTy_eval_ok (ops : NumOps α) (γ : TyEnv) (env : Env α) (e : Expr α) (ty : StaticTy)
    (hTy : inferTy γ e = some ty) (hPure : isPureExpr e = true) (hEnv : TypedEnv γ env) :
    ∃ v, eval ops env e = .ok v ∧ ValHasTy v ty := by
  induction e generalizing ty with
  | numLit n =>
    simp only [inferTy, Option.some.injEq] at hTy; subst hTy
    exact ⟨.num n, rfl, trivial⟩
  | boolLit b =>
    simp only [inferTy, Option.some.injEq] at hTy; subst hTy
    exact ⟨.bool b, rfl, trivial⟩
  | var x =>
    simp only [inferTy] at hTy
    obtain ⟨v, hv, hvt⟩ := hEnv x ty hTy
    exact ⟨v, by simp [eval, hv], hvt⟩
  | divChecked _ _ => simp [isPureExpr] at hPure
  | add a b iha ihb =>
    simp only [isPureExpr, Bool.and_eq_true] at hPure
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb
    cases ta <;> cases tb <;> simp at hTy
    subst hTy
    obtain ⟨va, hva, hvta⟩ := iha .num ha hPure.1
    obtain ⟨vb, hvb, hvtb⟩ := ihb .num hb hPure.2
    cases va <;> try contradiction
    cases vb <;> try contradiction
    rename_i na nb
    exact ⟨.num (ops.add na nb), by simp [eval, hva, hvb], trivial⟩
  | sub a b iha ihb =>
    simp only [isPureExpr, Bool.and_eq_true] at hPure
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb
    cases ta <;> cases tb <;> simp at hTy
    subst hTy
    obtain ⟨va, hva, hvta⟩ := iha .num ha hPure.1
    obtain ⟨vb, hvb, hvtb⟩ := ihb .num hb hPure.2
    cases va <;> try contradiction
    cases vb <;> try contradiction
    rename_i na nb
    exact ⟨.num (ops.sub na nb), by simp [eval, hva, hvb], trivial⟩
  | mul a b iha ihb =>
    simp only [isPureExpr, Bool.and_eq_true] at hPure
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb
    cases ta <;> cases tb <;> simp at hTy
    subst hTy
    obtain ⟨va, hva, hvta⟩ := iha .num ha hPure.1
    obtain ⟨vb, hvb, hvtb⟩ := ihb .num hb hPure.2
    cases va <;> try contradiction
    cases vb <;> try contradiction
    rename_i na nb
    exact ⟨.num (ops.mul na nb), by simp [eval, hva, hvb], trivial⟩
  | eq a b iha ihb =>
    simp only [isPureExpr, Bool.and_eq_true] at hPure
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb
    rcases hTy with ⟨hEqT, hOut⟩
    subst hEqT; subst hOut
    obtain ⟨va, hva, hvta⟩ := iha ta ha hPure.1
    obtain ⟨vb, hvb, hvtb⟩ := ihb ta hb hPure.2
    cases ta
    · cases va <;> try contradiction
      cases vb <;> try contradiction
      rename_i na nb
      exact ⟨.bool (ops.numEq na nb), by simp [eval, hva, hvb], trivial⟩
    · cases va <;> try contradiction
      cases vb <;> try contradiction
      rename_i ba bb
      exact ⟨.bool (ba == bb), by simp [eval, hva, hvb], trivial⟩
  | ite c t e ihc iht ihe =>
    simp only [isPureExpr, Bool.and_eq_true] at hPure
    simp only [inferTy] at hTy
    cases hc : inferTy γ c with
    | none => simp [hc] at hTy
    | some tc =>
      cases tc with
      | num => simp [hc] at hTy
      | bool =>
        cases ht : inferTy γ t <;> cases he : inferTy γ e <;> simp [hc, ht, he] at hTy
        rename_i tt te
        rcases hTy with ⟨hEqT, hOut⟩
        subst hEqT; subst hOut
        obtain ⟨vc, hvc, hvtc⟩ := ihc .bool hc hPure.1.1
        cases vc <;> try contradiction
        rename_i bc
        cases bc
        · obtain ⟨ve, hve, hvte⟩ := ihe tt he hPure.2
          exact ⟨ve, by simp [eval, hvc, hve], hvte⟩
        · obtain ⟨vt, hvt, hvtt⟩ := iht tt ht hPure.1.2
          exact ⟨vt, by simp [eval, hvc, hvt], hvtt⟩

theorem eval_ok_preserves_valTy (ops : NumOps α) (γ : TyEnv) (env : Env α) (e : Expr α)
    (ty : StaticTy) (v : Val α)
    (hTy : inferTy γ e = some ty) (hEnv : TypedEnv γ env) (hEval : eval ops env e = .ok v) :
    ValHasTy v ty := by
  induction e generalizing ty v with
  | numLit n =>
    simp only [inferTy, Option.some.injEq] at hTy; subst hTy
    simp only [eval, Outcome.ok.injEq] at hEval; subst hEval; trivial
  | boolLit b =>
    simp only [inferTy, Option.some.injEq] at hTy; subst hTy
    simp only [eval, Outcome.ok.injEq] at hEval; subst hEval; trivial
  | var x =>
    simp only [inferTy] at hTy
    obtain ⟨v0, hv0, hvt0⟩ := hEnv x ty hTy
    simp only [eval, hv0, Outcome.ok.injEq] at hEval; subst hEval; exact hvt0
  | add a b _ _ | sub a b _ _ | mul a b _ _ =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    simp only [eval] at hEval
    cases haE : eval ops env a with
    | trap => simp [haE] at hEval
    | ok va =>
      cases hbE : eval ops env b with
      | trap => simp [haE, hbE] at hEval
      | ok vb =>
        cases va <;> cases vb <;> simp [haE, hbE] at hEval
        subst hEval; trivial
  | divChecked a b _ _ =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; cases ta <;> cases tb <;> simp at hTy; subst hTy
    simp only [eval] at hEval
    cases haE : eval ops env a with
    | trap => simp [haE] at hEval
    | ok va =>
      cases hbE : eval ops env b with
      | trap => simp [haE, hbE] at hEval
      | ok vb =>
        cases va with
        | bool _ => simp [haE, hbE] at hEval
        | num na =>
          cases vb with
          | bool _ => simp [haE, hbE] at hEval
          | num nb =>
            cases hd : ops.divChecked na nb <;> simp [haE, hbE, hd] at hEval
            subst hEval; trivial
  | eq a b _ _ =>
    simp only [inferTy] at hTy
    cases ha : inferTy γ a <;> cases hb : inferTy γ b <;> simp [ha, hb] at hTy
    rename_i ta tb; rcases hTy with ⟨hEq, hOut⟩; subst hEq; subst hOut
    simp only [eval] at hEval
    cases haE : eval ops env a with
    | trap => simp [haE] at hEval
    | ok va =>
      cases hbE : eval ops env b with
      | trap => simp [haE, hbE] at hEval
      | ok vb =>
        cases va <;> cases vb <;> simp [haE, hbE] at hEval <;> (subst hEval; trivial)
  | ite c t e _ iht ihe =>
    simp only [inferTy] at hTy
    cases hc : inferTy γ c with
    | none => simp [hc] at hTy
    | some tc =>
      cases tc with
      | num => simp [hc] at hTy
      | bool =>
        cases ht : inferTy γ t <;> cases he : inferTy γ e <;> simp [hc, ht, he] at hTy
        rename_i tt te; rcases hTy with ⟨hEq, hOut⟩; subst hEq; subst hOut
        simp only [eval] at hEval
        cases hcE : eval ops env c with
        | trap => simp [hcE] at hEval
        | ok vc =>
          cases vc with
          | num _ => simp [hcE] at hEval
          | bool bc =>
            cases bc
            · simp only [hcE, Outcome.bind] at hEval; exact ihe tt v he hEval
            · simp only [hcE, Outcome.bind] at hEval; exact iht tt v ht hEval

theorem typedEnv_set_insert {γ : TyEnv} {env : Env α} {x : VarId} {ty : StaticTy} {v : Val α}
    (hEnv : TypedEnv γ env) (hVal : ValHasTy v ty) :
    TypedEnv (γ.insert x ty) (env.set x v) := by
  intro y t hy
  simp only [TyEnv.insert, Env.set] at hy ⊢
  by_cases hEq : y == x
  · simp [hEq] at hy ⊢; subst hy; exact hVal
  · simp [hEq] at hy ⊢; exact hEnv y t hy

theorem typedEnv_set_same {γ : TyEnv} {env : Env α} {x : VarId} {ty : StaticTy} {v : Val α}
    (hEnv : TypedEnv γ env) (hx : γ x = some ty) (hVal : ValHasTy v ty) :
    TypedEnv γ (env.set x v) := by
  intro y t hy
  simp only [Env.set]
  by_cases hEq : y = x
  · subst hEq; simp
    rw [hx] at hy; injection hy with hEqT; subst hEqT; exact hVal
  · simp [hEq]; exact hEnv y t hy

theorem typedEnv_mono {γ1 γ2 : TyEnv} {env : Env α}
    (hSub : TySub γ1 γ2) (hEnv : TypedEnv γ2 env) :
    TypedEnv γ1 env := fun x ty hx => hEnv x ty (hSub x ty hx)

theorem exec_preserves_typedEnv (ops : NumOps α) (γ γ' : TyEnv) (s : Stmt α) (env env' : Env α)
    (hChk : CheckStmt γ s = some γ') (hEnv : TypedEnv γ env)
    (hExec : exec ops env s = .ok (env', none)) :
    TypedEnv γ' env' := by
  induction s generalizing γ γ' env env' with
  | skip =>
    simp only [CheckStmt, Option.some.injEq] at hChk; subst hChk
    simp only [exec, Outcome.ok.injEq, Prod.mk.injEq] at hExec
    rcases hExec with ⟨hEq, _⟩; subst hEq; exact hEnv
  | letDecl x init =>
    simp only [CheckStmt] at hChk
    cases hTy : inferTy γ init <;> simp [hTy] at hChk
    rename_i ty; subst hChk
    simp only [exec] at hExec
    cases hEv : eval ops env init <;> simp [hEv] at hExec
    rename_i v; subst hExec
    exact typedEnv_set_insert hEnv (eval_ok_preserves_valTy ops γ env init ty v hTy hEnv hEv)
  | assign x rhs =>
    simp only [CheckStmt] at hChk
    cases hx : γ x <;> simp [hx] at hChk
    rename_i ty
    cases hr : inferTy γ rhs <;> simp [hr] at hChk
    rename_i rty
    by_cases hEq : ty = rty
    · subst hEq; simp at hChk; subst hChk
      simp only [exec] at hExec
      cases hEv : eval ops env rhs <;> simp [hEv] at hExec
      rename_i v
      cases hOld : env x <;> simp [hOld] at hExec
      subst hExec
      exact typedEnv_set_same hEnv hx (eval_ok_preserves_valTy ops γ env rhs ty v hr hEnv hEv)
    · simp [hEq] at hChk
  | seq s1 s2 ih1 ih2 =>
    simp only [CheckStmt] at hChk
    cases h1 : CheckStmt γ s1 <;> simp [h1] at hChk
    rename_i γMid
    simp only [exec] at hExec
    cases hx1 : exec ops env s1 <;> simp [hx1] at hExec
    rename_i p1; rcases p1 with ⟨envMid, r1⟩
    cases r1 <;> simp at hExec
    exact ih2 γMid γ' envMid env' hChk (ih1 γ γMid env envMid h1 hEnv hx1) hExec
  | ifStmt c ts es iht ihe =>
    simp only [CheckStmt] at hChk
    cases hc : inferTy γ c with
    | none => simp [hc] at hChk
    | some tc =>
      cases tc with
      | num => simp [hc] at hChk
      | bool =>
        cases ht : CheckStmt γ ts <;> cases he : CheckStmt γ es <;> simp [hc, ht, he] at hChk
        rename_i γt γe
        subst hChk
        simp only [exec] at hExec
        cases hEv : eval ops env c with
        | trap => simp [hEv] at hExec
        | ok vc =>
          cases vc with
          | num _ => simp [hEv] at hExec
          | bool bc =>
            cases bc
            · simp only [hEv, Outcome.bind] at hExec
              exact typedEnv_mono (tySub_inter_right γt γe) (ihe γ γe env env' he hEnv hExec)
            · simp only [hEv, Outcome.bind] at hExec
              exact typedEnv_mono (tySub_inter_left γt γe) (iht γ γt env env' ht hEnv hExec)
  | ret e =>
    simp only [exec] at hExec
    cases hEv : eval ops env e <;> simp [hEv] at hExec

/-- Fundamental Relational Simulation Theorem for `assigned_after`-aware `dceStmt`:
    Proves simultaneously that:
      - Dead pure `letDecl` and `assign` statements never erase traps and preserve live values;
      - Surviving `assign` statements NEVER fail due to an orphaned `letDecl` because
        `DeclAgree assBefore env1 env2` guarantees `(env1 x).isSome = (env2 x).isSome`;
      - Left- and right-nested `seq` trees thread `(liveMid, assMid)` backward soundly. -/
theorem dceStmt_sim (ops : NumOps α) (s : Stmt α) (γ γ' : TyEnv)
    (liveAfter assAfter : VarSet) (env1 env2 : Env α)
    (hChk : CheckStmt γ s = some γ')
    (hTyped : TypedEnv γ env2)
    (hLive : LiveAgree (dceStmt s liveAfter assAfter).2.1 env1 env2)
    (hDecl : DeclAgree (dceStmt s liveAfter assAfter).2.2 env1 env2) :
    ExecSim liveAfter assAfter (exec ops env1 (dceStmt s liveAfter assAfter).1) (exec ops env2 s) := by
  induction s generalizing γ γ' liveAfter assAfter env1 env2 with
  | skip =>
    simp only [dceStmt, exec, ExecSim] at hLive hDecl ⊢
    exact ⟨hLive, hDecl⟩
  | letDecl x init =>
    simp only [CheckStmt] at hChk
    cases hTy : inferTy γ init <;> simp [hTy] at hChk
    rename_i ty
    simp only [dceStmt] at hLive hDecl ⊢
    by_cases hDrop : (!liveAfter x && !assAfter x && isPureExpr init) = true
    · simp only [hDrop, ↓reduceIte] at hLive hDecl ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrop
      rcases hDrop with ⟨⟨hDeadL, hDeadA⟩, hPure⟩
      obtain ⟨v, hv, _⟩ := pure_inferTy_eval_ok ops γ env2 init ty hTy hPure hTyped
      simp only [exec, hv, Outcome.bind, ExecSim]
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [Env.set]
        have hne : y ≠ x := by intro hEq; subst hEq; rw [hDeadL] at hy; contradiction
        simp [hne]
        exact hLive y hy
      · intro y hy
        simp only [Env.set]
        have hne : y ≠ x := by intro hEq; subst hEq; rw [hDeadA] at hy; contradiction
        simp [hne]
        exact hDecl y hy
    · simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hLive hDecl ⊢
      have hUsed : LiveAgree (usedInExpr init) env1 env2 := by
        intro y hy
        exact hLive y (by simp [liveAssign, setUnion, hy])
      have hEvalEq := eval_agree_used ops init env1 env2 hUsed
      simp only [exec, hEvalEq]
      cases eval ops env2 init with
      | trap => trivial
      | ok v =>
        simp only [Outcome.bind, ExecSim]
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [Env.set]
          by_cases hEq : y = x
          · simp [hEq]
          · simp [hEq]
            exact hLive y (by simp [liveAssign, setUnion, setKill, hEq, hy])
        · intro y hy
          simp only [Env.set]
          by_cases hEq : y = x
          · simp [hEq]
          · simp [hEq]
            exact hDecl y (by simp [setKill, hEq, hy])
  | assign x rhs =>
    simp only [CheckStmt] at hChk
    cases hx : γ x <;> simp [hx] at hChk
    rename_i ty
    cases hr : inferTy γ rhs <;> simp [hr] at hChk
    rename_i rty
    by_cases hEqT : ty = rty
    · subst hEqT
      obtain ⟨vOld, hvOld, _⟩ := hTyped x ty hx
      simp only [dceStmt] at hLive hDecl ⊢
      by_cases hDrop : (!liveAfter x && isPureExpr rhs) = true
      · simp only [hDrop, ↓reduceIte] at hLive hDecl ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrop
        rcases hDrop with ⟨hDeadL, hPure⟩
        obtain ⟨v, hv, _⟩ := pure_inferTy_eval_ok ops γ env2 rhs ty hr hPure hTyped
        simp only [exec, hv, hvOld, Outcome.bind, ExecSim]
        refine ⟨?_, ?_⟩
        · intro y hy
          simp only [Env.set]
          have hne : y ≠ x := by intro hEq; subst hEq; rw [hDeadL] at hy; contradiction
          simp [hne]
          exact hLive y hy
        · intro y hy
          simp only [Env.set]
          by_cases hEq : y = x
          · subst hEq
            have hSome := hDecl y hy
            simp [hvOld] at hSome ⊢
            exact hSome
          · simp [hEq]
            exact hDecl y hy
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hLive hDecl ⊢
        have hUsed : LiveAgree (usedInExpr rhs) env1 env2 := by
          intro y hy
          exact hLive y (by simp [liveAssign, setUnion, hy])
        have hEvalEq := eval_agree_used ops rhs env1 env2 hUsed
        have hSome1 : (env1 x).isSome = true := by
          have hEqSome := hDecl x (by simp [setInsert])
          rw [hvOld] at hEqSome
          exact hEqSome
        cases hEnv1x : env1 x with
        | none => simp [hEnv1x] at hSome1
        | some _ =>
          simp only [exec, hEvalEq, hvOld, hEnv1x]
          cases eval ops env2 rhs with
          | trap => trivial
          | ok v =>
            simp only [Outcome.bind, ExecSim]
            refine ⟨?_, ?_⟩
            · intro y hy
              simp only [Env.set]
              by_cases hEq : y = x
              · simp [hEq]
              · simp [hEq]
                exact hLive y (by simp [liveAssign, setUnion, setKill, hEq, hy])
            · intro y hy
              simp only [Env.set]
              by_cases hEq : y = x
              · simp [hEq]
              · simp [hEq]
                exact hDecl y (by simp [setInsert, hEq, hy])
    · simp [hEqT] at hChk
  | seq s1 s2 ih1 ih2 =>
    simp only [CheckStmt] at hChk
    cases h1 : CheckStmt γ s1 <;> simp [h1] at hChk
    rename_i γMid
    simp only [dceStmt] at hLive hDecl ⊢
    have hSim1 := ih1 γ γMid (dceStmt s2 liveAfter assAfter).2.1
      (dceStmt s2 liveAfter assAfter).2.2 env1 env2 h1 hTyped hLive hDecl
    simp only [exec]
    cases hx1 : exec ops env1 (dceStmt s1 (dceStmt s2 liveAfter assAfter).2.1
        (dceStmt s2 liveAfter assAfter).2.2).1 with
    | trap =>
      cases hx2 : exec ops env2 s1 with
      | trap => trivial
      | ok _ => simp [hx1, hx2, ExecSim] at hSim1
    | ok p1 =>
      cases hx2 : exec ops env2 s1 with
      | trap => simp [hx1, hx2, ExecSim] at hSim1
      | ok p2 =>
        rcases p1 with ⟨e1Mid, r1⟩
        rcases p2 with ⟨e2Mid, r2⟩
        cases r1 with
        | none =>
          cases r2 with
          | none =>
            simp only [hx1, hx2, ExecSim] at hSim1
            have hTypedMid := exec_preserves_typedEnv ops γ γMid s1 env2 e2Mid h1 hTyped hx2
            simp only [Outcome.bind]
            exact ih2 γMid γ' liveAfter assAfter e1Mid e2Mid hChk hTypedMid hSim1.1 hSim1.2
          | some _ => simp [hx1, hx2, ExecSim] at hSim1
        | some rv1 =>
          cases r2 with
          | none => simp [hx1, hx2, ExecSim] at hSim1
          | some rv2 =>
            simp only [hx1, hx2, ExecSim] at hSim1
            subst hSim1; simp [ExecSim]
  | ifStmt c ts es iht ihe =>
    simp only [CheckStmt] at hChk
    cases hc : inferTy γ c with
    | none => simp [hc] at hChk
    | some tc =>
      cases tc with
      | num => simp [hc] at hChk
      | bool =>
        cases ht : CheckStmt γ ts <;> cases he : CheckStmt γ es <;> simp [hc, ht, he] at hChk
        rename_i γt γe
        simp only [dceStmt] at hLive hDecl ⊢
        have hcAg : LiveAgree (usedInExpr c) env1 env2 := by
          intro y hy; exact hLive y (by simp [setUnion, hy])
        have hcEq := eval_agree_used ops c env1 env2 hcAg
        simp only [exec, hcEq]
        cases eval ops env2 c with
        | trap => trivial
        | ok vc =>
          cases vc with
          | num _ => trivial
          | bool b =>
            cases b
            · simp only [Outcome.bind]
              apply ihe γ γe liveAfter assAfter env1 env2 he hTyped
              · intro y hy; exact hLive y (by simp [setUnion, hy])
              · intro y hy; exact hDecl y (by simp [setUnion, hy])
            · simp only [Outcome.bind]
              apply iht γ γt liveAfter assAfter env1 env2 ht hTyped
              · intro y hy; exact hLive y (by simp [setUnion, hy])
              · intro y hy; exact hDecl y (by simp [setUnion, hy])
  | ret e =>
    simp only [dceStmt] at hLive ⊢
    have heEq := eval_agree_used ops e env1 env2 hLive
    simp only [exec, heEq]
    cases eval ops env2 e <;> simp [ExecSim]

/-- Direct `opt/mod.rs` DCE pass (`dceStmt` + `simplifySkips`). -/
def dceOpt (s : Stmt α) : Stmt α :=
  simplifySkips (dceStmt s setEmpty setEmpty).1

/-- Combined verified Phase 0 pipeline matching `opt/mod.rs` (`constFoldStmt` + `dceOpt`). -/
def optimizeMirPhase0 (ops : NumOps α) (s : Stmt α) : Stmt α :=
  dceOpt (constFoldStmt ops s)

theorem execSim_empty_to_runStmtIn (ops : NumOps α) (env1 env2 : Env α) (s1 s2 : Stmt α)
    (hSim : ExecSim setEmpty setEmpty (exec ops env1 s1) (exec ops env2 s2)) :
    runStmtIn ops env1 s1 = runStmtIn ops env2 s2 := by
  simp only [runStmtIn]
  cases hx1 : exec ops env1 s1 with
  | trap =>
    cases hx2 : exec ops env2 s2 with
    | trap => rfl
    | ok _ => simp [hx1, hx2, ExecSim] at hSim
  | ok p1 =>
    cases hx2 : exec ops env2 s2 with
    | trap => simp [hx1, hx2, ExecSim] at hSim
    | ok p2 =>
      rcases p1 with ⟨_, r1⟩
      rcases p2 with ⟨_, r2⟩
      cases r1 with
      | none =>
        cases r2 with
        | none => rfl
        | some _ => simp [hx1, hx2, ExecSim] at hSim
      | some rv1 =>
        cases r2 with
        | none => simp [hx1, hx2, ExecSim] at hSim
        | some rv2 =>
          simp only [hx1, hx2, ExecSim] at hSim
          simp [hSim]

/-- Universal Operational Soundness of `assigned_after`-aware `dceOpt`:
    Preserves exact `Outcome (Option (Val α))` (both return values and traps, never
    orphaning `letDecl`s needed by surviving `assign`s) for ALL `ops`, environments, and ASTs. -/
theorem dceOpt_sound (ops : NumOps α) (γ γ' : TyEnv) (env : Env α) (s : Stmt α)
    (hChk : CheckStmt γ s = some γ') (hTyped : TypedEnv γ env) :
    runStmtIn ops env (dceOpt s) = runStmtIn ops env s := by
  unfold dceOpt
  have hSim := dceStmt_sim ops s γ γ' setEmpty setEmpty env env hChk hTyped
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← exec_simplifySkips_eq ops env (dceStmt s setEmpty setEmpty).1] at hSim
  exact execSim_empty_to_runStmtIn ops env env _ s hSim

/-- Universal End-to-End Soundness of `optimizeMirPhase0` (`constFoldStmt` + `dceOpt`)
    across ALL numeric domains `α` (`Int`, IEEE-754 `Float`, `BitVec 32`). -/
theorem optimizeMirPhase0_sound (ops : NumOps α) (γ γ' : TyEnv) (env : Env α) (s : Stmt α)
    (hChk : CheckStmt γ s = some γ') (hTyped : TypedEnv γ env) :
    runStmtIn ops env (optimizeMirPhase0 ops s) = runStmtIn ops env s := by
  unfold optimizeMirPhase0
  obtain ⟨γcf, hChkCf, _⟩ := constFoldStmt_preserves_checkStmt ops s γ'
    (fun _ _ h => h) hChk
  rw [dceOpt_sound ops γ γcf env (constFoldStmt ops s) hChkCf hTyped]
  simp only [runStmtIn, constFoldStmt_sound]

theorem optimizeMirPhase0_closed_sound (ops : NumOps α) (γ' : TyEnv) (s : Stmt α)
    (hChk : CheckStmt TyEnv.empty s = some γ') :
    runClosed ops (optimizeMirPhase0 ops s) = runClosed ops s :=
  optimizeMirPhase0_sound ops TyEnv.empty γ' Env.empty s hChk (fun _ _ h => by contradiction)

theorem optimizeMirPhase0_float_closed_sound (γ' : TyEnv) (s : Stmt Float)
    (hChk : CheckStmt TyEnv.empty s = some γ') :
    runClosed floatOps (optimizeMirPhase0 floatOps s) = runClosed floatOps s :=
  optimizeMirPhase0_closed_sound floatOps γ' s hChk

/-! ### Part 2C: Syntactic `ScopedStmt` (`verify_mir_local_decls`) Preservation -/

def ScopeAgree (live ass d1 d2 : VarSet) : Prop :=
  (∀ y, d1 y = true → d2 y = true) ∧
  (∀ y, (live y = true ∨ ass y = true) → d2 y = true → d1 y = true)

theorem exprVarsDeclared_of_used {d1 d2 : VarSet} (e : Expr α)
    (hDecl2 : exprVarsDeclared d2 e = true)
    (hSub : ∀ y, usedInExpr e y = true → d2 y = true → d1 y = true) :
    exprVarsDeclared d1 e = true := by
  induction e with
  | numLit _ | boolLit _ => rfl
  | var x =>
    simp only [exprVarsDeclared] at hDecl2 ⊢
    exact hSub x (by simp [usedInExpr]) hDecl2
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | divChecked a b iha ihb | eq a b iha ihb =>
    simp only [exprVarsDeclared, Bool.and_eq_true] at hDecl2 ⊢
    exact ⟨iha hDecl2.1 (fun y hy => hSub y (by simp [usedInExpr, setUnion, hy])),
           ihb hDecl2.2 (fun y hy => hSub y (by simp [usedInExpr, setUnion, hy]))⟩
  | ite c t e ihc iht ihe =>
    simp only [exprVarsDeclared, Bool.and_eq_true] at hDecl2 ⊢
    exact ⟨⟨ihc hDecl2.1.1 (fun y hy => hSub y (by simp [usedInExpr, setUnion, hy])),
            iht hDecl2.1.2 (fun y hy => hSub y (by simp [usedInExpr, setUnion, hy]))⟩,
           ihe hDecl2.2 (fun y hy => hSub y (by simp [usedInExpr, setUnion, hy]))⟩

/-- If `d2 y = true` on entry to an alpha-scoped statement `s` (`ScopedStmt d2 s = some d2'`)
    that does not unconditionally return (`definitelyReturns s = false`), then:
    (1) `assAfter y = true → assBefore y = true`, and
    (2) `liveAfter y = true → liveBefore y = true ∨ assBefore y = true`. -/
theorem declared_preserved_backward (s : Stmt α) (d2 d2' liveAfter assAfter : VarSet) (y : VarId)
    (hSc : ScopedStmt d2 s = some d2')
    (hNoRet : definitelyReturns s = false)
    (hInD2 : d2 y = true) :
    (assAfter y = true → (dceStmt s liveAfter assAfter).2.2 y = true) ∧
    (liveAfter y = true →
      (dceStmt s liveAfter assAfter).2.1 y = true ∨
      (dceStmt s liveAfter assAfter).2.2 y = true) ∧
    d2' y = true := by
  induction s generalizing d2 d2' liveAfter assAfter with
  | skip =>
    simp only [ScopedStmt, Option.some.injEq] at hSc; subst hSc
    exact ⟨fun h => h, fun h => Or.inl h, hInD2⟩
  | ret _ => simp [definitelyReturns] at hNoRet
  | letDecl x init =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (!d2 x && exprVarsDeclared d2 init) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      have hne : y ≠ x := by intro hEq; subst hEq; rw [hCond.1] at hInD2; contradiction
      simp only [dceStmt]
      by_cases hDrop : (!liveAfter x && !assAfter x && isPureExpr init) = true
      · simp only [hDrop, ↓reduceIte]
        exact ⟨fun h => h, fun h => Or.inl h, by simp [setInsert, hInD2]⟩
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, by simp [setInsert, hInD2]⟩
        · intro ha; simp [setKill, hne, ha]
        · intro hl; exact Or.inl (by simp [liveAssign, setUnion, setKill, hne, hl])
    · simp [hCond] at hSc
  | assign x rhs =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (d2 x && exprVarsDeclared d2 rhs) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [dceStmt]
      by_cases hDrop : (!liveAfter x && isPureExpr rhs) = true
      · simp only [hDrop, ↓reduceIte]
        exact ⟨fun h => h, fun h => Or.inl h, hInD2⟩
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun ha => by simp [setInsert, ha], ?_, hInD2⟩
        intro hl
        by_cases hEq : y = x
        · subst hEq; exact Or.inr (by simp [setInsert])
        · exact Or.inl (by simp [liveAssign, setUnion, setKill, hEq, hl])
    · simp [hCond] at hSc
  | seq s1 s2 ih1 ih2 =>
    simp only [definitelyReturns, Bool.or_eq_false_iff] at hNoRet
    simp only [ScopedStmt] at hSc
    cases h1 : ScopedStmt d2 s1 <;> simp [h1] at hSc
    rename_i dMid
    simp only [dceStmt]
    obtain ⟨hA1, hL1, hdMid⟩ := ih1 d2 dMid
      (dceStmt s2 liveAfter assAfter).2.1 (dceStmt s2 liveAfter assAfter).2.2 h1 hNoRet.1 hInD2
    obtain ⟨hA2, hL2, hd2'⟩ := ih2 dMid d2' liveAfter assAfter hSc hNoRet.2 hdMid
    refine ⟨fun ha => hA1 (hA2 ha), ?_, hd2'⟩
    intro hl
    rcases hL2 hl with hlm | ham
    · exact hL1 hlm
    · exact Or.inr (hA1 ham)
  | ifStmt c ts es iht ihe =>
    simp only [definitelyReturns, Bool.and_eq_false_iff] at hNoRet
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared d2 c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt d2 ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt d2 es <;> simp [he] at hSc
      rename_i de
      subst hSc
      simp only [dceStmt]
      rcases hNoRet with hnt | hne_ret
      · obtain ⟨hAt, hLt, _⟩ := iht d2 dt liveAfter assAfter ht hnt hInD2
        refine ⟨fun ha => by simp [setUnion, hAt ha], ?_, hInD2⟩
        intro hl
        rcases hLt hl with hlt | hat
        · exact Or.inl (by simp [setUnion, hlt])
        · exact Or.inr (by simp [setUnion, hat])
      · obtain ⟨hAe, hLe, _⟩ := ihe d2 de liveAfter assAfter he hne_ret hInD2
        refine ⟨fun ha => by simp [setUnion, hAe ha], ?_, hInD2⟩
        intro hl
        rcases hLe hl with hle | hae
        · exact Or.inl (by simp [setUnion, hle])
        · exact Or.inr (by simp [setUnion, hae])
    · simp [hc] at hSc

def NoPostRet : Stmt α → Bool
  | .skip | .letDecl _ _ | .assign _ _ | .ret _ => true
  | .seq s1 s2 => !definitelyReturns s1 && NoPostRet s1 && NoPostRet s2
  | .ifStmt _ ts es => NoPostRet ts && NoPostRet es

theorem pruneAfterRet_definitelyReturns (s : Stmt α) :
    definitelyReturns (pruneAfterRet s) = definitelyReturns s := by
  induction s with
  | skip | letDecl _ _ | assign _ _ | ret _ => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [pruneAfterRet]
    by_cases h1 : definitelyReturns (pruneAfterRet s1) = true
    · simp only [h1, ↓reduceIte]
      have hOrig : definitelyReturns s1 = true := by rw [← ih1]; exact h1
      simp [definitelyReturns, hOrig, h1]
    · simp [h1, Bool.not_eq_true] at ih1 ⊢
      simp [definitelyReturns, ← ih1, h1, ih2]
  | ifStmt c ts es iht ihe =>
    simp [pruneAfterRet, definitelyReturns, iht, ihe]

theorem pruneAfterRet_noPostRet (s : Stmt α) :
    NoPostRet (pruneAfterRet s) = true := by
  induction s with
  | skip | letDecl _ _ | assign _ _ | ret _ => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [pruneAfterRet]
    by_cases h1 : definitelyReturns (pruneAfterRet s1) = true
    · simp [h1, ih1]
    · simp [h1, NoPostRet, ih1, ih2]
  | ifStmt c ts es iht ihe =>
    simp [pruneAfterRet, NoPostRet, iht, ihe]

theorem pruneAfterRet_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ∃ dp, ScopedStmt decls (pruneAfterRet s) = some dp ∧
      (definitelyReturns s = false → dp = d') := by
  induction s generalizing decls d' with
  | skip | letDecl _ _ | assign _ _ => exact ⟨d', hSc, fun _ => rfl⟩
  | ret _ => exact ⟨d', hSc, fun h => by simp [definitelyReturns] at h⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [ScopedStmt] at hSc
    cases h1 : ScopedStmt decls s1 <;> simp [h1] at hSc
    rename_i dMid
    obtain ⟨dp1, hSc1, hEq1⟩ := ih1 decls dMid h1
    simp only [pruneAfterRet]
    by_cases hRet1 : definitelyReturns (pruneAfterRet s1) = true
    · simp only [hRet1, ↓reduceIte]
      have hRetOrig : definitelyReturns s1 = true := by
        rw [← pruneAfterRet_definitelyReturns s1]; exact hRet1
      exact ⟨dp1, hSc1, fun h => by simp [definitelyReturns, hRetOrig] at h⟩
    · simp only [hRet1, Bool.false_eq_true, ↓reduceIte]
      have hRetOrig : definitelyReturns s1 = false := by
        rw [← pruneAfterRet_definitelyReturns s1]
        exact Bool.eq_false_iff.mpr hRet1
      have hDpEq : dp1 = dMid := hEq1 hRetOrig
      subst hDpEq
      obtain ⟨dp2, hSc2, hEq2⟩ := ih2 dp1 d' hSc
      refine ⟨dp2, by simp [ScopedStmt, hSc1, hSc2], ?_⟩
      intro hRetSeq
      simp only [definitelyReturns, hRetOrig, Bool.false_or] at hRetSeq
      exact hEq2 hRetSeq
  | ifStmt c ts es iht ihe =>
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared decls c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt decls ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt decls es <;> simp [he] at hSc
      rename_i de
      subst hSc
      obtain ⟨dpt, hSct, _⟩ := iht decls dt ht
      obtain ⟨dpe, hSce, _⟩ := ihe decls de he
      exact ⟨decls, by simp [pruneAfterRet, ScopedStmt, hc, hSct, hSce], fun _ => rfl⟩
    · simp [hc] at hSc

theorem scoped_seq_skip_right (decls : VarSet) (a : Stmt α) :
    ScopedStmt decls (.seq a .skip) = ScopedStmt decls a := by
  conv => lhs; unfold ScopedStmt
  cases ScopedStmt decls a <;> rfl

theorem simplifySkips_scoped_step (decls : VarSet) (a b : Stmt α) (d' : VarSet)
    (hSc : ScopedStmt decls (.seq a b) = some d') :
    ScopedStmt decls (match a, b with
      | .skip, y => y
      | x, .skip => x
      | x, y => .seq x y) = some d' := by
  cases a <;> cases b <;>
    first | exact hSc | (rw [scoped_seq_skip_right] at hSc; exact hSc)

theorem simplifySkips_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ScopedStmt decls (simplifySkips s) = some d' := by
  induction s generalizing decls d' with
  | skip | letDecl _ _ | assign _ _ | ret _ => exact hSc
  | seq s1 s2 ih1 ih2 =>
    simp only [ScopedStmt] at hSc
    cases h1 : ScopedStmt decls s1 <;> simp [h1] at hSc
    rename_i dMid
    simp only [simplifySkips]
    apply simplifySkips_scoped_step
    simp only [ScopedStmt, ih1 decls dMid h1, ih2 dMid d' hSc]
  | ifStmt c ts es iht ihe =>
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared decls c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt decls ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt decls es <;> simp [he] at hSc
      rename_i de
      subst hSc
      simp [simplifySkips, ScopedStmt, hc, iht decls dt ht, ihe decls de he]
    · simp [hc] at hSc

/-- Syntactic Scope Preservation Theorem for `dceStmt`:
    Every `assign` and `var` read in `(dceStmt s liveAfter assAfter).1` remains declared in `d1`! -/
theorem dceStmt_preserves_scoped (s : Stmt α) (d1 d2 d2' liveAfter assAfter : VarSet)
    (hSc : ScopedStmt d2 s = some d2')
    (hNoPost : NoPostRet s = true)
    (hAg : ScopeAgree (dceStmt s liveAfter assAfter).2.1 (dceStmt s liveAfter assAfter).2.2 d1 d2) :
    ∃ d1', ScopedStmt d1 (dceStmt s liveAfter assAfter).1 = some d1' ∧
      (definitelyReturns s = false → ScopeAgree liveAfter assAfter d1' d2') := by
  induction s generalizing d1 d2 d2' liveAfter assAfter with
  | skip =>
    simp only [ScopedStmt, Option.some.injEq] at hSc; subst hSc
    exact ⟨d1, rfl, fun _ => hAg⟩
  | letDecl x init =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (!d2 x && exprVarsDeclared d2 init) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [dceStmt] at hAg ⊢
      by_cases hDrop : (!liveAfter x && !assAfter x && isPureExpr init) = true
      · simp only [hDrop, ↓reduceIte] at hAg ⊢
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrop
        refine ⟨d1, rfl, fun _ => ⟨?_, ?_⟩⟩
        · intro y hy; simp [setInsert, hAg.1 y hy]
        · intro y hLA hdIns
          have hne : y ≠ x := by
            intro hEq; subst hEq
            rcases hLA with hl | ha
            · rw [hDrop.1.1] at hl; contradiction
            · rw [hDrop.1.2] at ha; contradiction
          simp [setInsert, hne] at hdIns
          exact hAg.2 y hLA hdIns
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hAg ⊢
        have hNotD1 : d1 x = false := by
          cases hd1 : d1 x
          · rfl
          · have := hAg.1 x hd1; rw [hCond.1] at this; contradiction
        have hDeclInit1 : exprVarsDeclared d1 init = true :=
          exprVarsDeclared_of_used init hCond.2 (fun y hy hd2y =>
            hAg.2 y (Or.inl (by simp [liveAssign, setUnion, hy])) hd2y)
        refine ⟨setInsert x d1, by simp [ScopedStmt, hNotD1, hDeclInit1], fun _ => ⟨?_, ?_⟩⟩
        · intro y hy
          simp only [setInsert, Bool.or_eq_true] at hy ⊢
          rcases hy with hEq | hd1y
          · exact Or.inl hEq
          · exact Or.inr (hAg.1 y hd1y)
        · intro y hLA hdIns
          by_cases hEq : y = x
          · simp [setInsert, hEq]
          · simp [setInsert, hEq] at hdIns ⊢
            apply hAg.2 y _ hdIns
            rcases hLA with hl | ha
            · exact Or.inl (by simp [liveAssign, setUnion, setKill, hEq, hl])
            · exact Or.inr (by simp [setKill, hEq, ha])
    · simp [hCond] at hSc
  | assign x rhs =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (d2 x && exprVarsDeclared d2 rhs) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true] at hCond
      simp only [dceStmt] at hAg ⊢
      by_cases hDrop : (!liveAfter x && isPureExpr rhs) = true
      · simp only [hDrop, ↓reduceIte] at hAg ⊢
        exact ⟨d1, rfl, fun _ => hAg⟩
      · simp only [hDrop, Bool.false_eq_true, ↓reduceIte] at hAg ⊢
        have hd1x : d1 x = true :=
          hAg.2 x (Or.inr (by simp [setInsert])) hCond.1
        have hDeclRhs1 : exprVarsDeclared d1 rhs = true :=
          exprVarsDeclared_of_used rhs hCond.2 (fun y hy hd2y =>
            hAg.2 y (Or.inl (by simp [liveAssign, setUnion, hy])) hd2y)
        refine ⟨d1, by simp [ScopedStmt, hd1x, hDeclRhs1], fun _ => ⟨hAg.1, ?_⟩⟩
        intro y hLA hd2y
        by_cases hEq : y = x
        · subst hEq; exact hd1x
        · apply hAg.2 y _ hd2y
          rcases hLA with hl | ha
          · exact Or.inl (by simp [liveAssign, setUnion, setKill, hEq, hl])
          · exact Or.inr (by simp [setInsert, hEq, ha])
    · simp [hCond] at hSc
  | seq s1 s2 ih1 ih2 =>
    simp only [NoPostRet, Bool.and_eq_true, Bool.not_eq_true'] at hNoPost
    rcases hNoPost with ⟨⟨hNoRet1, hNP1⟩, hNP2⟩
    simp only [ScopedStmt] at hSc
    cases h1 : ScopedStmt d2 s1 <;> simp [h1] at hSc
    rename_i d2Mid
    simp only [dceStmt] at hAg ⊢
    obtain ⟨d1Mid, hSc1, hAgMidFn⟩ := ih1 d1 d2 d2Mid
      (dceStmt s2 liveAfter assAfter).2.1 (dceStmt s2 liveAfter assAfter).2.2 h1 hNP1 hAg
    have hAgMid := hAgMidFn hNoRet1
    obtain ⟨d1', hSc2, hAgAfter⟩ := ih2 d1Mid d2Mid d2' liveAfter assAfter hSc hNP2 hAgMid
    refine ⟨d1', by simp [ScopedStmt, hSc1, hSc2], ?_⟩
    intro hNoRetSeq
    simp only [definitelyReturns, hNoRet1, Bool.false_or] at hNoRetSeq
    exact hAgAfter hNoRetSeq
  | ifStmt c ts es iht ihe =>
    simp only [NoPostRet, Bool.and_eq_true] at hNoPost
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared d2 c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt d2 ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt d2 es <;> simp [he] at hSc
      rename_i de
      subst hSc
      simp only [dceStmt] at hAg ⊢
      have hc1 : exprVarsDeclared d1 c = true :=
        exprVarsDeclared_of_used c hc (fun y hy hd2y =>
          hAg.2 y (Or.inl (by simp [setUnion, hy])) hd2y)
      have hAgT : ScopeAgree (dceStmt ts liveAfter assAfter).2.1
          (dceStmt ts liveAfter assAfter).2.2 d1 d2 :=
        ⟨hAg.1, fun y hLA hd2y => hAg.2 y (by
          rcases hLA with hl | ha
          · exact Or.inl (by simp [setUnion, hl])
          · exact Or.inr (by simp [setUnion, ha])) hd2y⟩
      have hAgE : ScopeAgree (dceStmt es liveAfter assAfter).2.1
          (dceStmt es liveAfter assAfter).2.2 d1 d2 :=
        ⟨hAg.1, fun y hLA hd2y => hAg.2 y (by
          rcases hLA with hl | ha
          · exact Or.inl (by simp [setUnion, hl])
          · exact Or.inr (by simp [setUnion, ha])) hd2y⟩
      obtain ⟨_, hScT, _⟩ := iht d1 d2 dt liveAfter assAfter ht hNoPost.1 hAgT
      obtain ⟨_, hScE, _⟩ := ihe d1 d2 de liveAfter assAfter he hNoPost.2 hAgE
      refine ⟨d1, by simp [ScopedStmt, hc1, hScT, hScE], ?_⟩
      intro hNoRetIf
      refine ⟨hAg.1, ?_⟩
      intro y hLA hd2y
      simp only [definitelyReturns, Bool.and_eq_false_iff] at hNoRetIf
      rcases hNoRetIf with hnt | hne_ret
      · obtain ⟨hAt, hLt, _⟩ := declared_preserved_backward ts d2 dt liveAfter assAfter y ht hnt hd2y
        rcases hLA with hl | ha
        · rcases hLt hl with hlt | hat
          · exact hAg.2 y (Or.inl (by simp [setUnion, hlt])) hd2y
          · exact hAg.2 y (Or.inr (by simp [setUnion, hat])) hd2y
        · exact hAg.2 y (Or.inr (by simp [setUnion, hAt ha])) hd2y
      · obtain ⟨hAe, hLe, _⟩ := declared_preserved_backward es d2 de liveAfter assAfter y he hne_ret hd2y
        rcases hLA with hl | ha
        · rcases hLe hl with hle | hae
          · exact hAg.2 y (Or.inl (by simp [setUnion, hle])) hd2y
          · exact hAg.2 y (Or.inr (by simp [setUnion, hae])) hd2y
        · exact hAg.2 y (Or.inr (by simp [setUnion, hAe ha])) hd2y
    · simp [hc] at hSc
  | ret e =>
    simp only [ScopedStmt] at hSc
    by_cases he : exprVarsDeclared d2 e = true
    · simp only [he, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [dceStmt] at hAg ⊢
      have he1 : exprVarsDeclared d1 e = true :=
        exprVarsDeclared_of_used e he (fun y hy hd2y => hAg.2 y (Or.inl hy) hd2y)
      exact ⟨d1, by simp [ScopedStmt, he1], fun h => by simp [definitelyReturns] at h⟩
    · simp [he] at hSc

/-- Universal Scope-Safety Theorem (`dceFull_preserves_scoped`):
    For EVERY well-scoped statement `s` (`ScopedStmt decls s = some d'`), `dceFull s` is
    guaranteed well-scoped (`∃ dOpt, ScopedStmt decls (dceFull s) = some dOpt`) — ZERO
    surviving `assign` or `var` is ever left with an orphaned `letDecl`! -/
theorem dceFull_preserves_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ∃ dOpt, ScopedStmt decls (dceFull s) = some dOpt := by
  unfold dceFull
  obtain ⟨dp, hScP, _⟩ := pruneAfterRet_scoped s decls d' hSc
  have hNP := pruneAfterRet_noPostRet s
  obtain ⟨d1, hScD, _⟩ := dceStmt_preserves_scoped (pruneAfterRet s) decls decls dp
    setEmpty setEmpty hScP hNP ⟨fun _ h => h, fun _ _ h => h⟩
  exact ⟨d1, simplifySkips_scoped _ decls d1 hScD⟩

/-! ### Part 2D: Left-Spine `cleanSkips` + `seqFromVec` Canonicalization & Hardened DCE -/

/-- Exact functional mirror of `ir::lower::flatten_seq_non_skip` (`sources/src/ir/lower.rs:905-914`). -/
def flattenSeqNonSkip : Stmt α → List (Stmt α)
  | .skip => []
  | .seq a b => flattenSeqNonSkip a ++ flattenSeqNonSkip b
  | other => [other]

/-- Flatten a list of statements in execution order removing all top-level `Skip`s and `Seq`s. -/
def flattenStmtList : List (Stmt α) → List (Stmt α)
  | [] => []
  | s :: rest => flattenSeqNonSkip s ++ flattenStmtList rest

/-- Build a canonical left-associated `Seq` spine (`iter.fold(first, |acc, next| Seq(acc, next))`). -/
def foldLeftSeq : List (Stmt α) → Stmt α
  | [] => .skip
  | first :: rest => rest.foldl .seq first

/-- Exact functional mirror of `ir::lower::seq_from_vec` (`sources/src/ir/lower.rs:917-929`):
    flattens `Seq` trees, strips `Skip` statements, and constructs a left-associated `Seq` spine. -/
def seqFromVec (stmts : List (Stmt α)) : Stmt α :=
  foldLeftSeq (flattenStmtList stmts)

/-- Exact functional mirror of `opt::clean_skips::collect_cleaned` (`sources/src/opt/mod.rs:1370-1409`):
    traverses `Seq` spines left-to-right, removes `Skip`s, recursively canonicalizes `ifStmt`
    branches, and short-circuits immediately upon encountering any statement that definitely exits
    (`ret` or a two-branch exiting `ifStmt`). -/
def collectCleaned : Stmt α → List (Stmt α) × Bool
  | .skip => ([], false)
  | .letDecl x init => ([.letDecl x init], false)
  | .assign x rhs => ([.assign x rhs], false)
  | .ret e => ([.ret e], true)
  | .seq a b =>
    let resA := collectCleaned a
    if resA.2 then
      (resA.1, true)
    else
      let resB := collectCleaned b
      (resA.1 ++ resB.1, resB.2)
  | .ifStmt c ts es =>
    let ct := seqFromVec (collectCleaned ts).1
    let ce := seqFromVec (collectCleaned es).1
    let exits := definitelyReturns ct && definitelyReturns ce
    ([.ifStmt c ct ce], exits)

/-- Exact functional mirror of hardened `opt::clean_skips` (`sources/src/opt/mod.rs:1369-1413`). -/
def cleanSkips (s : Stmt α) : Stmt α :=
  seqFromVec (collectCleaned s).1

/-- Exact mirror of hardened `opt::dce_program` (`sources/src/opt/mod.rs:1089-1096`):
    canonicalizes via `cleanSkips`, applies backward-liveness `dceStmt`, and re-canonicalizes. -/
def dceHardened (s : Stmt α) : Stmt α :=
  cleanSkips (dceStmt (cleanSkips s) setEmpty setEmpty).1

/-- Sequential execution of a statement list `stmts`, short-circuiting on `.trap` or early `some rv`. -/
def execList (ops : NumOps α) (env : Env α) : List (Stmt α) → Outcome (Env α × Option (Val α))
  | [] => .ok (env, none)
  | s :: rest =>
    Outcome.bind (exec ops env s) (fun (env1, r1) =>
      match r1 with
      | some rv => .ok (env1, some rv)
      | none => execList ops env1 rest)

/-- Associativity of `Stmt.seq` under exact `exec` (`Outcome`) semantics. -/
theorem exec_seq_assoc (ops : NumOps α) (env : Env α) (s1 s2 s3 : Stmt α) :
    exec ops env (.seq (.seq s1 s2) s3) = exec ops env (.seq s1 (.seq s2 s3)) := by
  simp only [exec]
  cases exec ops env s1 with
  | trap => rfl
  | ok p1 =>
    rcases p1 with ⟨env1, r1⟩
    cases r1 <;> rfl

theorem execList_singleton (ops : NumOps α) (env : Env α) (s : Stmt α) :
    execList ops env [s] = exec ops env s := by
  simp only [execList]
  cases exec ops env s with
  | trap => rfl
  | ok p =>
    rcases p with ⟨env1, r1⟩
    cases r1 <;> rfl

theorem execList_append (ops : NumOps α) (env : Env α) (xs ys : List (Stmt α)) :
    execList ops env (xs ++ ys) =
    Outcome.bind (execList ops env xs) (fun (env1, r1) =>
      match r1 with
      | some rv => .ok (env1, some rv)
      | none => execList ops env1 ys) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, execList]
    cases exec ops env x with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 with
      | some _ => rfl
      | none => exact ih env1

theorem exec_foldl_seq (ops : NumOps α) (env : Env α) (acc : Stmt α) (rest : List (Stmt α)) :
    exec ops env (rest.foldl .seq acc) =
    Outcome.bind (exec ops env acc) (fun (env1, r1) =>
      match r1 with
      | some rv => .ok (env1, some rv)
      | none => execList ops env1 rest) := by
  induction rest generalizing env acc with
  | nil =>
    simp only [List.foldl, execList]
    cases exec ops env acc with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 <;> rfl
  | cons next tail ih =>
    simp only [List.foldl]
    rw [ih env (.seq acc next)]
    simp only [exec]
    cases exec ops env acc with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 <;> rfl

theorem exec_foldLeftSeq (ops : NumOps α) (env : Env α) (stmts : List (Stmt α)) :
    exec ops env (foldLeftSeq stmts) = execList ops env stmts := by
  cases stmts with
  | nil => rfl
  | cons first rest =>
    simp only [foldLeftSeq, execList]
    exact exec_foldl_seq ops env first rest

theorem execList_flattenSeqNonSkip (ops : NumOps α) (env : Env α) (s : Stmt α) :
    execList ops env (flattenSeqNonSkip s) = exec ops env s := by
  induction s generalizing env with
  | skip => rfl
  | seq a b iha ihb =>
    simp only [flattenSeqNonSkip, execList_append, iha env, exec]
    cases exec ops env a with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 with
      | some _ => rfl
      | none => exact ihb env1
  | letDecl _ _ | assign _ _ | ifStmt _ _ _ | ret _ =>
    exact execList_singleton ops env _

theorem execList_flattenStmtList (ops : NumOps α) (env : Env α) (stmts : List (Stmt α)) :
    execList ops env (flattenStmtList stmts) = execList ops env stmts := by
  induction stmts generalizing env with
  | nil => rfl
  | cons s rest ih =>
    simp only [flattenStmtList, execList_append, execList_flattenSeqNonSkip, execList]
    cases exec ops env s with
    | trap => rfl
    | ok p =>
      rcases p with ⟨env1, r1⟩
      cases r1 with
      | some _ => rfl
      | none => exact ih env1

/-- Universal Operational Soundness of `seqFromVec` (`ir::lower::seq_from_vec`):
    Flattening `Seq` trees, removing `Skip`s, and left-associating into a `Seq` spine
    preserves exact `execList` / `exec` semantics for ALL `ops`, `env`, and statement lists. -/
theorem seqFromVec_sound (ops : NumOps α) (env : Env α) (stmts : List (Stmt α)) :
    exec ops env (seqFromVec stmts) = execList ops env stmts := by
  unfold seqFromVec
  rw [exec_foldLeftSeq, execList_flattenStmtList]

theorem seqFromVec_singleton_sound (ops : NumOps α) (env : Env α) (s : Stmt α) :
    exec ops env (seqFromVec [s]) = exec ops env s := by
  rw [seqFromVec_sound, execList_singleton]

theorem collectCleaned_exits_no_fallthrough (ops : NumOps α) (s : Stmt α) (env env' : Env α)
    (hExit : (collectCleaned s).2 = true) :
    execList ops env (collectCleaned s).1 ≠ .ok (env', none) := by
  induction s generalizing env env' with
  | skip | letDecl _ _ | assign _ _ =>
    simp [collectCleaned] at hExit
  | ret e =>
    simp only [collectCleaned, execList_singleton, exec]
    cases eval ops env e <;> simp
  | seq a b iha ihb =>
    simp only [collectCleaned] at hExit ⊢
    by_cases ha : (collectCleaned a).2 = true
    · simp only [ha, ↓reduceIte]
      exact iha env env' ha
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at hExit ⊢
      rw [execList_append]
      cases hExecA : execList ops env (collectCleaned a).1 with
      | trap => simp
      | ok p =>
        rcases p with ⟨midEnv, r1⟩
        cases r1 with
        | some _ => simp
        | none => exact ihb midEnv env' hExit
  | ifStmt c ts es _ _ =>
    simp only [collectCleaned] at hExit ⊢
    rw [execList_singleton]
    apply definitelyReturns_no_fallthrough ops _ env env'
    simpa [definitelyReturns] using hExit

theorem execList_collectCleaned_eq (ops : NumOps α) (env : Env α) (s : Stmt α) :
    execList ops env (collectCleaned s).1 = exec ops env s := by
  induction s generalizing env with
  | skip => rfl
  | letDecl _ _ | assign _ _ | ret _ =>
    simp only [collectCleaned, execList_singleton]
  | seq a b iha ihb =>
    simp only [collectCleaned]
    by_cases ha : (collectCleaned a).2 = true
    · simp only [ha, ↓reduceIte, exec]
      cases hExecA : exec ops env a with
      | trap => rw [iha env, hExecA]; rfl
      | ok p =>
        rcases p with ⟨env1, r1⟩
        cases r1 with
        | some rv => rw [iha env, hExecA]; rfl
        | none =>
          have hFall : execList ops env (collectCleaned a).1 = .ok (env1, none) := by
            rw [iha env, hExecA]
          exact False.elim (collectCleaned_exits_no_fallthrough ops a env env1 ha hFall)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, execList_append, iha env, exec]
      cases exec ops env a with
      | trap => rfl
      | ok p =>
        rcases p with ⟨env1, r1⟩
        cases r1 with
        | some _ => rfl
        | none => exact ihb env1
  | ifStmt c ts es iht ihe =>
    simp only [collectCleaned, execList_singleton, exec]
    cases eval ops env c with
    | trap => rfl
    | ok vc =>
      cases vc with
      | num _ => rfl
      | bool b =>
        cases b
        · simp only [Outcome.bind, seqFromVec_sound, ihe env]
        · simp only [Outcome.bind, seqFromVec_sound, iht env]

/-- Main True-Positive Theorem (`cleanSkips_sound`):
    Flattening and left-associating `Seq` via `seqFromVec` while removing `Skip` statements and
    pruning unreachable statements after a definite exit (`ret` or two-branch exiting `ifStmt`)
    preserves exact `Outcome (Env α × Option (Val α))` statement execution semantics across ALL
    numeric domains `α` (both `Int` and IEEE-754 `Float`), ALL `ops`, ALL `env`, and ALL `s`! -/
theorem cleanSkips_sound (ops : NumOps α) (env : Env α) (s : Stmt α) :
    exec ops env (cleanSkips s) = exec ops env s := by
  unfold cleanSkips
  rw [seqFromVec_sound, execList_collectCleaned_eq]

/-- IEEE-754 `Float` instantiation of `cleanSkips_sound` (zero `DecidableEq Float` use). -/
theorem cleanSkips_float_sound (env : Env Float) (s : Stmt Float) :
    exec floatOps env (cleanSkips s) = exec floatOps env s :=
  cleanSkips_sound floatOps env s

theorem cleanSkips_runStmtIn_sound (ops : NumOps α) (env : Env α) (s : Stmt α) :
    runStmtIn ops env (cleanSkips s) = runStmtIn ops env s := by
  simp only [runStmtIn, cleanSkips_sound]

/-! #### Structural Normal-Form Proofs (`IsCanonicalLeftSpine`) -/

def isSeqOrSkip : Stmt α → Bool
  | .skip | .seq _ _ => true
  | _ => false

/-- Canonical left-spine normal-form checker:
    - `.skip` is permitted only at block root (`allowTopSkip = true`), never inside `.seq`;
    - every `.seq lhs rhs` is strictly left-associated (`!isSeqOrSkip rhs`), `Skip`-free,
      and contains no post-exit statements (`!definitelyReturns lhs`);
    - every `.ifStmt` recursively has canonical `thenS` and `elseS` blocks. -/
def checkCanonicalSpine (allowTopSkip : Bool) : Stmt α → Bool
  | .skip => allowTopSkip
  | .letDecl _ _ | .assign _ _ | .ret _ => true
  | .ifStmt _ ts es => checkCanonicalSpine true ts && checkCanonicalSpine true es
  | .seq lhs rhs =>
    !definitelyReturns lhs &&
    checkCanonicalSpine false lhs &&
    !isSeqOrSkip rhs &&
    checkCanonicalSpine false rhs

def IsCanonicalLeftSpine (s : Stmt α) : Bool :=
  checkCanonicalSpine true s

theorem checkCanonicalSpine_true_of_false {s : Stmt α}
    (h : checkCanonicalSpine false s = true) :
    checkCanonicalSpine true s = true := by
  cases s with
  | skip => contradiction
  | _ => exact h

theorem noPostRet_of_checkCanonicalSpine (allowSkip : Bool) (s : Stmt α)
    (h : checkCanonicalSpine allowSkip s = true) :
    NoPostRet s = true := by
  induction s generalizing allowSkip with
  | skip | letDecl _ _ | assign _ _ | ret _ => rfl
  | ifStmt _ ts es iht ihe =>
    simp only [checkCanonicalSpine, Bool.and_eq_true] at h
    simp only [NoPostRet, iht true h.1, ihe true h.2, Bool.and_self]
  | seq lhs rhs ihl ihr =>
    simp only [checkCanonicalSpine, Bool.and_eq_true] at h
    simp only [NoPostRet, h.1.1.1, ihl false h.1.1.2, ihr false h.2, Bool.and_self]

def AllCanonicalNonExiting : List (Stmt α) → Prop
  | [] => True
  | x :: xs =>
    isSeqOrSkip x = false ∧
    checkCanonicalSpine false x = true ∧
    definitelyReturns x = false ∧
    AllCanonicalNonExiting xs

theorem allCanonicalNonExiting_append {xs ys : List (Stmt α)}
    (hx : AllCanonicalNonExiting xs) (hy : AllCanonicalNonExiting ys) :
    AllCanonicalNonExiting (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x rest ih =>
    exact ⟨hx.1, hx.2.1, hx.2.2.1, ih hx.2.2.2⟩

theorem flattenSeqNonSkip_of_not_seqOrSkip {s : Stmt α} (h : isSeqOrSkip s = false) :
    flattenSeqNonSkip s = [s] := by
  cases s <;> simp [isSeqOrSkip, flattenSeqNonSkip] at h ⊢

theorem flattenStmtList_of_nonExiting {xs : List (Stmt α)} (h : AllCanonicalNonExiting xs) :
    flattenStmtList xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [flattenStmtList, flattenSeqNonSkip_of_not_seqOrSkip h.1, List.singleton_append,
      ih h.2.2.2]

theorem flattenStmtList_append (xs ys : List (Stmt α)) :
    flattenStmtList (xs ++ ys) = flattenStmtList xs ++ flattenStmtList ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, flattenStmtList, ih, List.append_assoc]

theorem foldl_seq_nonExiting {acc : Stmt α} {xs : List (Stmt α)}
    (hAccCanon : checkCanonicalSpine false acc = true)
    (hAccNoRet : definitelyReturns acc = false)
    (hXs : AllCanonicalNonExiting xs) :
    checkCanonicalSpine false (xs.foldl .seq acc) = true ∧
    definitelyReturns (xs.foldl .seq acc) = false := by
  induction xs generalizing acc with
  | nil => exact ⟨hAccCanon, hAccNoRet⟩
  | cons x rest ih =>
    apply ih _ _ hXs.2.2.2
    · simp [checkCanonicalSpine, hAccNoRet, hAccCanon, hXs.1, hXs.2.1]
    · simp [definitelyReturns, hAccNoRet, hXs.2.2.1]

def CleanListInv (exits : Bool) (items : List (Stmt α)) : Prop :=
  if exits then
    ∃ pref last,
      items = pref ++ [last] ∧
      AllCanonicalNonExiting pref ∧
      isSeqOrSkip last = false ∧
      checkCanonicalSpine false last = true ∧
      definitelyReturns last = true
  else
    AllCanonicalNonExiting items

theorem seqFromVec_canonical_of_cleanListInv {exits : Bool} {items : List (Stmt α)}
    (hInv : CleanListInv exits items) :
    checkCanonicalSpine true (seqFromVec items) = true := by
  cases exits with
  | false =>
    simp only [CleanListInv, Bool.false_eq_true, ↓reduceIte] at hInv
    unfold seqFromVec
    rw [flattenStmtList_of_nonExiting hInv]
    cases items with
    | nil => rfl
    | cons first rest =>
      apply checkCanonicalSpine_true_of_false
      exact (foldl_seq_nonExiting hInv.2.1 hInv.2.2.1 hInv.2.2.2).1
  | true =>
    simp only [CleanListInv, ↓reduceIte] at hInv
    rcases hInv with ⟨pref, last, rfl, hPref, hNotSS, hCanonL, _⟩
    unfold seqFromVec
    rw [flattenStmtList_append, flattenStmtList_of_nonExiting hPref]
    simp only [flattenStmtList, flattenSeqNonSkip_of_not_seqOrSkip hNotSS, List.append_nil]
    cases pref with
    | nil =>
      simp only [List.nil_append, foldLeftSeq, List.foldl]
      exact checkCanonicalSpine_true_of_false hCanonL
    | cons first mid =>
      simp only [List.cons_append, foldLeftSeq, List.foldl_append, List.foldl]
      obtain ⟨hMidCanon, hMidNoRet⟩ :=
        foldl_seq_nonExiting hPref.2.1 hPref.2.2.1 hPref.2.2.2
      apply checkCanonicalSpine_true_of_false
      simp [checkCanonicalSpine, hMidNoRet, hMidCanon, hNotSS, hCanonL]

theorem collectCleaned_inv (s : Stmt α) :
    CleanListInv (collectCleaned s).2 (collectCleaned s).1 := by
  induction s with
  | skip => trivial
  | letDecl _ _ | assign _ _ =>
    exact ⟨rfl, rfl, rfl, trivial⟩
  | ret e =>
    exact ⟨[], .ret e, rfl, trivial, rfl, rfl, rfl⟩
  | seq a b iha ihb =>
    simp only [collectCleaned]
    by_cases ha : (collectCleaned a).2 = true
    · simp only [ha, ↓reduceIte]
      simpa [CleanListInv, ha] using iha
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at iha ⊢
      simp only [CleanListInv, Bool.false_eq_true, ↓reduceIte] at iha
      cases hb : (collectCleaned b).2 with
      | false =>
        simp only [hb, CleanListInv, Bool.false_eq_true, ↓reduceIte] at ihb ⊢
        exact allCanonicalNonExiting_append iha ihb
      | true =>
        simp only [hb, CleanListInv, ↓reduceIte] at ihb ⊢
        rcases ihb with ⟨prefB, lastB, hEqB, hPrefB, hSS, hCanL, hRetL⟩
        refine ⟨(collectCleaned a).1 ++ prefB, lastB, ?_,
          allCanonicalNonExiting_append iha hPrefB, hSS, hCanL, hRetL⟩
        rw [hEqB, List.append_assoc]
  | ifStmt c ts es iht ihe =>
    simp only [collectCleaned]
    have hCt := seqFromVec_canonical_of_cleanListInv iht
    have hCe := seqFromVec_canonical_of_cleanListInv ihe
    have hIfCanon :
        checkCanonicalSpine false
          (.ifStmt c (seqFromVec (collectCleaned ts).1) (seqFromVec (collectCleaned es).1)) = true := by
      simp [checkCanonicalSpine, hCt, hCe]
    cases hEx :
        (definitelyReturns (seqFromVec (collectCleaned ts).1) &&
         definitelyReturns (seqFromVec (collectCleaned es).1)) with
    | false =>
      simp only [CleanListInv, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, hIfCanon, hEx, trivial⟩
    | true =>
      simp only [CleanListInv, ↓reduceIte]
      exact ⟨[], _, rfl, trivial, rfl, hIfCanon, hEx⟩

/-- Universal Structural Normal-Form Theorem (`cleanSkips_isCanonicalLeftSpine`):
    For EVERY statement `s`, `cleanSkips s` is guaranteed to be in canonical `Skip`-free,
    strictly left-associated, `NoPostRet` normal form! -/
theorem cleanSkips_isCanonicalLeftSpine (s : Stmt α) :
    IsCanonicalLeftSpine (cleanSkips s) = true :=
  seqFromVec_canonical_of_cleanListInv (collectCleaned_inv s)

theorem cleanSkips_noPostRet (s : Stmt α) :
    NoPostRet (cleanSkips s) = true :=
  noPostRet_of_checkCanonicalSpine true (cleanSkips s) (cleanSkips_isCanonicalLeftSpine s)

theorem dceHardened_isCanonicalLeftSpine (s : Stmt α) :
    IsCanonicalLeftSpine (dceHardened s) = true :=
  cleanSkips_isCanonicalLeftSpine _

/-! #### Scope & Static-Type Preservation Through `cleanSkips` and `dceHardened` -/

def ScopedStmtList (decls : VarSet) : List (Stmt α) → Option VarSet
  | [] => some decls
  | s :: rest =>
    match ScopedStmt decls s with
    | some d1 => ScopedStmtList d1 rest
    | none => none

def CheckStmtList (γ : TyEnv) : List (Stmt α) → Option TyEnv
  | [] => some γ
  | s :: rest =>
    match CheckStmt γ s with
    | some γ1 => CheckStmtList γ1 rest
    | none => none

theorem scopedStmtList_append (d0 : VarSet) (xs ys : List (Stmt α)) :
    ScopedStmtList d0 (xs ++ ys) =
    match ScopedStmtList d0 xs with
    | some d1 => ScopedStmtList d1 ys
    | none => none := by
  induction xs generalizing d0 with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, ScopedStmtList]
    cases ScopedStmt d0 x with
    | none => rfl
    | some d1 => exact ih d1

theorem scopedStmt_foldl_seq (d0 : VarSet) (acc : Stmt α) (rest : List (Stmt α)) :
    ScopedStmt d0 (rest.foldl .seq acc) =
    match ScopedStmt d0 acc with
    | some d1 => ScopedStmtList d1 rest
    | none => none := by
  induction rest generalizing d0 acc with
  | nil =>
    simp only [List.foldl, ScopedStmtList]
    cases ScopedStmt d0 acc <;> rfl
  | cons next tail ih =>
    simp only [List.foldl, ih d0 (.seq acc next), ScopedStmt]
    cases ScopedStmt d0 acc <;> rfl

theorem scopedStmt_seqFromVec (decls : VarSet) (stmts : List (Stmt α)) :
    ScopedStmt decls (seqFromVec stmts) = ScopedStmtList decls stmts := by
  have hFlatOne : ∀ (d : VarSet) (s : Stmt α),
      ScopedStmtList d (flattenSeqNonSkip s) = ScopedStmt d s := by
    intro d s
    induction s generalizing d with
    | skip => rfl
    | seq a b iha ihb =>
      simp only [flattenSeqNonSkip, scopedStmtList_append, iha d, ScopedStmt]
      cases ScopedStmt d a with
      | none => rfl
      | some d1 => exact ihb d1
    | letDecl _ _ | assign _ _ | ifStmt _ _ _ | ret _ =>
      simp only [flattenSeqNonSkip, ScopedStmtList]
      cases ScopedStmt d _ <;> rfl
  have hFlatList : ∀ (d : VarSet) (xs : List (Stmt α)),
      ScopedStmtList d (flattenStmtList xs) = ScopedStmtList d xs := by
    intro d xs
    induction xs generalizing d with
    | nil => rfl
    | cons x rest ih =>
      simp only [flattenStmtList, scopedStmtList_append, hFlatOne d x, ScopedStmtList]
      cases ScopedStmt d x with
      | none => rfl
      | some d1 => exact ih d1
  unfold seqFromVec
  cases hFl : flattenStmtList stmts with
  | nil =>
    rw [← hFlatList decls stmts, hFl]
    rfl
  | cons first rest =>
    rw [← hFlatList decls stmts, hFl]
    simp only [foldLeftSeq, ScopedStmtList]
    exact scopedStmt_foldl_seq decls first rest

theorem checkStmtList_append (γ0 : TyEnv) (xs ys : List (Stmt α)) :
    CheckStmtList γ0 (xs ++ ys) =
    match CheckStmtList γ0 xs with
    | some γ1 => CheckStmtList γ1 ys
    | none => none := by
  induction xs generalizing γ0 with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, CheckStmtList]
    cases CheckStmt γ0 x with
    | none => rfl
    | some γ1 => exact ih γ1

theorem checkStmt_foldl_seq (γ0 : TyEnv) (acc : Stmt α) (rest : List (Stmt α)) :
    CheckStmt γ0 (rest.foldl .seq acc) =
    match CheckStmt γ0 acc with
    | some γ1 => CheckStmtList γ1 rest
    | none => none := by
  induction rest generalizing γ0 acc with
  | nil =>
    simp only [List.foldl, CheckStmtList]
    cases CheckStmt γ0 acc <;> rfl
  | cons next tail ih =>
    simp only [List.foldl, ih γ0 (.seq acc next), CheckStmt]
    cases CheckStmt γ0 acc <;> rfl

theorem checkStmt_seqFromVec (γ : TyEnv) (stmts : List (Stmt α)) :
    CheckStmt γ (seqFromVec stmts) = CheckStmtList γ stmts := by
  have hFlatOne : ∀ (g : TyEnv) (s : Stmt α),
      CheckStmtList g (flattenSeqNonSkip s) = CheckStmt g s := by
    intro g s
    induction s generalizing g with
    | skip => rfl
    | seq a b iha ihb =>
      simp only [flattenSeqNonSkip, checkStmtList_append, iha g, CheckStmt]
      cases CheckStmt g a with
      | none => rfl
      | some g1 => exact ihb g1
    | letDecl _ _ | assign _ _ | ifStmt _ _ _ | ret _ =>
      simp only [flattenSeqNonSkip, CheckStmtList]
      cases CheckStmt g _ <;> rfl
  have hFlatList : ∀ (g : TyEnv) (xs : List (Stmt α)),
      CheckStmtList g (flattenStmtList xs) = CheckStmtList g xs := by
    intro g xs
    induction xs generalizing g with
    | nil => rfl
    | cons x rest ih =>
      simp only [flattenStmtList, checkStmtList_append, hFlatOne g x, CheckStmtList]
      cases CheckStmt g x with
      | none => rfl
      | some g1 => exact ih g1
  unfold seqFromVec
  cases hFl : flattenStmtList stmts with
  | nil =>
    rw [← hFlatList γ stmts, hFl]
    rfl
  | cons first rest =>
    rw [← hFlatList γ stmts, hFl]
    simp only [foldLeftSeq, CheckStmtList]
    exact checkStmt_foldl_seq γ first rest

theorem collectCleaned_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ∃ dc, ScopedStmtList decls (collectCleaned s).1 = some dc ∧
      ((collectCleaned s).2 = false → dc = d') := by
  induction s generalizing decls d' with
  | skip =>
    simp only [ScopedStmt, Option.some.injEq] at hSc; subst hSc
    exact ⟨decls, rfl, fun _ => rfl⟩
  | letDecl _ _ | assign _ _ =>
    exact ⟨d', by simp [collectCleaned, ScopedStmtList, hSc], fun _ => rfl⟩
  | ret _ =>
    exact ⟨d', by simp [collectCleaned, ScopedStmtList, hSc], fun h => by simp [collectCleaned] at h⟩
  | seq a b iha ihb =>
    simp only [ScopedStmt] at hSc
    cases haSc : ScopedStmt decls a <;> simp [haSc] at hSc
    rename_i dMid
    obtain ⟨dcA, hListA, hEqA⟩ := iha decls dMid haSc
    simp only [collectCleaned]
    by_cases haEx : (collectCleaned a).2 = true
    · simp only [haEx, ↓reduceIte]
      exact ⟨dcA, hListA, fun h => by simp at h⟩
    · simp only [haEx, Bool.false_eq_true, ↓reduceIte]
      have hMidEq : dcA = dMid := hEqA (Bool.eq_false_iff.mpr haEx)
      subst hMidEq
      obtain ⟨dcB, hListB, hEqB⟩ := ihb dcA d' hSc
      exact ⟨dcB, by simp [scopedStmtList_append, hListA, hListB], hEqB⟩
  | ifStmt c ts es iht ihe =>
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared decls c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt decls ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt decls es <;> simp [he] at hSc
      rename_i de
      subst hSc
      obtain ⟨dct, hSct, _⟩ := iht decls dt ht
      obtain ⟨dce, hSce, _⟩ := ihe decls de he
      refine ⟨decls, ?_, fun _ => rfl⟩
      simp [collectCleaned, ScopedStmtList, ScopedStmt, hc, scopedStmt_seqFromVec, hSct, hSce]
    · simp [hc] at hSc

/-- `cleanSkips` preserves `ScopedStmt` (`verify_mir_local_decls`) for EVERY well-scoped `s`. -/
theorem cleanSkips_preserves_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ∃ dc, ScopedStmt decls (cleanSkips s) = some dc := by
  obtain ⟨dc, hList, _⟩ := collectCleaned_scoped s decls d' hSc
  exact ⟨dc, by rw [cleanSkips, scopedStmt_seqFromVec]; exact hList⟩

/-- Hardened `opt::dce_program` (`dceHardened`) preserves `ScopedStmt` on ALL well-scoped statements. -/
theorem dceHardened_preserves_scoped (s : Stmt α) (decls d' : VarSet)
    (hSc : ScopedStmt decls s = some d') :
    ∃ dOpt, ScopedStmt decls (dceHardened s) = some dOpt := by
  unfold dceHardened
  obtain ⟨dc, hScClean⟩ := cleanSkips_preserves_scoped s decls d' hSc
  obtain ⟨d1, hScDce, _⟩ := dceStmt_preserves_scoped (cleanSkips s) decls decls dc
    setEmpty setEmpty hScClean (cleanSkips_noPostRet s) ⟨fun _ h => h, fun _ _ h => h⟩
  exact cleanSkips_preserves_scoped _ decls d1 hScDce

def TyAgreesOn (decls : VarSet) (γ1 γ2 : TyEnv) : Prop :=
  ∀ x, decls x = true → γ1 x = γ2 x

theorem inferTy_of_tyAgreesOn {decls : VarSet} {γ1 γ2 : TyEnv} (e : Expr α)
    (hDecl : exprVarsDeclared decls e = true)
    (hAg : TyAgreesOn decls γ1 γ2) :
    inferTy γ1 e = inferTy γ2 e := by
  induction e with
  | numLit _ | boolLit _ => rfl
  | var x =>
    simp only [exprVarsDeclared] at hDecl
    exact hAg x hDecl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb
  | divChecked a b iha ihb | eq a b iha ihb =>
    simp only [exprVarsDeclared, Bool.and_eq_true] at hDecl
    simp only [inferTy, iha hDecl.1, ihb hDecl.2]
  | ite c t e ihc iht ihe =>
    simp only [exprVarsDeclared, Bool.and_eq_true] at hDecl
    simp only [inferTy, ihc hDecl.1.1, iht hDecl.1.2, ihe hDecl.2]

theorem scoped_checkStmt_preserves_declared (s : Stmt α) (decls d' : VarSet) (γ γ' : TyEnv)
    (hSc : ScopedStmt decls s = some d')
    (hChk : CheckStmt γ s = some γ') :
    ∀ x, decls x = true → d' x = true ∧ γ' x = γ x := by
  induction s generalizing decls d' γ γ' with
  | skip =>
    simp only [ScopedStmt, Option.some.injEq] at hSc; subst hSc
    simp only [CheckStmt, Option.some.injEq] at hChk; subst hChk
    exact fun _ hx => ⟨hx, rfl⟩
  | letDecl z init =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (!decls z && exprVarsDeclared decls init) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [CheckStmt] at hChk
      cases hTy : inferTy γ init <;> simp [hTy] at hChk
      subst hChk
      intro x hx
      have hne : x ≠ z := by intro hEq; subst hEq; rw [hCond.1] at hx; contradiction
      exact ⟨by simp [setInsert, hx], by simp [TyEnv.insert, hne]⟩
    · simp [hCond] at hSc
  | assign z rhs =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (decls z && exprVarsDeclared decls rhs) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [CheckStmt] at hChk
      cases hz : γ z <;> simp [hz] at hChk
      cases hr : inferTy γ rhs <;> simp [hr] at hChk
      rename_i ty rty
      by_cases hEq : ty = rty
      · subst hEq; simp at hChk; subst hChk
        exact fun _ hx => ⟨hx, rfl⟩
      · simp [hEq] at hChk
    · simp [hCond] at hSc
  | seq s1 s2 ih1 ih2 =>
    simp only [ScopedStmt] at hSc
    cases hs1 : ScopedStmt decls s1 <;> simp [hs1] at hSc
    rename_i dMid
    simp only [CheckStmt] at hChk
    cases hc1 : CheckStmt γ s1 <;> simp [hc1] at hChk
    rename_i γMid
    intro x hx
    obtain ⟨hdMid, hγMid⟩ := ih1 decls dMid γ γMid hs1 hc1 x hx
    obtain ⟨hd', hγ'⟩ := ih2 dMid d' γMid γ' hSc hChk x hdMid
    exact ⟨hd', hγ'.trans hγMid⟩
  | ifStmt c ts es iht ihe =>
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared decls c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases ht : ScopedStmt decls ts <;> simp [ht] at hSc
      rename_i dt
      cases he : ScopedStmt decls es <;> simp [he] at hSc
      rename_i de
      subst hSc
      simp only [CheckStmt] at hChk
      cases hcTy : inferTy γ c with
      | none => simp [hcTy] at hChk
      | some tc =>
        cases tc with
        | num => simp [hcTy] at hChk
        | bool =>
          cases hct : CheckStmt γ ts <;> cases hce : CheckStmt γ es <;>
            simp [hcTy, hct, hce] at hChk
          rename_i γt γe
          subst hChk
          intro x hx
          have hγt := (iht decls dt γ γt ht hct x hx).2
          have hγe := (ihe decls de γ γe he hce x hx).2
          refine ⟨hx, ?_⟩
          simp only [tyInter, hγt, hγe]
          cases γ x <;> simp
    · simp [hc] at hSc
  | ret e =>
    simp only [ScopedStmt] at hSc
    by_cases he : exprVarsDeclared decls e = true
    · simp only [he, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [CheckStmt] at hChk
      cases hEv : inferTy γ e <;> simp [hEv] at hChk
      subst hChk
      exact fun _ hx => ⟨hx, rfl⟩
    · simp [he] at hSc

theorem collectCleaned_checkStmt_of_scoped (s : Stmt α) (decls d' : VarSet) (γ1 γ2 γ2' : TyEnv)
    (hSc : ScopedStmt decls s = some d')
    (hChk : CheckStmt γ2 s = some γ2')
    (hAg : TyAgreesOn decls γ1 γ2) :
    ∃ γ1', CheckStmtList γ1 (collectCleaned s).1 = some γ1' ∧
      ((collectCleaned s).2 = false → TyAgreesOn d' γ1' γ2') := by
  induction s generalizing decls d' γ1 γ2 γ2' with
  | skip =>
    simp only [ScopedStmt, Option.some.injEq] at hSc; subst hSc
    simp only [CheckStmt, Option.some.injEq] at hChk; subst hChk
    exact ⟨γ1, rfl, fun _ => hAg⟩
  | letDecl x init =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (!decls x && exprVarsDeclared decls init) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
      simp only [CheckStmt] at hChk
      cases hTy2 : inferTy γ2 init <;> simp [hTy2] at hChk
      rename_i ty; subst hChk
      have hTy1 : inferTy γ1 init = some ty := by
        rw [inferTy_of_tyAgreesOn init hCond.2 hAg, hTy2]
      refine ⟨γ1.insert x ty, by simp [collectCleaned, CheckStmtList, CheckStmt, hTy1], ?_⟩
      intro _ y hy
      simp only [setInsert, Bool.or_eq_true, beq_iff_eq] at hy
      by_cases hEq : y = x
      · simp [TyEnv.insert, hEq]
      · rcases hy with rfl | hd
        · exact False.elim (hEq rfl)
        · simp [TyEnv.insert, hEq, hAg y hd]
    · simp [hCond] at hSc
  | assign x rhs =>
    simp only [ScopedStmt] at hSc
    by_cases hCond : (decls x && exprVarsDeclared decls rhs) = true
    · simp only [hCond, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [Bool.and_eq_true] at hCond
      simp only [CheckStmt] at hChk
      cases hx2 : γ2 x <;> simp [hx2] at hChk
      rename_i ty
      cases hr2 : inferTy γ2 rhs <;> simp [hr2] at hChk
      rename_i rty
      by_cases hEq : ty = rty
      · subst hEq; simp at hChk; subst hChk
        have hx1 : γ1 x = some ty := by rw [hAg x hCond.1, hx2]
        have hr1 : inferTy γ1 rhs = some ty := by
          rw [inferTy_of_tyAgreesOn rhs hCond.2 hAg, hr2]
        exact ⟨γ1, by simp [collectCleaned, CheckStmtList, CheckStmt, hx1, hr1], fun _ => hAg⟩
      · simp [hEq] at hChk
    · simp [hCond] at hSc
  | ret e =>
    simp only [ScopedStmt] at hSc
    by_cases he : exprVarsDeclared decls e = true
    · simp only [he, ↓reduceIte, Option.some.injEq] at hSc; subst hSc
      simp only [CheckStmt] at hChk
      cases he2 : inferTy γ2 e <;> simp [he2] at hChk
      rename_i ty; subst hChk
      have he1 : inferTy γ1 e = some ty := by
        rw [inferTy_of_tyAgreesOn e he hAg, he2]
      exact ⟨γ1, by simp [collectCleaned, CheckStmtList, CheckStmt, he1],
        fun h => by simp [collectCleaned] at h⟩
    · simp [he] at hSc
  | seq a b iha ihb =>
    simp only [ScopedStmt] at hSc
    cases haSc : ScopedStmt decls a <;> simp [haSc] at hSc
    rename_i dMid
    simp only [CheckStmt] at hChk
    cases haChk : CheckStmt γ2 a <;> simp [haChk] at hChk
    rename_i γ2Mid
    obtain ⟨γ1Mid, hList1, hAgMidFn⟩ := iha decls dMid γ1 γ2 γ2Mid haSc haChk hAg
    simp only [collectCleaned]
    by_cases haEx : (collectCleaned a).2 = true
    · simp only [haEx, ↓reduceIte]
      exact ⟨γ1Mid, hList1, fun h => by simp at h⟩
    · simp only [haEx, Bool.false_eq_true, ↓reduceIte]
      have hAgMid := hAgMidFn (Bool.eq_false_iff.mpr haEx)
      obtain ⟨γ1', hList2, hAgOut⟩ := ihb dMid d' γ1Mid γ2Mid γ2' hSc hChk hAgMid
      exact ⟨γ1', by simp [checkStmtList_append, hList1, hList2], hAgOut⟩
  | ifStmt c ts es iht ihe =>
    simp only [ScopedStmt] at hSc
    by_cases hc : exprVarsDeclared decls c = true
    · simp only [hc, ↓reduceIte] at hSc
      cases htSc : ScopedStmt decls ts <;> simp [htSc] at hSc
      rename_i dt
      cases heSc : ScopedStmt decls es <;> simp [heSc] at hSc
      rename_i de
      subst hSc
      simp only [CheckStmt] at hChk
      cases hc2 : inferTy γ2 c with
      | none => simp [hc2] at hChk
      | some tc =>
        cases tc with
        | num => simp [hc2] at hChk
        | bool =>
          cases htChk2 : CheckStmt γ2 ts <;> cases heChk2 : CheckStmt γ2 es <;>
            simp [hc2, htChk2, heChk2] at hChk
          rename_i γ2t γ2e
          subst hChk
          have hc1 : inferTy γ1 c = some .bool := by
            rw [inferTy_of_tyAgreesOn c hc hAg, hc2]
          obtain ⟨γ1t, htList1, _⟩ := iht decls dt γ1 γ2 γ2t htSc htChk2 hAg
          obtain ⟨γ1e, heList1, _⟩ := ihe decls de γ1 γ2 γ2e heSc heChk2 hAg
          have htChk1 : CheckStmt γ1 (seqFromVec (collectCleaned ts).1) = some γ1t := by
            rw [checkStmt_seqFromVec]; exact htList1
          have heChk1 : CheckStmt γ1 (seqFromVec (collectCleaned es).1) = some γ1e := by
            rw [checkStmt_seqFromVec]; exact heList1
          obtain ⟨dct, htScClean⟩ := cleanSkips_preserves_scoped ts decls dt htSc
          obtain ⟨dce, heScClean⟩ := cleanSkips_preserves_scoped es decls de heSc
          refine ⟨tyInter γ1t γ1e, ?_, ?_⟩
          · simp [collectCleaned, CheckStmtList, CheckStmt, hc1, htChk1, heChk1]
          · intro _ x hx
            have h1t := (scoped_checkStmt_preserves_declared (cleanSkips ts) decls dct γ1 γ1t
              htScClean htChk1 x hx).2
            have h1e := (scoped_checkStmt_preserves_declared (cleanSkips es) decls dce γ1 γ1e
              heScClean heChk1 x hx).2
            have h2t := (scoped_checkStmt_preserves_declared ts decls dt γ2 γ2t
              htSc htChk2 x hx).2
            have h2e := (scoped_checkStmt_preserves_declared es decls de γ2 γ2e
              heSc heChk2 x hx).2
            simp only [tyInter, h1t, h1e, h2t, h2e, hAg x hx]
    · simp [hc] at hSc

theorem cleanSkips_preserves_checkStmt_of_scoped (s : Stmt α) (decls d' : VarSet) (γ γ' : TyEnv)
    (hSc : ScopedStmt decls s = some d')
    (hChk : CheckStmt γ s = some γ') :
    ∃ γc, CheckStmt γ (cleanSkips s) = some γc := by
  obtain ⟨γc, hList, _⟩ :=
    collectCleaned_checkStmt_of_scoped s decls d' γ γ γ' hSc hChk (fun _ _ => rfl)
  exact ⟨γc, by rw [cleanSkips, checkStmt_seqFromVec]; exact hList⟩

/-- Universal Operational Soundness of hardened `opt::dce_program` (`dceHardened` =
    `cleanSkips` -> `dceStmt` -> `cleanSkips`) across ALL numeric domains `α` (`Int`, `Float`),
    ALL `ops`, ALL `env`, and ALL well-scoped, well-typed statements `s`! -/
theorem dceHardened_sound (ops : NumOps α) (decls d' : VarSet) (γ γ' : TyEnv)
    (env : Env α) (s : Stmt α)
    (hSc : ScopedStmt decls s = some d')
    (hChk : CheckStmt γ s = some γ')
    (hTyped : TypedEnv γ env) :
    runStmtIn ops env (dceHardened s) = runStmtIn ops env s := by
  unfold dceHardened
  obtain ⟨γc, hChkC⟩ := cleanSkips_preserves_checkStmt_of_scoped s decls d' γ γ' hSc hChk
  have hSim := dceStmt_sim ops (cleanSkips s) γ γc setEmpty setEmpty env env hChkC hTyped
    (fun _ _ => rfl) (fun _ _ => rfl)
  rw [← cleanSkips_sound ops env (dceStmt (cleanSkips s) setEmpty setEmpty).1] at hSim
  rw [execSim_empty_to_runStmtIn ops env env _ (cleanSkips s) hSim]
  simp only [runStmtIn, cleanSkips_sound]

/-! ## Part 3: Bit-Precise 32-Bit `BVDecide` Theorems (`Z3_T03` / `Z3_T04` Kernel Parity) -/

/-- `BVDecide` Proof 1 (`Z3_T03` / `alg_expr` `BitOr` idempotence): `(a ||| b) ||| 0 = a ||| b`. -/
theorem bv32_bitor_zero_idempotent (a b : BitVec 32) :
    ((a ||| b) ||| 0#32) = (a ||| b) := by
  bv_decide

/-- `BVDecide` Proof 2 (`Z3_T03` ECMA-262 shift-count mask bound): `(s &&& 31) < 32`. -/
theorem bv32_shl_mask5_in_bounds (s : BitVec 32) :
    (s &&& 0x1f#32) < 0x20#32 := by
  bv_decide

/-- `BVDecide` Proof 3 (`Z3_T04` left-nested `Seq` + shadowing bitvector equivalence). -/
theorem bv32_dce_left_nested_eq (a b c : BitVec 32) :
    (let x := a + b; let _dead := c * 999#32; let xShadow := x + 5#32; xShadow) =
    (let x := a + b; let xShadow := x + 5#32; xShadow) := by
  bv_decide

/-! ## Part 4: Explicit `∃` Non-Vacuity Witness Theorems -/

def countExprOps : Expr α → Nat
  | .numLit _ | .boolLit _ | .var _ => 0
  | .add a b | .sub a b | .mul a b | .divChecked a b | .eq a b =>
    1 + countExprOps a + countExprOps b
  | .ite c t e => 1 + countExprOps c + countExprOps t + countExprOps e

def countStmtNodes : Stmt α → Nat
  | .skip => 0
  | .letDecl _ e | .assign _ e | .ret e => 1 + countExprOps e
  | .seq s1 s2 => countStmtNodes s1 + countStmtNodes s2
  | .ifStmt c ts es => 1 + countExprOps c + countStmtNodes ts + countStmtNodes es

/-- Non-Vacuity Witness 1 (`constFoldStmt`):
    Satisfies `CheckStmt`, strictly reduces operation count, folds `if (2 + 3 == 5)` branch,
    and evaluates to `.ok (some (.num 42))`. -/
def witnessConstFoldProg : Stmt Int :=
  .seq (.letDecl 0 (.add (.numLit 20) (.mul (.numLit 11) (.numLit 2))))
       (.ifStmt (.eq (.add (.numLit 2) (.numLit 3)) (.numLit 5))
                (.ret (.var 0))
                (.ret (.numLit 0)))

theorem nonvacuous_constFold_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv),
      CheckStmt TyEnv.empty s = some γ' ∧
      countStmtNodes (constFoldStmt intOps s) < countStmtNodes s ∧
      runClosed intOps (constFoldStmt intOps s) = .ok (some (.num 42)) ∧
      runClosed intOps s = .ok (some (.num 42)) := by
  refine ⟨witnessConstFoldProg, _, rfl, ?_, rfl, rfl⟩
  decide

/-- Non-Vacuity Witness 2 (Left-Nested `Seq` DCE):
    `((let x0 = 10 + 5; let dead1 = 777); dead1 = 888); return x0`
    Eliminates BOTH `let dead1 = 777` AND `dead1 = 888` while keeping `let x0` across the
    left-nested `.seq`! -/
def witnessLeftNestedDceProg : Stmt Int :=
  .seq (.seq (.seq (.letDecl 0 (.add (.numLit 10) (.numLit 5)))
                   (.letDecl 1 (.numLit 777)))
             (.assign 1 (.numLit 888)))
       (.ret (.var 0))

theorem nonvacuous_left_nested_dce_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv) (d' : VarSet),
      CheckStmt TyEnv.empty s = some γ' ∧
      ScopedStmt setEmpty s = some d' ∧
      optimizeMirPhase0 intOps s = .seq (.letDecl 0 (.numLit 15)) (.ret (.var 0)) ∧
      runClosed intOps (optimizeMirPhase0 intOps s) = .ok (some (.num 15)) := by
  refine ⟨witnessLeftNestedDceProg, _, _, rfl, rfl, ?_, rfl⟩
  decide

/-- Non-Vacuity Witness 3 (`assigned_after` Declaration Preservation vs Orphan Mutant):
    `let x0 = 1; let dead = 99; x0 = 2; return x0`
    Notice `x0`'s initial value `1` is NEVER read (`live` after `let x0 = 1` is `false`!),
    yet `x0 = 2` survives (`assigned_after` is `true`!).
    Proves:
      1. `let dead = 99` IS eliminated;
      2. `let x0 = 1` IS KEPT (`ScopedStmt` holds on optimized output, returning `.num 2`);
      3. An orphan mutant that drops `let x0 = 1` fails `ScopedStmt` (`= none`) AND traps! -/
def witnessReassignedLetProg : Stmt Int :=
  .seq (.seq (.seq (.letDecl 0 (.numLit 1))
                   (.letDecl 1 (.numLit 99)))
             (.assign 0 (.numLit 2)))
       (.ret (.var 0))

def mutantOrphanAssignProg : Stmt Int :=
  .seq (.assign 0 (.numLit 2)) (.ret (.var 0))

theorem nonvacuous_assigned_after_preserves_let_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv) (d' dOpt : VarSet),
      CheckStmt TyEnv.empty s = some γ' ∧
      ScopedStmt setEmpty s = some d' ∧
      ScopedStmt setEmpty (dceFull s) = some dOpt ∧
      optimizeMirPhase0 intOps s =
        .seq (.seq (.letDecl 0 (.numLit 1)) (.assign 0 (.numLit 2))) (.ret (.var 0)) ∧
      runClosed intOps (optimizeMirPhase0 intOps s) = .ok (some (.num 2)) ∧
      ScopedStmt setEmpty mutantOrphanAssignProg = none ∧
      runClosed intOps mutantOrphanAssignProg = .trap := by
  refine ⟨witnessReassignedLetProg, _, _, _, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  decide

/-- Non-Vacuity Witness 4 (Trap Preservation on Dead Fallible `divChecked 1 0`):
    `let dead = 1 / 0; return 0` -> `dceOpt` MUST NOT erase the deterministic trap! -/
def witnessDeadTrapProg : Stmt Int :=
  .seq (.letDecl 0 (.divChecked (.numLit 1) (.numLit 0)))
       (.ret (.numLit 0))

theorem nonvacuous_dead_trap_preserved_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv),
      CheckStmt TyEnv.empty s = some γ' ∧
      runClosed intOps s = .trap ∧
      runClosed intOps (optimizeMirPhase0 intOps s) = .trap := by
  exact ⟨witnessDeadTrapProg, _, rfl, rfl, rfl⟩

/-- Non-Vacuity Witness 5 (Post-`ret` Unreachable `assign` Scope Defect in `dceOpt` vs `dceFull`):
    Mechanically proves Audit Finding 2 (`opt/mod.rs:1312-1316`):
    On `let x0 = 1; (return 0; x0 = 4 / 2)`, `dceOpt` (without `pruneAfterRet`) clears
    `assigned_after` at `ret` while leaving `x0 = 4 / 2` in the AST, deleting `let x0 = 1`
    and failing `ScopedStmt` (`= none`), whereas `dceFull` (`pruneAfterRet` + `dceStmt`)
    preserves both `ScopedStmt` (`= some _`) and exact runtime semantics! -/
def witnessPostRetImpureAssign : Stmt Int :=
  .seq (.letDecl 0 (.numLit 1))
       (.seq (.ret (.numLit 0))
             (.assign 0 (.divChecked (.numLit 4) (.numLit 2))))

theorem nonvacuous_postRet_orphan_vs_dceFull_witness :
    ∃ (s : Stmt Int) (d' dFull : VarSet),
      ScopedStmt setEmpty s = some d' ∧
      ScopedStmt setEmpty (dceOpt s) = none ∧
      ScopedStmt setEmpty (dceFull s) = some dFull ∧
      runClosed intOps (dceFull s) = .ok (some (.num 0)) := by
  exact ⟨witnessPostRetImpureAssign, _, _, rfl, rfl, rfl, rfl⟩

/-- Non-Vacuity Witness 6 (`cleanSkips` + `seqFromVec` Left-Spine Canonicalization & Post-`ret` Pruning):
    Right-associated `s1; (Skip; (s2; (Skip; (return (x0 + x1); x0 = 1 / 0))))`
    Proves simultaneously:
      1. Input satisfies `CheckStmt` and `ScopedStmt`, and is NOT in canonical left-spine form
         (`IsCanonicalLeftSpine s = false`);
      2. `cleanSkips s` flattens and left-associates the `Seq` tree into
         `.seq (.seq s1 s2) (.ret (.add (.var 0) (.var 1)))`, strips both `Skip`s, AND prunes
         the unreachable trapping `.assign 0 (.divChecked 1 0)` after `ret`;
      3. `IsCanonicalLeftSpine (cleanSkips s) = true` and `ScopedStmt` is preserved;
      4. Full `exec` outcome (both post-`Env` at live bindings and `.ok (some (.num 42))`) matches! -/
def witnessRightNestedDirtyProg : Stmt Int :=
  .seq (.letDecl 0 (.numLit 19))
       (.seq .skip
             (.seq (.letDecl 1 (.numLit 23))
                   (.seq .skip
                         (.seq (.ret (.add (.var 0) (.var 1)))
                               (.assign 0 (.divChecked (.numLit 1) (.numLit 0)))))))

theorem nonvacuous_cleanSkips_left_spine_and_prune_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv) (d' dClean : VarSet),
      CheckStmt TyEnv.empty s = some γ' ∧
      ScopedStmt setEmpty s = some d' ∧
      IsCanonicalLeftSpine s = false ∧
      IsCanonicalLeftSpine (cleanSkips s) = true ∧
      ScopedStmt setEmpty (cleanSkips s) = some dClean ∧
      cleanSkips s =
        .seq (.seq (.letDecl 0 (.numLit 19)) (.letDecl 1 (.numLit 23)))
             (.ret (.add (.var 0) (.var 1))) ∧
      runClosed intOps (cleanSkips s) = .ok (some (.num 42)) ∧
      runClosed intOps s = .ok (some (.num 42)) := by
  refine ⟨witnessRightNestedDirtyProg, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  decide

/-- Non-Vacuity Witness 7 (Hardened `dceHardened` = `cleanSkips` -> `dceStmt` -> `cleanSkips`):
    On `let x0 = 1; (return 0; x0 = 4 / 2)`, hardened `opt::dce_program` (`sources/src/opt/mod.rs:1089-1096`)
    canonicalizes to `.ret (.numLit 0)`, satisfies `IsCanonicalLeftSpine`, preserves `ScopedStmt`,
    and preserves exact runtime outcome `.ok (some (.num 0))`! -/
theorem nonvacuous_dceHardened_canonical_witness :
    ∃ (s : Stmt Int) (γ' : TyEnv) (d' dHard : VarSet),
      CheckStmt TyEnv.empty s = some γ' ∧
      ScopedStmt setEmpty s = some d' ∧
      dceHardened s = .ret (.numLit 0) ∧
      IsCanonicalLeftSpine (dceHardened s) = true ∧
      ScopedStmt setEmpty (dceHardened s) = some dHard ∧
      runClosed intOps (dceHardened s) = .ok (some (.num 0)) ∧
      runClosed intOps s = .ok (some (.num 0)) := by
  refine ⟨witnessPostRetImpureAssign, _, _, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  decide

end FableP0TeamA

/-! ## Part 5: Kernel Axiom Audit (`#print axioms`) -/

#print axioms FableP0TeamA.constFoldStmt_sound
#print axioms FableP0TeamA.constFoldStmt_float_sound
#print axioms FableP0TeamA.dceStmt_sim
#print axioms FableP0TeamA.dceOpt_sound
#print axioms FableP0TeamA.optimizeMirPhase0_sound
#print axioms FableP0TeamA.optimizeMirPhase0_float_closed_sound
#print axioms FableP0TeamA.dceFull_preserves_scoped
#print axioms FableP0TeamA.exec_seq_assoc
#print axioms FableP0TeamA.seqFromVec_sound
#print axioms FableP0TeamA.cleanSkips_sound
#print axioms FableP0TeamA.cleanSkips_float_sound
#print axioms FableP0TeamA.cleanSkips_isCanonicalLeftSpine
#print axioms FableP0TeamA.cleanSkips_preserves_scoped
#print axioms FableP0TeamA.dceHardened_isCanonicalLeftSpine
#print axioms FableP0TeamA.dceHardened_preserves_scoped
#print axioms FableP0TeamA.dceHardened_sound
#print axioms FableP0TeamA.bv32_bitor_zero_idempotent
#print axioms FableP0TeamA.bv32_shl_mask5_in_bounds
#print axioms FableP0TeamA.bv32_dce_left_nested_eq
#print axioms FableP0TeamA.nonvacuous_constFold_witness
#print axioms FableP0TeamA.nonvacuous_left_nested_dce_witness
#print axioms FableP0TeamA.nonvacuous_assigned_after_preserves_let_witness
#print axioms FableP0TeamA.nonvacuous_dead_trap_preserved_witness
#print axioms FableP0TeamA.nonvacuous_postRet_orphan_vs_dceFull_witness
#print axioms FableP0TeamA.nonvacuous_cleanSkips_left_spine_and_prune_witness
#print axioms FableP0TeamA.nonvacuous_dceHardened_canonical_witness

