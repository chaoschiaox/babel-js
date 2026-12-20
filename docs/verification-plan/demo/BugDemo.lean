/-
  Demonstration: Formal Verification Refutes Unsound Optimizations (Zero Proof Holes)
  ===================================================================================
  Instead of leaving unprovable proof holes, this file formally PROVES negation/refutation
  theorems (`∃ e, eval (buggyOpt e) ≠ eval e`) in pure Core Lean 4 (`Init` only) for three
  classic compiler optimization bugs:
    1. Reversed subtraction operands in constant folding (`n2 - n1` vs `n1 - n2`).
    2. Unsound strength reduction (`e * 0 -> 0`) erasing a division-by-zero trap in `e`.
    3. Naive Dead Code Elimination over left-nested `Seq (Seq (Assign x 1) (Assign y 2)) (Ret x)`,
       which erroneously deletes `Assign x 1` because `x` is not used in `Assign y 2`!
-/

namespace BugDemo

inductive Outcome (α : Type) where
  | ok (val : α)
  | trap
  deriving DecidableEq, Repr

@[simp]
def Outcome.bind (x : Outcome α) (f : α → Outcome β) : Outcome β :=
  match x with
  | .ok v => f v
  | .trap => .trap

/-! ## Bug 1: Reversed Operands in Subtraction Constant Folding -/

inductive SubExpr where
  | lit (n : Int)
  | sub (e1 e2 : SubExpr)
  deriving DecidableEq, Repr

def evalSub : SubExpr → Int
  | .lit n => n
  | .sub e1 e2 => evalSub e1 - evalSub e2

/-- BUGGY optimizer: computes `n2 - n1` instead of `n1 - n2`. -/
def constFoldSubBuggy : SubExpr → SubExpr
  | .lit n => .lit n
  | .sub (.lit n1) (.lit n2) => .lit (n2 - n1)
  | .sub e1 e2 => .sub (constFoldSubBuggy e1) (constFoldSubBuggy e2)

/-- FIXED optimizer: computes `n1 - n2`. -/
def constFoldSubFixed : SubExpr → SubExpr
  | .lit n => .lit n
  | .sub e1 e2 =>
    match constFoldSubFixed e1, constFoldSubFixed e2 with
    | .lit n1, .lit n2 => .lit (n1 - n2)
    | f1, f2 => .sub f1 f2

/-- Refutation theorem `(0` proof holes): `constFoldSubBuggy` violates semantic preservation on `5 - 3`. -/
theorem constFoldSubBuggy_unsound :
    ∃ e : SubExpr, evalSub (constFoldSubBuggy e) ≠ evalSub e := by
  refine ⟨.sub (.lit 5) (.lit 3), ?_⟩
  decide

theorem eval_fold_sub_step (f1 f2 : SubExpr) :
    evalSub (match f1, f2 with
      | .lit n1, .lit n2 => .lit (n1 - n2)
      | a, b => .sub a b) = evalSub f1 - evalSub f2 := by
  cases f1 <;> cases f2 <;> rfl

/-- Soundness theorem `(0` proof holes): `constFoldSubFixed` preserves semantics on ALL `SubExpr`. -/
theorem constFoldSubFixed_sound (e : SubExpr) :
    evalSub (constFoldSubFixed e) = evalSub e := by
  induction e with
  | lit _ => rfl
  | sub e1 e2 ih1 ih2 =>
    simp only [constFoldSubFixed, evalSub]
    rw [eval_fold_sub_step, ih1, ih2]

/-! ## Bug 2: Unsound `e * 0 -> 0` Erasing Division-by-Zero Traps -/

inductive DivExpr where
  | lit (n : Int)
  | mul (e1 e2 : DivExpr)
  | div (e1 e2 : DivExpr)
  deriving DecidableEq, Repr

def evalDiv : DivExpr → Outcome Int
  | .lit n => .ok n
  | .mul e1 e2 =>
    Outcome.bind (evalDiv e1) (fun v1 =>
      Outcome.bind (evalDiv e2) (fun v2 => .ok (v1 * v2)))
  | .div e1 e2 =>
    Outcome.bind (evalDiv e1) (fun v1 =>
      Outcome.bind (evalDiv e2) (fun v2 =>
        if v2 == 0 then .trap else .ok (v1 / v2)))

/-- BUGGY strength reduction: rewrites `e1 * 0 -> 0` without checking whether `e1` traps! -/
def strengthReduceBuggy : DivExpr → DivExpr
  | .mul _ (.lit 0) => .lit 0
  | .mul e1 e2 => .mul (strengthReduceBuggy e1) (strengthReduceBuggy e2)
  | .div e1 e2 => .div (strengthReduceBuggy e1) (strengthReduceBuggy e2)
  | .lit n => .lit n

/-- Refutation theorem `(0` proof holes): `(1 / 0) * 0` traps in source semantics, whereas
    `strengthReduceBuggy` silently returns `.ok 0`! -/
theorem strengthReduceBuggy_unsound :
    ∃ e : DivExpr, evalDiv (strengthReduceBuggy e) ≠ evalDiv e := by
  refine ⟨.mul (.div (.lit 1) (.lit 0)) (.lit 0), ?_⟩
  decide

/-! ## Bug 3: Naive Local-`Seq` Dead Code Elimination Breaking Left-Nested Sequences -/

inductive Stmt where
  | assign (x : Nat) (val : Int)
  | seq (s1 s2 : Stmt)
  | ret (x : Nat)
  deriving DecidableEq, Repr

def usedLocal (x : Nat) : Stmt → Bool
  | .assign _ _ => false
  | .seq s1 s2 => usedLocal x s1 || usedLocal x s2
  | .ret y => x == y

/-- BUGGY naive DCE (exact bug present in the initial Phase 0 draft):
    checks `usedLocal x rest` ONLY against the immediate sibling `rest`, ignoring variables
    used after a left-nested `.seq`! -/
def naiveDce : Stmt → Stmt
  | .assign x v => .assign x v
  | .seq (.assign x v) rest =>
    if usedLocal x rest then .seq (.assign x v) (naiveDce rest) else naiveDce rest
  | .seq s1 s2 => .seq (naiveDce s1) (naiveDce s2)
  | .ret x => .ret x

abbrev Env := Nat → Option Int

def exec (env : Env) : Stmt → Outcome (Env × Option Int)
  | .assign x v => .ok ((fun y => if y == x then some v else env y), none)
  | .seq s1 s2 =>
    Outcome.bind (exec env s1) (fun (env1, r1) =>
      match r1 with
      | some v => .ok (env1, some v)
      | none => exec env1 s2)
  | .ret x =>
    match env x with
    | some v => .ok (env, some v)
    | none => .trap

def runStmt (s : Stmt) : Outcome (Option Int) :=
  Outcome.bind (exec (fun _ => none) s) (fun (_, r) => .ok r)

/-- Counterexample program: `(x0 := 42; x1 := 7); return x0`. -/
def leftNestedProgram : Stmt :=
  .seq (.seq (.assign 0 42) (.assign 1 7)) (.ret 0)

/-- Refutation theorem `(0` proof holes): `leftNestedProgram` returns `.ok (some 42)`, whereas
    `naiveDce` deletes `x0 := 42` inside the inner `.seq` and causes `.trap`! -/
theorem naiveDce_breaks_left_nested_seq :
    runStmt leftNestedProgram = .ok (some 42) ∧
    runStmt (naiveDce leftNestedProgram) = .trap ∧
    runStmt (naiveDce leftNestedProgram) ≠ runStmt leftNestedProgram := by
  decide

end BugDemo
