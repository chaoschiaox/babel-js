/-
  Test Suite: Verified Constant Folding & Operation-Count Reduction (Zero Proof Holes)
  ====================================================================================
  Standalone Core Lean 4 (`Init` only) test suite exercising bottom-up constant folding
  across positive, negative, zero, deep-tree, and mixed variable/constant expressions.
-/

namespace VerifiedConstFoldTests

inductive Expr where
  | lit (n : Int)
  | var (x : Nat)
  | add (e1 e2 : Expr)
  deriving DecidableEq, Repr

def eval (env : Nat → Int) : Expr → Int
  | .lit n => n
  | .var x => env x
  | .add e1 e2 => eval env e1 + eval env e2

def constFold : Expr → Expr
  | .lit n => .lit n
  | .var x => .var x
  | .add e1 e2 =>
    match constFold e1, constFold e2 with
    | .lit n1, .lit n2 => .lit (n1 + n2)
    | f1, f2 => .add f1 f2

theorem eval_fold_step (env : Nat → Int) (f1 f2 : Expr) :
    eval env (match f1, f2 with
      | .lit n1, .lit n2 => .lit (n1 + n2)
      | a, b => .add a b) = eval env f1 + eval env f2 := by
  cases f1 <;> cases f2 <;> rfl

/-- Universal soundness theorem (`0` proof holes). -/
theorem constFold_sound (env : Nat → Int) (e : Expr) :
    eval env (constFold e) = eval env e := by
  induction e with
  | lit _ => rfl
  | var _ => rfl
  | add e1 e2 ih1 ih2 =>
    simp only [constFold, eval]
    rw [eval_fold_step, ih1, ih2]

/-- Counts dynamic `.add` operations remaining in an expression tree. -/
def countOps : Expr → Nat
  | .lit _ => 0
  | .var _ => 0
  | .add e1 e2 => 1 + countOps e1 + countOps e2

/-- Test 1: Simple addition `2 + 3 -> 5`. -/
theorem test1_simple : constFold (.add (.lit 2) (.lit 3)) = .lit 5 := rfl

/-- Test 2: Deep nested constants `((1 + 2) + (3 + 4)) -> 10` (0 remaining ops!). -/
def deepConst : Expr :=
  .add (.add (.lit 1) (.lit 2)) (.add (.lit 3) (.lit 4))

theorem test2_deep_folds_to_single_lit :
    constFold deepConst = .lit 10 ∧ countOps deepConst = 3 ∧ countOps (constFold deepConst) = 0 := by
  decide

/-- Test 3: Negative and zero constants `(-5 + 5) + 0 -> 0`. -/
theorem test3_neg_zero :
    constFold (.add (.add (.lit (-5)) (.lit 5)) (.lit 0)) = .lit 0 := rfl

/-- Test 4: Mixed variable + foldable subtree `(2 + 3) + x0 -> 5 + x0`. -/
def mixedExpr : Expr := .add (.add (.lit 2) (.lit 3)) (.var 0)

theorem test4_mixed_fold :
    constFold mixedExpr = .add (.lit 5) (.var 0) ∧ countOps (constFold mixedExpr) = 1 := by
  decide

theorem test4_mixed_semantics (env : Nat → Int) :
    eval env (constFold mixedExpr) = eval env mixedExpr :=
  constFold_sound env mixedExpr

/-- Test 5: Parameterized tree generator of arbitrary depth `k`. -/
def mkTree : Nat → Expr
  | 0 => .lit 1
  | k + 1 => .add (mkTree k) (mkTree k)

theorem test5_generated_tree_depth4 :
    constFold (mkTree 4) = .lit 16 ∧ countOps (constFold (mkTree 4)) = 0 := by
  decide

theorem test5_generated_all_depths (env : Nat → Int) (k : Nat) :
    eval env (constFold (mkTree k)) = eval env (mkTree k) :=
  constFold_sound env (mkTree k)

end VerifiedConstFoldTests
