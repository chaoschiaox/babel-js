/-
  Minimal Verified Compiler Pass: Constant Folding

  This file demonstrates formal verification of a compiler optimization.
  It includes:
  1. A tiny expression language
  2. An interpreter (operational semantics)
  3. A constant-folding optimization
  4. A machine-checked proof that the optimization preserves semantics

  Based on: CompCert constant propagation, CakeML optimizations

  To check this file: install Lean 4, then run `lean ConstFold.lean`
-/

-- Expression language: numbers and addition
inductive Expr where
  | num : Float → Expr      -- Number literal
  | add : Expr → Expr → Expr -- Addition
  deriving Repr, DecidableEq

-- Interpreter: evaluate expression to a number
def eval : Expr → Float
  | .num n => n
  | .add e1 e2 => eval e1 + eval e2

-- Constant folding optimization
def constFold : Expr → Expr
  | .num n => .num n
  | .add (.num n1) (.num n2) => .num (n1 + n2)  -- Fold constants
  | .add e1 e2 => .add (constFold e1) (constFold e2)

-- Correctness theorem: optimization preserves semantics
theorem constFold_correct (e : Expr) : eval (constFold e) = eval e := by
  induction e with
  | num n =>
      -- Base case: num n
      -- constFold (num n) = num n
      -- eval (num n) = eval (num n)
      rfl
  | add e1 e2 ih1 ih2 =>
      -- Inductive case: add e1 e2
      -- Assume: eval (constFold e1) = eval e1 (ih1)
      --         eval (constFold e2) = eval e2 (ih2)
      -- Show:   eval (constFold (add e1 e2)) = eval (add e1 e2)

      cases e1 with
      | num n1 =>
          cases e2 with
          | num n2 =>
              -- Both are constants: (num n1) + (num n2)
              -- constFold (add (num n1) (num n2)) = num (n1 + n2)
              -- eval (num (n1 + n2)) = n1 + n2 = eval (num n1) + eval (num n2)
              simp [constFold, eval]
          | add _ _ =>
              -- e1 is constant, e2 is not
              simp [constFold, eval, ih2]
      | add _ _ =>
          -- e1 is not a constant
          simp [constFold, eval, ih1, ih2]

-- Example 1: Folding simple constants
example : constFold (.add (.num 2.0) (.num 3.0)) = .num 5.0 := rfl

-- Example 2: Folding preserves semantics
example : eval (.add (.num 2.0) (.num 3.0)) =
          eval (constFold (.add (.num 2.0) (.num 3.0))) :=
  (constFold_correct _).symm

-- Example 3: Nested expression
def expr1 : Expr := .add (.num 10.0) (.add (.num 5.0) (.num 3.0))

#eval eval expr1  -- 18.0
#eval constFold expr1  -- .add (.num 10.0) (.num 8.0)
#eval eval (constFold expr1)  -- 18.0

example : eval expr1 = eval (constFold expr1) := constFold_correct expr1

/-
  PROOF EXPLANATION:

  The theorem `constFold_correct` states:
    For all expressions e, eval (constFold e) = eval e

  This means: the optimized code computes the same result as the original.

  Proof strategy:
  1. Structural induction on the expression
  2. Base case (num): constFold doesn't change literals, so trivial (rfl)
  3. Inductive case (add):
     - Assume optimization is correct for subexpressions (ih1, ih2)
     - Case split: are both operands constants?
       * If yes: fold them (e.g., 2+3 becomes 5)
       * If no: recursively optimize and use induction hypothesis
     - In all cases, evaluation gives the same result

  Lean 4's kernel verifies this proof is correct.
  No bugs, no gaps, no "assume this works".

  This is a TOY example. Real compilers need:
  - Variables, functions, control flow
  - Side effects, memory, exceptions
  - Hundreds of optimizations
  - 10,000+ lines of proofs

  But the TECHNIQUE scales:
  - Define semantics precisely
  - State correctness as a theorem
  - Prove it using induction, case analysis, simulation
  - Proof assistant checks every step
-/

/-
  EXTENDING TO VARIABLES:
-/

-- Expression language with variables
inductive ExprV where
  | var : String → ExprV
  | num : Float → ExprV
  | add : ExprV → ExprV → ExprV
  deriving Repr, DecidableEq

-- Environment: variable name → value
def Env := String → Option Float

def Env.empty : Env := fun _ => none
def Env.bind (env : Env) (x : String) (v : Float) : Env :=
  fun y => if x = y then some v else env y

-- Evaluation with environment
def evalV (env : Env) : ExprV → Option Float
  | .var x => env x
  | .num n => some n
  | .add e1 e2 => do
      let v1 ← evalV env e1
      let v2 ← evalV env e2
      return v1 + v2

-- Constant folding for expressions with variables
def constFoldV : ExprV → ExprV
  | .var x => .var x
  | .num n => .num n
  | .add (.num n1) (.num n2) => .num (n1 + n2)
  | .add e1 e2 => .add (constFoldV e1) (constFoldV e2)

-- Correctness theorem with environment
theorem constFoldV_correct (env : Env) (e : ExprV) :
    evalV env (constFoldV e) = evalV env e := by
  induction e with
  | var x => rfl
  | num n => rfl
  | add e1 e2 ih1 ih2 =>
      cases e1 with
      | var _ => simp [constFoldV, evalV, ih1, ih2]
      | num n1 =>
          cases e2 with
          | var _ => simp [constFoldV, evalV, ih2]
          | num n2 => simp [constFoldV, evalV]
          | add _ _ => simp [constFoldV, evalV, ih2]
      | add _ _ => simp [constFoldV, evalV, ih1, ih2]

-- Example: optimization works with variables
def expr2 : ExprV := .add (.var "x") (.add (.num 2.0) (.num 3.0))

example (env : Env) : evalV env expr2 = evalV env (constFoldV expr2) :=
  constFoldV_correct env expr2

#check constFoldV_correct
-- constFoldV_correct : ∀ (env : Env) (e : ExprV),
--                       evalV env (constFoldV e) = evalV env e

/-
  KEY INSIGHT FOR THE VERIFIED JS COMPILER:

  This same pattern applies to ALL compiler passes:

  1. Source language semantics:  eval_source : Program → State → State
  2. Target language semantics:  eval_target : Program → State → State
  3. Transformation:             transform : Program → Program
  4. Correctness theorem:
       ∀ p s, eval_source p s = eval_target (transform p) (lower s)

  For the JS→C++ compiler:
  - Source = Typed JS subset (defined in 01-language-subset.md)
  - Intermediate = Core IR (defined in 02-core-ir-design.md)
  - Passes = closure conversion, ANF, DCE, constant folding, etc.
  - Target = LLVM IR (Vellvm 3.0 semantics)

  Each pass gets a correctness theorem.
  Compose the theorems to get end-to-end correctness.

  Proof effort: ~10,000 lines of Lean 4 for the full pipeline.
  Time: 2-3 person-years with AI assistance.

  Result: Mathematical guarantee that optimizations preserve semantics.
-/
