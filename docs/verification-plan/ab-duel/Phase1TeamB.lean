/-
  Phase 1 Red-Team Adversarial Verification (Team B — Fable Major Agent)
  ======================================================================
  Self-contained Core Lean 4 (`Init` only, zero proof holes, zero axioms)
  mechanically proving existential refutation theorems (`∃ ..., ... ≠ ...`) for:

  1. Trap-erasing & effect-erasing/duplicating function inlining without pure-arg guards
     (`zero(arr[99]) -> 0`, `zero(print(7)) -> 0`, `dbl(print(7)) -> print(7) + print(7)`).
  2. Unboxed closure capture divergence:
     (a) Self-mutating stateful closure counter (`makeAcc(10)`);
     (b) NEW BUG (`sources/src/ir/lower.rs:959-964, 1004-1020`): `collect_captured_mutated`
         only boxes variables assigned INSIDE an `ArrowFn`, leaving outer-mutated captured
         variables (`let x = 10; let f = () => x; x = 20; return f();`) unboxed (`10 ≠ 20`).
  3. Eager `&&` / `||` evaluation & unsound right-zero annihilation (`(arr[99]==1) && false -> false`)
     diverging from ECMA-262 short-circuit trap/trace semantics.
  4. NEW BUG (`sources/src/ir/lower.rs:388-411`): `for (let i = 0; i < n; i = i + 1)`
     allocating a single pre-loop `Cell_Num` across all iterations (`333 ≠ 12` for `n = 3`).
  5. NEW FALSE NEGATIVE (`sources/src/verify/z3_smt.rs:717-742, 770-793`): `SymEncoder`
     discarding field/capture names in `AllocRecord` and `MakeClosure`, causing Z3 translation
     validation to return `UNSAT` on capture-swapped candidates that diverge at runtime.
  6. NEW BUG (`sources/src/ir/lower.rs:75-76, 751` & `interp.rs:149`): Lifted `closure_fn_1`
     colliding with user top-level `function closure_fn_1(...)`, hijacking arrow closures (`999 ≠ 42`).
-/

namespace FableP1TeamB

/-- Observable execution result with deterministic trap vs value and host `console.log` trace. -/
inductive EvalObs (α : Type) where
  | ok (val : α) (trace : List Int)
  | trap (trace : List Int)
  deriving DecidableEq, Repr

@[simp]
def EvalObs.bind (r : EvalObs α) (k : α → List Int → EvalObs β) : EvalObs β :=
  match r with
  | .ok v tr => k v tr
  | .trap tr => .trap tr

/-! ## 1. Trap-Erasing & Effect-Erasing/Duplicating Inlining Without Pure-Arg Guard -/

inductive CallExpr where
  | lit (n : Int)
  | param0
  | add (a b : CallExpr)
  | arrGet (arr : List Int) (idx : Nat)
  | printRet (msg : Int) (retVal : Int)
  | call1 (arg : CallExpr)
  deriving DecidableEq, Repr

def nthChecked : List Int → Nat → Option Int
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => nthChecked xs k

/-- Single-callee Phase 1 program: `function callee(p0) { return calleeBody; } main() { return mainExpr; }`. -/
structure InlineProg where
  calleeBody : CallExpr
  mainExpr : CallExpr
  deriving DecidableEq, Repr

def evalCallExpr (calleeBody : CallExpr) : Nat → Int → List Int → CallExpr → EvalObs Int
  | 0, _, tr, _ => .trap tr
  | fuel + 1, p0Val, tr, expr =>
    match expr with
    | .lit n => .ok n tr
    | .param0 => .ok p0Val tr
    | .add a b =>
      EvalObs.bind (evalCallExpr calleeBody fuel p0Val tr a) (fun va tr1 =>
        EvalObs.bind (evalCallExpr calleeBody fuel p0Val tr1 b) (fun vb tr2 =>
          .ok (va + vb) tr2))
    | .arrGet arr idx =>
      match nthChecked arr idx with
      | some v => .ok v tr
      | none => .trap tr
    | .printRet msg v => .ok v (tr ++ [msg])
    | .call1 arg =>
      EvalObs.bind (evalCallExpr calleeBody fuel p0Val tr arg) (fun vArg tr1 =>
        evalCallExpr calleeBody fuel vArg tr1 calleeBody)

def evalInlineProg (p : InlineProg) : EvalObs Int :=
  evalCallExpr p.calleeBody 8 0 [] p.mainExpr

def substParam0 (arg : CallExpr) : CallExpr → CallExpr
  | .lit n => .lit n
  | .param0 => arg
  | .add a b => .add (substParam0 arg a) (substParam0 arg b)
  | .arrGet arr idx => .arrGet arr idx
  | .printRet msg v => .printRet msg v
  | .call1 a => .call1 (substParam0 arg a)

/-- BUGGY inliner: substitutes `arg` into `calleeBody` WITHOUT checking `is_pure_and_trap_free(arg)`. -/
def buggyInlineNoArgGuard (calleeBody : CallExpr) : CallExpr → CallExpr
  | .call1 arg => substParam0 (buggyInlineNoArgGuard calleeBody arg) calleeBody
  | .add a b => .add (buggyInlineNoArgGuard calleeBody a) (buggyInlineNoArgGuard calleeBody b)
  | other => other

def runBuggyInline (p : InlineProg) : InlineProg :=
  { p with mainExpr := buggyInlineNoArgGuard p.calleeBody p.mainExpr }

/-- Theorem 1a: Without the pure-and-trap-free argument guard, inlining `zero(arr[99])`
    erases a deterministic out-of-bounds trap (`.ok 0 []` vs `.trap []`). -/
theorem buggy_inline_erases_oob_trap :
    ∃ p : InlineProg, evalInlineProg (runBuggyInline p) ≠ evalInlineProg p := by
  refine ⟨{ calleeBody := .lit 0, mainExpr := .call1 (.arrGet [10, 20] 99) }, ?_⟩
  decide

/-- Theorem 1b: Without the pure-arg guard, inlining `zero(printRet 7 1)` erases stdout effects,
    and inlining `dbl(printRet 7 1)` duplicates stdout effects (`[7, 7]` vs `[7]`). -/
theorem buggy_inline_corrupts_effects :
    (∃ p : InlineProg, evalInlineProg (runBuggyInline p) ≠ evalInlineProg p) ∧
    (let pDup : InlineProg := { calleeBody := .add .param0 .param0, mainExpr := .call1 (.printRet 7 1) }
     evalInlineProg (runBuggyInline pDup) = .ok 2 [7, 7] ∧ evalInlineProg pDup = .ok 2 [7]) := by
  constructor
  · refine ⟨{ calleeBody := .lit 0, mainExpr := .call1 (.printRet 7 1) }, ?_⟩
    decide
  · decide

/-! ## 2. Unboxed Closure Capture Divergence & `lower.rs:959-964` Outer-Mutation Bug -/

/-- Classic self-mutating counter `makeAcc(init)`: two sequential calls `f(d1) + f(d2)`. -/
def boxedCounterTwoCalls (init d1 d2 : Int) : Int :=
  let c1 := init + d1
  let c2 := c1 + d2
  c1 + c2

def unboxedStaleCounterTwoCalls (init d1 d2 : Int) : Int :=
  let c1 := init + d1
  let c2 := init + d2
  c1 + c2

/-- Theorem 2a: Unboxed value-copy capture diverges on stateful closure `makeAcc(10); f(3) + f(5)`. -/
theorem unboxed_counter_closure_diverges :
    ∃ init d1 d2 : Int, unboxedStaleCounterTwoCalls init d1 d2 ≠ boxedCounterTwoCalls init d1 d2 := by
  refine ⟨10, 3, 5, ?_⟩
  decide

/-- Exact AST slice for `sources/src/ir/lower.rs:959-964`:
    `let x = initVal; let f = () => { [optional x = x + innerDelta;] return x; };
     [optional x = outerAssign;] return f();` -/
structure OuterMutClosureProg where
  initVal : Int
  mutatedInsideClosure : Bool
  innerDelta : Int
  mutatedInOuterScope : Bool
  outerNewVal : Int
  deriving DecidableEq, Repr

/-- ECMA-262 lexical environment semantics: `f` observes `x`'s live binding whether `x` is
    mutated inside `f` OR mutated in the enclosing scope after `f` is created. -/
def evalEcmaLexicalClosure (p : OuterMutClosureProg) : Int :=
  let afterOuter := if p.mutatedInOuterScope then p.outerNewVal else p.initVal
  if p.mutatedInsideClosure then afterOuter + p.innerDelta else afterOuter

/-- Exact model of `babel-js` `lower.rs:158, 243, 959-964`:
    `collect_captured_mutated_in_expr` ONLY boxes `x` into `Cell_Num` when `p.mutatedInsideClosure = true`!
    When `p.mutatedInsideClosure = false`, `MakeClosure` copies `p.initVal` at creation time,
    ignoring `x = p.outerNewVal` in the outer function! -/
def evalBabelLoweredClosure (p : OuterMutClosureProg) : Int :=
  if p.mutatedInsideClosure then
    let cellAfterOuter := if p.mutatedInOuterScope then p.outerNewVal else p.initVal
    cellAfterOuter + p.innerDelta
  else
    p.initVal

/-- Theorem 2b (CONFIRMED BUG `sources/src/ir/lower.rs:959-964`):
    On `let x = 10; let f = () => x; x = 20; return f();`, `babel-js` returns `10` while
    ECMA-262 / Node.js returns `20`. -/
theorem babel_outer_mutated_closure_capture_unsound :
    ∃ p : OuterMutClosureProg,
      evalBabelLoweredClosure p ≠ evalEcmaLexicalClosure p ∧
      evalBabelLoweredClosure p = 10 ∧
      evalEcmaLexicalClosure p = 20 := by
  refine ⟨{
    initVal := 10
    mutatedInsideClosure := false
    innerDelta := 0
    mutatedInOuterScope := true
    outerNewVal := 20
  }, ?_⟩
  decide

/-! ## 3. Short-Circuit `&&` / `||` vs Eager Evaluation & Unsound Right-Zero Rewrites -/

inductive BoolMirExpr where
  | bLit (b : Bool)
  | eqArr (arr : List Int) (idx : Nat) (target : Int)
  | scAnd (lhs rhs : BoolMirExpr)
  | scOr (lhs rhs : BoolMirExpr)
  deriving DecidableEq, Repr

def evalShortCircuit (tr : List Int) : BoolMirExpr → EvalObs Bool
  | .bLit b => .ok b tr
  | .eqArr arr idx target =>
    match nthChecked arr idx with
    | some v => .ok (v == target) tr
    | none => .trap tr
  | .scAnd lhs rhs =>
    EvalObs.bind (evalShortCircuit tr lhs) (fun lv tr1 =>
      if lv then evalShortCircuit tr1 rhs else .ok false tr1)
  | .scOr lhs rhs =>
    EvalObs.bind (evalShortCircuit tr lhs) (fun lv tr1 =>
      if lv then .ok true tr1 else evalShortCircuit tr1 rhs)

/-- BUGGY eager boolean evaluator: evaluates both operands before applying `&&` / `||`. -/
def evalEagerBool (tr : List Int) : BoolMirExpr → EvalObs Bool
  | .bLit b => .ok b tr
  | .eqArr arr idx target =>
    match nthChecked arr idx with
    | some v => .ok (v == target) tr
    | none => .trap tr
  | .scAnd lhs rhs =>
    EvalObs.bind (evalEagerBool tr lhs) (fun lv tr1 =>
      EvalObs.bind (evalEagerBool tr1 rhs) (fun rv tr2 =>
        .ok (lv && rv) tr2))
  | .scOr lhs rhs =>
    EvalObs.bind (evalEagerBool tr lhs) (fun lv tr1 =>
      EvalObs.bind (evalEagerBool tr1 rhs) (fun rv tr2 =>
        .ok (lv || rv) tr2))

/-- BUGGY algebraic simplifier rewriting `e && false -> false` regardless of traps in `e`. -/
def unsoundRewriteAndFalse : BoolMirExpr → BoolMirExpr
  | .scAnd _ (.bLit false) => .bLit false
  | other => other

/-- Theorem 3: Both eager `&&`/`||` evaluation (`false && arr[99]==1`, `true || arr[99]==1`)
    and unsound left-erasing `e && false -> false` (`arr[99]==1 && false`) diverge from ECMA-262. -/
theorem eager_and_or_and_right_zero_unsound :
    (∃ e : BoolMirExpr, evalEagerBool [] e ≠ evalShortCircuit [] e) ∧
    (∃ e : BoolMirExpr, evalShortCircuit [] (.scOr (.bLit true) e) ≠ evalEagerBool [] (.scOr (.bLit true) e)) ∧
    (∃ e : BoolMirExpr, evalShortCircuit [] (unsoundRewriteAndFalse e) ≠ evalShortCircuit [] e) := by
  refine ⟨⟨.scAnd (.bLit false) (.eqArr [1, 2] 99 1), by decide⟩,
          ⟨.eqArr [1, 2] 99 1, by decide⟩,
          ⟨.scAnd (.eqArr [1, 2] 99 1) (.bLit false), by decide⟩⟩

/-! ## 4. NEW BUG (`lower.rs:388-411`): `for (let i = ...)` Shared Closure Cell Aliasing -/

/-- ES2015 per-iteration `for (let i = 0; i < n; i = i + 1)` creates a distinct lexical binding
    per iteration (`[0, 1, ..., n-1]`). -/
def es2015ForLetCaptures (n : Nat) : List Nat :=
  List.range n

/-- `babel-js` `lower.rs:388-411` lowers `let i = 0` once before `MirStmt::While`, so when `i`
    is boxed into a single `Cell_Num`, all `n` closures read the post-loop value `n`! -/
def babelSharedCellForLetCaptures (n : Nat) : List Nat :=
  List.replicate n n

def weightedChecksum : List Nat → Nat
  | [a, b, c] => a * 100 + b * 10 + c
  | _ => 0

/-- Theorem 4 (CONFIRMED BUG `sources/src/ir/lower.rs:388-411`):
    For `n = 3`, ES2015 / Node.js evaluates `fns[0]()*100 + fns[1]()*10 + fns[2]()` to `12`,
    whereas `babel-js` evaluates it to `333`. -/
theorem for_let_shared_cell_diverges :
    ∃ n : Nat,
      babelSharedCellForLetCaptures n ≠ es2015ForLetCaptures n ∧
      weightedChecksum (babelSharedCellForLetCaptures n) = 333 ∧
      weightedChecksum (es2015ForLetCaptures n) = 12 := by
  refine ⟨3, ?_⟩
  decide

/-! ## 5. NEW FALSE NEGATIVE (`z3_smt.rs:717-742, 770-793`): `MakeClosure`/`AllocRecord` Label Erasure -/

/-- `MakeClosure` expression capturing `(fieldName, varValue)` pairs for `subEnv(__env) = cap_a - cap_b`. -/
structure ClosureAllocCandidate where
  funcName : String
  envRecord : String
  captures : List (String × Int)
  deriving DecidableEq, Repr

/-- Exact model of `SymEncoder::encode_expr` on `MirExpr::MakeClosure` (`z3_smt.rs:770-793`):
    projects ONLY `funcName` and `captures.map Prod.snd`, discarding capture field names and `envRecord`! -/
def z3SymEncodeMakeClosure (c : ClosureAllocCandidate) : String × List Int :=
  (c.funcName, c.captures.map Prod.snd)

def lookupField (k : String) : List (String × Int) → Int
  | [] => 0
  | (k', v) :: rest => if k == k' then v else lookupField k rest

/-- Runtime semantics (`interp.rs:593-595`): binds captures by field name and computes `cap_a - cap_b`. -/
def evalSubClosure (c : ClosureAllocCandidate) : Int :=
  lookupField "cap_a" c.captures - lookupField "cap_b" c.captures

/-- Theorem 5 (CONFIRMED FALSE NEGATIVE `sources/src/verify/z3_smt.rs:770-793`):
    There exist `orig` and `cand` such that `z3_smt.rs` produces the IDENTICAL SMT term
    (`z3SymEncodeMakeClosure orig = z3SymEncodeMakeClosure cand`, yielding `UNSAT`), while
    runtime execution diverges (`10 - 3 = 7` vs `3 - 10 = -7`)! -/
theorem z3_make_closure_label_erasure_false_negative :
    ∃ orig cand : ClosureAllocCandidate,
      z3SymEncodeMakeClosure orig = z3SymEncodeMakeClosure cand ∧
      evalSubClosure orig ≠ evalSubClosure cand := by
  refine ⟨
    { funcName := "closure_fn_0", envRecord := "Env_Clo_0", captures := [("cap_a", 10), ("cap_b", 3)] },
    { funcName := "closure_fn_0", envRecord := "Env_Tampered", captures := [("cap_b", 10), ("cap_a", 3)] },
    ?_
  ⟩
  decide

/-! ## 6. NEW BUG (`lower.rs:75-76, 751` & `interp.rs:149`): Lifted Closure Function Hijacking -/

/-- `lower_all` emits `lifted_functions ++ top_functions`, and `interp.rs:149` builds `fn_map`
    with last-write-wins semantics (`top_functions` overwrite colliding `lifted_functions`). -/
def lookupFnLastWins (name : String) (fns : List (String × Int)) : Option Int :=
  fns.foldl (fun acc (fnName, retVal) => if fnName == name then some retVal else acc) none

def runMirArrowZeroArg (arrowRet : Int) (userTopFns : List (String × Int)) : Option Int :=
  let lifted := [("closure_fn_1", arrowRet)]
  let allMirFns := lifted ++ userTopFns
  lookupFnLastWins "closure_fn_1" allMirFns

/-- Theorem 6 (CONFIRMED BUG `lower.rs:75-76, 751` & `interp.rs:149`):
    When user code defines `function closure_fn_1(...): number { return 999; }`, `() => 42`
    evaluates to `some 999` in `JS-MIR` instead of `some 42` (`Node.js`). -/
theorem lifted_closure_name_collision_hijacks_arrow :
    ∃ (arrowRet : Int) (userTopFns : List (String × Int)),
      runMirArrowZeroArg arrowRet userTopFns ≠ some arrowRet ∧
      runMirArrowZeroArg arrowRet userTopFns = some 999 := by
  refine ⟨42, [("closure_fn_1", 999), ("main", 0)], ?_⟩
  decide

#print axioms buggy_inline_erases_oob_trap
#print axioms buggy_inline_corrupts_effects
#print axioms unboxed_counter_closure_diverges
#print axioms babel_outer_mutated_closure_capture_unsound
#print axioms eager_and_or_and_right_zero_unsound
#print axioms for_let_shared_cell_diverges
#print axioms z3_make_closure_label_erasure_false_negative
#print axioms lifted_closure_name_collision_hijacks_arrow

end FableP1TeamB
