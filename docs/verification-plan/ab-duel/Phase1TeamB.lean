/-
  Phase 1 Red-Team Adversarial Verification (Team B — Fable Major Agent)
  ======================================================================
  Self-contained Core Lean 4 (`Init` only, zero proof holes, zero axioms)
  mechanically proving 16 existential refutation theorems (`∃ ..., ... ≠ ...`)
  across Phase 1 threat vectors, live `frontend/` + `ir/lower.rs` edge-case bugs,
  and `JsMirRefinement.lean` (§1) / `Phase1TeamA.lean` formal boundary gaps:

  1. Trap-erasing & effect-erasing/duplicating function inlining without pure-arg guards
     (`opt/mod.rs:875`: `zero(arr[99]) -> 0`, `zero(print(7)) -> 0`, `dbl(print(7)) -> print(7)+print(7)`).
  2. Unboxed closure capture divergence:
     (a) Self-mutating stateful closure counter (`makeAcc(10)`) refuting read-only value-copy
         capture (`JsMirRefinement.lean:52-56`) when mutation is present;
     (b) Inner-only mutation analysis (`lower.rs:931-939` regression guard): boxing only variables
         assigned inside an `ArrowFn` leaves outer-mutated captures (`let x = 10; let f = () => x;
         x = 20; return f();`) stale (`10 ≠ 20`).
  3. Eager `&&` / `||` evaluation & unsound right-zero annihilation (`(arr[99]==1) && false -> false`)
     diverging from ECMA-262 short-circuit trap/trace semantics (`opt/mod.rs:360-363`).
  4. LIVE BUG (`sources/src/ir/lower.rs:403-427`): `for (let i = 0; i < n; i = i + 1)`
     allocating a single pre-loop `Cell_Num` across all iterations (`333 ≠ 12` for `n = 3`).
  5. Label-erased SMT `MakeClosure` / `AllocRecord` UF encoding (`z3_smt.rs:757-771, 815-829`
     regression guard): omitting capture field names equates capture-swapped closures (`7 ≠ -7`).
  6. LIVE BUG (`sources/src/ir/lower.rs:64-68, 94-95, 766` & `sources/src/ir/interp.rs:158`):
     Lifted `closure_fn_1` colliding with user top-level `function closure_fn_1(...)`, hijacking
     arrow closures (`999 ≠ 42`).
  7. NEW LIVE BUG (`sources/src/ir/lower.rs:126, 647-664`): `JsExpr::RecordLit` reorders
     unevaluated field-initializer `MirExpr`s into canonical schema order without temporary
     let-bindings, reversing stateful side effects (`12 ≠ 21`) and leaking post-trap `console.log`
     output before an earlier field's OOB trap (`.trap [7] ≠ .trap []`).
  8. NEW LIVE BUG (`sources/src/frontend/typecheck.rs:204-239` & `sources/src/ir/lower.rs:252-293`):
     Missing ECMA-262 §14.2.2 Temporal Dead Zone (TDZ) hoisting on block-scoped `let`/`const`
     shadowing (`let x = 10; { let y = x; let x = 99; return y + x; }` evaluates to `some 109`
     in `babel-js` vs TDZ `ReferenceError` `none` in `Node.js`).
  9. NEW LIVE BUG (`sources/src/ir/lower.rs:72-74, 156-169, 740-752`): User `type Cell_Num = ...`
     or `type Env_Empty = ...` registered before `ensure_cell_record` / `ensure_empty_env_record`
     poisons `self.records`, omitting `"value"` and crashing boxed closure variable reads (`none ≠ some 10`).
  10. NEW LIVE BUG (`sources/src/frontend/typecheck.rs:16-24` & `sources/src/ir/lower.rs:116-125,
      253-255, 639-645`): Structural compatibility between distinct named aliases (`Point` vs `Vec2`)
      combined with hint-ignoring `RecordLit` lowering emits `Let v_p: Rec_Vec2 = AllocRecord("Point")`,
      accepted by `typecheck.rs` (`true`) but rejected by nominal C++20/C# 13 compilation (`false`).
  11. NEW LIVE BUG (`sources/src/frontend/parser.rs:458-475`): Syntax-directed `console.log(e);`
      and `obj.push(e);` statement parsing hijacks lexical `let console = { log: ... }` closures
      (`(0, [42]) ≠ (42, [])`) and falsely rejects `{ push: (x: number) => void }` record methods.
  12. NEW LIVE BUG (`sources/src/frontend/lexer.rs:147-149, 245-265`): Raw byte-indexed operator
      lookahead (`&src[i..i+2]` after `&src[i..i+3]`) on 3-byte UTF-8 input (`"€ "`) slices a
      UTF-8 continuation byte (`false ≠ true`), panicking instead of returning `Err`.
  13. METATHEORY BOUNDARY GAP (`Phase1TeamA.lean:1674-1678` & `JsMirRefinement.lean:225-228`):
      Without `hNoFuel`, inlining a pure function at the call-depth limit `fuel = 0` (`interp.rs:293`)
      turns `.outOfFuel` (`overflowed`) into `.ok v []` (`exited 0`), violating BOTH exact equality
      AND Rattle's asymmetric `rattleRefines spec tgt` relation (`false ≠ true`).
  14. METATHEORY MODEL GAP (`Phase1TeamA.lean:856-858` vs `interp.rs:697` / ECMA-262):
      `MirExpr.strLen` in `Phase1TeamA.lean` counts Unicode scalar values (`String.length = 1` on
      astral `U+1F600`) whereas ECMA-262, `Node.js`, `JS-MIR`, `C++20`, and `C# 13` count
      UTF-16 code units (`2 ≠ 1`).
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

/-! ## 2. Unboxed Closure Capture Divergence (Self-Mutation & Outer-Mutation Regression Guard) -/

/-- Classic self-mutating counter `makeAcc(init)`: two sequential calls `f(d1) + f(d2)`. -/
def boxedCounterTwoCalls (init d1 d2 : Int) : Int :=
  let c1 := init + d1
  let c2 := c1 + d2
  c1 + c2

def unboxedStaleCounterTwoCalls (init d1 d2 : Int) : Int :=
  let c1 := init + d1
  let c2 := init + d2
  c1 + c2

/-- Theorem 2a: Unboxed value-copy capture (`JsMirRefinement.lean:52`) diverges on stateful
    closure `makeAcc(10); f(3) + f(5)` (`28 ≠ 31`). -/
theorem unboxed_counter_closure_diverges :
    ∃ init d1 d2 : Int, unboxedStaleCounterTwoCalls init d1 d2 ≠ boxedCounterTwoCalls init d1 d2 := by
  refine ⟨10, 3, 5, ?_⟩
  decide

/-- AST slice for outer-scope post-capture mutation (`lower.rs:931-939` regression guard):
    `let x = initVal; let f = () => { [optional x = x + innerDelta;] return x; };
     [optional x = outerNewVal;] return f();` -/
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

/-- Defective inner-only boxing analysis: boxes `x` into `Cell_Num` ONLY when
    `p.mutatedInsideClosure = true`, copying stale `p.initVal` when `x` is mutated only outside `f`. -/
def evalBabelLoweredClosure (p : OuterMutClosureProg) : Int :=
  if p.mutatedInsideClosure then
    let cellAfterOuter := if p.mutatedInOuterScope then p.outerNewVal else p.initVal
    cellAfterOuter + p.innerDelta
  else
    p.initVal

/-- Theorem 2b: Inner-only capture-mutation analysis returns `10` on
    `let x = 10; let f = () => x; x = 20; return f();` while ECMA-262 returns `20`. -/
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

/-! ## 4. LIVE BUG (`sources/src/ir/lower.rs:403-427`): `for (let i = ...)` Shared Closure Cell Aliasing -/

/-- ES2015 per-iteration `for (let i = 0; i < n; i = i + 1)` creates a distinct lexical binding
    per iteration (`[0, 1, ..., n-1]`). -/
def es2015ForLetCaptures (n : Nat) : List Nat :=
  List.range n

/-- `babel-js` `lower.rs:403-427` lowers `let i = 0` once before `MirStmt::While`, so when `i`
    is boxed into a single `Cell_Num`, all `n` closures read the post-loop value `n`! -/
def babelSharedCellForLetCaptures (n : Nat) : List Nat :=
  List.replicate n n

def weightedChecksum : List Nat → Nat
  | [a, b, c] => a * 100 + b * 10 + c
  | _ => 0

/-- Theorem 4 (LIVE BUG `sources/src/ir/lower.rs:403-427`):
    For `n = 3`, ES2015 / Node.js evaluates `fns[0]()*100 + fns[1]()*10 + fns[2]()` to `12`,
    whereas `babel-js` evaluates it to `333`. -/
theorem for_let_shared_cell_diverges :
    ∃ n : Nat,
      babelSharedCellForLetCaptures n ≠ es2015ForLetCaptures n ∧
      weightedChecksum (babelSharedCellForLetCaptures n) = 333 ∧
      weightedChecksum (es2015ForLetCaptures n) = 12 := by
  refine ⟨3, ?_⟩
  decide

/-! ## 5. SMT `MakeClosure`/`AllocRecord` Label-Erasure False Negative (`z3_smt.rs:815-829` Guard) -/

/-- `MakeClosure` expression capturing `(fieldName, varValue)` pairs for `subEnv(__env) = cap_a - cap_b`. -/
structure ClosureAllocCandidate where
  funcName : String
  envRecord : String
  captures : List (String × Int)
  deriving DecidableEq, Repr

/-- Unsound label-erased UF encoding of `MirExpr::MakeClosure`: projects ONLY `funcName` and
    `captures.map Prod.snd`, discarding capture field names and `envRecord`. -/
def z3SymEncodeMakeClosure (c : ClosureAllocCandidate) : String × List Int :=
  (c.funcName, c.captures.map Prod.snd)

def lookupField (k : String) : List (String × Int) → Int
  | [] => 0
  | (k', v) :: rest => if k == k' then v else lookupField k rest

/-- Runtime semantics (`interp.rs:604-608`): binds captures by field name and computes `cap_a - cap_b`. -/
def evalSubClosure (c : ClosureAllocCandidate) : Int :=
  lookupField "cap_a" c.captures - lookupField "cap_b" c.captures

/-- Theorem 5: Label-erased `MakeClosure` SMT encoding produces identical terms (`UNSAT`) on
    capture-swapped candidates that diverge at runtime (`10 - 3 = 7` vs `3 - 10 = -7`). -/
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

/-! ## 6. LIVE BUG (`lower.rs:64-68, 94-95, 766` & `interp.rs:158`): Lifted Closure Function Hijacking -/

/-- `lower_all` emits `lifted_functions ++ top_functions`, and `interp.rs:158` builds `fn_map`
    with last-write-wins semantics (`top_functions` overwrite colliding `lifted_functions`). -/
def lookupFnLastWins (name : String) (fns : List (String × Int)) : Option Int :=
  fns.foldl (fun acc (fnName, retVal) => if fnName == name then some retVal else acc) none

def runMirArrowZeroArg (arrowRet : Int) (userTopFns : List (String × Int)) : Option Int :=
  let lifted := [("closure_fn_1", arrowRet)]
  let allMirFns := lifted ++ userTopFns
  lookupFnLastWins "closure_fn_1" allMirFns

/-- Theorem 6 (LIVE BUG `sources/src/ir/lower.rs:64-68, 94-95, 766` & `interp.rs:158`):
    When user code defines `function closure_fn_1(...): number { return 999; }`, `() => 42`
    evaluates to `some 999` in `JS-MIR` instead of `some 42` (`Node.js`). -/
theorem lifted_closure_name_collision_hijacks_arrow :
    ∃ (arrowRet : Int) (userTopFns : List (String × Int)),
      runMirArrowZeroArg arrowRet userTopFns ≠ some arrowRet ∧
      runMirArrowZeroArg arrowRet userTopFns = some 999 := by
  refine ⟨42, [("closure_fn_1", 999), ("main", 0)], ?_⟩
  decide

/-! ## 7. NEW LIVE BUG (`sources/src/ir/lower.rs:126, 647-664`): `RecordLit` Field Reordering -/

/-- Effectful/trapping field initializer expressions inside `JsExpr::RecordLit`. -/
inductive RecInitExpr where
  | lit (n : Int)
  | incCounter
  | oobTrap
  | logRet (msg : Int) (val : Int)
  deriving DecidableEq, Repr

/-- Evaluates a single `RecInitExpr` over `(counterState, stdoutTrace)`. -/
def stepRecInit (cnt : Int) (tr : List Int) : RecInitExpr → EvalObs (Int × Int)
  | .lit n => .ok (n, cnt) tr
  | .incCounter => .ok (cnt + 1, cnt + 1) tr
  | .oobTrap => .trap tr
  | .logRet msg val => .ok (val, cnt) (tr ++ [msg])

def evalFieldList (cnt : Int) (tr : List Int) :
    List (String × RecInitExpr) → EvalObs (List (String × Int) × Int)
  | [] => .ok ([], cnt) tr
  | (fname, fexpr) :: rest =>
    EvalObs.bind (stepRecInit cnt tr fexpr) (fun (v, cnt1) tr1 =>
      EvalObs.bind (evalFieldList cnt1 tr1 rest) (fun (restFields, cnt2) tr2 =>
        .ok ((fname, v) :: restFields, cnt2) tr2))

/-- ECMA-262 §13.2.5.5 (`Node.js`): evaluates object literal fields strictly in source syntax order. -/
def evalRecordLitEcma (fields : List (String × RecInitExpr)) : EvalObs Int :=
  EvalObs.bind (evalFieldList 0 [] fields) (fun (vals, _) tr =>
    .ok (lookupField "a" vals * 10 + lookupField "b" vals) tr)

/-- Exact model of `babel-js` `lower.rs:647-664`: reorders unevaluated `MirExpr`s to match
    `schemaOrder` (`["a", "b"]` from `type Pair = { a, b }` or `lower.rs:126` `sort_by`) BEFORE evaluation! -/
def reorderUnevaluatedFields (schemaOrder : List String)
    (fields : List (String × RecInitExpr)) : List (String × RecInitExpr) :=
  schemaOrder.filterMap (fun sf => fields.find? (fun (k, _) => k == sf))

def evalRecordLitBabel (schemaOrder : List String)
    (fields : List (String × RecInitExpr)) : EvalObs Int :=
  evalRecordLitEcma (reorderUnevaluatedFields schemaOrder fields)

/-- Theorem 7 (NEW LIVE BUG `sources/src/ir/lower.rs:126, 647-664`):
    1. On `{ b: inc(), a: inc() }`, `Node.js` returns `.ok 21 []` (`b=1, a=2`) while `babel-js`
       returns `.ok 12 []` (`a=1, b=2`).
    2. On `{ b: arr[99], a: logRet(7, 0) }`, `Node.js` traps immediately (`.trap []`) while
       `babel-js` prints `7` before trapping (`.trap [7]`). -/
theorem record_lit_field_reorder_corrupts_effects_and_traps :
    (∃ fields : List (String × RecInitExpr),
      evalRecordLitBabel ["a", "b"] fields = .ok 12 [] ∧
      evalRecordLitEcma fields = .ok 21 [] ∧
      evalRecordLitBabel ["a", "b"] fields ≠ evalRecordLitEcma fields) ∧
    (∃ fields : List (String × RecInitExpr),
      evalRecordLitBabel ["a", "b"] fields = .trap [7] ∧
      evalRecordLitEcma fields = .trap [] ∧
      evalRecordLitBabel ["a", "b"] fields ≠ evalRecordLitEcma fields) := by
  refine ⟨⟨[("b", .incCounter), ("a", .incCounter)], by decide⟩,
          ⟨[("b", .oobTrap), ("a", .logRet 7 0)], by decide⟩⟩

/-! ## 8. NEW LIVE BUG (`typecheck.rs:204-239` & `lower.rs:252-293`): Missing Block-Scope TDZ -/

inductive TdzExpr where
  | lit (n : Int)
  | var (name : String)
  | add (a b : TdzExpr)
  deriving DecidableEq, Repr

inductive TdzStmt where
  | letDecl (name : String) (init : TdzExpr)
  | ret (e : TdzExpr)
  deriving DecidableEq, Repr

inductive BindingState where
  | uninitTdz
  | ready (v : Int)
  deriving DecidableEq, Repr

def lookupLexState (x : String) : List (List (String × BindingState)) → Option BindingState
  | [] => none
  | frame :: outer =>
    match frame.find? (fun (k, _) => k == x) with
    | some (_, st) => some st
    | none => lookupLexState x outer

def evalTdzExpr (scopes : List (List (String × BindingState))) : TdzExpr → Option Int
  | .lit n => some n
  | .var x =>
    match lookupLexState x scopes with
    | some (.ready v) => some v
    | _ => none
  | .add a b =>
    match evalTdzExpr scopes a, evalTdzExpr scopes b with
    | some va, some vb => some (va + vb)
    | _, _ => none

def collectBlockDecls : List TdzStmt → List (String × BindingState)
  | [] => []
  | .letDecl name _ :: rest => (name, .uninitTdz) :: collectBlockDecls rest
  | .ret _ :: rest => collectBlockDecls rest

def updateTopFrame (name : String) (v : Int) : List (String × BindingState) → List (String × BindingState)
  | [] => [(name, .ready v)]
  | (k, st) :: rest => if k == name then (k, .ready v) :: rest else (k, st) :: updateTopFrame name v rest

def execBlockStmts (hoistTdz : Bool) (frame : List (String × BindingState))
    (outer : List (List (String × BindingState))) : List TdzStmt → Option Int
  | [] => none
  | .letDecl name init :: rest =>
    match evalTdzExpr (frame :: outer) init with
    | none => none
    | some v =>
      let frame' := if hoistTdz then updateTopFrame name v frame else (name, .ready v) :: frame
      execBlockStmts hoistTdz frame' outer rest
  | .ret e :: _ => evalTdzExpr (frame :: outer) e

/-- ECMA-262 §14.2.2 (`Node.js`): hoists all block `let`/`const` names as `.uninitTdz` on entry. -/
def evalEcmaBlockWithOuterX (outerX : Int) (block : List TdzStmt) : Option Int :=
  execBlockStmts true (collectBlockDecls block) [[("x", .ready outerX)]] block

/-- `babel-js` (`typecheck.rs:210-238`, `lower.rs:253-292`): starts block with empty frame `[]`,
    so references to `x` before `let x = ...` silently bind to `outerX` instead of faulting! -/
def evalBabelBlockWithOuterX (outerX : Int) (block : List TdzStmt) : Option Int :=
  execBlockStmts false [] [[("x", .ready outerX)]] block

/-- Theorem 8 (NEW LIVE BUG `sources/src/frontend/typecheck.rs:204-239` & `lower.rs:252-293`):
    Both `{ let y = x; let x = 99; return y + x; }` and `{ let x = x + 1; return x; }` under
    outer `let x = 10` fault with TDZ `ReferenceError` (`none`) in `Node.js`, but evaluate to
    `some 109` and `some 11` in `babel-js`! -/
theorem missing_tdz_block_shadowing_diverges :
    (∃ blk : List TdzStmt,
      evalBabelBlockWithOuterX 10 blk = some 109 ∧
      evalEcmaBlockWithOuterX 10 blk = none ∧
      evalBabelBlockWithOuterX 10 blk ≠ evalEcmaBlockWithOuterX 10 blk) ∧
    (∃ blk : List TdzStmt,
      evalBabelBlockWithOuterX 10 blk = some 11 ∧
      evalEcmaBlockWithOuterX 10 blk = none ∧
      evalBabelBlockWithOuterX 10 blk ≠ evalEcmaBlockWithOuterX 10 blk) := by
  refine ⟨⟨[.letDecl "y" (.var "x"), .letDecl "x" (.lit 99), .ret (.add (.var "y") (.var "x"))], by decide⟩,
          ⟨[.letDecl "x" (.add (.var "x") (.lit 1)), .ret (.var "x")], by decide⟩⟩

/-! ## 9. NEW LIVE BUG (`lower.rs:72-74, 156-169, 740-752`): `Cell_<T>` / `Env_Empty` Schema Poisoning -/

structure RecordSchema where
  name : String
  fields : List String
  deriving DecidableEq, Repr

def registerRecordIfAbsent (schemas : List RecordSchema) (s : RecordSchema) : List RecordSchema :=
  if schemas.any (fun r => r.name == s.name) then schemas else schemas ++ [s]

/-- Exact model of `lower_all` (`lower.rs:72-74` followed by `ensure_cell_record` at `lower.rs:156-169`):
    registers user `type` aliases first, then conditionally inserts `Cell_Num { fields: ["value"] }`
    only if `"Cell_Num"` is absent, then checks if `"Cell_Num"` provides `"value"` for closure boxing. -/
def boxedCellReadSucceeds (userAliases : List RecordSchema) (initVal : Int) : Option Int :=
  let afterUser := userAliases.foldl registerRecordIfAbsent []
  let afterCell := registerRecordIfAbsent afterUser { name := "Cell_Num", fields := ["value"] }
  match afterCell.find? (fun r => r.name == "Cell_Num") with
  | some schema => if schema.fields.elem "value" then some initVal else none
  | none => none

/-- Theorem 9 (NEW LIVE BUG `sources/src/ir/lower.rs:72-74, 156-169`):
    A user `type Cell_Num = { bogus: boolean };` poisons `self.records["Cell_Num"]`, causing
    `ensure_cell_record` to skip inserting `"value"` (`none ≠ some 10`). -/
theorem cell_record_alias_poisoning_corrupts_schema :
    ∃ (userAliases : List RecordSchema) (initVal : Int),
      boxedCellReadSucceeds userAliases initVal = none ∧
      boxedCellReadSucceeds [] initVal = some initVal ∧
      boxedCellReadSucceeds userAliases initVal ≠ boxedCellReadSucceeds [] initVal := by
  refine ⟨[{ name := "Cell_Num", fields := ["bogus"] }], 10, ?_⟩
  decide

/-! ## 10. NEW LIVE BUG (`typecheck.rs:16-24` & `lower.rs:116-125, 253-255, 639-645`): Nominal Record Mismatch -/

structure NamedRecAlias where
  aliasName : String
  fieldNames : List String
  deriving DecidableEq, Repr

/-- `typecheck.rs:16-24`: structural compatibility ignores alias names. -/
def structurallyCompatible (f1 f2 : List String) : Bool :=
  f1.length == f2.length && f1.all (fun k => f2.elem k)

/-- `lower.rs:117-125, 639-645`: anonymous `RecordLit` ignores `Let` type hint and picks the FIRST
    structurally compatible alias in `prog.type_aliases`, while `Let` variable uses `declAlias`!
    Nominal backends (`cpp_emitter.rs:60`, `csharp_emitter.rs:45`) require `allocName == declAlias`. -/
def lowerTypedRecordLetNominalOk (aliases : List NamedRecAlias)
    (declAlias : String) (litFields : List String) : Bool × Bool :=
  let declFields := (aliases.find? (fun a => a.aliasName == declAlias)).map (·.fieldNames) |>.getD []
  let frontendAccepted := structurallyCompatible declFields litFields
  let allocName :=
    match aliases.find? (fun a => structurallyCompatible a.fieldNames litFields) with
    | some firstMatch => firstMatch.aliasName
    | none => "AnonRec"
  let nominalBackendCompiles := (allocName == declAlias)
  (frontendAccepted, nominalBackendCompiles)

/-- Theorem 10 (NEW LIVE BUG `typecheck.rs:16-24` & `lower.rs:116-125, 639-645`):
    With `type Point = { x, y }; type Vec2 = { x, y };`, `let p: Vec2 = { x: 7, y: 8 };` is
    accepted by `typecheck_program` (`true`) yet emits `Rec_Vec2 p = make_shared<Rec_Point>(...)`,
    failing nominal C++20 / C# 13 compilation (`false`). -/
theorem structural_alias_nominal_mismatch_breaks_typed_let :
    ∃ (aliases : List NamedRecAlias) (declAlias : String) (litFields : List String),
      lowerTypedRecordLetNominalOk aliases declAlias litFields = (true, false) ∧
      (lowerTypedRecordLetNominalOk aliases declAlias litFields).1 ≠
      (lowerTypedRecordLetNominalOk aliases declAlias litFields).2 := by
  refine ⟨[ { aliasName := "Point", fieldNames := ["x", "y"] }
          , { aliasName := "Vec2",  fieldNames := ["x", "y"] } ],
          "Vec2", ["x", "y"], ?_⟩
  decide

/-! ## 11. NEW LIVE BUG (`sources/src/frontend/parser.rs:458-475`): `console.log` & `.push` Hijacking -/

/-- Statement `obj.method(arg);` in a scope where `localBindings` lists shadowed record variables. -/
def execMemberCallStmtEcma (localBindings : List String) (obj method : String) (arg : Int) :
    Int × List Int :=
  if localBindings.elem obj then
    (arg, []) -- calls local record's closure method `(x) => { acc = acc + x; }`
  else if obj == "console" && method == "log" then
    (0, [arg])
  else
    (0, [])

/-- `parser.rs:458-466`: unconditionally rewrites `console.log(arg);` to `JsStmt::ConsoleLog(arg)`
    at parse time without checking whether `console` is shadowed by a lexical `let console = ...`! -/
def execMemberCallStmtBabel (localBindings : List String) (obj method : String) (arg : Int) :
    Int × List Int :=
  if obj == "console" && method == "log" then
    (0, [arg])
  else
    execMemberCallStmtEcma localBindings obj method arg

/-- Theorem 11 (NEW LIVE BUG `sources/src/frontend/parser.rs:458-475`):
    When `let console = { log: (x: number): void => { acc = acc + x; } };` is in scope,
    `console.log(42);` yields `(42, [])` in ECMA-262 vs `(0, [42])` in `babel-js`. -/
theorem parser_console_and_push_hijack_diverges :
    ∃ (locals : List String) (obj method : String) (arg : Int),
      execMemberCallStmtBabel locals obj method arg = (0, [42]) ∧
      execMemberCallStmtEcma locals obj method arg = (42, []) ∧
      execMemberCallStmtBabel locals obj method arg ≠ execMemberCallStmtEcma locals obj method arg := by
  refine ⟨["console"], "console", "log", 42, ?_⟩
  decide

/-! ## 12. NEW LIVE BUG (`sources/src/frontend/lexer.rs:245-265`): UTF-8 Byte-Slice Panic -/

def nthByte : List Nat → Nat → Option Nat
  | [], _ => none
  | b :: _, 0 => some b
  | _ :: bs, k + 1 => nthByte bs k

/-- True iff byte index `idx` in a valid UTF-8 buffer `bytes` is a char boundary
    (not a continuation byte `0b10xxxxxx`, i.e., `(b / 64) % 4 != 2`). -/
def isUtf8CharBoundary (bytes : List Nat) (idx : Nat) : Bool :=
  if idx == 0 || idx == bytes.length then true
  else match nthByte bytes idx with
       | some b => (b / 64) % 4 != 2
       | none => false

/-- Models `lexer.rs:245-265` on an unrecognized lead byte at `i = 0`: checks `i + 2 < len`
    (slices `0..3`), and when not `"===" | "!==" | ">>>"`, checks `i + 1 < len` and slices `0..2`! -/
def lexerMultiCharSliceSafeAtZero (bytes : List Nat) : Bool :=
  let len := bytes.length
  let triSafe := if 2 < len then isUtf8CharBoundary bytes 3 else true
  let duoSafe := if 1 < len then isUtf8CharBoundary bytes 2 else true
  triSafe && duoSafe

/-- Theorem 12 (NEW LIVE BUG `sources/src/frontend/lexer.rs:245-265`):
    On UTF-8 `"€ "` (`[0xE2, 0x82, 0xAC, 0x20]`, length 4), `0..3` is a valid boundary (`true`)
    but the fallback `0..2` lands on continuation byte `0xAC` (`false`), panicking Rust `&src[0..2]`. -/
theorem lexer_utf8_duo_slice_hits_continuation_byte :
    ∃ utf8Bytes : List Nat,
      isUtf8CharBoundary utf8Bytes 3 = true ∧
      isUtf8CharBoundary utf8Bytes 2 = false ∧
      lexerMultiCharSliceSafeAtZero utf8Bytes = false := by
  refine ⟨[0xE2, 0x82, 0xAC, 0x20], ?_⟩
  decide

/-! ## 13. Metatheory Boundary Gap (`Phase1TeamA.lean:1674-1678` & `JsMirRefinement.lean:225-228`) -/

inductive MiniStatus where
  | exitedZero (ret : Int)
  | overflowed
  | crashed
  deriving DecidableEq, Repr

/-- Exact boolean decision procedure for Rattle's asymmetric `rattleRefines spec tgt`
    (`JsMirRefinement.lean:225-228`) with empty stdout traces. -/
def rattleRefinesBool (spec tgt : MiniStatus) : Bool :=
  (spec == .crashed) || (tgt == .overflowed) || (tgt == spec)

/-- Evaluates `main = call inc(41)` at call-depth budget `fuel` (`Phase1TeamA.lean:947-955`). -/
def evalCallBeforeInline (fuel : Nat) (arg : Int) : MiniStatus :=
  match fuel with
  | 0 => .overflowed
  | _ + 1 => .exitedZero (arg + 1)

/-- Evaluates `inlineInExpr` of `call inc(41) -> 41 + 1` (`Phase1TeamA.lean:1595-1596`):
    succeeds even at `fuel = 0` because the call frame was eliminated! -/
def evalCallAfterInline (_fuel : Nat) (arg : Int) : MiniStatus :=
  .exitedZero (arg + 1)

/-- Theorem 13 (Audit of `Phase1TeamA.lean:1676` & `JsMirRefinement.lean:225-228`):
    At the call-depth boundary `fuel = 0` (omitting `hNoFuel`), `evalCallBeforeInline 0 41 = .overflowed`
    while `evalCallAfterInline 0 41 = .exitedZero 42`: exact equality fails AND Rattle's asymmetric
    `rattleRefines spec tgt` is `false` (`overflowed` is NOT refined by `exitedZero 42`)! -/
theorem team_a_inline_without_fuel_guard_violates_rattle_refines :
    ∃ (fuel : Nat) (arg : Int),
      evalCallAfterInline fuel arg ≠ evalCallBeforeInline fuel arg ∧
      rattleRefinesBool (evalCallBeforeInline fuel arg) (evalCallAfterInline fuel arg) = false := by
  refine ⟨0, 41, ?_⟩
  decide

/-! ## 14. Metatheory Model Gap (`Phase1TeamA.lean:856-858` `String.length` vs ECMA-262 UTF-16 `.length`) -/

/-- `Phase1TeamA.lean:857` models `MirExpr.strLen` via Lean `String.length` (Unicode scalar count). -/
def teamAStrLen (s : String) : Nat :=
  s.length

/-- ECMA-262 §22.1.3.10 / `Node.js` / `interp.rs:697` / `cpp_emitter.rs:562` / `csharp_emitter.rs:494`:
    `s.length` counts UTF-16 code units (`2` for astral codepoints `≥ 0x10000`, `1` for BMP). -/
def ecmaUtf16StrLen (s : String) : Nat :=
  s.data.foldl (fun acc c => acc + (if c.toNat ≥ 0x10000 then 2 else 1)) 0

/-- Theorem 14 (Audit of `Phase1TeamA.lean:856-858`):
    There exists a valid string literal (`Char.ofNat 0x1F600`, `U+1F600`) where Team A's `MirExpr.strLen`
    evaluates to `1` while ECMA-262 and all 4 `babel-js` backends evaluate `.length` to `2` (`1 ≠ 2`). -/
theorem team_a_strlen_scalar_vs_utf16_diverges :
    ∃ s : String,
      teamAStrLen s = 1 ∧
      ecmaUtf16StrLen s = 2 ∧
      teamAStrLen s ≠ ecmaUtf16StrLen s := by
  refine ⟨String.singleton (Char.ofNat 0x1F600), ?_⟩
  decide

#print axioms buggy_inline_erases_oob_trap
#print axioms buggy_inline_corrupts_effects
#print axioms unboxed_counter_closure_diverges
#print axioms babel_outer_mutated_closure_capture_unsound
#print axioms eager_and_or_and_right_zero_unsound
#print axioms for_let_shared_cell_diverges
#print axioms z3_make_closure_label_erasure_false_negative
#print axioms lifted_closure_name_collision_hijacks_arrow
#print axioms record_lit_field_reorder_corrupts_effects_and_traps
#print axioms missing_tdz_block_shadowing_diverges
#print axioms cell_record_alias_poisoning_corrupts_schema
#print axioms structural_alias_nominal_mismatch_breaks_typed_let
#print axioms parser_console_and_push_hijack_diverges
#print axioms lexer_utf8_duo_slice_hits_continuation_byte
#print axioms team_a_inline_without_fuel_guard_violates_rattle_refines
#print axioms team_a_strlen_scalar_vs_utf16_diverges

end FableP1TeamB
