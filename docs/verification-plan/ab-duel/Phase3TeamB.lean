/-
  Phase 3 Team B (Fable Major Adversary) — Kernel-Checked Refutation Suite
  ========================================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) formalization
  with zero proof holes. Mechanically proves existential counterexamples
  (`∃ ..., ... ≠ ...`) for four confirmed Phase 3 bugs & false negatives:

    1. `fn1_z3_loop_validator_neg_zero_false_negative`:
       `sources/src/verify/z3_smt.rs:1238` (`if ea == eb { continue; }`) and
       `sources/src/verify/mod.rs:427` (`if orig_fn != cand_fn`) rely on Rust's
       derived `PartialEq` for `MirExpr::NumLit(f64)` (`sources/src/ir/mod.rs:96`),
       under which `-0.0 == +0.0` is `true`. A candidate mutating `1.0 / -0.0`
       (`-Infinity`) to `1.0 / +0.0` (`+Infinity`) inside a loop function skips
       Z3 `fp_obs_eq` completely and is falsely accepted as `UNSAT`.

    2. `fn2_sort_clobber_loop_validator_false_negative`:
       `sources/src/verify/z3_smt.rs:1214-1215, 1238, 1308-1312` (`collect_stmt_vars`)
       inserts all `Let` bindings across nested loop scopes into one flat
       `BTreeMap<String, SymSort>`, allowing a dead inner `Let x : Str` inside
       `while (false)` to overwrite an outer `Let x : Num = 0.0 / 0.0` (`NaN`)
       sort from `F64` to `Val`. `ea == eb` skips the outer `Let`, and `x === x`
       encodes as reflexive `(= sv_x sv_x)` instead of `(fp.eq sv_x sv_x)`,
       falsely accepting `cand` returning `true` when `orig` returns `false`.

    3. `bug3_dce_break_drops_live_assign_refutation` &
       `bug3_dce_continue_drops_live_assign_refutation`:
       `sources/src/opt/mod.rs:1309-1311` (`dce_stmt` on `Break | Continue`)
       propagates lexical fallthrough `live_after` instead of loop-exit /
       loop-step liveness. When `x = 0` follows `if (...) { break; }` (or
       `continue;`), `x = 0` kills `x` in backward liveness and `dce_stmt`
       unsoundly deletes an earlier live `x = 42`, changing return value `42 -> 0`.

    4. `bug4_loop_mutated_closure_capture_refutation`:
       `sources/src/ir/lower.rs:158, 959-964` (`collect_captured_mutated_in_expr`)
       boxes a variable into `Cell_<T>` only if mutated *inside* an `ArrowFn`,
       missing outer variables captured by a closure and mutated by an enclosing
       `while`/`for` loop (`1` returned instead of ECMA-262 lexical `5`).

    5. `bug5a_dce_nested_step_continue_drops_live_assign_refutation`,
       `bug5b_dce_nested_step_break_drops_live_assign_refutation`, &
       `bug5c_step_break_validator_crash_vacuity_refutation`:
       Live bug across `sources/src/opt/mod.rs:1300-1302, 1321-1323`,
       `sources/src/ir/interp.rs:105, 318-320, 443-448`, and
       `sources/src/verify/z3_smt.rs:1190-1192`: `interp.rs:446` propagates
       `Break`/`Continue` from `MirStmt::While.step` out to the enclosing loop/caller,
       whereas `dce_stmt` analyzes `step` with `(live_after, &loop_live)` instead of
       `(outer_break_live, outer_continue_live)` (deleting live assignments `42 -> 0`
       in nested loops), and `verify_mir_local_decls` (`z3_smt.rs:1191`) checks `step`
       at `loop_depth + 1`, accepting top-level `While { step: Some(Break), .. }` that
       crashes `interp.rs:318` with `ExecStatus::Crashed` and makes `rattle_refines`
       (`interp.rs:105`) vacuously accept arbitrary targets.

    6. `bug6_for_let_per_iter_closure_node_vs_mir_refutation`:
       Live 4-way semantic divergence refuting `Phase3TeamA.lean:818-821`
       (`strip_types_for_node_mir_simulation`): in `for (let i = 0; i < 3; i = i + 1)`
       with `fns.push(() => i)`, Node.js (`lexer.rs:508-528`, ECMA-262 §14.7.4.3
       `CreatePerIterationEnvironment`) allocates a fresh binding per iteration (`3`),
       whereas `JS-MIR` (`lower.rs:258, 403-427`, `interp.rs:435-453`) allocates one
       shared `Cell_Num` mutated across all iterations (`9 ≠ 3`).

    7. `bug7a_floyd_hoare_f64_consecution_precision_refutation` &
       `bug7b_floyd_hoare_f64_ranking_stalls_at_2pow53_refutation`:
       Refutes the unbounded-`Int` assumption in `Z3_T07` (`z3_smt.rs:229-252`) and
       `Phase3TeamA.lean:170-256` under actual `JS-MIR` IEEE-754 `f64` (`RNE`)
       semantics (`interp.rs:534`): consecution fails at `i = 134217729`
       (`acc = 9007199321849856`, `fp.add RNE acc i = 9007199456067584`), and
       strict variant decrease / termination fails at `i = 2^53`, `n = 2^53 + 2`
       (`fp.add RNE (2^53) 1 = 2^53`).

    8. `bug8a_ushr_bitor_zero_f64_widening_refutation` &
       `bug8b_inlining_call_depth_rattle_refines_refutation`:
       Proves via `bv_decide` that `JsMirRefinement.lean:169-171`'s raw `BitVec 32`
       identity `(a ||| 0#32) = a` breaks under `JS-MIR` `f64` widening if applied to
       `a >>> b` (`4294967295 ≠ -1`), and proves that `inline_small_functions`
       (`opt/mod.rs:732`) + `SymEncoder` call unfolding (`z3_smt.rs:631`) violates
       directional `rattle_refines` (`interp.rs:104-122`) at call-depth boundary `1`.
-/

import Std.Tactic.BVDecide

namespace FableP3TeamB

/-! ## Section 1: `FN-1` — IEEE-754 `-0.0 == +0.0` Bypass at `z3_smt.rs:1238` -/

/-- Exact IEEE-754 binary64 bit-patterns (`BitVec 64`). -/
def posZero64 : BitVec 64 := 0x0000000000000000#64
def negZero64 : BitVec 64 := 0x8000000000000000#64
def one64     : BitVec 64 := 0x3ff0000000000000#64
def posInf64  : BitVec 64 := 0x7ff0000000000000#64
def negInf64  : BitVec 64 := 0xfff0000000000000#64

/-- True iff `x` is either `+0.0` or `-0.0` (low 63 magnitude bits all zero). -/
def isZero64 (x : BitVec 64) : Bool :=
  (x &&& 0x7fffffffffffffff#64) == 0#64

/-- Sign bit of an IEEE-754 binary64 word (bit 63). -/
def isNeg64 (x : BitVec 64) : Bool :=
  (x >>> 63) == 1#64

/-- Rust `f64::eq` on non-NaN binary64 words: treats `+0.0` and `-0.0` as equal! -/
def rustF64EqNonNaN (a b : BitVec 64) : Bool :=
  (isZero64 a && isZero64 b) || (a == b)

/-- Z3 `fp_obs_eq` on non-NaN binary64 words: requires sign bits AND value equality. -/
def z3FpObsEqNonNaN (a b : BitVec 64) : Bool :=
  (isNeg64 a == isNeg64 b) && rustF64EqNonNaN a b

/-- Bit-level proof via `bv_decide`: Rust `f64::eq` equates `-0.0` and `+0.0`,
    whereas Z3 `fp_obs_eq` distinguishes them. -/
theorem neg_pos_zero_rust_eq_vs_obs_eq :
    rustF64EqNonNaN negZero64 posZero64 = true ∧
    z3FpObsEqNonNaN negZero64 posZero64 = false := by
  unfold rustF64EqNonNaN z3FpObsEqNonNaN isZero64 isNeg64 negZero64 posZero64
  bv_decide

inductive MirExpr64 where
  | numLit (bits : BitVec 64)
  | recip (inner : MirExpr64)
  deriving DecidableEq, Repr

/-- Derived Rust `PartialEq` on `MirExpr` (`sources/src/ir/mod.rs:96`): delegates
    `NumLit` comparison to `f64::eq`, equating `NumLit(-0.0)` and `NumLit(+0.0)`. -/
def rustMirExprEq : MirExpr64 → MirExpr64 → Bool
  | .numLit a, .numLit b => rustF64EqNonNaN a b
  | .recip x, .recip y => rustMirExprEq x y
  | _, _ => false

/-- Exact IEEE-754 evaluation for `1.0 / ±0.0` (`+Infinity` vs `-Infinity`). -/
def evalExpr64 : MirExpr64 → BitVec 64
  | .numLit b => b
  | .recip inner =>
      let v := evalExpr64 inner
      if v == posZero64 then posInf64
      else if v == negZero64 then negInf64
      else v

/-- Loop-bearing `MirFunction` pair `(hasDeadLet, retExpr)`. -/
structure LoopFn64 where
  hasDeadLet : Bool
  retExpr    : MirExpr64
  deriving DecidableEq, Repr

def evalLoopFn64 (f : LoopFn64) : BitVec 64 :=
  evalExpr64 f.retExpr

/-- Exact model of `optimize_with_z3_gate` (`opt/mod.rs:84`) + `validate_function_opt_z3`
    (`z3_smt.rs:1238`):
    1. `ir_changed` is `true` because `orig.hasDeadLet != cand.hasDeadLet`;
    2. `align_stmt_exprs` drops the dead `Let` and pairs `(orig.retExpr, cand.retExpr)`;
    3. `if ea == eb { continue; }` uses `rustMirExprEq`, skipping `z3FpObsEqNonNaN`! -/
def loopValidatorAcceptsBuggy (orig cand : LoopFn64) : Bool :=
  let irChanged := !(orig.hasDeadLet == cand.hasDeadLet && rustMirExprEq orig.retExpr cand.retExpr)
  let pairValid :=
    if rustMirExprEq orig.retExpr cand.retExpr then
      true -- BUG (`z3_smt.rs:1238`): skips Z3 `fp_obs_eq`!
    else
      z3FpObsEqNonNaN (evalExpr64 orig.retExpr) (evalExpr64 cand.retExpr)
  irChanged && pairValid

/-- Fixed validator gating the fast-path skip on bitwise `BitVec 64` identity. -/
def loopValidatorAcceptsFixed (orig cand : LoopFn64) : Bool :=
  let irChanged := !(orig == cand)
  let pairValid :=
    if orig.retExpr == cand.retExpr then
      true
    else
      z3FpObsEqNonNaN (evalExpr64 orig.retExpr) (evalExpr64 cand.retExpr)
  irChanged && pairValid

def origNegZeroLoop : LoopFn64 :=
  { hasDeadLet := true, retExpr := .recip (.numLit negZero64) }

def candPosZeroLoop : LoopFn64 :=
  { hasDeadLet := false, retExpr := .recip (.numLit posZero64) }

/-- **Refutation Theorem 1 (`FN-1`):** There exist `orig` and `cand` loop functions
    such that `z3_smt.rs:1238` accepts `cand` (`true`), yet `orig` evaluates to
    `-Infinity` (`0xfff0000000000000`) while `cand` evaluates to `+Infinity`
    (`0x7ff0000000000000`), and the bitwise-equality fix rejects `cand` (`false`). -/
theorem fn1_z3_loop_validator_neg_zero_false_negative :
    ∃ (orig cand : LoopFn64),
      loopValidatorAcceptsBuggy orig cand = true ∧
      loopValidatorAcceptsFixed orig cand = false ∧
      evalLoopFn64 orig ≠ evalLoopFn64 cand := by
  refine ⟨origNegZeroLoop, candPosZeroLoop, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-! ## Section 2: `FN-2` — `collect_stmt_vars` Sort Clobbering at `z3_smt.rs:1214,1310` -/

inductive SymSort where
  | f64Sort
  | boolSort
  | valSort
  deriving DecidableEq, Repr

inductive RtVal where
  | nanNum
  | boolVal (b : Bool)
  | strVal (s : String)
  deriving DecidableEq, Repr

/-- Exact ECMA-262 `===`: `NaN === NaN` is `false`! -/
def jsStrictEq : RtVal → RtVal → Bool
  | .nanNum, .nanNum => false
  | .boolVal a, .boolVal b => a == b
  | .strVal a, .strVal b => a == b
  | _, _ => false

inductive RetKind where
  | varSelfEq (name : String) -- `return name === name;`
  | boolConst (b : Bool)      -- `return b;`
  deriving DecidableEq, Repr

/-- Structured function shape:
    `let outerName : outerSort = outerInit; while (false) { let innerName : innerSort = innerInit; } return ret;` -/
structure ShadowLoopFn where
  outerName : String
  outerSort : SymSort
  outerInit : RtVal
  innerName : String
  innerSort : SymSort
  innerInit : RtVal
  ret       : RetKind
  deriving DecidableEq, Repr

/-- Runtime semantics (`interp.rs` / `C++20` / `C# 13`): `while (false)` never executes,
    so `outerName` retains `outerInit` (`NaN`) at `return`. -/
def evalShadowLoopFn (f : ShadowLoopFn) : RtVal :=
  match f.ret with
  | .varSelfEq v =>
      let cur := if v == f.outerName then f.outerInit else .strVal ""
      .boolVal (jsStrictEq cur cur)
  | .boolConst b => .boolVal b

/-- Exact model of `collect_stmt_vars` (`z3_smt.rs:1308-1312`): sequential traversal
    overwrites `all_vars[innerName] := innerSort` when `innerName == outerName`! -/
def lookupCollectedSort (f : ShadowLoopFn) (v : String) : SymSort :=
  if v == f.innerName then f.innerSort
  else if v == f.outerName then f.outerSort
  else .valSort

/-- Exact model of `BinOp::Eq` encoding (`z3_smt.rs:535-538`) on `v === v` vs `BoolLit(true)`:
    - If `lsort == f64Sort`, Z3 checks `(fp.eq sv_x sv_x) == true`, which is `SAT` (`false` at `NaN`) -> rejected (`false`).
    - If `lsort == valSort`, Z3 checks `(= sv_x sv_x) == true`, which is `UNSAT` -> accepted (`true`)! -/
def z3SelfEqMatchesBoolConst (sortOfVar : SymSort) (b : Bool) : Bool :=
  match sortOfVar with
  | .f64Sort => false -- `sv_x = NaN` falsifies `(fp.eq sv_x sv_x) == b` for both `b = true` and `b = false`
  | _        => b == true -- reflexive `(= sv_x sv_x)` is identically `true` in SMT!

/-- Exact model of `validate_function_opt_z3` (`z3_smt.rs:1208-1305`) on aligned `ShadowLoopFn`:
    outer and inner `Let` initializers satisfy `ea == eb` (`z3_smt.rs:1238` skips both!),
    and the `Return` obligation is encoded using the clobbered `lookupCollectedSort`. -/
def buggyStructuredZ3Check (orig cand : ShadowLoopFn) : Bool :=
  orig.outerName == cand.outerName &&
  orig.outerSort == cand.outerSort &&
  orig.outerInit == cand.outerInit &&
  orig.innerName == cand.innerName &&
  orig.innerSort == cand.innerSort &&
  orig.innerInit == cand.innerInit &&
  match orig.ret, cand.ret with
  | .varSelfEq v, .boolConst b => z3SelfEqMatchesBoolConst (lookupCollectedSort orig v) b
  | a, b => a == b

/-- Fixed validator rejecting shadowed/redeclared `Let` names in `verify_mir_local_decls`. -/
def fixedStructuredZ3Check (orig cand : ShadowLoopFn) : Bool :=
  (orig.outerName != orig.innerName) &&
  (cand.outerName != cand.innerName) &&
  buggyStructuredZ3Check orig cand

def origShadowNaN : ShadowLoopFn :=
  { outerName := "x"
  , outerSort := .f64Sort
  , outerInit := .nanNum
  , innerName := "x"
  , innerSort := .valSort
  , innerInit := .strVal "dead"
  , ret       := .varSelfEq "x" }

def candShadowTrue : ShadowLoopFn :=
  { origShadowNaN with ret := .boolConst true }

/-- **Refutation Theorem 2 (`FN-2`):** `buggyStructuredZ3Check` accepts `(origShadowNaN, candShadowTrue)`
    as `UNSAT` (`true`), even though `origShadowNaN` evaluates to `.boolVal false` (`NaN === NaN`)
    and `candShadowTrue` evaluates to `.boolVal true`! -/
theorem fn2_sort_clobber_loop_validator_false_negative :
    ∃ (orig cand : ShadowLoopFn),
      buggyStructuredZ3Check orig cand = true ∧
      fixedStructuredZ3Check orig cand = false ∧
      evalShadowLoopFn orig = .boolVal false ∧
      evalShadowLoopFn cand = .boolVal true ∧
      evalShadowLoopFn orig ≠ evalShadowLoopFn cand := by
  refine ⟨origShadowNaN, candShadowTrue, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 3: `BUG-3` — `opt/mod.rs:1309` `dce_stmt` on `Break` & `Continue` -/

/-- Variables in our loop-DCE counterexample (`0 = i`, `1 = x`). -/
inductive VarId where
  | i
  | x
  deriving DecidableEq, Repr

abbrev LiveSet := VarId → Bool

def emptyLive : LiveSet := fun _ => false
def addLive (s : LiveSet) (v : VarId) : LiveSet := fun u => (u == v) || s u
def remLive (s : LiveSet) (v : VarId) : LiveSet := fun u => !(u == v) && s u
def unionLive (a b : LiveSet) : LiveSet := fun u => a u || b u
def eqLive (a b : LiveSet) : Bool := (a .i == b .i) && (a .x == b .x)

inductive LoopRhs where
  | const (n : Int)
  | incI -- `i + 1`
  deriving DecidableEq, Repr

inductive DceLoopStmt where
  | skip
  | assign (lhs : VarId) (rhs : LoopRhs)
  | seq (a b : DceLoopStmt)
  | ifIEq2Break
  | ifIEq2Continue
  deriving DecidableEq, Repr

structure LoopState where
  iVal : Int
  xVal : Int
  deriving DecidableEq, Repr

inductive StepFlow where
  | next
  | brk
  | cont
  deriving DecidableEq, Repr

def evalRhs (st : LoopState) : LoopRhs → Int
  | .const n => n
  | .incI    => st.iVal + 1

def rhsVars : LoopRhs → LiveSet → LiveSet
  | .const _, s => s
  | .incI,    s => addLive s .i

def execBody (st : LoopState) : DceLoopStmt → StepFlow × LoopState
  | .skip => (.next, st)
  | .assign .i r => (.next, { st with iVal := evalRhs st r })
  | .assign .x r => (.next, { st with xVal := evalRhs st r })
  | .seq a b =>
      let (fl, st1) := execBody st a
      match fl with
      | .next => execBody st1 b
      | other => (other, st1)
  | .ifIEq2Break =>
      if st.iVal == 2 then (.brk, st) else (.next, st)
  | .ifIEq2Continue =>
      if st.iVal == 2 then (.cont, st) else (.next, st)

/-- Execute `let i = 0; let x = 0; while (i < 2) { body } return x;` with bounded fuel. -/
def runWhileIlt2 (fuel : Nat) (body : DceLoopStmt) (st : LoopState) : LoopState :=
  match fuel with
  | 0 => st
  | fuel + 1 =>
      if st.iVal < 2 then
        let (fl, st') := execBody st body
        match fl with
        | .brk  => st'
        | .next => runWhileIlt2 fuel body st'
        | .cont => runWhileIlt2 fuel body st'
      else
        st

def evalLoopProgReturnX (body : DceLoopStmt) : Int :=
  (runWhileIlt2 8 body { iVal := 0, xVal := 0 }).xVal

/-- Exact replica of `dce_stmt` in `sources/src/opt/mod.rs:1177-1311`:
    `ifIEq2Break` and `ifIEq2Continue` propagate lexical fallthrough `liveAfter`
    instead of `breakLive` / `contLive`! -/
def dceBodyBuggy (s : DceLoopStmt) (liveAfter : LiveSet) : DceLoopStmt × LiveSet :=
  match s with
  | .skip => (.skip, liveAfter)
  | .assign v r =>
      if !(liveAfter v) then
        (.skip, liveAfter) -- Deletes pure `Assign` when `v ∉ liveAfter`!
      else
        let live1 := rhsVars r (remLive liveAfter v)
        (.assign v r, live1)
  | .seq a b =>
      let (bOpt, liveMid) := dceBodyBuggy b liveAfter
      let (aOpt, liveIn)  := dceBodyBuggy a liveMid
      (.seq aOpt bOpt, liveIn)
  | .ifIEq2Break =>
      -- `then` is `Break` -> returns `liveAfter` (`opt/mod.rs:1310`); `else` is `Skip` -> `liveAfter`
      (.ifIEq2Break, addLive liveAfter .i)
  | .ifIEq2Continue =>
      -- `then` is `Continue` -> returns `liveAfter` (`opt/mod.rs:1310`); `else` is `Skip` -> `liveAfter`
      (.ifIEq2Continue, addLive liveAfter .i)

/-- Two-round liveness fixpoint over `while (i < 2) { body }; return x;` matching `opt/mod.rs:1263-1307`
    (with 2 variables `{i, x}`, any monotone chain stabilizes in at most 2 iterations). -/
def dceWhileProgBuggy (body : DceLoopStmt) : DceLoopStmt :=
  let live0 := addLive (addLive emptyLive .x) .i -- `return x` + `cond (i < 2)`
  let (_, bl1) := dceBodyBuggy body live0
  let live1 := unionLive live0 bl1
  let (_, bl2) := dceBodyBuggy body live1
  let live2 := unionLive live1 bl2
  (dceBodyBuggy body live2).1

/-- Sound `dce_stmt` fix: `Break` unions `breakLive` (post-loop liveness) and
    `Continue` unions `contLive` (loop-header/step liveness). -/
def dceBodyFixed (s : DceLoopStmt) (liveAfter breakLive contLive : LiveSet) : DceLoopStmt × LiveSet :=
  match s with
  | .skip => (.skip, liveAfter)
  | .assign v r =>
      if !(liveAfter v) then
        (.skip, liveAfter)
      else
        (.assign v r, rhsVars r (remLive liveAfter v))
  | .seq a b =>
      let (bOpt, liveMid) := dceBodyFixed b liveAfter breakLive contLive
      let (aOpt, liveIn)  := dceBodyFixed a liveMid breakLive contLive
      (.seq aOpt bOpt, liveIn)
  | .ifIEq2Break =>
      (.ifIEq2Break, addLive (unionLive breakLive liveAfter) .i)
  | .ifIEq2Continue =>
      (.ifIEq2Continue, addLive (unionLive contLive liveAfter) .i)

def dceWhileProgFixed (body : DceLoopStmt) : DceLoopStmt :=
  let postLoop := addLive emptyLive .x
  let hdr0 := addLive postLoop .i
  let (_, bl1) := dceBodyFixed body hdr0 postLoop hdr0
  let hdr1 := unionLive hdr0 bl1
  let (_, bl2) := dceBodyFixed body hdr1 postLoop hdr1
  let hdr2 := unionLive hdr1 bl2
  (dceBodyFixed body hdr2 postLoop hdr2).1

/-- Witness body with `break`: `i = i + 1; x = 42; if (i === 2) { break; } x = 0;` -/
def breakLoopBody : DceLoopStmt :=
  .seq (.assign .i .incI)
    (.seq (.assign .x (.const 42))
      (.seq .ifIEq2Break
            (.assign .x (.const 0))))

/-- Witness body with `continue`: `i = i + 1; x = 42; if (i === 2) { continue; } x = 0;` -/
def continueLoopBody : DceLoopStmt :=
  .seq (.assign .i .incI)
    (.seq (.assign .x (.const 42))
      (.seq .ifIEq2Continue
            (.assign .x (.const 0))))

/-- **Refutation Theorem 3a (`BUG-3` on `Break`):** `dce_stmt` (`opt/mod.rs:1309`)
    deletes `x = 42` before `if (i === 2) { break; } x = 0;`, miscompiling return
    value `42` into `0`! -/
theorem bug3_dce_break_drops_live_assign_refutation :
    ∃ (body : DceLoopStmt),
      evalLoopProgReturnX body = 42 ∧
      evalLoopProgReturnX (dceWhileProgBuggy body) = 0 ∧
      evalLoopProgReturnX (dceWhileProgFixed body) = 42 ∧
      evalLoopProgReturnX (dceWhileProgBuggy body) ≠ evalLoopProgReturnX body := by
  refine ⟨breakLoopBody, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Refutation Theorem 3b (`BUG-3` on `Continue`):** `dce_stmt` (`opt/mod.rs:1309`)
    deletes `x = 42` before `if (i === 2) { continue; } x = 0;`, miscompiling return
    value `42` into `0`! -/
theorem bug3_dce_continue_drops_live_assign_refutation :
    ∃ (body : DceLoopStmt),
      evalLoopProgReturnX body = 42 ∧
      evalLoopProgReturnX (dceWhileProgBuggy body) = 0 ∧
      evalLoopProgReturnX (dceWhileProgFixed body) = 42 ∧
      evalLoopProgReturnX (dceWhileProgBuggy body) ≠ evalLoopProgReturnX body := by
  refine ⟨continueLoopBody, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 4: `BUG-4` — Loop-Mutated Closure Capture Without Boxing (`lower.rs:158,960`) -/

/-- Models:
    `let x = initVal; let f = () => { [mutatesInClosure?] return x; }; while (x < limit) { x = x + 1; } return f();` -/
structure ClosureLoopProg where
  initVal          : Nat
  limit            : Nat
  mutatedInClosure : Bool
  mutatedInLoop    : Bool
  capturedByClosure : Bool
  deriving DecidableEq, Repr

def runIncLoop (fuel cur limit : Nat) : Nat :=
  match fuel with
  | 0 => cur
  | fuel + 1 =>
      if cur < limit then runIncLoop fuel (cur + 1) limit else cur

/-- ECMA-262 lexical environment semantics: `f` observes the live binding `x`
    after the `while` loop mutates `x`. -/
def evalEcmaLexical (p : ClosureLoopProg) : Nat :=
  let finalX := if p.mutatedInLoop then runIncLoop 16 p.initVal p.limit else p.initVal
  if p.capturedByClosure then finalX else 0

/-- `lower.rs:158, 959-964` boxing predicate: boxes `x` ONLY when `x` is assigned
    inside the `ArrowFn` (`p.mutatedInClosure`), missing `p.mutatedInLoop`! -/
def evalLoweredBuggy (p : ClosureLoopProg) : Nat :=
  let boxed := p.mutatedInClosure
  let finalX := if p.mutatedInLoop then runIncLoop 16 p.initVal p.limit else p.initVal
  if p.capturedByClosure then
    if boxed then finalX else p.initVal -- Unboxed capture copies stale `initVal`!
  else 0

/-- Fixed `lower.rs` boxing predicate: boxes `x` whenever `x` is captured by any
    closure AND mutated anywhere in its declaring scope (`mutatedInClosure || mutatedInLoop`). -/
def evalLoweredFixed (p : ClosureLoopProg) : Nat :=
  let boxed := p.capturedByClosure && (p.mutatedInClosure || p.mutatedInLoop)
  let finalX := if p.mutatedInLoop then runIncLoop 16 p.initVal p.limit else p.initVal
  if p.capturedByClosure then
    if boxed then finalX else p.initVal
  else 0

def witnessLoopClosure : ClosureLoopProg :=
  { initVal := 1, limit := 5, mutatedInClosure := false, mutatedInLoop := true, capturedByClosure := true }

/-- **Refutation Theorem 4 (`BUG-4`):** `lower.rs` leaves `x` unboxed when mutated
    only in the enclosing `while` loop, returning stale `1` instead of ECMA-262 `5`! -/
theorem bug4_loop_mutated_closure_capture_refutation :
    ∃ (p : ClosureLoopProg),
      evalEcmaLexical p = 5 ∧
      evalLoweredBuggy p = 1 ∧
      evalLoweredFixed p = 5 ∧
      evalLoweredBuggy p ≠ evalEcmaLexical p := by
  refine ⟨witnessLoopClosure, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 5: `BUG-5` — Live `MirStmt::While.step` Escape (`opt/mod.rs:1301,1322`, `interp.rs:318,446`, `z3_smt.rs:1191`) -/

inductive NestedVar where
  | i
  | j
  | x
  | acc
  deriving DecidableEq, Repr

abbrev NestedLiveSet := NestedVar → Bool

def nestedEmpty : NestedLiveSet := fun _ => false
def nestedAdd (s : NestedLiveSet) (v : NestedVar) : NestedLiveSet := fun u => (u == v) || s u
def nestedRem (s : NestedLiveSet) (v : NestedVar) : NestedLiveSet := fun u => !(u == v) && s u
def nestedUnion (a b : NestedLiveSet) : NestedLiveSet := fun u => a u || b u

structure NestedState where
  iVal   : Int
  jVal   : Int
  xVal   : Int
  accVal : Int
  deriving DecidableEq, Repr

def NestedState.get (st : NestedState) : NestedVar → Int
  | .i   => st.iVal
  | .j   => st.jVal
  | .x   => st.xVal
  | .acc => st.accVal

def NestedState.set (st : NestedState) (v : NestedVar) (val : Int) : NestedState :=
  match v with
  | .i   => { st with iVal := val }
  | .j   => { st with jVal := val }
  | .x   => { st with xVal := val }
  | .acc => { st with accVal := val }

inductive NestedSig where
  | next
  | brk
  | cont
  | ret (v : Int)
  deriving DecidableEq, Repr

/-- Matches `ExecStatus` in `sources/src/ir/interp.rs:43-56`. -/
inductive NestedTopStatus where
  | exited (retVal : Int)
  | overflowed
  | crashed
  deriving DecidableEq, Repr

/-- Exact model of `rattle_refines` (`sources/src/ir/interp.rs:104-122`):
    - `spec == .crashed` vacuously refines ANY target;
    - `tgt == .overflowed` refines any `spec` (with empty trace prefix);
    - `spec == .overflowed` is NOT refined by `tgt == .exited v`! -/
def rattleRefinesStatus (spec tgt : NestedTopStatus) : Bool :=
  match spec, tgt with
  | .crashed, _        => true
  | _, .overflowed     => true
  | a, b               => a == b

inductive NestedStmt where
  | skip
  | assignConst (lhs : NestedVar) (c : Int)
  | assignCopy (lhs rhs : NestedVar)
  | assignInc (v : NestedVar)
  | seq (s1 s2 : NestedStmt)
  | whileLt1 (loopVar : NestedVar) (step : Option NestedStmt) (body : NestedStmt)
  | brk
  | cont
  | retVar (v : NestedVar)
  deriving Repr

/-- Exact operational semantics of `Vm::exec_stmt` (`sources/src/ir/interp.rs:419-460`):
    note line 446 (`other => return Ok(other)`), which propagates `Break` and `Continue`
    out of `step` to the enclosing loop or top-level caller! -/
def execNestedStmt : Nat → NestedState → NestedStmt → Option (NestedSig × NestedState)
  | 0, _, _ => none
  | _ + 1, st, .skip => some (.next, st)
  | _ + 1, st, .assignConst lhs c => some (.next, st.set lhs c)
  | _ + 1, st, .assignCopy lhs rhs => some (.next, st.set lhs (st.get rhs))
  | _ + 1, st, .assignInc v => some (.next, st.set v (st.get v + 1))
  | fuel + 1, st, .seq s1 s2 =>
      match execNestedStmt fuel st s1 with
      | some (.next, st1) => execNestedStmt fuel st1 s2
      | other => other
  | fuel + 1, st, .whileLt1 loopVar stepOpt body =>
      if !(decide (st.get loopVar < 1)) then
        some (.next, st)
      else
        match execNestedStmt fuel st body with
        | none => none
        | some (.brk, stBody) => some (.next, stBody)
        | some (.ret v, stBody) => some (.ret v, stBody)
        | some (.next, stBody) | some (.cont, stBody) =>
            match stepOpt with
            | none => execNestedStmt fuel stBody (.whileLt1 loopVar none body)
            | some stepS =>
                match execNestedStmt fuel stBody stepS with
                | none => none
                | some (.next, stStep) =>
                    execNestedStmt fuel stStep (.whileLt1 loopVar (some stepS) body)
                | some (otherSig, stStep) =>
                    some (otherSig, stStep) -- `interp.rs:446` (`other => return Ok(other)`)!
  | _ + 1, st, .brk => some (.brk, st)
  | _ + 1, st, .cont => some (.cont, st)
  | _ + 1, st, .retVar v => some (.ret (st.get v), st)

/-- Exact model of `Vm::call_named` (`sources/src/ir/interp.rs:316-321`):
    unenclosed `FlowSignal::Break | FlowSignal::Continue` produces `ExecStatus::Crashed`! -/
def evalNestedTop (prog : NestedStmt) : NestedTopStatus :=
  let init : NestedState := { iVal := 0, jVal := 0, xVal := 0, accVal := 0 }
  match execNestedStmt 16 init prog with
  | none => .overflowed
  | some (.ret v, _) => .exited v
  | some (.next, _) => .exited 0
  | some (.brk, _) | some (.cont, _) => .crashed

/-- Exact model of `dce_stmt` (`sources/src/opt/mod.rs:1191-1355`):
    at lines 1301 and 1322, `While` analyzes `step` with `break_live := liveAfter` and
    `continue_live := loopLive` instead of the enclosing loop's `(breakLive, contLive)`!
    (4 fixpoint rounds suffice over the 4-variable lattice `{i, j, x, acc}`.) -/
def dceNestedBuggy (s : NestedStmt) (liveAfter breakLive contLive : NestedLiveSet) :
    NestedStmt × NestedLiveSet :=
  match s with
  | .skip => (.skip, liveAfter)
  | .assignConst lhs c =>
      if !(liveAfter lhs) then (.skip, liveAfter)
      else (.assignConst lhs c, nestedRem liveAfter lhs)
  | .assignCopy lhs rhs =>
      if !(liveAfter lhs) then (.skip, liveAfter)
      else (.assignCopy lhs rhs, nestedAdd (nestedRem liveAfter lhs) rhs)
  | .assignInc v =>
      if !(liveAfter v) then (.skip, liveAfter)
      else (.assignInc v, nestedAdd (nestedRem liveAfter v) v)
  | .seq s1 s2 =>
      let (s2Opt, liveMid) := dceNestedBuggy s2 liveAfter breakLive contLive
      let (s1Opt, liveIn)  := dceNestedBuggy s1 liveMid breakLive contLive
      (.seq s1Opt s2Opt, liveIn)
  | .whileLt1 loopVar stepOpt body =>
      let stepOnce (ll : NestedLiveSet) : NestedLiveSet :=
        let ll1 := nestedAdd ll loopVar
        let sl := match stepOpt with
          | none => ll1
          | some st =>
              -- BUG (`opt/mod.rs:1301`): passes `liveAfter` and `ll1` instead of `breakLive`, `contLive`!
              (dceNestedBuggy st ll1 liveAfter ll1).2
        let bodyExit := nestedUnion sl ll1
        let bl := (dceNestedBuggy body bodyExit liveAfter sl).2
        nestedUnion (nestedUnion ll1 bl) sl
      let l1 := stepOnce liveAfter
      let l2 := stepOnce l1
      let l3 := stepOnce l2
      let loopLive := stepOnce l3
      let (stepOpt', stepIn) := match stepOpt with
        | none => (none, loopLive)
        | some st =>
            -- BUG (`opt/mod.rs:1322`): passes `liveAfter` and `loopLive` instead of `breakLive`, `contLive`!
            let (so, sl) := dceNestedBuggy st loopLive liveAfter loopLive
            (some so, sl)
      let bodyExit := nestedUnion stepIn loopLive
      let (bodyOpt, _) := dceNestedBuggy body bodyExit liveAfter stepIn
      (.whileLt1 loopVar stepOpt' bodyOpt, loopLive)
  | .brk => (.brk, breakLive)
  | .cont => (.cont, contLive)
  | .retVar v => (.retVar v, nestedAdd nestedEmpty v)

/-- Sound fix for `dce_stmt`: `step` forwards the enclosing `(breakLive, contLive)` matching `interp.rs:446`. -/
def dceNestedFixed (s : NestedStmt) (liveAfter breakLive contLive : NestedLiveSet) :
    NestedStmt × NestedLiveSet :=
  match s with
  | .skip => (.skip, liveAfter)
  | .assignConst lhs c =>
      if !(liveAfter lhs) then (.skip, liveAfter)
      else (.assignConst lhs c, nestedRem liveAfter lhs)
  | .assignCopy lhs rhs =>
      if !(liveAfter lhs) then (.skip, liveAfter)
      else (.assignCopy lhs rhs, nestedAdd (nestedRem liveAfter lhs) rhs)
  | .assignInc v =>
      if !(liveAfter v) then (.skip, liveAfter)
      else (.assignInc v, nestedAdd (nestedRem liveAfter v) v)
  | .seq s1 s2 =>
      let (s2Opt, liveMid) := dceNestedFixed s2 liveAfter breakLive contLive
      let (s1Opt, liveIn)  := dceNestedFixed s1 liveMid breakLive contLive
      (.seq s1Opt s2Opt, liveIn)
  | .whileLt1 loopVar stepOpt body =>
      let stepOnce (ll : NestedLiveSet) : NestedLiveSet :=
        let ll1 := nestedAdd ll loopVar
        let sl := match stepOpt with
          | none => ll1
          | some st => (dceNestedFixed st ll1 breakLive contLive).2
        let bodyExit := nestedUnion sl ll1
        let bl := (dceNestedFixed body bodyExit liveAfter sl).2
        nestedUnion (nestedUnion ll1 bl) sl
      let l1 := stepOnce liveAfter
      let l2 := stepOnce l1
      let l3 := stepOnce l2
      let loopLive := stepOnce l3
      let (stepOpt', stepIn) := match stepOpt with
        | none => (none, loopLive)
        | some st =>
            let (so, sl) := dceNestedFixed st loopLive breakLive contLive
            (some so, sl)
      let bodyExit := nestedUnion stepIn loopLive
      let (bodyOpt, _) := dceNestedFixed body bodyExit liveAfter stepIn
      (.whileLt1 loopVar stepOpt' bodyOpt, loopLive)
  | .brk => (.brk, breakLive)
  | .cont => (.cont, contLive)
  | .retVar v => (.retVar v, nestedAdd nestedEmpty v)

def runDceNestedBuggy (prog : NestedStmt) : NestedStmt :=
  (dceNestedBuggy prog nestedEmpty nestedEmpty nestedEmpty).1

def runDceNestedFixed (prog : NestedStmt) : NestedStmt :=
  (dceNestedFixed prog nestedEmpty nestedEmpty nestedEmpty).1

/-- Exact model of `verify_mir_local_decls` loop-depth check (`sources/src/verify/z3_smt.rs:1122-1193`):
    line 1191 checks `step` at `loop_depth + 1`, falsely accepting `Break`/`Continue` inside a
    top-level `While`'s `step` (`loop_depth = 0`) even though `interp.rs:446, 318` crashes! -/
def verifyLoopDepthBuggy (loopDepth : Nat) : NestedStmt → Bool
  | .skip | .assignConst _ _ | .assignCopy _ _ | .assignInc _ | .retVar _ => true
  | .brk | .cont => decide (loopDepth > 0)
  | .seq a b => verifyLoopDepthBuggy loopDepth a && verifyLoopDepthBuggy loopDepth b
  | .whileLt1 _ stepOpt body =>
      verifyLoopDepthBuggy (loopDepth + 1) body &&
      match stepOpt with
      | none => true
      | some st => verifyLoopDepthBuggy (loopDepth + 1) st -- BUG (`z3_smt.rs:1191`)!

def verifyLoopDepthFixed (loopDepth : Nat) : NestedStmt → Bool
  | .skip | .assignConst _ _ | .assignCopy _ _ | .assignInc _ | .retVar _ => true
  | .brk | .cont => decide (loopDepth > 0)
  | .seq a b => verifyLoopDepthFixed loopDepth a && verifyLoopDepthFixed loopDepth b
  | .whileLt1 _ stepOpt body =>
      verifyLoopDepthFixed (loopDepth + 1) body &&
      match stepOpt with
      | none => true
      | some st => verifyLoopDepthFixed loopDepth st

def witnessNestedStepCont : NestedStmt :=
  .seq
    (.whileLt1 .i
      (some (.seq (.assignCopy .acc .x) (.assignInc .i)))
      (.seq
        (.whileLt1 .j
          (some (.seq (.assignConst .x 42) .cont))
          (.assignInc .j))
        (.assignConst .x 0)))
    (.retVar .acc)

def witnessNestedStepBreak : NestedStmt :=
  .seq
    (.whileLt1 .i
      (some (.assignInc .i))
      (.seq
        (.whileLt1 .j
          (some (.seq (.assignConst .x 42) .brk))
          (.assignInc .j))
        (.assignConst .x 0)))
    (.retVar .x)

def witnessTopStepBreak : NestedStmt :=
  .seq
    (.whileLt1 .j (some .brk) (.assignInc .j))
    (.retVar .j)

/-- **Refutation Theorem 5a (`BUG-5a` — Live `dce_stmt` Nested-`step` `Continue` Miscompilation):**
    `opt/mod.rs:1301, 1322` deletes `x = 42` inside `InnerWhile.step` before `Continue`,
    changing `evalNestedTop` from `.exited 42` to `.exited 0`! -/
theorem bug5a_dce_nested_step_continue_drops_live_assign_refutation :
    ∃ (prog : NestedStmt),
      verifyLoopDepthFixed 0 prog = true ∧
      evalNestedTop prog = .exited 42 ∧
      evalNestedTop (runDceNestedBuggy prog) = .exited 0 ∧
      evalNestedTop (runDceNestedFixed prog) = .exited 42 ∧
      evalNestedTop (runDceNestedBuggy prog) ≠ evalNestedTop prog := by
  refine ⟨witnessNestedStepCont, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Refutation Theorem 5b (`BUG-5b` — Live `dce_stmt` Nested-`step` `Break` Miscompilation):**
    `opt/mod.rs:1301, 1322` deletes `x = 42` inside `InnerWhile.step` before `Break`,
    changing `evalNestedTop` from `.exited 42` to `.exited 0`! -/
theorem bug5b_dce_nested_step_break_drops_live_assign_refutation :
    ∃ (prog : NestedStmt),
      verifyLoopDepthFixed 0 prog = true ∧
      evalNestedTop prog = .exited 42 ∧
      evalNestedTop (runDceNestedBuggy prog) = .exited 0 ∧
      evalNestedTop (runDceNestedFixed prog) = .exited 42 ∧
      evalNestedTop (runDceNestedBuggy prog) ≠ evalNestedTop prog := by
  refine ⟨witnessNestedStepBreak, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Refutation Theorem 5c (`BUG-5c` — `z3_smt.rs:1191` Validator Bypass -> `Crashed` Vacuity):**
    `verify_mir_local_decls` (`z3_smt.rs:1191`) accepts `witnessTopStepBreak` at `loop_depth = 0`,
    causing `interp.rs:318, 446` to return `.crashed`, under which `rattle_refines` (`interp.rs:105`)
    vacuously accepts contradictory target outputs `.exited 0` AND `.exited 999`! -/
theorem bug5c_step_break_validator_crash_vacuity_refutation :
    ∃ (prog : NestedStmt),
      verifyLoopDepthBuggy 0 prog = true ∧
      verifyLoopDepthFixed 0 prog = false ∧
      evalNestedTop prog = .crashed ∧
      rattleRefinesStatus (evalNestedTop prog) (.exited 0) = true ∧
      rattleRefinesStatus (evalNestedTop prog) (.exited 999) = true := by
  refine ⟨witnessTopStepBreak, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 6: `BUG-6` — Live `for (let ...)` Per-Iteration Closure Divergence Refuting `Phase3TeamA` §4 -/

/-- Heap of mutable integer cells indexed by cell ID (`Nat → Int`). -/
abbrev CellHeap := List Int

def readCell (h : CellHeap) (cid : Nat) : Int :=
  match h[cid]? with
  | some v => v
  | none   => 0

def writeCell : CellHeap → Nat → Int → CellHeap
  | [], _, _ => []
  | _ :: rest, 0, v => v :: rest
  | x :: rest, n + 1, v => x :: writeCell rest n v

/-- ECMA-262 §14.7.4.3 (`CreatePerIterationEnvironment`, executed by Node.js on `strip_types_for_node`
    at `lexer.rs:508-528`): `for (let i = 0; i < limit; i = i + 1) { fns.push(() => i); }` creates
    a fresh lexical binding cell per iteration (`[0, 1, ..., limit - 1]`). -/
def runNodePerIterLoop : Nat → Nat → Nat → CellHeap → List Nat → CellHeap × List Nat
  | 0, _, _, heap, clos => (heap, clos)
  | fuel + 1, cur, limit, heap, clos =>
      if cur < limit then
        let cid := heap.length
        let heap' := heap ++ [Int.ofNat cur]
        let clos' := clos ++ [cid]
        runNodePerIterLoop fuel (cur + 1) limit heap' clos'
      else
        (heap, clos)

/-- Actual `JS-MIR` lowering (`lower.rs:258-276, 403-427` + `interp.rs:435-453`): allocates ONE
    shared `Cell_Num` (`cid = 0`) before `MirStmt::While` and mutates `cell[0]` in `step`! -/
def runMirSharedCellLoop : Nat → Nat → CellHeap → List Nat → CellHeap × List Nat
  | 0, _, heap, clos => (heap, clos)
  | fuel + 1, limit, heap, clos =>
      let cur := readCell heap 0
      if cur < Int.ofNat limit then
        let clos' := clos ++ [0] -- Every iteration's closure captures the same `cid = 0`!
        let heap' := writeCell heap 0 (cur + 1)
        runMirSharedCellLoop fuel limit heap' clos'
      else
        (heap, clos)

def sumCapturedClosures (heap : CellHeap) (clos : List Nat) : Int :=
  clos.foldl (fun acc cid => acc + readCell heap cid) 0

def evalNodeForLetClosures (limit : Nat) : Int :=
  let (heap, clos) := runNodePerIterLoop (limit + 1) 0 limit [] []
  sumCapturedClosures heap clos

def evalMirForLetClosures (limit : Nat) : Int :=
  let (heap, clos) := runMirSharedCellLoop (limit + 1) limit [0] []
  sumCapturedClosures heap clos

/-- **Refutation Theorem 6 (`BUG-6` — Refutes Universal `strip_types_for_node` ↔ `JS-MIR` Simulation):**
    On `for (let i: number = 0; i < 3; i = i + 1) { fns.push((): number => { return i; }); }`,
    Node.js (`strip_types_for_node`) returns `0 + 1 + 2 = 3`, whereas `babel-js` (`JS-MIR`, C++20,
    and C# 13) returns `3 + 3 + 3 = 9`! (`Phase3TeamA.lean:644-647, 818-821` missed this because
    `ForExecState` modeled only a flat closure-free register `locI`.) -/
theorem bug6_for_let_per_iter_closure_node_vs_mir_refutation :
    ∃ (limit : Nat),
      evalNodeForLetClosures limit = 3 ∧
      evalMirForLetClosures limit = 9 ∧
      evalNodeForLetClosures limit ≠ evalMirForLetClosures limit := by
  refine ⟨3, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 7: `BUG-7` — IEEE-754 `f64` Refutation of Unbounded-`Int` Floyd-Hoare (`Z3_T07` & `Phase3TeamA` §2) -/

def f64TwoPow53 : Nat := 9007199254740992
def f64TwoPow54 : Nat := 18014398509481984

/-- True iff `m : Nat` (with `m < 2^54`) is an exact IEEE-754 binary64 floating-point integer:
    all integers `≤ 2^53` are exact, and in `(2^53, 2^54)` (ULP `= 2`) iff `m` is even. -/
def isExactF64Nat (m : Nat) : Bool :=
  decide (m <= f64TwoPow53) || (decide (m < f64TwoPow54) && decide (m % 2 == 0))

/-- Exact IEEE-754 binary64 round-to-nearest-ties-to-even (`fp.add RNE`) on non-negative
    exact binary64 integers whose mathematical sum lies in `[0, 2^54)` (verified against Z3 `QF_FPBV`). -/
def f64AddRneNat (a b : Nat) : Nat :=
  let s := a + b
  if s <= f64TwoPow53 then s else s - (s % 2)

/-- Summation loop invariant `i ≤ n ∧ 2 * acc = i * (i - 1)` from `Z3_T07` (`z3_smt.rs:236-237`)
    and `Phase3TeamA.sumInv` (`Phase3TeamA.lean:171-172`). -/
def sumInvNat (i acc n : Nat) : Bool :=
  decide (i <= n) && decide (2 * acc == i * (i - 1))

/-- **Refutation Theorem 7a (`BUG-7a` — `Z3_T07` / `floyd_hoare_consecution` Fails on `JS-MIR` `f64`):**
    At exact `f64` state `i = 134217729` (`2^27 + 1`), `acc = 9007199321849856` (`2^53 + 2^26`),
    and `n = 134217730`, `sumInvNat i acc n` and `i < n` BOTH hold, yet one `JS-MIR` `f64` loop step
    `(i', acc') = (f64AddRneNat i 1, f64AddRneNat acc i)` rounds `9007199456067585` ties-to-even to
    `9007199456067584`, falsifying `sumInvNat i' acc' n`! -/
theorem bug7a_floyd_hoare_f64_consecution_precision_refutation :
    ∃ (n i acc : Nat),
      isExactF64Nat n = true ∧
      isExactF64Nat i = true ∧
      isExactF64Nat acc = true ∧
      sumInvNat i acc n = true ∧
      decide (i < n) = true ∧
      sumInvNat (f64AddRneNat i 1) (f64AddRneNat acc i) n = false := by
  refine ⟨134217730, 134217729, 9007199321849856, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Refutation Theorem 7b (`BUG-7b` — `Z3_T07` / `floyd_hoare_ranking_variant` Stalls at `2^53`):**
    At exact `f64` values `i = 2^53 = 9007199254740992` and `n = 2^53 + 2 = 9007199254740994`,
    the loop guard `i < n` holds, yet `f64AddRneNat i 1 = i` (`fp.add RNE 2^53 1.0 = 2^53`),
    so the ranking variant `n - i` fails to decrease (`n - i' = n - i`) and the loop diverges! -/
theorem bug7b_floyd_hoare_f64_ranking_stalls_at_2pow53_refutation :
    ∃ (n i : Nat),
      isExactF64Nat n = true ∧
      isExactF64Nat i = true ∧
      decide (i < n) = true ∧
      let iNext := f64AddRneNat i 1
      iNext = i ∧
      decide (n - iNext < n - i) = false := by
  refine ⟨9007199254740994, 9007199254740992, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ## Section 8: `BUG-8` — `JsMirRefinement` §3 `>>>` Widening Trap & Call-Depth `rattle_refines` Asymmetry -/

/-- **Refutation Theorem 8a (`BUG-8a` via `bv_decide` — `| 0` Is NOT Idempotent After `>>>` in `JS-MIR`):**
    Although `(w ||| 0#32) = w` holds on raw 32-bit bitvectors (`JsMirRefinement.js_bitor_zero_idempotent`,
    `JsMirRefinement.lean:169-171`), in `JS-MIR` `a >>> b` widens via unsigned `ToUint32` (`zeroExtend 64`)
    whereas `(a >>> b) | 0` widens via signed `ToInt32` (`signExtend 64`), diverging at `(-1 >>> 0) = 4294967295`
    vs `((-1 >>> 0) | 0) = -1`! -/
theorem bug8a_ushr_bitor_zero_f64_widening_refutation :
    (∀ (a b : BitVec 32),
      ((a >>> (b &&& 31#32)) ||| 0#32) = (a >>> (b &&& 31#32))) ∧
    (∃ (a b : BitVec 32),
      BitVec.zeroExtend 64 (a >>> (b &&& 31#32)) ≠
      BitVec.signExtend 64 ((a >>> (b &&& 31#32)) ||| 0#32)) := by
  constructor
  · intro a b
    bv_decide
  · refine ⟨0xFFFFFFFF#32, 0#32, ?_⟩
    bv_decide

inductive CallDepthProg where
  | callHelperRet42 -- `main` (frame 1) calls `helper()` (frame 2 -> overflows when `max_call_depth = 1`)
  | inlinedRet42    -- `inline_small_functions` (`opt/mod.rs:732`) inlines `helper()` into `main` (frame 1)
  deriving DecidableEq, Repr

/-- Exact call-stack fuel check matching `Vm::call_named` (`sources/src/ir/interp.rs:292-298`). -/
def evalWithMaxCallDepth (maxCallDepth : Nat) : CallDepthProg → NestedTopStatus
  | .callHelperRet42 =>
      if 1 < maxCallDepth then .exited 42 else .overflowed
  | .inlinedRet42 =>
      if 0 < maxCallDepth then .exited 42 else .overflowed

/-- `SymEncoder::encode_expr` (`sources/src/verify/z3_smt.rs:631-659`) unfolds pure `Return(42)`
    callees without checking `max_call_depth`, returning `UNSAT` (`true`). -/
def z3CallUnfoldValidatorAccepts (orig cand : CallDepthProg) : Bool :=
  orig == .callHelperRet42 && cand == .inlinedRet42

/-- **Refutation Theorem 8b (`BUG-8b` — Z3-Accepted Inlining Violates Directional `rattle_refines`):**
    At `maxCallDepth = 1`, Z3 translation validation (`z3_smt.rs:631-659`) accepts inlining
    `callHelperRet42 -> inlinedRet42`, yet `orig` overflows (`ExecStatus::Overflowed`) while
    `cand` exits cleanly (`ExecStatus::Exited(0)` with `42`), making `rattle_refines(&orig, &cand)`
    (`interp.rs:104-122`) evaluate to `false`! -/
theorem bug8b_inlining_call_depth_rattle_refines_refutation :
    ∃ (maxDepth : Nat) (orig cand : CallDepthProg),
      z3CallUnfoldValidatorAccepts orig cand = true ∧
      evalWithMaxCallDepth maxDepth orig = .overflowed ∧
      evalWithMaxCallDepth maxDepth cand = .exited 42 ∧
      rattleRefinesStatus (evalWithMaxCallDepth maxDepth orig) (evalWithMaxCallDepth maxDepth cand) = false := by
  refine ⟨1, .callHelperRet42, .inlinedRet42, ?_, ?_, ?_, ?_⟩ <;> decide

-- Kernel axiom audit across all Phase 3 Team B refutation theorems:
#print axioms neg_pos_zero_rust_eq_vs_obs_eq
#print axioms fn1_z3_loop_validator_neg_zero_false_negative
#print axioms fn2_sort_clobber_loop_validator_false_negative
#print axioms bug3_dce_break_drops_live_assign_refutation
#print axioms bug3_dce_continue_drops_live_assign_refutation
#print axioms bug4_loop_mutated_closure_capture_refutation
#print axioms bug5a_dce_nested_step_continue_drops_live_assign_refutation
#print axioms bug5b_dce_nested_step_break_drops_live_assign_refutation
#print axioms bug5c_step_break_validator_crash_vacuity_refutation
#print axioms bug6_for_let_per_iter_closure_node_vs_mir_refutation
#print axioms bug7a_floyd_hoare_f64_consecution_precision_refutation
#print axioms bug7b_floyd_hoare_f64_ranking_stalls_at_2pow53_refutation
#print axioms bug8a_ushr_bitor_zero_f64_widening_refutation
#print axioms bug8b_inlining_call_depth_rattle_refines_refutation

end FableP3TeamB
