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

-- Kernel axiom audit across all Phase 3 Team B refutation theorems:
#print axioms neg_pos_zero_rust_eq_vs_obs_eq
#print axioms fn1_z3_loop_validator_neg_zero_false_negative
#print axioms fn2_sort_clobber_loop_validator_false_negative
#print axioms bug3_dce_break_drops_live_assign_refutation
#print axioms bug3_dce_continue_drops_live_assign_refutation
#print axioms bug4_loop_mutated_closure_capture_refutation

end FableP3TeamB
