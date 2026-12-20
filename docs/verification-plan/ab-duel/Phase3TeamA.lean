/-
  Phase 3 Team A Formal Verification Suite (`FableP3TeamA`)
  =========================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`), zero proof holes.

  Mechanically proves:
    1. Bit-exact 32-bit `BVDecide` theorems for ECMAScript `ToInt32`/`ToUint32`
       shift-count masking (`< 32`), mod-32 shift periodicity, `| 0` idempotence,
       signed `>>` vs unsigned `>>>` (agreement on non-negative inputs, sign
       preservation/clearing, and `-1 >>> 0 = 4294967295` 64-bit widening separation),
       and Murmur3 `rotl32` (`rotl17`, `rotl15`, `rotl13`, and general `0 < r < 32`);
    2. Inductive Floyd-Hoare summation loop correctness: Initiation, Consecution,
       Ranking variant `> 0` and strict decrease, Postcondition `2 * acc = n * (n - 1)`,
       plus total functional correctness of an executable summation loop;
    3. Structured `While { cond, step, body }` operational semantics proving that
       `Continue` (at top level or nested inside `Seq`/`If`) ALWAYS executes `step`
       before re-evaluating `cond`, plus separation against naive `while` desugaring;
    4. Explicit existential (`∃`) Non-Vacuity witnesses for every theorem family.
-/

import Std.Tactic.BVDecide

namespace FableP3TeamA

/-! ## Section 1: Bit-Exact 32-Bit `ToInt32` / `ToUint32` Bitwise Semantics (`BVDecide`) -/

/-- ECMAScript 5-bit shift count mask (`ToUint32(b) & 0x1f`). -/
def mask5 (b : BitVec 32) : BitVec 32 :=
  b &&& 31#32

/-- ECMAScript 32-bit left shift `a << b`. -/
def jsShl32 (a b : BitVec 32) : BitVec 32 :=
  a <<< mask5 b

/-- ECMAScript 32-bit signed arithmetic right shift `a >> b`. -/
def jsShrSigned32 (a b : BitVec 32) : BitVec 32 :=
  BitVec.sshiftRight' a (mask5 b)

/-- ECMAScript 32-bit unsigned logical right shift `a >>> b`. -/
def jsShrUnsigned32 (a b : BitVec 32) : BitVec 32 :=
  a >>> mask5 b

/-- ECMAScript `a | 0` `ToInt32` coercion idiom on 32-bit words. -/
def jsBitOrZero32 (a : BitVec 32) : BitVec 32 :=
  a ||| 0#32

/-- Murmur3 32-bit rotate-left `(x << r) | (x >>> (32 - r))` lowered via JS shifts. -/
def murmur3Rotl32 (x r : BitVec 32) : BitVec 32 :=
  jsShl32 x r ||| jsShrUnsigned32 x (32#32 - r)

/-- **Theorem 1.1 (`bv_decide`):** Shift-count masking `b &&& 31#32` is strictly `< 32`
    for all `2^32` inputs, ruling out C++20 `[expr.shift]` undefined behavior. -/
theorem thm_shift_mask_lt_32 (b : BitVec 32) :
    BitVec.ult (mask5 b) 32#32 = true := by
  unfold mask5
  bv_decide

/-- **Theorem 1.2 (`bv_decide`):** Shift counts in `<<`, `>>`, and `>>>` are periodic modulo 32. -/
theorem thm_shift_periodic_mod32 (a b k : BitVec 32) :
    jsShl32 a (b + (k <<< 5#32)) = jsShl32 a b ∧
    jsShrSigned32 a (b + (k <<< 5#32)) = jsShrSigned32 a b ∧
    jsShrUnsigned32 a (b + (k <<< 5#32)) = jsShrUnsigned32 a b := by
  unfold jsShl32 jsShrSigned32 jsShrUnsigned32 mask5
  bv_decide

/-- **Theorem 1.3a (`bv_decide`):** `a | 0` is bit-exact idempotent on `BitVec 32`. -/
theorem thm_bitor_zero_idempotent (a : BitVec 32) :
    jsBitOrZero32 a = a := by
  unfold jsBitOrZero32
  bv_decide

/-- **Theorem 1.3b (`bv_decide`):** Redundant outer `| 0` after any 32-bit bitwise op is idempotent. -/
theorem thm_double_bitor_zero (a b : BitVec 32) :
    jsBitOrZero32 (a ||| b) = (a ||| b) ∧
    jsBitOrZero32 (a &&& b) = (a &&& b) ∧
    jsBitOrZero32 (a ^^^ b) = (a ^^^ b) ∧
    jsBitOrZero32 (jsShl32 a b) = jsShl32 a b ∧
    jsBitOrZero32 (jsShrSigned32 a b) = jsShrSigned32 a b := by
  unfold jsBitOrZero32 jsShl32 jsShrSigned32 mask5
  bv_decide

/-- **Theorem 1.4a (`bv_decide`):** On non-negative 32-bit signed integers (`slt a 0 = false`),
    signed `>>` and unsigned `>>>` produce identical 32-bit results for all shift counts. -/
theorem thm_shr_signed_eq_unsigned_nonneg (a b : BitVec 32)
    (hNonNeg : BitVec.slt a 0#32 = false) :
    jsShrSigned32 a b = jsShrUnsigned32 a b := by
  unfold jsShrSigned32 jsShrUnsigned32 mask5
  bv_decide

/-- **Theorem 1.4b (`bv_decide`):** Signed `>>` preserves the sign bit on negative inputs (`a < 0`),
    whereas unsigned `>>>` clears the sign bit whenever `mask5 b ≠ 0`. -/
theorem thm_shr_signed_vs_unsigned_sign_behavior (a b : BitVec 32)
    (hNeg : BitVec.slt a 0#32 = true)
    (hShiftPos : mask5 b ≠ 0#32) :
    BitVec.slt (jsShrSigned32 a b) 0#32 = true ∧
    BitVec.slt (jsShrUnsigned32 a b) 0#32 = false ∧
    jsShrSigned32 a b ≠ jsShrUnsigned32 a b := by
  unfold jsShrSigned32 jsShrUnsigned32 mask5 at *
  bv_decide

/-- **Theorem 1.4c (`bv_decide`):** At shift count `0`, widening `a >>> 0` as unsigned (`ToUint32`)
    vs `a >> 0` as signed (`ToInt32`) strictly diverges on every negative 32-bit input (`M07`). -/
theorem thm_ushr_zero_vs_sshr_zero_widen64 (a : BitVec 32)
    (hNeg : BitVec.slt a 0#32 = true) :
    BitVec.zeroExtend 64 (jsShrUnsigned32 a 0#32) ≠
    BitVec.signExtend 64 (jsShrSigned32 a 0#32) := by
  unfold jsShrUnsigned32 jsShrSigned32 mask5
  bv_decide

/-- **Theorem 1.5a (`bv_decide`):** Murmur3 `rotl32` at `r = 17`, `15`, and `13` matches
    canonical `BitVec.rotateLeft`. -/
theorem thm_murmur3_rotl_constants (x : BitVec 32) :
    murmur3Rotl32 x 17#32 = BitVec.rotateLeft x 17 ∧
    murmur3Rotl32 x 15#32 = BitVec.rotateLeft x 15 ∧
    murmur3Rotl32 x 13#32 = BitVec.rotateLeft x 13 := by
  unfold murmur3Rotl32 jsShl32 jsShrUnsigned32 mask5
  bv_decide

/-- **Theorem 1.5b (`bv_decide`):** General parameterized `murmur3Rotl32 x r` for all `0 < r < 32`
    is inverted by `murmur3Rotl32 · (32 - r)` (bijection on `BitVec 32`). -/
theorem thm_murmur3_rotl32_bijective (x r : BitVec 32)
    (hLo : BitVec.ult 0#32 r = true)
    (hHi : BitVec.ult r 32#32 = true) :
    murmur3Rotl32 (murmur3Rotl32 x r) (32#32 - r) = x := by
  unfold murmur3Rotl32 jsShl32 jsShrUnsigned32 mask5
  bv_decide

/-- **Non-Vacuity 1 (`∃` Witnesses for Bitwise Theorems):** -/
theorem nonvacuity_bitwise_suite :
    (∃ b : BitVec 32, BitVec.ult 31#32 b = true ∧ BitVec.ult (mask5 b) 32#32 = true) ∧
    (∃ a : BitVec 32, a ≠ 0#32 ∧ jsBitOrZero32 a = a) ∧
    (∃ a b : BitVec 32,
      BitVec.slt a 0#32 = false ∧ mask5 b ≠ 0#32 ∧ jsShrSigned32 a b = jsShrUnsigned32 a b) ∧
    (∃ a b : BitVec 32,
      BitVec.slt a 0#32 = true ∧ mask5 b ≠ 0#32 ∧ jsShrSigned32 a b ≠ jsShrUnsigned32 a b) ∧
    (∃ a : BitVec 32,
      BitVec.slt a 0#32 = true ∧ (jsShrUnsigned32 a 0#32).toNat = 4294967295) ∧
    (∃ x r : BitVec 32,
      BitVec.ult 0#32 r = true ∧ BitVec.ult r 32#32 = true ∧
      murmur3Rotl32 x r ≠ x ∧ murmur3Rotl32 x 17#32 = BitVec.rotateLeft x 17) := by
  refine ⟨⟨100#32, ?_, ?_⟩, ⟨0x12345678#32, ?_, ?_⟩, ⟨0x40000000#32, 3#32, ?_, ?_, ?_⟩,
          ⟨0xFFFFFFFF#32, 1#32, ?_, ?_, ?_⟩, ⟨0xFFFFFFFF#32, ?_, ?_⟩,
          ⟨0x01234567#32, 17#32, ?_, ?_, ?_, ?_⟩⟩ <;> decide


/-! ## Section 2: Inductive Floyd-Hoare Summation Loop Correctness (`Z3_T07`) -/

/-- Inductive loop invariant `0 ≤ i ≤ n ∧ 2 * acc = i * (i - 1)` for `while (i < n) { acc += i; i += 1; }`. -/
def sumInv (i acc n : Int) : Prop :=
  0 ≤ i ∧ i ≤ n ∧ 2 * acc = i * (i - 1)

/-- Well-founded integer ranking variant `n - i`. -/
def sumRank (i n : Int) : Int :=
  n - i

/-- **Theorem 2.1 (Floyd-Hoare Initiation):** Precondition `0 ≤ n` establishes `sumInv 0 0 n`. -/
theorem floyd_hoare_initiation (n : Int) (hNonNeg : 0 ≤ n) :
    sumInv 0 0 n := by
  refine ⟨by omega, hNonNeg, by decide⟩

private theorem gauss_step_algebra (i acc : Int) (hEq : 2 * acc = i * (i - 1)) :
    2 * (acc + i) = (i + 1) * ((i + 1) - 1) := by
  have hLhs : 2 * (acc + i) = 2 * acc + 2 * i := Int.mul_add 2 acc i
  have hSub : (i + 1) - 1 = i := by omega
  have hRhs : (i + 1) * i = i * i + 1 * i := Int.add_mul i 1 i
  have hExpand : i * (i - 1) = i * i - i * 1 := Int.mul_sub i i 1
  rw [hLhs, hEq, hSub, hRhs, hExpand]
  omega

/-- **Theorem 2.2 (Floyd-Hoare Consecution):** `sumInv i acc n ∧ i < n` preserves `sumInv (i + 1) (acc + i) n`. -/
theorem floyd_hoare_consecution (n i acc : Int)
    (hInv : sumInv i acc n) (hCond : i < n) :
    sumInv (i + 1) (acc + i) n := by
  rcases hInv with ⟨hLo, _, hEq⟩
  exact ⟨by omega, by omega, gauss_step_algebra i acc hEq⟩

/-- **Theorem 2.3 (Floyd-Hoare Ranking Variant `> 0` & Strict Decrease):** -/
theorem floyd_hoare_ranking_variant (n i acc : Int)
    (hInv : sumInv i acc n) (hCond : i < n) :
    0 < sumRank i n ∧ sumRank (i + 1) n < sumRank i n := by
  let _ := hInv
  unfold sumRank
  omega

/-- **Theorem 2.4 (Floyd-Hoare Postcondition):** Loop exit `¬(i < n)` implies `2 * acc = n * (n - 1)`. -/
theorem floyd_hoare_postcondition (n i acc : Int)
    (hInv : sumInv i acc n) (hExit : ¬(i < n)) :
    i = n ∧ 2 * acc = n * (n - 1) := by
  rcases hInv with ⟨_, hHi, hEq⟩
  have hEqN : i = n := by omega
  subst hEqN
  exact ⟨rfl, hEq⟩

/-- Executable tail-recursive runner for `while (i < n) { acc := acc + i; i := i + 1 }`. -/
def runSumLoop : Nat → Int → Int → Int → Option (Int × Int)
  | 0, _, _, _ => none
  | fuel + 1, i, acc, n =>
    if i < n then
      runSumLoop fuel (i + 1) (acc + i) n
    else
      some (i, acc)

/-- **Theorem 2.5 (Total Inductive Loop Correctness):** Starting from `(i = 0, acc = 0)` for any `n : Nat`,
    `runSumLoop (n + 1) 0 0 n` terminates with `some (n, acc)` satisfying `2 * acc = n * (n - 1)`. -/
theorem floyd_hoare_total_correctness (n : Nat) :
    ∃ acc : Int,
      runSumLoop (n + 1) 0 0 (n : Int) = some ((n : Int), acc) ∧
      2 * acc = (n : Int) * ((n : Int) - 1) := by
  have hInit : sumInv 0 0 (n : Int) := floyd_hoare_initiation (n : Int) (by omega)
  have hStep : ∀ (k : Nat) (i acc : Int),
      sumInv i acc (n : Int) →
      (n : Int) - i = (k : Int) →
      ∃ accFinal : Int,
        runSumLoop (k + 1) i acc (n : Int) = some ((n : Int), accFinal) ∧
        2 * accFinal = (n : Int) * ((n : Int) - 1) := by
    intro k
    induction k with
    | zero =>
      intro i acc hInv hRem
      have hNotLt : ¬(i < (n : Int)) := by omega
      have hEval : runSumLoop 1 i acc (n : Int) = some (i, acc) := by
        simp [runSumLoop, hNotLt]
      have hPost := floyd_hoare_postcondition (n : Int) i acc hInv hNotLt
      exact ⟨acc, by rw [hEval, hPost.1], hPost.2⟩
    | succ m ih =>
      intro i acc hInv hRem
      have hLt : i < (n : Int) := by omega
      have hEval : runSumLoop (m + 2) i acc (n : Int) = runSumLoop (m + 1) (i + 1) (acc + i) (n : Int) := by
        simp [runSumLoop, hLt]
      rw [hEval]
      exact ih (i + 1) (acc + i)
        (floyd_hoare_consecution (n : Int) i acc hInv hLt)
        (by omega)
  exact hStep n 0 0 hInit (by omega)

/-- **Non-Vacuity 2 (`∃` Witnesses for Floyd-Hoare VCs & Total Loop Execution):** -/
theorem nonvacuity_floyd_hoare_suite :
    (∃ n : Int, 0 < n ∧ sumInv 0 0 n) ∧
    (∃ n i acc : Int,
      sumInv i acc n ∧ i < n ∧ 0 < acc ∧
      sumInv (i + 1) (acc + i) n ∧
      0 < sumRank i n ∧ sumRank (i + 1) n < sumRank i n) ∧
    (∃ n acc : Int,
      0 < n ∧ runSumLoop 11 0 0 n = some (n, acc) ∧ 2 * acc = n * (n - 1) ∧ acc = 45) := by
  refine ⟨⟨10, by omega, floyd_hoare_initiation 10 (by omega)⟩,
          ⟨10, 4, 6, ?_, by omega, by omega, ?_, ?_⟩,
          ⟨10, 45, by omega, rfl, by decide, rfl⟩⟩
  · exact ⟨by omega, by omega, by decide⟩
  · exact ⟨by omega, by omega, by decide⟩
  · unfold sumRank; omega


/-! ## Section 3: Structured `While { cond, step, body }` Operational Semantics -/

/-- Control-flow signal matching `sources/src/ir/interp.rs` (`FlowSignal`). -/
inductive FlowSignal where
  | next
  | brk
  | cont
  | ret (val : Int)
  deriving DecidableEq, Repr

/-- Execution state with two named loop registers (`i`, `s`) and an event log recording
    exact ordering of condition checks, body actions, and `step` executions. -/
structure LoopState where
  i : Int
  s : Int
  events : List String
  deriving DecidableEq, Repr

def LoopState.log (st : LoopState) (ev : String) : LoopState :=
  { st with events := st.events ++ [ev] }

/-- Structured `JS-MIR` statement fragment modeling `MirStmt::While { cond, step, body }`,
    `Seq`, `If`, `Break`, `Continue`, and `Return` (`sources/src/ir/mod.rs:210-291`). -/
inductive MirLoopStmt where
  | skip
  | modify (f : LoopState → LoopState)
  | seq (s1 s2 : MirLoopStmt)
  | ite (cond : LoopState → Bool) (thenS elseS : MirLoopStmt)
  | whileLoop (cond : LoopState → Bool) (step : Option MirLoopStmt) (body : MirLoopStmt)
  | brk
  | cont
  | ret (f : LoopState → Int)

/-- Fuel-bounded big-step operational semantics matching `Vm::exec_stmt` (`interp.rs:312-449`),
    also logging `"cond"` on each loop guard evaluation so re-evaluation order is observable. -/
def execMirStmt : Nat → LoopState → MirLoopStmt → Option (FlowSignal × LoopState)
  | 0, _, _ => none
  | _ + 1, st, .skip => some (.next, st)
  | _ + 1, st, .modify f => some (.next, f st)
  | fuel + 1, st, .seq s1 s2 =>
    match execMirStmt fuel st s1 with
    | some (.next, st1) => execMirStmt fuel st1 s2
    | other => other
  | fuel + 1, st, .ite cond thenS elseS =>
    if cond st then execMirStmt fuel st thenS else execMirStmt fuel st elseS
  | fuel + 1, st, .whileLoop cond stepOpt body =>
    let stCond := st.log "cond"
    if !cond st then
      some (.next, stCond)
    else
      match execMirStmt fuel stCond body with
      | none => none
      | some (.brk, stBody) => some (.next, stBody)
      | some (.ret v, stBody) => some (.ret v, stBody)
      | some (.next, stBody) | some (.cont, stBody) =>
        match stepOpt with
        | none => execMirStmt fuel stBody (.whileLoop cond none body)
        | some stepS =>
          match execMirStmt fuel stBody stepS with
          | none => none
          | some (.next, stStep) => execMirStmt fuel stStep (.whileLoop cond (some stepS) body)
          | some (otherSig, stStep) => some (otherSig, stStep)
  | _ + 1, st, .brk => some (.brk, st)
  | _ + 1, st, .cont => some (.cont, st)
  | _ + 1, st, .ret f => some (.ret (f st), st)

/-- **Theorem 3.1 (`Continue` Always Executes `step` Before Re-evaluating `cond`):**
    For ANY `cond`, `stepS`, `body`, `fuel`, and state `st`, whenever `cond st = true` and
    `body` exits via `FlowSignal.cont` in state `stBody` (and `stepS` completes normally in
    state `stStep`), `whileLoop cond (some stepS) body` ALWAYS executes `stepS` on `stBody`
    and re-enters the loop at `stStep` (so the next `cond` check observes `stStep`, never `stBody`). -/
theorem while_continue_executes_step_before_recond
    (fuel : Nat) (st stBody stStep : LoopState)
    (cond : LoopState → Bool) (stepS body : MirLoopStmt)
    (hCondTrue : cond st = true)
    (hBodyCont : execMirStmt (fuel + 1) (st.log "cond") body = some (.cont, stBody))
    (hStepNext : execMirStmt (fuel + 1) stBody stepS = some (.next, stStep)) :
    execMirStmt (fuel + 2) st (.whileLoop cond (some stepS) body) =
    execMirStmt (fuel + 1) stStep (.whileLoop cond (some stepS) body) := by
  simp [execMirStmt, hCondTrue, hBodyCont, hStepNext]

/-- **Theorem 3.2 (Nested `Continue` Inside `Seq` Skips Remaining Body AND Runs `step`):**
    In `body = seq (seq pre cont) skippedTail`, `Continue` aborts `skippedTail`, executes
    `stepS`, and immediately re-evaluates `cond` on the post-`stepS` state `stStep`! -/
theorem while_nested_seq_continue_skips_tail_and_runs_step
    (fuel : Nat) (st stPre stStep : LoopState)
    (cond : LoopState → Bool) (pre skippedTail stepS : MirLoopStmt)
    (hCondTrue : cond st = true)
    (hPre : execMirStmt fuel (st.log "cond") pre = some (.next, stPre))
    (hStep : execMirStmt (fuel + 2) stPre stepS = some (.next, stStep)) :
    let body := MirLoopStmt.seq (.seq pre .cont) skippedTail
    execMirStmt (fuel + 3) st (.whileLoop cond (some stepS) body) =
    execMirStmt (fuel + 2) stStep (.whileLoop cond (some stepS) body) := by
  intro body
  have hBody : execMirStmt (fuel + 2) (st.log "cond") body = some (.cont, stPre) := by
    cases fuel with
    | zero => simp [execMirStmt] at hPre
    | succ f =>
      dsimp only [body, execMirStmt]
      rw [hPre]
  exact while_continue_executes_step_before_recond (fuel + 1) st stPre stStep cond stepS body hCondTrue hBody hStep

/-- Concrete `for`-loop with `continue` (`ab_duel.rs` `TP-3.2`):
    `for (let i = 0; i < 6; i = i + 1) { if (i % 2 === 0) { continue; } s = s + i; }` -/
def oddSumCond (st : LoopState) : Bool := decide (st.i < 6)

def oddSumStep : MirLoopStmt :=
  .modify (fun st => { st with i := st.i + 1, events := st.events ++ ["step"] })

def oddSumBody : MirLoopStmt :=
  .seq
    (.ite (fun st => decide (st.i % 2 = 0)) .cont .skip)
    (.modify (fun st => { st with s := st.s + st.i, events := st.events ++ ["body_add"] }))

/-- Structured `JS-MIR` lowering (`While { cond, step: some oddSumStep, body: oddSumBody }`). -/
def structuredForOddSum : MirLoopStmt :=
  .whileLoop oddSumCond (some oddSumStep) oddSumBody

/-- Buggy naive `while` desugaring (`While { cond, step: none, body: Seq(oddSumBody, oddSumStep) }`)
    where `continue` jumps over `oddSumStep`! -/
def naiveDesugaredOddSum : MirLoopStmt :=
  .whileLoop oddSumCond none (.seq oddSumBody oddSumStep)

/-- **Theorem 3.3 (Structured `While` Terminates with `s = 9` & Exact `"step"`-Before-`"cond"` Trace,
    Whereas Naive Desugaring Diverges on `i = 0`):** -/
theorem structured_vs_naive_continue_separation :
    let init : LoopState := { i := 0, s := 0, events := [] }
    (∃ finalSt : LoopState,
      execMirStmt 20 init structuredForOddSum = some (.next, finalSt) ∧
      finalSt.i = 6 ∧
      finalSt.s = 9 ∧
      finalSt.events = [
        "cond", "step",
        "cond", "body_add", "step",
        "cond", "step",
        "cond", "body_add", "step",
        "cond", "step",
        "cond", "body_add", "step",
        "cond"
      ]) ∧
    execMirStmt 20 init naiveDesugaredOddSum = none := by
  refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Non-Vacuity 3 (`∃` Witnesses for Structured `While` & Nested `Seq` `Continue`):** -/
theorem nonvacuity_while_continue_suite :
    (∃ (st stBody stStep : LoopState) (fuel : Nat),
      oddSumCond st = true ∧
      execMirStmt (fuel + 1) (st.log "cond") oddSumBody = some (.cont, stBody) ∧
      execMirStmt (fuel + 1) stBody oddSumStep = some (.next, stStep) ∧
      stBody.i ≠ stStep.i ∧
      execMirStmt (fuel + 2) st structuredForOddSum =
      execMirStmt (fuel + 1) stStep structuredForOddSum) ∧
    (∃ (st finalSt : LoopState),
      let poisonedBody := MirLoopStmt.seq
        (.seq (.modify (fun x => x.log "pre")) .cont)
        (.modify (fun x => { x with s := -999 }))
      let loopStmt := MirLoopStmt.whileLoop (fun x => decide (x.i < 2)) (some oddSumStep) poisonedBody
      execMirStmt 12 st loopStmt = some (.next, finalSt) ∧
      finalSt.i = 2 ∧
      finalSt.s = 0 ∧
      finalSt.events = ["cond", "pre", "step", "cond", "pre", "step", "cond"]) := by
  refine ⟨⟨{ i := 0, s := 0, events := [] },
           { i := 0, s := 0, events := ["cond"] },
           { i := 1, s := 0, events := ["cond", "step"] },
           5, rfl, rfl, rfl, by decide, rfl⟩,
          ⟨{ i := 0, s := 0, events := [] },
           { i := 2, s := 0, events := ["cond", "pre", "step", "cond", "pre", "step", "cond"] },
           rfl, rfl, rfl, rfl⟩⟩

-- Kernel Axiom Audit (`#print axioms` across all three theorem families + non-vacuity suites):
#print axioms thm_shift_mask_lt_32
#print axioms thm_shift_periodic_mod32
#print axioms thm_bitor_zero_idempotent
#print axioms thm_double_bitor_zero
#print axioms thm_shr_signed_eq_unsigned_nonneg
#print axioms thm_shr_signed_vs_unsigned_sign_behavior
#print axioms thm_ushr_zero_vs_sshr_zero_widen64
#print axioms thm_murmur3_rotl_constants
#print axioms thm_murmur3_rotl32_bijective
#print axioms nonvacuity_bitwise_suite
#print axioms floyd_hoare_initiation
#print axioms floyd_hoare_consecution
#print axioms floyd_hoare_ranking_variant
#print axioms floyd_hoare_postcondition
#print axioms floyd_hoare_total_correctness
#print axioms nonvacuity_floyd_hoare_suite
#print axioms while_continue_executes_step_before_recond
#print axioms while_nested_seq_continue_skips_tail_and_runs_step
#print axioms structured_vs_naive_continue_separation
#print axioms nonvacuity_while_continue_suite

end FableP3TeamA
