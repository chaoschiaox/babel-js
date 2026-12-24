/-
  Phase 3 Team A Formal Verification Suite (`FableP3TeamA`)
  =========================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`), zero proof holes.

  Mechanically proves:
    1. Bit-exact 32-bit `BVDecide` theorems for ECMAScript `ToInt32`/`ToUint32`
       shift-count masking (`< 32`), mod-32 shift periodicity, `| 0` idempotence,
       `~` bitwise NOT involution/two's-complement/De Morgan laws, signed `>>` vs
       unsigned `>>>` (agreement on non-negative inputs, sign preservation/clearing,
       and `-1 >>> 0 = 4294967295` 64-bit widening separation), and Murmur3 `rotl32`
       (`rotl17`, `rotl15`, `rotl13`, and general `0 < r < 32`);
    2. Inductive Floyd-Hoare summation loop correctness: Initiation, Consecution,
       Ranking variant `> 0` and strict decrease, Postcondition `2 * acc = n * (n - 1)`,
       plus total functional correctness of an executable summation loop;
    3. Structured `While { cond, step, body }` operational semantics proving that
       `Continue` (at top level or nested inside `Seq`/`If`) ALWAYS executes `step`
       before re-evaluating `cond`, separation against naive `while` desugaring, and
       pointwise `While` congruence justifying `z3_smt.rs` structured loop validation;
    4. Universal `strip_types_for_node` ↔ `JS-MIR` `for`-loop simulation across
       arbitrary `init`/`step` statements (`VarDecl`, `Assign`, `MemberAssign`,
       `IndexAssign`, `ExprStmt`) with `Continue`/`Break`/`Return`, plus concrete
       `MemberAssign` + `Continue` parity and legacy-stripper divergence refutation;
    5. Explicit existential (`∃`) Non-Vacuity witnesses for every theorem family.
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

/-- ECMAScript `~a` 32-bit bitwise NOT (`UnOp::BitNot` in `interp.rs:481`, `z3_bitnot` in `z3_smt.rs:411`). -/
def jsBitNot32 (a : BitVec 32) : BitVec 32 :=
  ~~~a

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

/-- **Theorem 1.6 (`bv_decide`):** `~` bitwise NOT (`UnOp::BitNot` / `z3_bitnot`) satisfies
    `~~a = a | 0`, two's-complement negation `~a = -a - 1`, De Morgan duality over `&`/`|`,
    and 32-bit word agreement `a >>> 0 = a | 0` prior to `ToUint32` vs `ToInt32` widening. -/
theorem thm_bitnot_involution_demorgan_ushr0 (a b : BitVec 32) :
    jsBitNot32 (jsBitNot32 a) = jsBitOrZero32 a ∧
    jsBitNot32 a = (-a - 1#32) ∧
    jsBitNot32 (a &&& b) = (jsBitNot32 a ||| jsBitNot32 b) ∧
    jsBitNot32 (a ||| b) = (jsBitNot32 a &&& jsBitNot32 b) ∧
    jsShrUnsigned32 a 0#32 = jsBitOrZero32 a := by
  unfold jsBitNot32 jsBitOrZero32 jsShrUnsigned32 mask5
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

/-- **Theorem 3.4 (Structured `While` Refinement Congruence — `z3_smt.rs` Loop Validator):**
    Justifies `match_single_stmt` on `MirStmt::While { cond, step, body }` (`z3_smt.rs:1683-1702`):
    if `orig` and `cand` have pointwise equivalent loop guards, equivalent bodies, and aligned
    `(none, none)` or pointwise equivalent `(some sa, some sb)` steps, then the two `While` loops
    produce identical `(FlowSignal × LoopState)` outcomes for every fuel budget and initial state. -/
theorem while_refinement_congruence
    (cond1 cond2 : LoopState → Bool)
    (step1 step2 : Option MirLoopStmt)
    (body1 body2 : MirLoopStmt)
    (hCond : ∀ st, cond1 st = cond2 st)
    (hBody : ∀ fuel st, execMirStmt fuel st body1 = execMirStmt fuel st body2)
    (hStep :
      (step1 = none ∧ step2 = none) ∨
      ∃ sa sb, step1 = some sa ∧ step2 = some sb ∧
        ∀ fuel st, execMirStmt fuel st sa = execMirStmt fuel st sb) :
    ∀ fuel st,
      execMirStmt fuel st (.whileLoop cond1 step1 body1) =
      execMirStmt fuel st (.whileLoop cond2 step2 body2) := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ f ih =>
    intro st
    simp only [execMirStmt, hCond st, hBody f (st.log "cond")]
    cases hNot : (!cond2 st) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hB : execMirStmt f (st.log "cond") body2 with
      | none => rfl
      | some resB =>
        rcases resB with ⟨sigB, stBody⟩
        cases sigB with
        | brk => rfl
        | ret v => rfl
        | next =>
          rcases hStep with ⟨hN1, hN2⟩ | ⟨sa, sb, hS1, hS2, hEqS⟩
          · subst hN1; subst hN2; exact ih stBody
          · subst hS1; subst hS2
            simp only [hEqS f stBody]
            cases hSt : execMirStmt f stBody sb with
            | none => rfl
            | some resS =>
              rcases resS with ⟨sigS, stStep⟩
              cases sigS with
              | next => exact ih stStep
              | brk => rfl
              | cont => rfl
              | ret v => rfl
        | cont =>
          rcases hStep with ⟨hN1, hN2⟩ | ⟨sa, sb, hS1, hS2, hEqS⟩
          · subst hN1; subst hN2; exact ih stBody
          · subst hS1; subst hS2
            simp only [hEqS f stBody]
            cases hSt : execMirStmt f stBody sb with
            | none => rfl
            | some resS =>
              rcases resS with ⟨sigS, stStep⟩
              cases sigS with
              | next => exact ih stStep
              | brk => rfl
              | cont => rfl
              | ret v => rfl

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


/-! ## Section 4: `for`-Loop Arbitrary `init`/`step` Lowering & `strip_types_for_node` Simulation -/

/-- TypeScript type annotations stripped by `strip_types_for_node` (`sources/src/frontend/lexer.rs`). -/
inductive JsTypeAnn where
  | number
  | boolean
  | record (name : String)
  | array (elem : JsTypeAnn)
  deriving DecidableEq, Repr

/-- Execution state modeling local variable `locI`, heap record field `recI` (`rec.i`),
    heap array slot `arr0` (`arr[0]`), accumulator `acc`, and ordered event log. -/
structure ForExecState where
  locI : Int
  recI : Int
  arr0 : Int
  acc : Int
  events : List String
  deriving DecidableEq, Repr

def ForExecState.log (st : ForExecState) (ev : String) : ForExecState :=
  { st with events := st.events ++ [ev] }

/-- All `for (init; cond; step)` header statement forms accepted by `parser.rs:363-386, 424-454`. -/
inductive JsHeaderStmt where
  | varDecl (tyAnn : Option JsTypeAnn) (initVal : Int)
  | varAssign (rhs : ForExecState → Int)
  | memberAssign (rhs : ForExecState → Int)
  | indexAssign (rhs : ForExecState → Int)
  | exprStmt (ev : String)

/-- Typed JS structured loop AST covering `For`, `While`, `Seq`, `If`, `Break`, `Continue`, `Return`,
    and all `JsHeaderStmt` forms (`VarDecl`, `Assign`, `MemberAssign`, `IndexAssign`, `ExprStmt`). -/
inductive JsLoopAst where
  | header (h : JsHeaderStmt)
  | addAcc (rhs : ForExecState → Int)
  | seq (s1 s2 : JsLoopAst)
  | ite (cond : ForExecState → Bool) (thenS elseS : JsLoopAst)
  | whileStmt (cond : ForExecState → Bool) (body : JsLoopAst)
  | forStmt (init : Option JsHeaderStmt) (cond : ForExecState → Bool)
            (step : Option JsHeaderStmt) (body : JsLoopAst)
  | brk
  | cont
  | ret (rhs : ForExecState → Int)

/-- Fixed `strip_types_for_node` (`lexer.rs:508-528`): erases type annotations while preserving
    EVERY `init` and `step` statement form (`VarDecl`, `Assign`, `MemberAssign`, `IndexAssign`, `ExprStmt`). -/
def stripHeaderFixed : JsHeaderStmt → JsHeaderStmt
  | .varDecl _ v => .varDecl none v
  | .varAssign f => .varAssign f
  | .memberAssign f => .memberAssign f
  | .indexAssign f => .indexAssign f
  | .exprStmt ev => .exprStmt ev

def stripTypesFixed : JsLoopAst → JsLoopAst
  | .header h => .header (stripHeaderFixed h)
  | .addAcc f => .addAcc f
  | .seq s1 s2 => .seq (stripTypesFixed s1) (stripTypesFixed s2)
  | .ite c t e => .ite c (stripTypesFixed t) (stripTypesFixed e)
  | .whileStmt c b => .whileStmt c (stripTypesFixed b)
  | .forStmt init c step b =>
    .forStmt (init.map stripHeaderFixed) c (step.map stripHeaderFixed) (stripTypesFixed b)
  | .brk => .brk
  | .cont => .cont
  | .ret f => .ret f

/-- Pre-fix buggy stripper (which matched only `VarDecl`/`Assign` in `init` and only `Assign` in `step`,
    silently erasing `MemberAssign`, `IndexAssign`, and `ExprStmt` in `for` headers to `none`). -/
def stripForInitLegacyBuggy : Option JsHeaderStmt → Option JsHeaderStmt
  | some (.varDecl _ v) => some (.varDecl none v)
  | some (.varAssign f) => some (.varAssign f)
  | _ => none

def stripForStepLegacyBuggy : Option JsHeaderStmt → Option JsHeaderStmt
  | some (.varAssign f) => some (.varAssign f)
  | _ => none

def stripTypesLegacyBuggy : JsLoopAst → JsLoopAst
  | .header h => .header (stripHeaderFixed h)
  | .addAcc f => .addAcc f
  | .seq s1 s2 => .seq (stripTypesLegacyBuggy s1) (stripTypesLegacyBuggy s2)
  | .ite c t e => .ite c (stripTypesLegacyBuggy t) (stripTypesLegacyBuggy e)
  | .whileStmt c b => .whileStmt c (stripTypesLegacyBuggy b)
  | .forStmt init c step b =>
    .forStmt (stripForInitLegacyBuggy init) c (stripForStepLegacyBuggy step) (stripTypesLegacyBuggy b)
  | .brk => .brk
  | .cont => .cont
  | .ret f => .ret f

/-- ECMA-262 Node.js execution of a single `JsHeaderStmt`. -/
def evalJsHeader (h : JsHeaderStmt) (st : ForExecState) : ForExecState :=
  match h with
  | .varDecl _ v => { st with locI := v, events := st.events ++ ["let_loc"] }
  | .varAssign f => { st with locI := f st, events := st.events ++ ["assign_loc"] }
  | .memberAssign f => { st with recI := f st, events := st.events ++ ["member_assign"] }
  | .indexAssign f => { st with arr0 := f st, events := st.events ++ ["index_assign"] }
  | .exprStmt ev => st.log ev

/-- ECMA-262 §14.7.4.2 `ForBodyEvaluation` loop runner for Node.js. -/
def evalNodeForLoop :
    Nat →
    (ForExecState → Bool) →
    (ForExecState → Option (FlowSignal × ForExecState)) →
    Option JsHeaderStmt →
    ForExecState →
    Option (FlowSignal × ForExecState)
  | 0, _, _, _, _ => none
  | fuel + 1, cond, bodyFn, stepOpt, st =>
    let stCond := st.log "cond"
    if !cond st then
      some (.next, stCond)
    else
      match bodyFn stCond with
      | none => none
      | some (.brk, stBody) => some (.next, stBody)
      | some (.ret v, stBody) => some (.ret v, stBody)
      | some (.next, stBody) | some (.cont, stBody) =>
        let stNext := match stepOpt with
          | none => stBody
          | some h => evalJsHeader h stBody
        evalNodeForLoop fuel cond bodyFn stepOpt stNext

/-- ECMA-262 Node.js AST evaluator parameterized by per-loop iteration budget `iterFuel`. -/
def evalNodeAst (iterFuel : Nat) : JsLoopAst → ForExecState → Option (FlowSignal × ForExecState)
  | .header h, st => some (.next, evalJsHeader h st)
  | .addAcc f, st => some (.next, { st with acc := st.acc + f st, events := st.events ++ ["add_acc"] })
  | .seq s1 s2, st =>
    match evalNodeAst iterFuel s1 st with
    | some (.next, st1) => evalNodeAst iterFuel s2 st1
    | other => other
  | .ite cond thenS elseS, st =>
    if cond st then evalNodeAst iterFuel thenS st else evalNodeAst iterFuel elseS st
  | .whileStmt cond body, st =>
    evalNodeForLoop iterFuel cond (evalNodeAst iterFuel body) none st
  | .forStmt init cond step body, st =>
    let stInit := match init with
      | none => st
      | some h => evalJsHeader h st
    evalNodeForLoop iterFuel cond (evalNodeAst iterFuel body) step stInit
  | .brk, st => some (.brk, st)
  | .cont, st => some (.cont, st)
  | .ret f, st => some (.ret (f st), st)

/-- Lowered `JS-MIR` statement representation (`MirStmt` in `sources/src/ir/mod.rs` & `lower.rs`). -/
inductive MirForStmt where
  | letLoc (v : Int)
  | assignLoc (f : ForExecState → Int)
  | recordSet (f : ForExecState → Int)
  | arraySet (f : ForExecState → Int)
  | exprEffect (ev : String)
  | addAcc (f : ForExecState → Int)
  | seq (s1 s2 : MirForStmt)
  | ite (cond : ForExecState → Bool) (thenS elseS : MirForStmt)
  | whileLoop (cond : ForExecState → Bool) (step : Option MirForStmt) (body : MirForStmt)
  | brk
  | cont
  | ret (f : ForExecState → Int)

/-- Lowering of `JsHeaderStmt` to `JS-MIR` (`lower.rs:252-367`: `MemberAssign -> RecordSet`, `IndexAssign -> ArraySet`). -/
def lowerHeaderToMir : JsHeaderStmt → MirForStmt
  | .varDecl _ v => .letLoc v
  | .varAssign f => .assignLoc f
  | .memberAssign f => .recordSet f
  | .indexAssign f => .arraySet f
  | .exprStmt ev => .exprEffect ev

/-- Lowering of `JsLoopAst` to `JS-MIR` (`lower.rs:403-427`: `For { init, cond, step, body }` ->
    `Seq(init, While { cond, step, body })` or `While { cond, step, body }` when `init = none`). -/
def lowerToMirFor : JsLoopAst → MirForStmt
  | .header h => lowerHeaderToMir h
  | .addAcc f => .addAcc f
  | .seq s1 s2 => .seq (lowerToMirFor s1) (lowerToMirFor s2)
  | .ite c t e => .ite c (lowerToMirFor t) (lowerToMirFor e)
  | .whileStmt c b => .whileLoop c none (lowerToMirFor b)
  | .forStmt init c step b =>
    let mirWhile := MirForStmt.whileLoop c (step.map lowerHeaderToMir) (lowerToMirFor b)
    match init with
    | none => mirWhile
    | some h => .seq (lowerHeaderToMir h) mirWhile
  | .brk => .brk
  | .cont => .cont
  | .ret f => .ret f

/-- `JS-MIR` `Vm::exec_stmt` loop runner (`interp.rs:435-453`) executing general `MirForStmt` steps. -/
def execMirWhileLoop :
    Nat →
    (ForExecState → Bool) →
    (ForExecState → Option (FlowSignal × ForExecState)) →
    Option (ForExecState → Option (FlowSignal × ForExecState)) →
    ForExecState →
    Option (FlowSignal × ForExecState)
  | 0, _, _, _, _ => none
  | fuel + 1, cond, bodyFn, stepFnOpt, st =>
    let stCond := st.log "cond"
    if !cond st then
      some (.next, stCond)
    else
      match bodyFn stCond with
      | none => none
      | some (.brk, stBody) => some (.next, stBody)
      | some (.ret v, stBody) => some (.ret v, stBody)
      | some (.next, stBody) | some (.cont, stBody) =>
        match stepFnOpt with
        | none => execMirWhileLoop fuel cond bodyFn none stBody
        | some stepFn =>
          match stepFn stBody with
          | none => none
          | some (.next, stStep) => execMirWhileLoop fuel cond bodyFn (some stepFn) stStep
          | some (otherSig, stStep) => some (otherSig, stStep)

/-- `JS-MIR` statement evaluator (`interp.rs:324-460`). -/
def execMirFor (iterFuel : Nat) : MirForStmt → ForExecState → Option (FlowSignal × ForExecState)
  | .letLoc v, st => some (.next, { st with locI := v, events := st.events ++ ["let_loc"] })
  | .assignLoc f, st => some (.next, { st with locI := f st, events := st.events ++ ["assign_loc"] })
  | .recordSet f, st => some (.next, { st with recI := f st, events := st.events ++ ["member_assign"] })
  | .arraySet f, st => some (.next, { st with arr0 := f st, events := st.events ++ ["index_assign"] })
  | .exprEffect ev, st => some (.next, st.log ev)
  | .addAcc f, st => some (.next, { st with acc := st.acc + f st, events := st.events ++ ["add_acc"] })
  | .seq s1 s2, st =>
    match execMirFor iterFuel s1 st with
    | some (.next, st1) => execMirFor iterFuel s2 st1
    | other => other
  | .ite cond thenS elseS, st =>
    if cond st then execMirFor iterFuel thenS st else execMirFor iterFuel elseS st
  | .whileLoop cond none body, st =>
    execMirWhileLoop iterFuel cond (execMirFor iterFuel body) none st
  | .whileLoop cond (some stepS) body, st =>
    execMirWhileLoop iterFuel cond (execMirFor iterFuel body) (some (execMirFor iterFuel stepS)) st
  | .brk, st => some (.brk, st)
  | .cont, st => some (.cont, st)
  | .ret f, st => some (.ret (f st), st)

/-- **Theorem 4.1 (`strip_types_for_node` Header Preservation & `JS-MIR` Lowering Equivalence):**
    Every `for`-loop header statement `h : JsHeaderStmt` (`VarDecl`, `Assign`, `MemberAssign`,
    `IndexAssign`, `ExprStmt`) preserved by `stripHeaderFixed` executes identically in Node.js and
    in lowered `JS-MIR` (`RecordSet`, `ArraySet`, `Let`, `Assign`, `ExprStmt`). -/
theorem strip_types_for_node_header_mir_equiv
    (iterFuel : Nat) (h : JsHeaderStmt) (st : ForExecState) :
    evalJsHeader (stripHeaderFixed h) st = evalJsHeader h st ∧
    execMirFor iterFuel (lowerHeaderToMir h) st = some (.next, evalJsHeader h st) := by
  cases h <;> exact ⟨rfl, rfl⟩

private theorem node_loop_none_equiv_mir_while
    (iterFuel : Nat)
    (cond : ForExecState → Bool)
    (bodyNode bodyMir : ForExecState → Option (FlowSignal × ForExecState))
    (hBody : ∀ s, bodyNode s = bodyMir s)
    (st : ForExecState) :
    evalNodeForLoop iterFuel cond bodyNode none st =
    execMirWhileLoop iterFuel cond bodyMir none st := by
  induction iterFuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    simp only [evalNodeForLoop, execMirWhileLoop, hBody (st.log "cond")]
    cases hNot : (!cond st) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hB : bodyMir (st.log "cond") with
      | none => rfl
      | some res =>
        rcases res with ⟨sig, stBody⟩
        cases sig with
        | next => exact ih stBody
        | brk => rfl
        | cont => exact ih stBody
        | ret v => rfl

private theorem node_loop_some_equiv_mir_while
    (iterFuel : Nat)
    (cond : ForExecState → Bool)
    (bodyNode bodyMir : ForExecState → Option (FlowSignal × ForExecState))
    (hStep : JsHeaderStmt)
    (stepMir : ForExecState → Option (FlowSignal × ForExecState))
    (hBody : ∀ s, bodyNode s = bodyMir s)
    (hStepEq : ∀ s, stepMir s = some (.next, evalJsHeader hStep s))
    (st : ForExecState) :
    evalNodeForLoop iterFuel cond bodyNode (some (stripHeaderFixed hStep)) st =
    execMirWhileLoop iterFuel cond bodyMir (some stepMir) st := by
  induction iterFuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    simp only [evalNodeForLoop, execMirWhileLoop, hBody (st.log "cond")]
    cases hNot : (!cond st) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hB : bodyMir (st.log "cond") with
      | none => rfl
      | some res =>
        rcases res with ⟨sig, stBody⟩
        have hStrip : evalJsHeader (stripHeaderFixed hStep) stBody = evalJsHeader hStep stBody :=
          (strip_types_for_node_header_mir_equiv 0 hStep stBody).1
        cases sig with
        | next =>
          simp only [hStrip, hStepEq stBody]
          exact ih (evalJsHeader hStep stBody)
        | brk => rfl
        | cont =>
          simp only [hStrip, hStepEq stBody]
          exact ih (evalJsHeader hStep stBody)
        | ret v => rfl

/-- **Theorem 4.2 (Universal `strip_types_for_node` ↔ `JS-MIR` Simulation Theorem):**
    For ALL `iterFuel : Nat`, ALL structured ASTs `ast : JsLoopAst` (with arbitrarily nested
    `for` and `while` loops, `MemberAssign` / `IndexAssign` / `VarDecl` / `Assign` / `ExprStmt`
    `init` and `step` clauses, and `Continue` / `Break` / `Return`), and ALL initial states `st`,
    evaluating the fixed Node.js stripped AST produces the EXACT same `(FlowSignal × ForExecState)`
    as lowering to `JS-MIR` (`lowerToMirFor`) and executing `execMirFor`! -/
theorem strip_types_for_node_mir_simulation
    (iterFuel : Nat) (ast : JsLoopAst) (st : ForExecState) :
    evalNodeAst iterFuel (stripTypesFixed ast) st =
    execMirFor iterFuel (lowerToMirFor ast) st := by
  induction ast generalizing st with
  | header h =>
    rcases strip_types_for_node_header_mir_equiv iterFuel h st with ⟨h1, h2⟩
    simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, h1, h2]
  | addAcc f => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor, ih1 st]
    cases h1 : execMirFor iterFuel (lowerToMirFor s1) st with
    | none => rfl
    | some res1 =>
      rcases res1 with ⟨sig1, st1⟩
      cases sig1 with
      | next => exact ih2 st1
      | brk => rfl
      | cont => rfl
      | ret v => rfl
  | ite cond thenS elseS iht ihe =>
    simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor]
    cases cond st with
    | true => simp [iht st]
    | false => simp [ihe st]
  | whileStmt cond body ihb =>
    simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor]
    exact node_loop_none_equiv_mir_while iterFuel cond
      (evalNodeAst iterFuel (stripTypesFixed body))
      (execMirFor iterFuel (lowerToMirFor body))
      ihb st
  | forStmt init cond step body ihb =>
    cases init with
    | none =>
      cases step with
      | none =>
        simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor, Option.map]
        exact node_loop_none_equiv_mir_while iterFuel cond
          (evalNodeAst iterFuel (stripTypesFixed body))
          (execMirFor iterFuel (lowerToMirFor body))
          ihb st
      | some hStep =>
        simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor, Option.map]
        exact node_loop_some_equiv_mir_while iterFuel cond
          (evalNodeAst iterFuel (stripTypesFixed body))
          (execMirFor iterFuel (lowerToMirFor body))
          hStep
          (execMirFor iterFuel (lowerHeaderToMir hStep))
          ihb
          (fun s => (strip_types_for_node_header_mir_equiv iterFuel hStep s).2)
          st
    | some hInit =>
      have hInitStrip : evalJsHeader (stripHeaderFixed hInit) st = evalJsHeader hInit st :=
        (strip_types_for_node_header_mir_equiv iterFuel hInit st).1
      have hInitMir : execMirFor iterFuel (lowerHeaderToMir hInit) st = some (.next, evalJsHeader hInit st) :=
        (strip_types_for_node_header_mir_equiv iterFuel hInit st).2
      cases step with
      | none =>
        simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor, Option.map, hInitStrip, hInitMir]
        exact node_loop_none_equiv_mir_while iterFuel cond
          (evalNodeAst iterFuel (stripTypesFixed body))
          (execMirFor iterFuel (lowerToMirFor body))
          ihb (evalJsHeader hInit st)
      | some hStep =>
        simp only [stripTypesFixed, lowerToMirFor, evalNodeAst, execMirFor, Option.map, hInitStrip, hInitMir]
        exact node_loop_some_equiv_mir_while iterFuel cond
          (evalNodeAst iterFuel (stripTypesFixed body))
          (execMirFor iterFuel (lowerToMirFor body))
          hStep
          (execMirFor iterFuel (lowerHeaderToMir hStep))
          ihb
          (fun s => (strip_types_for_node_header_mir_equiv iterFuel hStep s).2)
          (evalJsHeader hInit st)
  | brk => rfl
  | cont => rfl
  | ret f => rfl

/-- Concrete `MemberAssign` `for`-loop with `Continue`:
    `for (rec.i = 0; rec.i < 6; rec.i = rec.i + 1) { if (rec.i % 2 === 0) { continue; } s = s + rec.i; }` -/
def memberAssignOddSumFor : JsLoopAst :=
  .forStmt
    (some (.memberAssign (fun _ => 0)))
    (fun st => decide (st.recI < 6))
    (some (.memberAssign (fun st => st.recI + 1)))
    (.seq
      (.ite (fun st => decide (st.recI % 2 = 0)) .cont (.header (.exprStmt "odd")))
      (.addAcc (fun st => st.recI)))

/-- **Theorem 4.3 (`MemberAssign` `for`-Loop Step + `Continue` Parity & Legacy-Bug Refutation):**
    1. Fixed `strip_types_for_node` and `JS-MIR` (`RecordSet` inside `While.step`) BOTH terminate
       cleanly on `memberAssignOddSumFor` with `recI = 6` and `acc = 9` (`1 + 3 + 5`);
    2. Pre-fix `stripTypesLegacyBuggy` (which dropped `MemberAssign` in `init` and `step`) diverges
       (`none` at iteration budget `10`) when `recI` starts at `0` because `continue` re-enters
       `rec.i < 6` without advancing `rec.i`! -/
theorem for_member_assign_continue_parity_and_legacy_refutation :
    let initSt : ForExecState := { locI := 0, recI := 0, arr0 := 0, acc := 0, events := [] }
    (∃ finalSt : ForExecState,
      evalNodeAst 10 (stripTypesFixed memberAssignOddSumFor) initSt = some (.next, finalSt) ∧
      execMirFor 10 (lowerToMirFor memberAssignOddSumFor) initSt = some (.next, finalSt) ∧
      finalSt.recI = 6 ∧
      finalSt.acc = 9) ∧
    evalNodeAst 10 (stripTypesLegacyBuggy memberAssignOddSumFor) initSt = none := by
  refine ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **Non-Vacuity 4 (`∃` Witnesses for `MemberAssign` & `IndexAssign` `for`-Loop Headers with `Continue`):** -/
theorem nonvacuity_for_header_step_suite :
    (∃ (initSt finalSt : ForExecState),
      initSt.recI = -99 ∧
      evalNodeAst 10 (stripTypesFixed memberAssignOddSumFor) initSt = some (.next, finalSt) ∧
      execMirFor 10 (lowerToMirFor memberAssignOddSumFor) initSt = some (.next, finalSt) ∧
      initSt.recI ≠ finalSt.recI ∧
      finalSt.recI = 6 ∧
      finalSt.acc = 9) ∧
    (∃ (initSt finalSt : ForExecState),
      let indexForAst := JsLoopAst.forStmt
        (some (.indexAssign (fun _ => 1)))
        (fun st => decide (st.arr0 < 7))
        (some (.indexAssign (fun st => st.arr0 + 2)))
        (.seq
          (.ite (fun st => decide (st.arr0 = 3)) .cont (.header (.exprStmt "keep")))
          (.addAcc (fun st => st.arr0)))
      evalNodeAst 8 (stripTypesFixed indexForAst) initSt = some (.next, finalSt) ∧
      execMirFor 8 (lowerToMirFor indexForAst) initSt = some (.next, finalSt) ∧
      initSt.arr0 ≠ finalSt.arr0 ∧
      finalSt.arr0 = 7 ∧
      finalSt.acc = 6) := by
  refine ⟨⟨{ locI := 0, recI := -99, arr0 := 0, acc := 0, events := [] },
           _, rfl, rfl, rfl, by decide, rfl, rfl⟩,
          ⟨{ locI := 0, recI := 0, arr0 := 0, acc := 0, events := [] },
           _, rfl, rfl, by decide, rfl, rfl⟩⟩

-- Kernel Axiom Audit (`#print axioms` across all four theorem families + non-vacuity suites):
#print axioms thm_shift_mask_lt_32
#print axioms thm_shift_periodic_mod32
#print axioms thm_bitor_zero_idempotent
#print axioms thm_double_bitor_zero
#print axioms thm_shr_signed_eq_unsigned_nonneg
#print axioms thm_shr_signed_vs_unsigned_sign_behavior
#print axioms thm_ushr_zero_vs_sshr_zero_widen64
#print axioms thm_murmur3_rotl_constants
#print axioms thm_murmur3_rotl32_bijective
#print axioms thm_bitnot_involution_demorgan_ushr0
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
#print axioms while_refinement_congruence
#print axioms nonvacuity_while_continue_suite
#print axioms strip_types_for_node_header_mir_equiv
#print axioms strip_types_for_node_mir_simulation
#print axioms for_member_assign_continue_parity_and_legacy_refutation
#print axioms nonvacuity_for_header_step_suite

end FableP3TeamA
