/-
  Phase 4 Team A Mechanization: Freestanding C++20 & C# 13 Codegen + Per-Function Z3 TV Fallback
  ==============================================================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`, zero proof holes) proving:
    1. Per-function mixed optimization + baseline fallback soundness (`optimize_with_z3_gate` in
       `sources/src/opt/mod.rs`) + fail-closed `None`-oracle soundness + concrete `∃` non-vacuity
       witness containing BOTH an accepted optimized function and a rolled-back broken candidate;
    2. Rattle `.verdict.axioms` `NeedsNoMore` host-axiom subset reflexivity, transitivity,
       `BitVec 32` bitmask monotonicity (`Z3_T10`), per-function `Print` gate safety, and
       concrete `∃` strict-chain non-vacuity witness;
    3. Exact byte-level formalization of `sanitize_ident` (`sources/src/backend/cpp_emitter.rs` &
       `csharp_emitter.rs`): constructive left-inverse decodability (`decodeSanitized`), full
       injectivity over arbitrary byte strings and prefixed symbols, and universal proof that
       `"_"` / `"v_"` / `"fn_"` / `"f_"` / `"p_"` / `"Rec_"` + `sanitizeIdent raw` never emits
       C++20 `[lex.name]/3.1` reserved `"__"` double underscores;
    4. Bit-precise C++20 / C# 13 shift-masking (`& 31`) and array bounds-check (`0 <= idx < len`)
       safety via `bv_decide`.
-/

import Std.Tactic.BVDecide

namespace FablePhase4TeamA

/-!
  ## Part 1: Per-Function Mixed Optimization + Baseline Fallback Soundness (`optimize_with_z3_gate`)
-/

/-- Per-function translation-validation selector (`sources/src/opt/mod.rs:52-169`):
    accepts `cand i` iff `validator (orig i) (cand i)` returns `true`, else rolls back to `orig i`. -/
def selectValidatedFn {FnId FnIR : Type}
    (validator : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR) (i : FnId) : FnIR :=
  if validator (orig i) (cand i) then cand i else orig i

/-- Pointwise soundness: if `validator` is sound on every accepted function pair, then every
    slot `i` of the mixed program has the exact same function semantics as `orig i`. -/
theorem selectValidatedFn_pointwise_sound {FnId FnIR FnObs : Type}
    (sem : FnIR → FnObs)
    (validator : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR)
    (h_val : ∀ i, validator (orig i) (cand i) = true → sem (cand i) = sem (orig i)) :
    ∀ i, sem (selectValidatedFn validator orig cand i) = sem (orig i) := by
  intro i
  unfold selectValidatedFn
  split
  · next h_ok => exact h_val i h_ok
  · rfl

/-- Whole-program mixed optimization + fallback soundness: whenever whole-program observable
    behavior `wholeSem` depends extensionally on per-function semantics `sem`, per-function
    Z3 translation validation + baseline fallback preserves exact whole-program behavior. -/
theorem mixed_program_fallback_sound {FnId FnIR FnObs ProgObs : Type}
    (sem : FnIR → FnObs)
    (wholeSem : (FnId → FnIR) → ProgObs)
    (h_ext : ∀ p1 p2 : FnId → FnIR, (∀ i, sem (p1 i) = sem (p2 i)) → wholeSem p1 = wholeSem p2)
    (validator : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR)
    (h_val : ∀ i, validator (orig i) (cand i) = true → sem (cand i) = sem (orig i)) :
    wholeSem (selectValidatedFn validator orig cand) = wholeSem orig := by
  apply h_ext
  exact selectValidatedFn_pointwise_sound sem validator orig cand h_val

/-- Full 3-gate selector modeling `optimize_with_z3_gate` (`opt/mod.rs:84-153`):
    1. Rejects `NeedsNoMore` violations immediately;
    2. Accepts unchanged IR (`cand == orig`) by reflexivity without invoking Z3;
    3. Otherwise accepts iff `z3Available && z3Valid orig cand`, failing closed when `z3Available = false`. -/
def optimizeWithZ3GateFn {FnId FnIR : Type} [DecidableEq FnIR]
    (z3Available : Bool)
    (needsNoMore : FnIR → FnIR → Bool)
    (z3Valid : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR) (i : FnId) : FnIR :=
  if !(needsNoMore (orig i) (cand i)) then
    orig i
  else if cand i = orig i then
    orig i
  else if z3Available && z3Valid (orig i) (cand i) then
    cand i
  else
    orig i

theorem optimizeWithZ3GateFn_sound {FnId FnIR FnObs ProgObs : Type} [DecidableEq FnIR]
    (sem : FnIR → FnObs)
    (wholeSem : (FnId → FnIR) → ProgObs)
    (h_ext : ∀ p1 p2 : FnId → FnIR, (∀ i, sem (p1 i) = sem (p2 i)) → wholeSem p1 = wholeSem p2)
    (z3Available : Bool)
    (needsNoMore : FnIR → FnIR → Bool)
    (z3Valid : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR)
    (h_z3 : ∀ i, z3Valid (orig i) (cand i) = true → sem (cand i) = sem (orig i)) :
    wholeSem (optimizeWithZ3GateFn z3Available needsNoMore z3Valid orig cand) = wholeSem orig := by
  apply h_ext
  intro i
  unfold optimizeWithZ3GateFn
  split
  · rfl
  · split
    · rfl
    · split
      · next h_and =>
        simp only [Bool.and_eq_true] at h_and
        exact h_z3 i h_and.2
      · rfl

/-- Fail-closed `None`-oracle theorem (`duel_phase4` TP-4.3): when `z3Available = false`,
    `optimizeWithZ3GateFn` returns `orig` syntactically at every function `i` without needing Z3. -/
theorem optimizeWithZ3GateFn_fail_closed_none {FnId FnIR : Type} [DecidableEq FnIR]
    (needsNoMore z3Valid : FnIR → FnIR → Bool)
    (orig cand : FnId → FnIR) (i : FnId) :
    optimizeWithZ3GateFn false needsNoMore z3Valid orig cand i = orig i := by
  unfold optimizeWithZ3GateFn
  split
  · rfl
  · split
    · rfl
    · simp

/-! ### Concrete Non-Vacuity Witness: Mixed Program with Accepted AND Rolled-Back Functions -/

/-- Simple arithmetic function body `x ↦ a * x + b + c` to witness syntactic optimization vs. corruption. -/
inductive ToyFnIR where
  | addPairThenMul (a b c : Int) -- `(a + b) * c`
  | constRet (k : Int)           -- folded `k`
  deriving DecidableEq, Repr

def evalToyFn : ToyFnIR → Int
  | .addPairThenMul a b c => (a + b) * c
  | .constRet k => k

def toyValidator (orig cand : ToyFnIR) : Bool :=
  decide (evalToyFn cand = evalToyFn orig)

theorem toyValidator_sound (o c : ToyFnIR) (h : toyValidator o c = true) :
    evalToyFn c = evalToyFn o := by
  unfold toyValidator at h
  exact of_decide_eq_true h

def toyWholeSem (prog : Bool → ToyFnIR) : Int :=
  evalToyFn (prog false) + evalToyFn (prog true)

/-- Non-vacuity witness (`∃`): exhibits a 2-function program where:
    - Function `false` (`(3 + 4) * 5 -> 35`) is syntactically changed AND **accepted** by the validator;
    - Function `true` (`(2 + 3) * 1 -> 999`) is semantically broken AND **rolled back** to baseline;
    - The mixed program runs `cand false` alongside `orig true` and preserves exact whole-program semantics (`40`). -/
theorem mixed_fallback_non_vacuous_witness :
    ∃ (orig cand : Bool → ToyFnIR) (validator : ToyFnIR → ToyFnIR → Bool),
      (∀ i, validator (orig i) (cand i) = true → evalToyFn (cand i) = evalToyFn (orig i)) ∧
      cand false ≠ orig false ∧
      validator (orig false) (cand false) = true ∧
      selectValidatedFn validator orig cand false = cand false ∧
      evalToyFn (cand true) ≠ evalToyFn (orig true) ∧
      validator (orig true) (cand true) = false ∧
      selectValidatedFn validator orig cand true = orig true ∧
      toyWholeSem (selectValidatedFn validator orig cand) = toyWholeSem orig := by
  refine ⟨
    fun b => if b then .addPairThenMul 2 3 1 else .addPairThenMul 3 4 5,
    fun b => if b then .constRet 999 else .constRet 35,
    toyValidator,
    ?_, ?_, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro i h
    exact toyValidator_sound _ _ h
  · decide
  · decide
  · apply mixed_program_fallback_sound evalToyFn toyWholeSem
    · intro p1 p2 hp
      simp only [toyWholeSem, hp false, hp true]
    · intro i h
      exact toyValidator_sound _ _ h

/-!
  ## Part 2: Rattle `.verdict.axioms` `NeedsNoMore` Subset Transitivity + Non-Vacuity
-/

/-- Extensional host-axiom subset relation: `cand` requires no foreign host axiom outside `orig`. -/
def NeedsNoMore {AxiomId : Type} (candUsed origUsed : AxiomId → Bool) : Prop :=
  ∀ a, candUsed a = true → origUsed a = true

theorem needsNoMore_refl {AxiomId : Type} (u : AxiomId → Bool) :
    NeedsNoMore u u := by
  intro _ h
  exact h

theorem needsNoMore_trans {AxiomId : Type}
    {u3 u2 u1 : AxiomId → Bool}
    (h32 : NeedsNoMore u3 u2)
    (h21 : NeedsNoMore u2 u1) :
    NeedsNoMore u3 u1 := by
  intro a h3
  exact h21 a (h32 a h3)

/-- Multi-pass optimization pipeline monotonicity: if baseline satisfies `allowlist` and each
    pass (`pass1`, `pass2`) satisfies `NeedsNoMore`, the final program satisfies `allowlist`. -/
theorem needsNoMore_preserves_allowlist {AxiomId : Type}
    {allowlist srcUsed pass1Used pass2Used : AxiomId → Bool}
    (h_allow : NeedsNoMore srcUsed allowlist)
    (h_p1 : NeedsNoMore pass1Used srcUsed)
    (h_p2 : NeedsNoMore pass2Used pass1Used) :
    NeedsNoMore pass2Used allowlist :=
  needsNoMore_trans h_p2 (needsNoMore_trans h_p1 h_allow)

/-- Bit-precise 32-bit axiom mask subset (`Z3_T10` in `sources/src/verify/z3_smt.rs:293-307`). -/
def bvSubset32 (a b : BitVec 32) : Bool :=
  (a &&& ~~~b) == 0#32

theorem bvSubset32_refl (a : BitVec 32) :
    bvSubset32 a a = true := by
  unfold bvSubset32
  bv_decide

theorem bvSubset32_trans (optUsed srcUsed allowed : BitVec 32)
    (h_src : bvSubset32 srcUsed allowed = true)
    (h_opt : bvSubset32 optUsed srcUsed = true) :
    bvSubset32 optUsed allowed = true := by
  unfold bvSubset32 at *
  bv_decide

/-- Non-vacuity witness (`∃`) for `NeedsNoMore`: strict chain `0 < optUsed ⊂ srcUsed ⊂ allowed`. -/
theorem needsNoMore_non_vacuous_witness :
    ∃ (allowed srcUsed optUsed : BitVec 32),
      bvSubset32 srcUsed allowed = true ∧
      bvSubset32 optUsed srcUsed = true ∧
      optUsed ≠ 0#32 ∧
      optUsed ≠ srcUsed ∧
      srcUsed ≠ allowed ∧
      bvSubset32 optUsed allowed = true := by
  refine ⟨0b111#32, 0b011#32, 0b001#32, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-!
  ## Part 3: Bijective `'Z'`-Escaped Identifier Sanitizer (`cpp_emitter.rs` & `csharp_emitter.rs`)
             Left-Inverse Decodability (Injectivity) + Zero `"__"` Reserved C++ Identifiers
-/

abbrev Byte := BitVec 8

def cZ : Byte := 0x5A#8          -- ASCII 'Z' (90)
def cUnderscore : Byte := 0x5F#8 -- ASCII '_' (95)

/-- Pass-through ASCII bytes in `sanitize_ident`: `'0'..='9' | 'a'..='z' | 'A'..='Y'`. -/
def isPassThrough (b : Byte) : Bool :=
  (0x30#8 ≤ b && b ≤ 0x39#8) ||
  (0x61#8 ≤ b && b ≤ 0x7A#8) ||
  (0x41#8 ≤ b && b ≤ 0x59#8)

/-- Lowercase hex digit encoder matching Rust `{other:02x}` on 4-bit nibble `0..15`. -/
def hexNibble (n : Byte) : Byte :=
  if n < 10#8 then 0x30#8 + n else 0x61#8 + (n - 10#8)

/-- Lowercase hex digit decoder (`'0'..'9'` -> `0..9`, `'a'..'f'` -> `10..15`). -/
def unhexNibble (c : Byte) : Option Byte :=
  if 0x30#8 ≤ c && c ≤ 0x39#8 then some (c - 0x30#8)
  else if 0x61#8 ≤ c && c ≤ 0x66#8 then some (c - 0x61#8 + 10#8)
  else none

/-- Exact single-byte transition of `sanitize_ident` (`cpp_emitter.rs:160-189`, `csharp_emitter.rs:160-189`). -/
def sanitizeStep (prevUnderscore : Bool) (b : Byte) : List Byte × Bool :=
  if b = cZ then
    ([cZ, cZ], false)
  else if b = cUnderscore then
    if prevUnderscore then
      ([cZ, 0x35#8, 0x66#8], false) -- "Z5f"
    else
      ([cUnderscore], true)         -- "_"
  else if isPassThrough b then
    ([b], false)
  else
    ([cZ, hexNibble (b >>> 4), hexNibble (b &&& 0x0F#8)], false)

/-- Stateful byte loop of `sanitize_ident`. -/
def sanitizeLoop (prevUnderscore : Bool) : List Byte → List Byte
  | [] => []
  | b :: rest =>
    let step := sanitizeStep prevUnderscore b
    step.1 ++ sanitizeLoop step.2 rest

/-- Exact `sanitize_ident` starting with `prev_underscore = true` (since `v_`, `fn_`, `f_`, `p_`, `Rec_` end in `'_'`). -/
def sanitizeIdent (raw : List Byte) : List Byte :=
  sanitizeLoop true raw

/-- Constructive prefix-free left-inverse decoder for `'Z'`-escaped identifier suffixes. -/
def decodeSanitized : List Byte → Option (List Byte)
  | [] => some []
  | b :: rest =>
    if b = cZ then
      match rest with
      | [] => none
      | b2 :: tail =>
        if b2 = cZ then
          Option.map (cZ :: ·) (decodeSanitized tail)
        else
          match tail with
          | [] => none
          | b3 :: tail2 =>
            match unhexNibble b2, unhexNibble b3 with
            | some hi, some lo => Option.map (((hi <<< 4) ||| lo) :: ·) (decodeSanitized tail2)
            | _, _ => none
    else
      Option.map (b :: ·) (decodeSanitized rest)

theorem hexNibble_hi_ne_Z (b : Byte) : hexNibble (b >>> 4) ≠ cZ := by
  unfold hexNibble cZ
  split <;> bv_decide

theorem hexNibble_hi_ne_underscore (b : Byte) : hexNibble (b >>> 4) ≠ cUnderscore := by
  unfold hexNibble cUnderscore
  split <;> bv_decide

theorem hexNibble_lo_ne_underscore (b : Byte) : hexNibble (b &&& 0x0F#8) ≠ cUnderscore := by
  unfold hexNibble cUnderscore
  split <;> bv_decide

theorem unhex_hex_hi (b : Byte) : unhexNibble (hexNibble (b >>> 4)) = some (b >>> 4) := by
  unfold unhexNibble hexNibble
  split
  · next h =>
    have h1 : (0x30#8 ≤ 0x30#8 + (b >>> 4) && 0x30#8 + (b >>> 4) ≤ 0x39#8) = true := by bv_decide
    have h2 : 0x30#8 + (b >>> 4) - 0x30#8 = b >>> 4 := by bv_decide
    simp [h1, h2]
  · next h =>
    have h1 : (0x30#8 ≤ 0x61#8 + ((b >>> 4) - 10#8) && 0x61#8 + ((b >>> 4) - 10#8) ≤ 0x39#8) = false := by bv_decide
    have h2 : (0x61#8 ≤ 0x61#8 + ((b >>> 4) - 10#8) && 0x61#8 + ((b >>> 4) - 10#8) ≤ 0x66#8) = true := by bv_decide
    have h3 : 0x61#8 + ((b >>> 4) - 10#8) - 0x61#8 + 10#8 = b >>> 4 := by bv_decide
    simp [h1, h2, h3]

theorem unhex_hex_lo (b : Byte) : unhexNibble (hexNibble (b &&& 0x0F#8)) = some (b &&& 0x0F#8) := by
  unfold unhexNibble hexNibble
  split
  · next h =>
    have h1 : (0x30#8 ≤ 0x30#8 + (b &&& 0x0F#8) && 0x30#8 + (b &&& 0x0F#8) ≤ 0x39#8) = true := by bv_decide
    have h2 : 0x30#8 + (b &&& 0x0F#8) - 0x30#8 = b &&& 0x0F#8 := by bv_decide
    simp [h1, h2]
  · next h =>
    have h1 : (0x30#8 ≤ 0x61#8 + ((b &&& 0x0F#8) - 10#8) && 0x61#8 + ((b &&& 0x0F#8) - 10#8) ≤ 0x39#8) = false := by bv_decide
    have h2 : (0x61#8 ≤ 0x61#8 + ((b &&& 0x0F#8) - 10#8) && 0x61#8 + ((b &&& 0x0F#8) - 10#8) ≤ 0x66#8) = true := by bv_decide
    have h3 : 0x61#8 + ((b &&& 0x0F#8) - 10#8) - 0x61#8 + 10#8 = b &&& 0x0F#8 := by bv_decide
    simp [h1, h2, h3]

theorem nibbles_reconstruct (b : Byte) : (((b >>> 4) <<< 4) ||| (b &&& 0x0F#8)) = b := by
  bv_decide

/-- Single-step prefix-free decodability: prepending `sanitizeStep prevU b` to any decodable
    `tail` decodes unambiguously to `b :: decodedTail`. -/
theorem decodeSanitized_ZZ (tail : List Byte) :
    decodeSanitized (cZ :: cZ :: tail) = Option.map (cZ :: ·) (decodeSanitized tail) := by
  cases tail <;> simp [decodeSanitized]

theorem decodeSanitized_nonZ (b : Byte) (tail : List Byte) (hZ : b ≠ cZ) :
    decodeSanitized (b :: tail) = Option.map (b :: ·) (decodeSanitized tail) := by
  cases tail with
  | nil => simp [decodeSanitized, hZ]
  | cons t1 ts => cases ts <;> simp [decodeSanitized, hZ]

theorem decode_sanitizeStep_append (prevU : Bool) (b : Byte) (tail decodedTail : List Byte)
    (hTail : decodeSanitized tail = some decodedTail) :
    decodeSanitized ((sanitizeStep prevU b).1 ++ tail) = some (b :: decodedTail) := by
  unfold sanitizeStep
  by_cases hZ : b = cZ
  · subst hZ
    simp [decodeSanitized_ZZ, hTail]
  · simp only [hZ, ↓reduceIte]
    by_cases hU : b = cUnderscore
    · subst hU
      cases prevU
      · have hUZ : cUnderscore ≠ cZ := by decide
        simp [decodeSanitized_nonZ _ _ hUZ, hTail]
      · have h5Z : (0x35#8 : Byte) ≠ cZ := by decide
        have hu5 : unhexNibble 0x35#8 = some 5#8 := by decide
        have huf : unhexNibble 0x66#8 = some 15#8 := by decide
        simp [decodeSanitized, h5Z, hu5, huf, hTail, cUnderscore]
    · simp only [hU, ↓reduceIte]
      by_cases hP : isPassThrough b = true
      · simp [hP, decodeSanitized_nonZ _ _ hZ, hTail]
      · simp [hP, decodeSanitized, hexNibble_hi_ne_Z, unhex_hex_hi, unhex_hex_lo,
          nibbles_reconstruct, hTail]

/-- Left-inverse theorem: `decodeSanitized` recovers `raw` from `sanitizeLoop prevU raw` for ALL `prevU` and ALL `raw`. -/
theorem decode_sanitizeLoop_left_inverse (raw : List Byte) (prevU : Bool) :
    decodeSanitized (sanitizeLoop prevU raw) = some raw := by
  induction raw generalizing prevU with
  | nil => rfl
  | cons b rest ih =>
    simp only [sanitizeLoop]
    exact decode_sanitizeStep_append prevU b
      (sanitizeLoop (sanitizeStep prevU b).2 rest) rest
      (ih (sanitizeStep prevU b).2)

/-- Left-inverse theorem for `sanitizeIdent`: `decodeSanitized (sanitizeIdent raw) = some raw`. -/
theorem decode_sanitizeIdent_left_inverse (raw : List Byte) :
    decodeSanitized (sanitizeIdent raw) = some raw :=
  decode_sanitizeLoop_left_inverse raw true

/-- Injectivity of `sanitizeIdent`: distinct raw identifiers NEVER collide after sanitization. -/
theorem sanitizeIdent_injective (raw1 raw2 : List Byte)
    (h : sanitizeIdent raw1 = sanitizeIdent raw2) : raw1 = raw2 := by
  have h1 := decode_sanitizeIdent_left_inverse raw1
  have h2 := decode_sanitizeIdent_left_inverse raw2
  rw [h] at h1
  exact Option.some.inj (h1.symm.trans h2)

/-- Injectivity with any fixed namespace prefix (`v_`, `fn_`, `f_`, `p_`, `Rec_`). -/
theorem prefixed_sanitizeIdent_injective (pref raw1 raw2 : List Byte)
    (h : pref ++ sanitizeIdent raw1 = pref ++ sanitizeIdent raw2) : raw1 = raw2 :=
  sanitizeIdent_injective raw1 raw2 (List.append_cancel_left h)

/-! ### Proof That `"_"` + `sanitizeIdent raw` NEVER Emits `"__"` (C++20 `[lex.name]/3.1`) -/

/-- Executable check returning `true` iff `[cUnderscore, cUnderscore]` (`"__"`) appears anywhere in `xs`. -/
def containsDoubleUnderscore : List Byte → Bool
  | a :: b :: rest => (decide (a = cUnderscore) && decide (b = cUnderscore)) || containsDoubleUnderscore (b :: rest)
  | _ => false

/-- Stateful invariant: given whether the immediately preceding byte was `'_'`, no two adjacent `'_'` occur. -/
def noAdjacentUnderscoreAfter (prevU : Bool) : List Byte → Bool
  | [] => true
  | b :: rest =>
    if b = cUnderscore then
      if prevU then false else noAdjacentUnderscoreAfter true rest
    else
      noAdjacentUnderscoreAfter false rest

theorem noAdjacent_iff_no_double :
    ∀ (xs : List Byte),
      (noAdjacentUnderscoreAfter false xs = !containsDoubleUnderscore xs) ∧
      (containsDoubleUnderscore (cUnderscore :: xs) = !noAdjacentUnderscoreAfter true xs)
  | [] => by simp [noAdjacentUnderscoreAfter, containsDoubleUnderscore]
  | x :: rest => by
    obtain ⟨ihF, ihT⟩ := noAdjacent_iff_no_double rest
    constructor
    · simp only [noAdjacentUnderscoreAfter]
      by_cases hx : x = cUnderscore
      · subst hx
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [ihT, Bool.not_not]
      · simp only [hx, ↓reduceIte]
        cases rest with
        | nil => simp [containsDoubleUnderscore, noAdjacentUnderscoreAfter]
        | cons y ys =>
          simp [containsDoubleUnderscore, hx, ihF]
    · by_cases hx : x = cUnderscore
      · subst hx
        simp [containsDoubleUnderscore, noAdjacentUnderscoreAfter]
      · simp only [containsDoubleUnderscore, noAdjacentUnderscoreAfter, hx, decide_false,
          Bool.and_false, Bool.false_or, ↓reduceIte, ihF, Bool.not_not]
        cases rest <;> simp [containsDoubleUnderscore, hx]

theorem sanitizeStep_preserves_noAdjacent (prevU : Bool) (b : Byte) (tail : List Byte) :
    noAdjacentUnderscoreAfter prevU ((sanitizeStep prevU b).1 ++ tail) =
      noAdjacentUnderscoreAfter (sanitizeStep prevU b).2 tail := by
  unfold sanitizeStep
  have hZU : cZ ≠ cUnderscore := by decide
  have h5U : (0x35#8 : Byte) ≠ cUnderscore := by decide
  have hfU : (0x66#8 : Byte) ≠ cUnderscore := by decide
  by_cases hZ : b = cZ
  · subst hZ
    simp [noAdjacentUnderscoreAfter, hZU]
  · simp only [hZ, ↓reduceIte]
    by_cases hU : b = cUnderscore
    · subst hU
      cases prevU <;> simp [noAdjacentUnderscoreAfter, hZU, h5U, hfU]
    · simp only [hU, ↓reduceIte]
      by_cases hP : isPassThrough b = true
      · simp [hP, noAdjacentUnderscoreAfter, hU]
      · simp [hP, noAdjacentUnderscoreAfter, hZU,
          hexNibble_hi_ne_underscore, hexNibble_lo_ne_underscore]

theorem sanitizeLoop_noAdjacent (raw : List Byte) (prevU : Bool) :
    noAdjacentUnderscoreAfter prevU (sanitizeLoop prevU raw) = true := by
  induction raw generalizing prevU with
  | nil => rfl
  | cons b rest ih =>
    simp only [sanitizeLoop, sanitizeStep_preserves_noAdjacent]
    exact ih (sanitizeStep prevU b).2

/-- Main C++20 `[lex.name]/3.1` hygiene theorem: `"_"` followed by `sanitizeIdent raw` NEVER
    contains `"__"` (`[0x5F, 0x5F]`) for ANY raw byte string `raw`. -/
theorem underscore_prefix_never_emits_double_underscore (raw : List Byte) :
    containsDoubleUnderscore (cUnderscore :: sanitizeIdent raw) = false := by
  rw [(noAdjacent_iff_no_double (sanitizeIdent raw)).2]
  unfold sanitizeIdent
  rw [sanitizeLoop_noAdjacent raw true]
  rfl

/-- Prefix lift: for any non-`"__"` prefix `[p0, ..., cUnderscore]` (such as `v_`, `fn_`, `f_`, `p_`, `Rec_`),
    `prefix ++ sanitizeIdent raw` NEVER contains `"__"`. -/
theorem ident_with_prefix_never_double_underscore (stem : List Byte) (raw : List Byte)
    (h_stem : containsDoubleUnderscore (stem ++ [cUnderscore]) = false) :
    containsDoubleUnderscore (stem ++ (cUnderscore :: sanitizeIdent raw)) = false := by
  induction stem with
  | nil => exact underscore_prefix_never_emits_double_underscore raw
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.nil_append, List.cons_append, containsDoubleUnderscore] at h_stem ⊢
      simp only [Bool.or_eq_false_iff] at h_stem ⊢
      exact ⟨h_stem.1, underscore_prefix_never_emits_double_underscore raw⟩
    | cons b tail =>
      simp only [List.cons_append, containsDoubleUnderscore, Bool.or_eq_false_iff] at h_stem ⊢
      exact ⟨h_stem.1, ih h_stem.2⟩

/-- Concrete C++20 `v_` prefix corollary (`[0x76, 0x5F] ++ sanitizeIdent raw`). -/
theorem cpp_v_prefix_never_double_underscore (raw : List Byte) :
    containsDoubleUnderscore ([0x76#8, cUnderscore] ++ sanitizeIdent raw) = false :=
  ident_with_prefix_never_double_underscore [0x76#8] raw (by decide)

/-- Non-vacuity & adversarial stress witness: `"__$Z_"` (`[0x5F, 0x5F, 0x24, 0x5A, 0x5F]`)
    encodes to `"Z5f_Z24ZZ_"` (preserving single `'_'`, escaping leading/consecutive `'_'`, `'$'`, `'Z'`),
    has zero `"__"` under `"v_"`, and decodes back to `"__$Z_"`. -/
theorem sanitizer_adversarial_non_vacuous_witness :
    ∃ raw : List Byte,
      containsDoubleUnderscore raw = true ∧
      containsDoubleUnderscore ([0x76#8, cUnderscore] ++ sanitizeIdent raw) = false ∧
      decodeSanitized (sanitizeIdent raw) = some raw := by
  refine ⟨[cUnderscore, cUnderscore, 0x24#8, cZ, cUnderscore], ?_, ?_, ?_⟩
  · decide
  · exact cpp_v_prefix_never_double_underscore _
  · exact decode_sanitizeIdent_left_inverse _

/-!
  ## Part 4: Bit-Precise C++20 / C# 13 Shift Masking & Pre-Cast Bounds Guard (`bv_decide`)
-/

/-- `js_shl` / `js_shr_s` / `js_shr_u` mask `b & 31u < 32u`, eliminating C++20 `[expr.shift]` UB. -/
theorem shift_mask31_strictly_lt_32 (b : BitVec 32) :
    BitVec.ult (b &&& 31#32) 32#32 = true := by
  bv_decide

/-- Signed `0 <= idx < len` (with `0 <= len`) implies unsigned `idx <u len` (`Z3_T06`). -/
theorem signed_bounds_guard_implies_unsigned_inbounds (idx len : BitVec 32)
    (h_len : BitVec.sle 0#32 len = true)
    (h_lo : BitVec.sle 0#32 idx = true)
    (h_hi : BitVec.slt idx len = true) :
    BitVec.ult idx len = true := by
  bv_decide

end FablePhase4TeamA

#print axioms FablePhase4TeamA.mixed_program_fallback_sound
#print axioms FablePhase4TeamA.optimizeWithZ3GateFn_sound
#print axioms FablePhase4TeamA.optimizeWithZ3GateFn_fail_closed_none
#print axioms FablePhase4TeamA.mixed_fallback_non_vacuous_witness
#print axioms FablePhase4TeamA.needsNoMore_preserves_allowlist
#print axioms FablePhase4TeamA.bvSubset32_trans
#print axioms FablePhase4TeamA.needsNoMore_non_vacuous_witness
#print axioms FablePhase4TeamA.decode_sanitizeIdent_left_inverse
#print axioms FablePhase4TeamA.sanitizeIdent_injective
#print axioms FablePhase4TeamA.prefixed_sanitizeIdent_injective
#print axioms FablePhase4TeamA.underscore_prefix_never_emits_double_underscore
#print axioms FablePhase4TeamA.cpp_v_prefix_never_double_underscore
#print axioms FablePhase4TeamA.sanitizer_adversarial_non_vacuous_witness
#print axioms FablePhase4TeamA.shift_mask31_strictly_lt_32
#print axioms FablePhase4TeamA.signed_bounds_guard_implies_unsigned_inbounds
