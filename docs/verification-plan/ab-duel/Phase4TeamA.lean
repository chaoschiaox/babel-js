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
       safety via `bv_decide`;
    5. Exact NUL-preserving C++20 string literal emission (`emit_cpp_str_lit` `std::string(lit, len)`
       vs C-string `strlen` truncation) and C# 13 fixed-width 4-hex-digit `\uXXXX` control-char
       escaping (`emit_cs_str_lit` vs greedy `\x` hex absorption), with universal left-inverse
       decodability, exact length preservation, and `∃` non-vacuity witnesses;
    6. Canonical left-associated `clean_skips`, C# void-safe `MirStmt::Return(e)` lowering, and
       recomputed `final_axioms` in `optimize_with_z3_gate`: when pure constant-folding/DCE
       eliminates a dead branch containing `Print`, `final_axioms` satisfies `NeedsNoMore`
       relative to `baseline.required_axioms` AND iff-precisely reflects surviving `Print`
       statements, backed by concrete `∃` witnesses.
-/

import Std.Tactic.BVDecide

namespace FablePhase4TeamA

/-!
  ## Part 1: Per-Function Mixed Optimization + Baseline Fallback Soundness (`optimize_with_z3_gate`)
-/

/-- Per-function translation-validation selector (`sources/src/opt/mod.rs:52-179`):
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

/-- Full 3-gate selector modeling `optimize_with_z3_gate` (`opt/mod.rs:84-154`):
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

/-!
  ## Part 5: NUL-Preserving C++20 `emit_cpp_str_lit` & 4-Hex-Digit `\uXXXX` C# 13 `emit_cs_str_lit`
-/

/-- Octal digit encoder `'0' + (n & 7)` matching Rust `{:03o}` digits (`cpp_emitter.rs:202`). -/
def octDigit (n : Byte) : Byte :=
  0x30#8 + (n &&& 0x07#8)

/-- Octal digit decoder (`'0'..'7'` -> `0..7`). -/
def unoctDigit (c : Byte) : Option Byte :=
  if 0x30#8 ≤ c && c ≤ 0x37#8 then some (c - 0x30#8) else none

theorem unoct_octDigit (x : Byte) : unoctDigit (octDigit x) = some (x &&& 0x07#8) := by
  unfold unoctDigit octDigit
  have hRange : (0x30#8 ≤ 0x30#8 + (x &&& 0x07#8) && 0x30#8 + (x &&& 0x07#8) ≤ 0x37#8) = true := by
    bv_decide
  have hSub : 0x30#8 + (x &&& 0x07#8) - 0x30#8 = x &&& 0x07#8 := by
    bv_decide
  simp [hRange, hSub]

theorem octDigit_ne_quote (x : Byte) : octDigit x ≠ 0x22#8 := by unfold octDigit; bv_decide
theorem octDigit_ne_backslash (x : Byte) : octDigit x ≠ 0x5C#8 := by unfold octDigit; bv_decide
theorem octDigit_ne_n (x : Byte) : octDigit x ≠ 0x6E#8 := by unfold octDigit; bv_decide
theorem octDigit_ne_r (x : Byte) : octDigit x ≠ 0x72#8 := by unfold octDigit; bv_decide
theorem octDigit_ne_t (x : Byte) : octDigit x ≠ 0x74#8 := by unfold octDigit; bv_decide

theorem oct_triad_reconstruct (b : Byte) :
    ((((b >>> 6) &&& 0x07#8) <<< 6) ||| (((b >>> 3) &&& 0x07#8) <<< 3) ||| (b &&& 0x07#8)) = b := by
  bv_decide

/-- Single-byte C++ string-literal escape matching `emit_cpp_str_lit` (`cpp_emitter.rs:194-205`). -/
def escapeCppByte (b : Byte) : List Byte :=
  if b = 0x22#8 then [0x5C#8, 0x22#8]
  else if b = 0x5C#8 then [0x5C#8, 0x5C#8]
  else if b = 0x0A#8 then [0x5C#8, 0x6E#8]
  else if b = 0x0D#8 then [0x5C#8, 0x72#8]
  else if b = 0x09#8 then [0x5C#8, 0x74#8]
  else if b < 0x20#8 || b == 0x7F#8 then
    [0x5C#8, octDigit (b >>> 6), octDigit (b >>> 3), octDigit b]
  else
    [b]

/-- Byte-stream C++ string literal body encoder (`cpp_emitter.rs:191-206`). -/
def escapeCppStrBytes : List Byte → List Byte
  | [] => []
  | b :: rest => escapeCppByte b ++ escapeCppStrBytes rest

/-- Consumes up to 2 additional octal digits after initial octal digit `d1` (C++20 `[lex.ccon]` max-3 rule). -/
def parseOctalAfterFirst (d1 : Byte) (tail1 : List Byte) : Byte × List Byte :=
  match tail1 with
  | [] => (d1, [])
  | c2 :: tail2 =>
    match unoctDigit c2 with
    | none => (d1, c2 :: tail2)
    | some d2 =>
      match tail2 with
      | [] => ((d1 <<< 3) ||| d2, [])
      | c3 :: tail3 =>
        match unoctDigit c3 with
        | none => ((d1 <<< 3) ||| d2, c3 :: tail3)
        | some d3 => ((d1 <<< 6) ||| (d2 <<< 3) ||| d3, tail3)

theorem parseOctalAfterFirst_len_le (d1 : Byte) (tail1 : List Byte) :
    (parseOctalAfterFirst d1 tail1).2.length ≤ tail1.length := by
  unfold parseOctalAfterFirst
  cases tail1 with
  | nil => simp
  | cons c2 tail2 =>
    dsimp only []
    cases unoctDigit c2 with
    | none => simp
    | some d2 =>
      dsimp only []
      cases tail2 with
      | nil => simp
      | cons c3 tail3 =>
        dsimp only []
        cases unoctDigit c3 <;> simp <;> omega

/-- ISO C++20 `[lex.ccon]` string-literal unescaper (including greedy 1..3-octal-digit escapes). -/
def unescapeCppStrBytes (xs : List Byte) : Option (List Byte) :=
  match xs with
  | [] => some []
  | b :: rest =>
    if b = 0x22#8 then
      none
    else if b = 0x5C#8 then
      match rest with
      | [] => none
      | c1 :: tail1 =>
        if c1 = 0x22#8 then Option.map (0x22#8 :: ·) (unescapeCppStrBytes tail1)
        else if c1 = 0x5C#8 then Option.map (0x5C#8 :: ·) (unescapeCppStrBytes tail1)
        else if c1 = 0x6E#8 then Option.map (0x0A#8 :: ·) (unescapeCppStrBytes tail1)
        else if c1 = 0x72#8 then Option.map (0x0D#8 :: ·) (unescapeCppStrBytes tail1)
        else if c1 = 0x74#8 then Option.map (0x09#8 :: ·) (unescapeCppStrBytes tail1)
        else
          match unoctDigit c1 with
          | none => none
          | some d1 =>
            let octRes := parseOctalAfterFirst d1 tail1
            have _hDec : octRes.2.length < (b :: c1 :: tail1).length := by
              have hLe := parseOctalAfterFirst_len_le d1 tail1
              simp only [octRes, List.length_cons]
              omega
            Option.map (octRes.1 :: ·) (unescapeCppStrBytes octRes.2)
    else
      Option.map (b :: ·) (unescapeCppStrBytes rest)
termination_by xs.length

theorem unescapeCpp_escapeCppByte_append (b : Byte) (tail decoded : List Byte)
    (hTail : unescapeCppStrBytes tail = some decoded) :
    unescapeCppStrBytes (escapeCppByte b ++ tail) = some (b :: decoded) := by
  unfold escapeCppByte
  have h5c22 : (0x5C#8 : Byte) ≠ 0x22#8 := by decide
  by_cases hQ : b = 0x22#8
  · subst hQ
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    rw [unescapeCppStrBytes.eq_def]
    simp [h5c22, hTail]
  · simp only [hQ, ↓reduceIte]
    by_cases hB : b = 0x5C#8
    · subst hB
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      rw [unescapeCppStrBytes.eq_def]
      simp [h5c22, hTail]
    · simp only [hB, ↓reduceIte]
      by_cases hN : b = 0x0A#8
      · subst hN
        have h1 : (0x6E#8 : Byte) ≠ 0x22#8 := by decide
        have h2 : (0x6E#8 : Byte) ≠ 0x5C#8 := by decide
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [unescapeCppStrBytes.eq_def]
        simp [h5c22, h1, h2, hTail]
      · simp only [hN, ↓reduceIte]
        by_cases hR : b = 0x0D#8
        · subst hR
          have h1 : (0x72#8 : Byte) ≠ 0x22#8 := by decide
          have h2 : (0x72#8 : Byte) ≠ 0x5C#8 := by decide
          have h3 : (0x72#8 : Byte) ≠ 0x6E#8 := by decide
          simp only [↓reduceIte, List.cons_append, List.nil_append]
          rw [unescapeCppStrBytes.eq_def]
          simp [h5c22, h1, h2, h3, hTail]
        · simp only [hR, ↓reduceIte]
          by_cases hT : b = 0x09#8
          · subst hT
            have h1 : (0x74#8 : Byte) ≠ 0x22#8 := by decide
            have h2 : (0x74#8 : Byte) ≠ 0x5C#8 := by decide
            have h3 : (0x74#8 : Byte) ≠ 0x6E#8 := by decide
            have h4 : (0x74#8 : Byte) ≠ 0x72#8 := by decide
            simp only [↓reduceIte, List.cons_append, List.nil_append]
            rw [unescapeCppStrBytes.eq_def]
            simp [h5c22, h1, h2, h3, h4, hTail]
          · simp only [hT, ↓reduceIte]
            by_cases hCtrl : (b < 0x20#8 || b == 0x7F#8) = true
            · simp only [hCtrl, ↓reduceIte, List.cons_append, List.nil_append]
              rw [unescapeCppStrBytes.eq_def]
              simp [h5c22, parseOctalAfterFirst,
                octDigit_ne_quote, octDigit_ne_backslash, octDigit_ne_n, octDigit_ne_r, octDigit_ne_t,
                unoct_octDigit, oct_triad_reconstruct, hTail]
            · simp only [hCtrl, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
              rw [unescapeCppStrBytes.eq_def]
              simp [hQ, hB, hTail]

/-- Universal left-inverse theorem: C++ string-literal unescaping recovers `s` byte-for-byte
    from `escapeCppStrBytes s`, even when `s` contains embedded NULs followed by `'0'..'7'`. -/
theorem unescapeCppStrBytes_left_inverse (s : List Byte) :
    unescapeCppStrBytes (escapeCppStrBytes s) = some s := by
  induction s with
  | nil => simp [escapeCppStrBytes, unescapeCppStrBytes]
  | cons b rest ih =>
    simp only [escapeCppStrBytes]
    exact unescapeCpp_escapeCppByte_append b (escapeCppStrBytes rest) rest ih

/-- Checks whether `s` contains an embedded NUL (`0x00`) byte (`s.as_bytes().contains(&0)`). -/
def hasNulByte : List Byte → Bool
  | [] => false
  | b :: rest => (b == 0x00#8) || hasNulByte rest

theorem octDigit_ne_nul (x : Byte) : (octDigit x == 0x00#8) = false := by
  apply beq_false_of_ne
  unfold octDigit
  bv_decide

theorem hasNulByte_append (xs ys : List Byte) :
    hasNulByte (xs ++ ys) = (hasNulByte xs || hasNulByte ys) := by
  induction xs with
  | nil => simp [hasNulByte]
  | cons x xs' ih => simp [hasNulByte, ih, Bool.or_assoc]

theorem escapeCppByte_no_raw_nul (b : Byte) : hasNulByte (escapeCppByte b) = false := by
  unfold escapeCppByte
  by_cases hQ : b = 0x22#8
  · subst hQ; decide
  · by_cases hB : b = 0x5C#8
    · subst hB; decide
    · by_cases hN : b = 0x0A#8
      · subst hN; decide
      · by_cases hR : b = 0x0D#8
        · subst hR; decide
        · by_cases hT : b = 0x09#8
          · subst hT; decide
          · by_cases hCtrl : (b < 0x20#8 || b == 0x7F#8) = true
            · have h5c : ((0x5C#8 : Byte) == 0x00#8) = false := by decide
              simp [hQ, hB, hN, hR, hT, hCtrl, hasNulByte, h5c, octDigit_ne_nul]
            · have hNe0 : (b == 0x00#8) = false := by
                cases hEq : (b == 0x00#8) with
                | false => rfl
                | true =>
                  have hb0 : b = 0x00#8 := LawfulBEq.eq_of_beq hEq
                  subst hb0
                  revert hCtrl
                  decide
              simp [hQ, hB, hN, hR, hT, hCtrl, hasNulByte, hNe0]

/-- Source-token NUL hygiene: `escapeCppStrBytes s` never emits a raw `0x00` byte into C++ source text. -/
theorem escapeCppStrBytes_no_raw_nul (s : List Byte) :
    hasNulByte (escapeCppStrBytes s) = false := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp [escapeCppStrBytes, hasNulByte_append, escapeCppByte_no_raw_nul, ih]

/-- C++ `std::string(const char* lit)` constructor (`strlen` truncates at first `0x00` byte). -/
def cppStdStringFromCstr (buf : List Byte) : List Byte :=
  buf.takeWhile (· != 0x00#8)

/-- C++ `std::string(const char* lit, size_t len)` constructor (explicit length preserves `0x00`). -/
def cppStdStringSized (buf : List Byte) (len : Nat) : List Byte :=
  buf.take len

/-- Full semantics of `emit_cpp_str_lit` (`cpp_emitter.rs:191-213`):
    emits `std::string(lit, s.len())` when `hasNulByte s`, and `std::string(lit)` otherwise. -/
def evalEmitCppStrLit (s : List Byte) : Option (List Byte) :=
  match unescapeCppStrBytes (escapeCppStrBytes s) with
  | none => none
  | some decoded =>
    if hasNulByte s then
      some (cppStdStringSized decoded s.length)
    else
      some (cppStdStringFromCstr decoded)

theorem cppStdStringFromCstr_eq_of_no_nul :
    ∀ (s : List Byte), hasNulByte s = false → cppStdStringFromCstr s = s
  | [], _ => rfl
  | b :: rest, h => by
    simp only [hasNulByte, Bool.or_eq_false_iff] at h
    have hNe : (b != 0x00#8) = true := by simp [bne, h.1]
    simp only [cppStdStringFromCstr, List.takeWhile, hNe, ↓reduceIte]
    exact congrArg (b :: ·) (cppStdStringFromCstr_eq_of_no_nul rest h.2)

/-- Exact NUL-preserving soundness of `emit_cpp_str_lit` (`cpp_emitter.rs:191-213`):
    for EVERY byte sequence `s` (with or without embedded `0x00` bytes), `evalEmitCppStrLit s = some s`. -/
theorem evalEmitCppStrLit_exact (s : List Byte) :
    evalEmitCppStrLit s = some s := by
  unfold evalEmitCppStrLit
  rw [unescapeCppStrBytes_left_inverse]
  by_cases hNul : hasNulByte s = true
  · simp [hNul, cppStdStringSized]
  · have hFalse : hasNulByte s = false := Bool.eq_false_iff.mpr hNul
    simp [hFalse, cppStdStringFromCstr_eq_of_no_nul s hFalse]

/-- Exact byte-length preservation of `emit_cpp_str_lit` for all strings `s`. -/
theorem evalEmitCppStrLit_preserves_length (s : List Byte) :
    (evalEmitCppStrLit s).map List.length = some s.length := by
  rw [evalEmitCppStrLit_exact]
  rfl

/-- Non-vacuity & truncation-contrast witness (`∃`): for `"a\0" ++ "7b"` (`[0x61, 0x00, 0x37, 0x62]`),
    naive C-string construction `std::string(lit)` truncates length from `4` down to `1`, whereas
    `emit_cpp_str_lit` (`std::string(lit, 4)` with 3-octal `\000` before `'7'`) preserves all `4` bytes. -/
theorem emitCppStrLit_nul_non_vacuous_witness :
    ∃ s : List Byte,
      hasNulByte s = true ∧
      s.length = 4 ∧
      (cppStdStringFromCstr s).length = 1 ∧
      (cppStdStringFromCstr s).length < s.length ∧
      evalEmitCppStrLit s = some s ∧
      (evalEmitCppStrLit s).map List.length = some 4 := by
  refine ⟨[0x61#8, 0x00#8, 0x37#8, 0x62#8], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · exact evalEmitCppStrLit_exact _
  · exact evalEmitCppStrLit_preserves_length _

/-! ### C# 13 Fixed-Width 4-Hex-Digit `\uXXXX` Control-Char Escaping (`csharp_emitter.rs:191-209`) -/

/-- Single-byte C# 13 string-literal escape matching `emit_cs_str_lit` (`csharp_emitter.rs:194-205`). -/
def escapeCsByte (b : Byte) : List Byte :=
  if b = 0x22#8 then [0x5C#8, 0x22#8]
  else if b = 0x5C#8 then [0x5C#8, 0x5C#8]
  else if b = 0x0A#8 then [0x5C#8, 0x6E#8]
  else if b = 0x0D#8 then [0x5C#8, 0x72#8]
  else if b = 0x09#8 then [0x5C#8, 0x74#8]
  else if b < 0x20#8 || b == 0x7F#8 then
    [0x5C#8, 0x75#8, 0x30#8, 0x30#8, hexNibble (b >>> 4), hexNibble (b &&& 0x0F#8)]
  else
    [b]

def escapeCsStrBytes : List Byte → List Byte
  | [] => []
  | b :: rest => escapeCsByte b ++ escapeCsStrBytes rest

/-- True iff `c` is a valid lowercase ASCII hex digit `'0'..'9' | 'a'..'f'`. -/
def isLowerHexDigit (c : Byte) : Bool :=
  (unhexNibble c).isSome

/-- Every non-`\t`/`\n`/`\r` control character (`< 0x20` or `0x7F`) is encoded by `escapeCsByte`
    as `"\u"` followed by **exactly 4 valid hex digits** (`\u00XX`, total width 6 bytes). -/
theorem escapeCsByte_ctrl_exact_4hex (b : Byte)
    (hCtrl : (b < 0x20#8 || b == 0x7F#8) = true)
    (hNotLf : b ≠ 0x0A#8) (hNotCr : b ≠ 0x0D#8) (hNotTab : b ≠ 0x09#8) :
    ∃ d3 d2 d1 d0 : Byte,
      escapeCsByte b = [0x5C#8, 0x75#8, d3, d2, d1, d0] ∧
      isLowerHexDigit d3 = true ∧
      isLowerHexDigit d2 = true ∧
      isLowerHexDigit d1 = true ∧
      isLowerHexDigit d0 = true := by
  have hNotQ : b ≠ 0x22#8 := by
    intro hEq; subst hEq; revert hCtrl; decide
  have hNotB : b ≠ 0x5C#8 := by
    intro hEq; subst hEq; revert hCtrl; decide
  refine ⟨0x30#8, 0x30#8, hexNibble (b >>> 4), hexNibble (b &&& 0x0F#8), ?_, ?_, ?_, ?_, ?_⟩
  · simp [escapeCsByte, hNotQ, hNotB, hNotLf, hNotCr, hNotTab, hCtrl]
  · decide
  · decide
  · simp [isLowerHexDigit, unhex_hex_hi]
  · simp [isLowerHexDigit, unhex_hex_lo]

/-- ECMA-334 §6.4.5.6 C# 13 string-literal unescaper (`\uXXXX` consumes fixed 4 hex digits). -/
def unescapeCsStrBytes : List Byte → Option (List Byte)
  | [] => some []
  | b :: rest =>
    if b = 0x22#8 then
      none
    else if b = 0x5C#8 then
      match rest with
      | [] => none
      | c1 :: tail1 =>
        if c1 = 0x22#8 then Option.map (0x22#8 :: ·) (unescapeCsStrBytes tail1)
        else if c1 = 0x5C#8 then Option.map (0x5C#8 :: ·) (unescapeCsStrBytes tail1)
        else if c1 = 0x6E#8 then Option.map (0x0A#8 :: ·) (unescapeCsStrBytes tail1)
        else if c1 = 0x72#8 then Option.map (0x0D#8 :: ·) (unescapeCsStrBytes tail1)
        else if c1 = 0x74#8 then Option.map (0x09#8 :: ·) (unescapeCsStrBytes tail1)
        else if c1 = 0x75#8 then
          match tail1 with
          | d3 :: d2 :: d1 :: d0 :: tail4 =>
            match unhexNibble d3, unhexNibble d2, unhexNibble d1, unhexNibble d0 with
            | some 0#8, some 0#8, some hi, some lo =>
              Option.map (((hi <<< 4) ||| lo) :: ·) (unescapeCsStrBytes tail4)
            | _, _, _, _ => none
          | _ => none
        else
          none
    else
      Option.map (b :: ·) (unescapeCsStrBytes rest)

theorem unescapeCs_escapeCsByte_append (b : Byte) (tail decoded : List Byte)
    (hTail : unescapeCsStrBytes tail = some decoded) :
    unescapeCsStrBytes (escapeCsByte b ++ tail) = some (b :: decoded) := by
  unfold escapeCsByte
  have h5c22 : (0x5C#8 : Byte) ≠ 0x22#8 := by decide
  by_cases hQ : b = 0x22#8
  · subst hQ
    simp only [↓reduceIte, List.cons_append, List.nil_append]
    rw [unescapeCsStrBytes.eq_def]
    simp [h5c22, hTail]
  · simp only [hQ, ↓reduceIte]
    by_cases hB : b = 0x5C#8
    · subst hB
      simp only [↓reduceIte, List.cons_append, List.nil_append]
      rw [unescapeCsStrBytes.eq_def]
      simp [h5c22, hTail]
    · simp only [hB, ↓reduceIte]
      by_cases hN : b = 0x0A#8
      · subst hN
        have h1 : (0x6E#8 : Byte) ≠ 0x22#8 := by decide
        have h2 : (0x6E#8 : Byte) ≠ 0x5C#8 := by decide
        simp only [↓reduceIte, List.cons_append, List.nil_append]
        rw [unescapeCsStrBytes.eq_def]
        simp [h5c22, h1, h2, hTail]
      · simp only [hN, ↓reduceIte]
        by_cases hR : b = 0x0D#8
        · subst hR
          have h1 : (0x72#8 : Byte) ≠ 0x22#8 := by decide
          have h2 : (0x72#8 : Byte) ≠ 0x5C#8 := by decide
          have h3 : (0x72#8 : Byte) ≠ 0x6E#8 := by decide
          simp only [↓reduceIte, List.cons_append, List.nil_append]
          rw [unescapeCsStrBytes.eq_def]
          simp [h5c22, h1, h2, h3, hTail]
        · simp only [hR, ↓reduceIte]
          by_cases hT : b = 0x09#8
          · subst hT
            have h1 : (0x74#8 : Byte) ≠ 0x22#8 := by decide
            have h2 : (0x74#8 : Byte) ≠ 0x5C#8 := by decide
            have h3 : (0x74#8 : Byte) ≠ 0x6E#8 := by decide
            have h4 : (0x74#8 : Byte) ≠ 0x72#8 := by decide
            simp only [↓reduceIte, List.cons_append, List.nil_append]
            rw [unescapeCsStrBytes.eq_def]
            simp [h5c22, h1, h2, h3, h4, hTail]
          · simp only [hT, ↓reduceIte]
            by_cases hCtrl : (b < 0x20#8 || b == 0x7F#8) = true
            · have hu1 : (0x75#8 : Byte) ≠ 0x22#8 := by decide
              have hu2 : (0x75#8 : Byte) ≠ 0x5C#8 := by decide
              have hu3 : (0x75#8 : Byte) ≠ 0x6E#8 := by decide
              have hu4 : (0x75#8 : Byte) ≠ 0x72#8 := by decide
              have hu5 : (0x75#8 : Byte) ≠ 0x74#8 := by decide
              have hz : unhexNibble 0x30#8 = some 0#8 := by decide
              simp only [hCtrl, ↓reduceIte, List.cons_append, List.nil_append]
              rw [unescapeCsStrBytes.eq_def]
              simp [h5c22, hu1, hu2, hu3, hu4, hu5, hz,
                unhex_hex_hi, unhex_hex_lo, nibbles_reconstruct, hTail]
            · simp only [hCtrl, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
              rw [unescapeCsStrBytes.eq_def]
              simp [hQ, hB, hTail]

/-- Universal left-inverse theorem for `emit_cs_str_lit`: C# `\uXXXX` escaping decodes back
    to `some s` for ALL byte sequences `s` (preserving embedded NULs and trailing hex digits). -/
theorem unescapeCsStrBytes_left_inverse (s : List Byte) :
    unescapeCsStrBytes (escapeCsStrBytes s) = some s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [escapeCsStrBytes]
    exact unescapeCs_escapeCsByte_append b (escapeCsStrBytes rest) rest ih

/-- Models C#'s variable-length `\xH..HHHH` escape lexer (ECMA-334 §6.4.5.6) to witness why
    `\x00` corrupts strings when followed by hex letters `'a'..'f'` / `'0'..'9'`. -/
def unescapeCsGreedyX : List Byte → Option (List (BitVec 16))
  | [] => some []
  | 0x5C#8 :: 0x78#8 :: rest =>
    match rest with
    | d1 :: tail1 =>
      match unhexNibble d1 with
      | none => none
      | some v1 =>
        let acc1 : BitVec 16 := BitVec.zeroExtend 16 v1
        match tail1 with
        | d2 :: tail2 =>
          match unhexNibble d2 with
          | none => Option.map (acc1 :: ·) (unescapeCsGreedyX (d2 :: tail2))
          | some v2 =>
            let acc2 : BitVec 16 := (acc1 <<< 4) ||| BitVec.zeroExtend 16 v2
            match tail2 with
            | d3 :: tail3 =>
              match unhexNibble d3 with
              | none => Option.map (acc2 :: ·) (unescapeCsGreedyX (d3 :: tail3))
              | some v3 =>
                let acc3 : BitVec 16 := (acc2 <<< 4) ||| BitVec.zeroExtend 16 v3
                match tail3 with
                | d4 :: tail4 =>
                  match unhexNibble d4 with
                  | none => Option.map (acc3 :: ·) (unescapeCsGreedyX (d4 :: tail4))
                  | some v4 =>
                    let acc4 : BitVec 16 := (acc3 <<< 4) ||| BitVec.zeroExtend 16 v4
                    Option.map (acc4 :: ·) (unescapeCsGreedyX tail4)
                | [] => some [acc3]
            | [] => some [acc2]
        | [] => some [acc1]
    | [] => none
  | b :: rest => Option.map (BitVec.zeroExtend 16 b :: ·) (unescapeCsGreedyX rest)

/-- Non-vacuity & `\x`-corruption contrast witness (`∃`): for `"\0foo"` (`[0x00, 0x66, 0x6F, 0x6F]`),
    `emit_cs_str_lit` emits `"\u0000foo"` which decodes back to all 4 bytes `[0x00, 'f', 'o', 'o']`,
    whereas variable-length `"\x00foo"` greedily absorbs `'f'` into `U+000F` (length 3 ≠ 4). -/
theorem emitCsStrLit_uXXXX_non_vacuous_witness :
    ∃ s : List Byte,
      hasNulByte s = true ∧
      s.length = 4 ∧
      unescapeCsStrBytes (escapeCsStrBytes s) = some s ∧
      unescapeCsGreedyX ([0x5C#8, 0x78#8, 0x30#8, 0x30#8] ++ s.tail) =
        some [0x000F#16, 0x006F#16, 0x006F#16] := by
  refine ⟨[0x00#8, 0x66#8, 0x6F#8, 0x6F#8], ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact unescapeCsStrBytes_left_inverse _
  · decide

/-!
  ## Part 6: Canonical `clean_skips`, Void-Safe C# `Return(e)`, & Recomputed `final_axioms`
-/

/-- Host capability axioms tracked in `MirProgram.required_axioms` (`opt/mod.rs:57, 89, 156-165`). -/
inductive HostAxiom where
  | consoleLog
  | other (id : Nat)
  deriving DecidableEq, Repr

/-- Structured `JS-MIR` expression subset with pure values, runtime variables, and side-effecting calls. -/
inductive Phase4Expr where
  | numLit (n : Int)
  | boolLit (b : Bool)
  | var (v : Nat)
  | callEffect (event : Int) (retVal : Int)
  deriving DecidableEq, Repr

/-- Structured `JS-MIR` statement subset modeling `Print`, `If`, `Seq`, `Skip`, and void/value `Return`. -/
inductive Phase4Stmt where
  | skip
  | printExpr (e : Phase4Expr)
  | exprStmt (e : Phase4Expr)
  | seq (s1 s2 : Phase4Stmt)
  | ifStmt (cond : Phase4Expr) (thenS elseS : Phase4Stmt)
  | ret (e : Phase4Expr)
  | retVoid
  deriving DecidableEq, Repr

/-- Observable statement execution result: stdout/effect `trace` + optional early-return value `retVal`. -/
structure StmtOutcome where
  trace : List Int
  retVal : Option Int
  deriving DecidableEq, Repr

def evalPhase4Expr (env : Nat → Int) : Phase4Expr → List Int × Int
  | .numLit n => ([], n)
  | .boolLit b => ([], if b then 1 else 0)
  | .var v => ([], env v)
  | .callEffect ev rv => ([ev], rv)

def evalPhase4Cond (env : Nat → Int) (e : Phase4Expr) : List Int × Bool :=
  let (tr, v) := evalPhase4Expr env e
  (tr, v != 0)

/-- Big-step operational semantics of `Phase4Stmt` with trace accumulation and early `Return` exit. -/
def evalPhase4Stmt (env : Nat → Int) : Phase4Stmt → StmtOutcome
  | .skip => { trace := [], retVal := none }
  | .printExpr e =>
    let (tr, v) := evalPhase4Expr env e
    { trace := tr ++ [v], retVal := none }
  | .exprStmt e =>
    let (tr, _) := evalPhase4Expr env e
    { trace := tr, retVal := none }
  | .seq s1 s2 =>
    let o1 := evalPhase4Stmt env s1
    match o1.retVal with
    | some r => { trace := o1.trace, retVal := some r }
    | none =>
      let o2 := evalPhase4Stmt env s2
      { trace := o1.trace ++ o2.trace, retVal := o2.retVal }
  | .ifStmt cond thenS elseS =>
    let (trC, b) := evalPhase4Cond env cond
    let oBranch := if b then evalPhase4Stmt env thenS else evalPhase4Stmt env elseS
    { trace := trC ++ oBranch.trace, retVal := oBranch.retVal }
  | .ret e =>
    let (tr, v) := evalPhase4Expr env e
    { trace := tr, retVal := some v }
  | .retVoid =>
    { trace := [], retVal := some 0 }

/-- Syntactic `Print` occurrence check (`stmt_uses_print` in `opt/mod.rs:181-191`). -/
def stmtUsesPrint : Phase4Stmt → Bool
  | .printExpr _ => true
  | .seq a b => stmtUsesPrint a || stmtUsesPrint b
  | .ifStmt _ t e => stmtUsesPrint t || stmtUsesPrint e
  | _ => false

/-- Definite control-flow exit check (`stmt_definitely_exits` in `opt/mod.rs:1358-1367`). -/
def stmtDefinitelyExits : Phase4Stmt → Bool
  | .ret _ | .retVoid => true
  | .seq a b => stmtDefinitelyExits a || stmtDefinitelyExits b
  | .ifStmt _ t e => stmtDefinitelyExits t && stmtDefinitelyExits e
  | _ => false

/-! ### C# 13 Void-Safe `MirStmt::Return(e)` Lowering (`csharp_emitter.rs:362-364`) -/

/-- C# 13 `fn_is_void` lowering of `MirStmt::Return(e)` to `{ <e>; return; }` (avoids `CS0127`). -/
def lowerCsVoidReturn (e : Phase4Expr) : Phase4Stmt :=
  .seq (.exprStmt e) .retVoid

/-- Void-safe C# `Return(e)` lowering preserves exact trace effects and early-exit short-circuiting. -/
theorem cs_void_return_lowering_sound (env : Nat → Int) (e : Phase4Expr) (trailing : Phase4Stmt)
    (hVoidVal : (evalPhase4Expr env e).2 = 0) :
    evalPhase4Stmt env (lowerCsVoidReturn e) = evalPhase4Stmt env (.ret e) ∧
    evalPhase4Stmt env (.seq (lowerCsVoidReturn e) trailing) = evalPhase4Stmt env (.seq (.ret e) trailing) := by
  constructor
  · simp [lowerCsVoidReturn, evalPhase4Stmt, hVoidVal]
  · simp [lowerCsVoidReturn, evalPhase4Stmt, hVoidVal]

theorem cs_void_return_non_vacuous_witness :
    ∃ (e : Phase4Expr) (trailing : Phase4Stmt),
      (evalPhase4Stmt (fun _ => 0) (.seq (lowerCsVoidReturn e) trailing)).trace = [77] ∧
      evalPhase4Stmt (fun _ => 0) (.seq (lowerCsVoidReturn e) trailing) =
        evalPhase4Stmt (fun _ => 0) (.seq (.ret e) trailing) := by
  refine ⟨.callEffect 77 0, .printExpr (.numLit 999), ?_, ?_⟩ <;> decide

/-! ### Canonical Left-Associated `clean_skips` (`opt/mod.rs:1369-1413`) & Dead-Branch `const_fold` -/

theorem evalPhase4Stmt_seq_skip_left (env : Nat → Int) (s : Phase4Stmt) :
    evalPhase4Stmt env (.seq .skip s) = evalPhase4Stmt env s := by
  cases h : evalPhase4Stmt env s
  simp [evalPhase4Stmt, h]

theorem evalPhase4Stmt_seq_skip_right (env : Nat → Int) (s : Phase4Stmt) :
    evalPhase4Stmt env (.seq s .skip) = evalPhase4Stmt env s := by
  simp only [evalPhase4Stmt]
  cases h : (evalPhase4Stmt env s).retVal <;>
    cases hs : evalPhase4Stmt env s <;>
    simp_all

theorem evalPhase4Stmt_seq_assoc (env : Nat → Int) (s1 s2 s3 : Phase4Stmt) :
    evalPhase4Stmt env (.seq (.seq s1 s2) s3) = evalPhase4Stmt env (.seq s1 (.seq s2 s3)) := by
  simp only [evalPhase4Stmt]
  cases h1 : (evalPhase4Stmt env s1).retVal with
  | some r1 => simp
  | none =>
    simp only []
    cases h2 : (evalPhase4Stmt env s2).retVal with
    | some r2 => simp
    | none => simp [List.append_assoc]

theorem stmtDefinitelyExits_retVal_isSome (env : Nat → Int) :
    ∀ (s : Phase4Stmt), stmtDefinitelyExits s = true → (evalPhase4Stmt env s).retVal.isSome = true
  | .skip, h => by cases h
  | .printExpr _, h => by cases h
  | .exprStmt _, h => by cases h
  | .ret _, _ => rfl
  | .retVoid, _ => rfl
  | .seq a b, h => by
    simp only [stmtDefinitelyExits, Bool.or_eq_true] at h
    simp only [evalPhase4Stmt]
    cases ha : (evalPhase4Stmt env a).retVal with
    | some _ => rfl
    | none =>
      cases h with
      | inl hExA =>
        have hSome := stmtDefinitelyExits_retVal_isSome env a hExA
        rw [ha] at hSome
        cases hSome
      | inr hExB =>
        simpa [evalPhase4Stmt] using stmtDefinitelyExits_retVal_isSome env b hExB
  | .ifStmt cond t e, h => by
    simp only [stmtDefinitelyExits, Bool.and_eq_true] at h
    simp only [evalPhase4Stmt]
    cases (evalPhase4Cond env cond).2
    · exact stmtDefinitelyExits_retVal_isSome env e h.2
    · exact stmtDefinitelyExits_retVal_isSome env t h.1

theorem evalPhase4Stmt_seq_definitelyExits_absorbs (env : Nat → Int) (s1 s2 : Phase4Stmt)
    (hEx : stmtDefinitelyExits s1 = true) :
    evalPhase4Stmt env (.seq s1 s2) = evalPhase4Stmt env s1 := by
  have hSome := stmtDefinitelyExits_retVal_isSome env s1 hEx
  simp only [evalPhase4Stmt]
  cases h1 : evalPhase4Stmt env s1 with
  | mk tr rv =>
    rw [h1] at hSome
    cases rv with
    | none => cases hSome
    | some r => rfl

theorem evalPhase4Stmt_seq_congr_right (env : Nat → Int) (a b1 b2 : Phase4Stmt)
    (h : evalPhase4Stmt env b1 = evalPhase4Stmt env b2) :
    evalPhase4Stmt env (.seq a b1) = evalPhase4Stmt env (.seq a b2) := by
  simp only [evalPhase4Stmt, h]

/-- Canonical left-associated sequence builder (`ir::lower::seq_from_vec`). -/
def seqFromList : List Phase4Stmt → Phase4Stmt
  | [] => .skip
  | s0 :: rest => rest.foldl Phase4Stmt.seq s0

theorem eval_foldl_seq (env : Nat → Int) :
    ∀ (rest : List Phase4Stmt) (acc : Phase4Stmt),
      evalPhase4Stmt env (rest.foldl Phase4Stmt.seq acc) =
        evalPhase4Stmt env (.seq acc (seqFromList rest))
  | [], acc => (evalPhase4Stmt_seq_skip_right env acc).symm
  | x :: xs, acc => by
    simp only [List.foldl, seqFromList]
    rw [eval_foldl_seq env xs (.seq acc x)]
    rw [evalPhase4Stmt_seq_assoc]
    exact evalPhase4Stmt_seq_congr_right env acc (.seq x (seqFromList xs))
      (xs.foldl Phase4Stmt.seq x) (eval_foldl_seq env xs x).symm

theorem eval_seqFromList_append (env : Nat → Int) (xs ys : List Phase4Stmt) :
    evalPhase4Stmt env (seqFromList (xs ++ ys)) =
      evalPhase4Stmt env (.seq (seqFromList xs) (seqFromList ys)) := by
  cases xs with
  | nil =>
    simp only [List.nil_append, seqFromList]
    exact (evalPhase4Stmt_seq_skip_left env (seqFromList ys)).symm
  | cons x xs' =>
    simp only [List.cons_append, seqFromList, List.foldl_append]
    exact eval_foldl_seq env ys (xs'.foldl Phase4Stmt.seq x)

/-- Exact model of `clean_skips::collect_cleaned` (`opt/mod.rs:1370-1412`). -/
def collectCleaned : Phase4Stmt → List Phase4Stmt × Bool
  | .skip => ([], false)
  | .seq a b =>
    let (la, exa) := collectCleaned a
    if exa then (la, true)
    else
      let (lb, exb) := collectCleaned b
      (la ++ lb, exb)
  | .ifStmt cond t e =>
    let ct := seqFromList (collectCleaned t).1
    let ce := seqFromList (collectCleaned e).1
    let ex := stmtDefinitelyExits ct && stmtDefinitelyExits ce
    ([.ifStmt cond ct ce], ex)
  | other =>
    ([other], stmtDefinitelyExits other)

/-- Canonical left-associated `clean_skips` (`opt/mod.rs:1369-1413`). -/
def cleanSkips (s : Phase4Stmt) : Phase4Stmt :=
  seqFromList (collectCleaned s).1

theorem stmtDefinitelyExits_foldl (rest : List Phase4Stmt) (acc : Phase4Stmt) :
    stmtDefinitelyExits (rest.foldl Phase4Stmt.seq acc) =
      (stmtDefinitelyExits acc || rest.any stmtDefinitelyExits) := by
  induction rest generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl, ih, stmtDefinitelyExits, Bool.or_assoc]

theorem stmtDefinitelyExits_seqFromList (xs : List Phase4Stmt) :
    stmtDefinitelyExits (seqFromList xs) = xs.any stmtDefinitelyExits := by
  cases xs with
  | nil => rfl
  | cons x xs' => simp [seqFromList, stmtDefinitelyExits_foldl]

theorem collectCleaned_exits_imp (s : Phase4Stmt) :
    (collectCleaned s).2 = true → stmtDefinitelyExits (cleanSkips s) = true := by
  induction s with
  | skip => intro h; cases h
  | printExpr _ => intro h; cases h
  | exprStmt _ => intro h; cases h
  | ret _ => intro _; rfl
  | retVoid => intro _; rfl
  | ifStmt cond t e _ _ =>
    exact id
  | seq a b iha ihb =>
    unfold cleanSkips at *
    simp only [collectCleaned]
    cases ha : collectCleaned a with
    | mk la exa =>
      rw [ha] at iha
      simp only [] at iha ⊢
      cases exa with
      | true =>
        intro _
        exact iha rfl
      | false =>
        cases hb : collectCleaned b with
        | mk lb exb =>
          rw [hb] at ihb
          simp only [Bool.false_eq_true, ↓reduceIte] at ihb ⊢
          intro hexb
          have hBEx : lb.any stmtDefinitelyExits = true := by
            rw [← stmtDefinitelyExits_seqFromList]
            exact ihb hexb
          rw [stmtDefinitelyExits_seqFromList, List.any_append, hBEx, Bool.or_true]

/-- Canonical left-associated `clean_skips` preserves exact trace + return semantics (`opt/mod.rs:1369-1413`). -/
theorem cleanSkips_sound (env : Nat → Int) (s : Phase4Stmt) :
    evalPhase4Stmt env (cleanSkips s) = evalPhase4Stmt env s := by
  induction s with
  | skip => rfl
  | printExpr _ => rfl
  | exprStmt _ => rfl
  | ret _ => rfl
  | retVoid => rfl
  | ifStmt cond t e iht ihe =>
    change evalPhase4Stmt env (.ifStmt cond (cleanSkips t) (cleanSkips e)) =
      evalPhase4Stmt env (.ifStmt cond t e)
    simp only [evalPhase4Stmt, iht, ihe]
  | seq a b iha ihb =>
    unfold cleanSkips at *
    simp only [collectCleaned]
    cases ha : collectCleaned a with
    | mk la exa =>
      rw [ha] at iha
      simp only [] at iha ⊢
      cases hExa : exa with
      | true =>
        simp only [↓reduceIte]
        have hCleanEx : stmtDefinitelyExits (seqFromList la) = true := by
          have h2 : (collectCleaned a).2 = true := by rw [ha]; exact hExa
          have hImp := collectCleaned_exits_imp a h2
          unfold cleanSkips at hImp
          rw [ha] at hImp
          exact hImp
        have hSome := stmtDefinitelyExits_retVal_isSome env (seqFromList la) hCleanEx
        rw [iha] at hSome ⊢
        simp only [evalPhase4Stmt]
        cases hOutA : evalPhase4Stmt env a with
        | mk tr rv =>
          rw [hOutA] at hSome
          cases rv with
          | none => cases hSome
          | some r => rfl
      | false =>
        cases hb : collectCleaned b with
        | mk lb exb =>
          rw [hb] at ihb
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [eval_seqFromList_append, evalPhase4Stmt]
          rw [iha, ihb]
          rfl

/-- Canonical `Seq` reassociation theorem: `cleanSkips` collapses right-associated `Seq(a, Seq(b, c))`
    and left-associated `Seq(Seq(a, b), c)` to the **exact same** canonical AST! -/
theorem cleanSkips_seq_reassoc_canonical (a b c : Phase4Stmt) :
    cleanSkips (.seq a (.seq b c)) = cleanSkips (.seq (.seq a b) c) := by
  simp only [cleanSkips, collectCleaned]
  cases collectCleaned a with
  | mk la exa =>
    cases exa with
    | true => simp
    | false =>
      cases collectCleaned b with
      | mk lb exb =>
        cases exb with
        | true => simp
        | false =>
          cases collectCleaned c with
          | mk lc exc => simp [List.append_assoc]

/-- Statement constant-folding of `if (true)` / `if (false)` dead branches (`opt/mod.rs:294-309`). -/
def constFoldStmt : Phase4Stmt → Phase4Stmt
  | .seq s1 s2 => .seq (constFoldStmt s1) (constFoldStmt s2)
  | .ifStmt (.boolLit true) thenS _ => constFoldStmt thenS
  | .ifStmt (.boolLit false) _ elseS => constFoldStmt elseS
  | .ifStmt cond thenS elseS => .ifStmt cond (constFoldStmt thenS) (constFoldStmt elseS)
  | other => other

theorem constFoldStmt_sound (env : Nat → Int) (s : Phase4Stmt) :
    evalPhase4Stmt env (constFoldStmt s) = evalPhase4Stmt env s := by
  induction s with
  | skip | printExpr _ | exprStmt _ | ret _ | retVoid => rfl
  | seq s1 s2 ih1 ih2 =>
    simp only [constFoldStmt, evalPhase4Stmt, ih1, ih2]
  | ifStmt cond thenS elseS iht ihe =>
    cases cond with
    | boolLit b =>
      cases b
      · simp [constFoldStmt, evalPhase4Stmt, evalPhase4Cond, evalPhase4Expr, ihe]
      · simp [constFoldStmt, evalPhase4Stmt, evalPhase4Cond, evalPhase4Expr, iht]
    | numLit _ | var _ | callEffect _ _ =>
      simp [constFoldStmt, evalPhase4Stmt, iht, ihe]

/-- Symbolic equivalence validator comparing canonical folded+cleaned normal forms (`Z3` gate oracle). -/
def symStmtValidator (origFn candFn : Phase4Stmt) : Bool :=
  cleanSkips (constFoldStmt candFn) == cleanSkips (constFoldStmt origFn)

theorem symStmtValidator_sound (origFn candFn : Phase4Stmt)
    (hVal : symStmtValidator origFn candFn = true) (env : Nat → Int) :
    evalPhase4Stmt env candFn = evalPhase4Stmt env origFn := by
  unfold symStmtValidator at hVal
  have hEq : cleanSkips (constFoldStmt candFn) = cleanSkips (constFoldStmt origFn) :=
    LawfulBEq.eq_of_beq hVal
  rw [← constFoldStmt_sound env candFn, ← cleanSkips_sound env (constFoldStmt candFn)]
  rw [hEq]
  rw [cleanSkips_sound env (constFoldStmt origFn), constFoldStmt_sound env origFn]

/-! ### Recomputed `final_axioms` in `optimize_with_z3_gate` (`opt/mod.rs:86-165`) -/

/-- Per-function 3-gate selector matching `optimize_with_z3_gate` (`opt/mod.rs:86-154`). -/
def gateSingleFn
    (z3Available : Bool)
    (baseAxioms : HostAxiom → Bool)
    (z3Valid : Phase4Stmt → Phase4Stmt → Bool)
    (origFn candFn : Phase4Stmt) : Phase4Stmt :=
  let origHasPrint := stmtUsesPrint origFn
  let candHasPrint := stmtUsesPrint candFn
  if candHasPrint && !origHasPrint && !(baseAxioms .consoleLog) then
    origFn
  else if candFn = origFn then
    origFn
  else if z3Available && z3Valid origFn candFn then
    candFn
  else
    origFn

/-- Checks whether any surviving function in `fnIds` contains a `Print` statement (`opt/mod.rs:157`). -/
def anyFnUsesPrint {FnId : Type} (fnIds : List FnId) (prog : FnId → Phase4Stmt) : Bool :=
  fnIds.any (fun i => stmtUsesPrint (prog i))

/-- Exact model of `final_axioms` recomputation at the end of `optimize_with_z3_gate` (`opt/mod.rs:156-165`):
    - Includes `.consoleLog` (`"host.console.log"`) iff at least one function in `final_fns` uses `Print`;
    - Preserves every non-`"host.console.log"` axiom from `baseline.required_axioms`. -/
def recomputeFinalAxioms {FnId : Type}
    (fnIds : List FnId)
    (baseAxioms : HostAxiom → Bool)
    (finalProg : FnId → Phase4Stmt) : HostAxiom → Bool
  | .consoleLog => anyFnUsesPrint fnIds finalProg
  | .other k => baseAxioms (.other k)

/-- Surviving-`Print` exactness theorem: `recomputeFinalAxioms` includes `.consoleLog`
    **if and only if** some function `i ∈ fnIds` in `finalProg` contains a `Print` statement. -/
theorem recomputeFinalAxioms_accurate_print_iff {FnId : Type}
    (fnIds : List FnId)
    (baseAxioms : HostAxiom → Bool)
    (finalProg : FnId → Phase4Stmt) :
    recomputeFinalAxioms fnIds baseAxioms finalProg .consoleLog = true ↔
      ∃ i ∈ fnIds, stmtUsesPrint (finalProg i) = true := by
  simp [recomputeFinalAxioms, anyFnUsesPrint, List.any_eq_true]

/-- Non-print baseline axioms are preserved verbatim by `recomputeFinalAxioms`. -/
theorem recomputeFinalAxioms_preserves_other {FnId : Type}
    (fnIds : List FnId)
    (baseAxioms : HostAxiom → Bool)
    (finalProg : FnId → Phase4Stmt)
    (k : Nat) :
    recomputeFinalAxioms fnIds baseAxioms finalProg (.other k) = baseAxioms (.other k) :=
  rfl

/-- Per-function `Print` gate bound: if baseline declares `.consoleLog` whenever `origFn` uses `Print`,
    then any `Print` in `gateSingleFn ... origFn candFn` implies `baseAxioms .consoleLog = true`. -/
theorem gateSingleFn_print_imp_baseAxiom
    (z3Available : Bool)
    (baseAxioms : HostAxiom → Bool)
    (z3Valid : Phase4Stmt → Phase4Stmt → Bool)
    (origFn candFn : Phase4Stmt)
    (hBaseWf : stmtUsesPrint origFn = true → baseAxioms .consoleLog = true)
    (hFinalPrint : stmtUsesPrint (gateSingleFn z3Available baseAxioms z3Valid origFn candFn) = true) :
    baseAxioms .consoleLog = true := by
  dsimp only [gateSingleFn] at hFinalPrint
  by_cases hReject : (stmtUsesPrint candFn && !stmtUsesPrint origFn && !baseAxioms .consoleLog) = true
  · simp only [hReject, ↓reduceIte] at hFinalPrint
    exact hBaseWf hFinalPrint
  · simp only [hReject, Bool.false_eq_true, ↓reduceIte] at hFinalPrint
    split at hFinalPrint
    · exact hBaseWf hFinalPrint
    · split at hFinalPrint
      · cases hBase : baseAxioms .consoleLog with
        | true => rfl
        | false =>
          cases hOrig : stmtUsesPrint origFn with
          | true =>
            have hTrue := hBaseWf hOrig
            rw [hBase] at hTrue
            exact hTrue
          | false =>
            simp [hFinalPrint, hOrig, hBase] at hReject
      · exact hBaseWf hFinalPrint

/-- Main `NeedsNoMore` theorem for recomputed `final_axioms` (`opt/mod.rs:86-165`):
    for every baseline program whose `required_axioms` accurately covers baseline `Print` usage,
    `recomputeFinalAxioms` over the Z3-gated program `finalProg` satisfies `NeedsNoMore finalAxioms baseAxioms`! -/
theorem recomputeFinalAxioms_needsNoMore_baseline {FnId : Type}
    (fnIds : List FnId)
    (z3Available : Bool)
    (baseAxioms : HostAxiom → Bool)
    (z3Valid : Phase4Stmt → Phase4Stmt → Bool)
    (orig cand : FnId → Phase4Stmt)
    (hBaseWf : ∀ i ∈ fnIds, stmtUsesPrint (orig i) = true → baseAxioms .consoleLog = true) :
    let finalProg := fun i => gateSingleFn z3Available baseAxioms z3Valid (orig i) (cand i)
    NeedsNoMore (recomputeFinalAxioms fnIds baseAxioms finalProg) baseAxioms := by
  intro finalProg ax hAx
  cases ax with
  | other k => exact hAx
  | consoleLog =>
    rw [recomputeFinalAxioms_accurate_print_iff] at hAx
    obtain ⟨i, hiMem, hiPrint⟩ := hAx
    exact gateSingleFn_print_imp_baseAxiom z3Available baseAxioms z3Valid (orig i) (cand i)
      (hBaseWf i hiMem) hiPrint

/-- Per-function semantic preservation of `gateSingleFn` under any sound `z3Valid` oracle. -/
theorem gateSingleFn_sound
    (z3Available : Bool)
    (baseAxioms : HostAxiom → Bool)
    (z3Valid : Phase4Stmt → Phase4Stmt → Bool)
    (origFn candFn : Phase4Stmt)
    (hZ3 : z3Valid origFn candFn = true → ∀ env, evalPhase4Stmt env candFn = evalPhase4Stmt env origFn)
    (env : Nat → Int) :
    evalPhase4Stmt env (gateSingleFn z3Available baseAxioms z3Valid origFn candFn) =
      evalPhase4Stmt env origFn := by
  dsimp only [gateSingleFn]
  split
  · rfl
  · split
    · rfl
    · split
      · next hAnd =>
        simp only [Bool.and_eq_true] at hAnd
        exact hZ3 hAnd.2 env
      · rfl

/-- Non-vacuity witness 1 (`∃`): when constant-folding + `cleanSkips` eliminates a dead `if (false)`
    branch containing `Print`:
    - `orig false` contains `Print` (`stmtUsesPrint (orig false) = true`) and `baseAxioms .consoleLog = true`;
    - `gateSingleFn` accepts the DCE-cleaned candidate `cand false = return v0`;
    - `recomputeFinalAxioms` drops `.consoleLog` (`finalAxioms .consoleLog = false`), retains `.other 0`,
      satisfies `NeedsNoMore finalAxioms baseAxioms` as a **strict subset** (`finalAxioms ≠ baseAxioms`),
      accurately reflects zero surviving `Print`s, and preserves exact execution semantics over all `env`! -/
theorem recomputeFinalAxioms_dead_print_eliminated_witness :
    ∃ (fnIds : List Bool)
      (baseAxioms : HostAxiom → Bool)
      (orig cand : Bool → Phase4Stmt),
      let finalProg := fun i => gateSingleFn true baseAxioms symStmtValidator (orig i) (cand i)
      let finalAxioms := recomputeFinalAxioms fnIds baseAxioms finalProg
      stmtUsesPrint (orig false) = true ∧
      baseAxioms .consoleLog = true ∧
      baseAxioms (.other 0) = true ∧
      finalProg false = cand false ∧
      cand false ≠ orig false ∧
      (∀ i ∈ fnIds, stmtUsesPrint (finalProg i) = false) ∧
      finalAxioms .consoleLog = false ∧
      finalAxioms (.other 0) = true ∧
      NeedsNoMore finalAxioms baseAxioms ∧
      finalAxioms ≠ baseAxioms ∧
      (∀ i, ∀ env : Nat → Int, evalPhase4Stmt env (finalProg i) = evalPhase4Stmt env (orig i)) := by
  let origFn : Bool → Phase4Stmt := fun b =>
    if b then .ret (.numLit 10)
    else .seq (.ifStmt (.boolLit false) (.printExpr (.var 0)) .skip) (.ret (.var 0))
  let candFn : Bool → Phase4Stmt := fun b => cleanSkips (constFoldStmt (origFn b))
  let baseAx : HostAxiom → Bool := fun a =>
    match a with
    | .consoleLog => true
    | .other 0 => true
    | .other _ => false
  refine ⟨[false, true], baseAx, origFn, candFn,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · apply recomputeFinalAxioms_needsNoMore_baseline [false, true] true baseAx symStmtValidator origFn candFn
    intro _ _ _
    rfl
  · intro hEq
    have hAt := congrFun hEq HostAxiom.consoleLog
    revert hAt
    decide
  · intro i env
    exact gateSingleFn_sound true baseAx symStmtValidator (origFn i) (candFn i)
      (symStmtValidator_sound (origFn i) (candFn i)) env

/-- Non-vacuity witness 2 (`∃`): when a dead `Print` is eliminated in `fn false` (`if (false) { print }`)
    while a live `Print` survives in `fn true` (`if (true) { print(v1) }; return 7`):
    - `stmtUsesPrint (finalProg false) = false` AND `stmtUsesPrint (finalProg true) = true`;
    - `recomputeFinalAxioms` retains `.consoleLog = true` (iff-accurately reflecting the surviving `Print`)
      AND satisfies `NeedsNoMore finalAxioms baseAxioms`! -/
theorem recomputeFinalAxioms_surviving_print_accurate_witness :
    ∃ (fnIds : List Bool)
      (baseAxioms : HostAxiom → Bool)
      (orig cand : Bool → Phase4Stmt),
      let finalProg := fun i => gateSingleFn true baseAxioms symStmtValidator (orig i) (cand i)
      let finalAxioms := recomputeFinalAxioms fnIds baseAxioms finalProg
      stmtUsesPrint (orig false) = true ∧
      stmtUsesPrint (finalProg false) = false ∧
      stmtUsesPrint (finalProg true) = true ∧
      finalAxioms .consoleLog = true ∧
      NeedsNoMore finalAxioms baseAxioms ∧
      (∀ i, ∀ env : Nat → Int, evalPhase4Stmt env (finalProg i) = evalPhase4Stmt env (orig i)) := by
  let origFn : Bool → Phase4Stmt := fun b =>
    if b then .seq (.ifStmt (.boolLit true) (.printExpr (.var 1)) .skip) (.ret (.numLit 7))
    else .seq (.ifStmt (.boolLit false) (.printExpr (.var 0)) .skip) (.ret (.var 0))
  let candFn : Bool → Phase4Stmt := fun b => cleanSkips (constFoldStmt (origFn b))
  let baseAx : HostAxiom → Bool := fun a =>
    match a with
    | .consoleLog => true
    | .other _ => false
  refine ⟨[false, true], baseAx, origFn, candFn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · apply recomputeFinalAxioms_needsNoMore_baseline [false, true] true baseAx symStmtValidator origFn candFn
    intro _ _ _
    rfl
  · intro i env
    exact gateSingleFn_sound true baseAx symStmtValidator (origFn i) (candFn i)
      (symStmtValidator_sound (origFn i) (candFn i)) env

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
#print axioms FablePhase4TeamA.unescapeCppStrBytes_left_inverse
#print axioms FablePhase4TeamA.escapeCppStrBytes_no_raw_nul
#print axioms FablePhase4TeamA.evalEmitCppStrLit_exact
#print axioms FablePhase4TeamA.evalEmitCppStrLit_preserves_length
#print axioms FablePhase4TeamA.emitCppStrLit_nul_non_vacuous_witness
#print axioms FablePhase4TeamA.escapeCsByte_ctrl_exact_4hex
#print axioms FablePhase4TeamA.unescapeCsStrBytes_left_inverse
#print axioms FablePhase4TeamA.emitCsStrLit_uXXXX_non_vacuous_witness
#print axioms FablePhase4TeamA.cs_void_return_lowering_sound
#print axioms FablePhase4TeamA.cs_void_return_non_vacuous_witness
#print axioms FablePhase4TeamA.cleanSkips_sound
#print axioms FablePhase4TeamA.cleanSkips_seq_reassoc_canonical
#print axioms FablePhase4TeamA.constFoldStmt_sound
#print axioms FablePhase4TeamA.recomputeFinalAxioms_accurate_print_iff
#print axioms FablePhase4TeamA.recomputeFinalAxioms_needsNoMore_baseline
#print axioms FablePhase4TeamA.recomputeFinalAxioms_dead_print_eliminated_witness
#print axioms FablePhase4TeamA.recomputeFinalAxioms_surviving_print_accurate_witness
