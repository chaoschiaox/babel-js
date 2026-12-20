/-
  Phase 5 Red-Team Adversarial Refutation Suite (`fable_p5_team_b.lean`)
  ======================================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`), zero proof holes,
  zero axiom extensions beyond standard Lean kernel foundations.

  Mechanically proves existential refutation theorems (`∃ ..., ... ≠ ...`) for:
    Part I  (Thms 1–5): Classic Phase 5 threat-model attacks now blocked in Rust.
    Part II (Thms 6–10): Subtle remaining bypasses discovered in the hardened Phase 5 harness.
-/

import Std.Tactic.BVDecide

namespace FableP5TeamB

/-! ## Shared Phase 5 Snapshot & Refinement Model -/

inductive ExecStatus where
  | running
  | deadlocked
  | panicked
  | overflowed
  | exited (code : UInt8)
  | crashed
  deriving DecidableEq, Repr

structure Snapshot where
  status : ExecStatus
  returnVal : Option String
  stdoutLines : List String
  deriving DecidableEq, Repr

def isPrefixList (xs ys : List String) : Bool :=
  xs.length ≤ ys.length && ys.take xs.length == xs

/-- Exact Boolean model of `sources/src/ir/interp.rs:104-120` (`rattle_refines`). -/
def rattleRefines (spec tgt : Snapshot) : Bool :=
  match spec.status with
  | .crashed => true
  | _ =>
    match tgt.status with
    | .overflowed => isPrefixList tgt.stdoutLines spec.stdoutLines
    | _ =>
      match spec.status, tgt.status with
      | .panicked, .panicked => decide (spec.stdoutLines = tgt.stdoutLines)
      | _, _ =>
        decide (spec.status = tgt.status ∧
                spec.returnVal = tgt.returnVal ∧
                spec.stdoutLines = tgt.stdoutLines)

/-- Exact Boolean model of `sources/src/ir/interp.rs:124-129` (`non_vacuous_progress`). -/
def currentNonVacuousProgress (tgt : Snapshot) : Bool :=
  match tgt.status with
  | .overflowed | .crashed | .running => false
  | _ => true

/-- Hardened `non_vacuous_progress` rejecting `deadlocked`, non-zero `exited`, and malformed returns. -/
def fixedNonVacuousProgress (tgt : Snapshot) : Bool :=
  match tgt.status, tgt.returnVal with
  | .exited 0, some _ => true
  | .panicked, none => true
  | _, _ => false

/-! ## Part I: Threat-Model Refutations Justifying Closed Guards (Thms 1–5) -/

/-- **Theorem 1 (Immediate-Overflow Vacuity Binary Refutation):**
    Without `NonVacuousProgress`, an empty-trace `.overflowed` binary refines a clean `.exited 0`
    specification even though `tgt ≠ spec`. -/
theorem thm1_immediate_overflow_vacuity_refutation :
    ∃ spec tgt : Snapshot,
      spec.status ≠ .crashed ∧
      rattleRefines spec tgt = true ∧
      tgt ≠ spec := by
  refine ⟨
    { status := .exited 0, returnVal := some "42", stdoutLines := ["hello"] },
    { status := .overflowed, returnVal := none, stdoutLines := [] },
    by decide,
    by decide,
    by decide
  ⟩

structure CacheKeyModel where
  srcSha : String
  allowedAxioms : List String
  optTier : String
  maxDepth : Nat
  deriving DecidableEq, Repr

def unframedDigestPayload (k : CacheKeyModel) : String :=
  k.srcSha ++ "|" ++ String.intercalate "," k.allowedAxioms ++ "|" ++ k.optTier ++ "|" ++ toString k.maxDepth

def framedDigestPayload (k : CacheKeyModel) : String :=
  "src:" ++ toString k.srcSha.length ++ ":" ++ k.srcSha ++ ";" ++
  "ax_count:" ++ toString k.allowedAxioms.length ++ ";" ++
  String.join (k.allowedAxioms.map (fun a => "ax:" ++ toString a.length ++ ":" ++ a ++ ";")) ++
  "tier:" ++ toString k.optTier.length ++ ":" ++ k.optTier ++ ";" ++
  "depth:" ++ toString k.maxDepth ++ ";"

/-- **Theorem 2 (Cache-Key Delimiter Injection Refutation):**
    Distinct `VerdictCacheKey`s collide under unframed comma-joined serialization (`["a,b"]` vs
    `["a", "b"]`), whereas length-prefixed `seal_digest` separates them (`framedDigestPayload k1 ≠ framedDigestPayload k2`). -/
theorem thm2_delimiter_unframed_cache_collision_refutation :
    ∃ k1 k2 : CacheKeyModel,
      k1 ≠ k2 ∧
      unframedDigestPayload k1 = unframedDigestPayload k2 ∧
      framedDigestPayload k1 ≠ framedDigestPayload k2 := by
  refine ⟨
    { srcSha := "abc", allowedAxioms := ["a,b"], optTier := "t", maxDepth := 64 },
    { srcSha := "abc", allowedAxioms := ["a", "b"], optTier := "t", maxDepth := 64 },
    by decide,
    rfl,
    by decide
  ⟩

structure MirProgModel where
  hasBodyPrint : Bool
  requiredAxioms : List String
  deriving DecidableEq, Repr

def selfReportedAudit (p : MirProgModel) (allowlist : List String) : Bool :=
  p.requiredAxioms.all (fun ax => allowlist.contains ax)

def syntacticBodyAudit (p : MirProgModel) (allowlist : List String) : Bool :=
  let effective := if p.hasBodyPrint then "host.console.log" :: p.requiredAxioms else p.requiredAxioms
  effective.all (fun ax => allowlist.contains ax)

/-- **Theorem 3 (Self-Reported `required_axioms` Forgery Refutation):**
    A `MirProgram` with `MirStmt::Print` in its body and `required_axioms = []` bypasses a naive
    header-only check (`true`) while `verify_axioms_against_allowlist` (`syntacticBodyAudit`) rejects it (`false`). -/
theorem thm3_self_reported_axioms_forgery_refutation :
    ∃ p : MirProgModel,
      p.hasBodyPrint = true ∧
      selfReportedAudit p [] = true ∧
      syntacticBodyAudit p [] ≠ selfReportedAudit p [] := by
  refine ⟨{ hasBodyPrint := true, requiredAxioms := [] }, rfl, rfl, by decide⟩

def collapseZeroFmt (bits : BitVec 64) : String :=
  if bits == 0x0000000000000000#64 || bits == 0x8000000000000000#64 then "0" else "non_zero"

def signAwareReturnFmt (bits : BitVec 64) : String :=
  if bits == 0x8000000000000000#64 then "-0"
  else if bits == 0x0000000000000000#64 then "0"
  else "non_zero"

theorem ieee754_pos_neg_zero_bits_distinct :
    (0x0000000000000000#64 : BitVec 64) ≠ 0x8000000000000000#64 := by
  bv_decide

/-- **Theorem 4 (IEEE-754 `-0.0` Return Collapse Refutation):**
    Bit-distinct IEEE-754 `+0.0` and `-0.0` collapse under `fmt_js_num` (`"0" = "0"`),
    whereas `format_return_val` distinguishes `"-0" ≠ "0"`. -/
theorem thm4_signed_zero_return_collapse_refutation :
    ∃ posZero negZero : BitVec 64,
      posZero ≠ negZero ∧
      collapseZeroFmt posZero = collapseZeroFmt negZero ∧
      signAwareReturnFmt posZero ≠ signAwareReturnFmt negZero := by
  refine ⟨0x0000000000000000#64, 0x8000000000000000#64,
    ieee754_pos_neg_zero_bits_distinct, rfl, by decide⟩

def buggyNonZeroExitMap (code : UInt8) : ExecStatus :=
  if code == 0 then .exited 0 else .panicked

def hardenedExitMap (code : UInt8) : ExecStatus :=
  if code == 0 then .exited 0
  else if code == 101 then .panicked
  else if code == 102 then .overflowed
  else .crashed

/-- **Theorem 5 (Non-101 Crash Exit Code Conflation Refutation):**
    Exit code `139` (`SIGSEGV`) was conflated with `.panicked` under `code != 0 => Panicked`,
    whereas `parse_process_output` maps `139` to `.crashed ≠ .panicked`. -/
theorem thm5_exit_code_crash_conflation_refutation :
    ∃ crashCode : UInt8,
      crashCode ≠ 101 ∧
      buggyNonZeroExitMap crashCode = .panicked ∧
      hardenedExitMap crashCode ≠ buggyNonZeroExitMap crashCode := by
  refine ⟨139, by decide, rfl, by decide⟩

/-! ## Part II: Confirmed Remaining Bypasses in Hardened Phase 5 (Thms 6–10) -/

/-- Models `sources/src/verify/mod.rs:388,404`: `recheck_verdict_independent` hashes
    `active_key.allowed_axioms` into `seal_digest`, then checks `claimed_opt_mir` against
    caller `allowlist` WITHOUT verifying `key.allowedAxioms == allowlist` or `NeedsNoMore`! -/
def currentRecheckAxiomGate
    (_key : CacheKeyModel) (allowlist srcAxioms candAxioms : List String) : Bool :=
  candAxioms.all (fun ax => allowlist.contains ax) && (srcAxioms.length ≥ 0)

def fixedRecheckAxiomGate
    (key : CacheKeyModel) (allowlist srcAxioms candAxioms : List String) : Bool :=
  (key.allowedAxioms == allowlist) &&
  candAxioms.all (fun ax => key.allowedAxioms.contains ax) &&
  candAxioms.all (fun ax => srcAxioms.contains ax)

/-- **Theorem 6 (Bypass #1 — Unbound `VerdictCacheKey.allowed_axioms` & `NeedsNoMore` Escape):**
    In `sources/src/verify/mod.rs:388,404`, a receipt sealed with `allowed_axioms = []` (forbidding I/O)
    AND escalating `candAxioms` from `[]` to `["host.console.log"]` is ACCEPTED (`true`) when
    `allowlist = ["host.console.log"]`, whereas the bound + `NeedsNoMore` gate rejects it (`false ≠ true`). -/
theorem thm6_recheck_unbound_key_axioms_bypass_refutation :
    ∃ (key : CacheKeyModel) (allowlist srcAxioms candAxioms : List String),
      key.allowedAxioms ≠ allowlist ∧
      currentRecheckAxiomGate key allowlist srcAxioms candAxioms = true ∧
      fixedRecheckAxiomGate key allowlist srcAxioms candAxioms ≠
        currentRecheckAxiomGate key allowlist srcAxioms candAxioms := by
  refine ⟨
    { srcSha := "sha", allowedAxioms := [], optTier := "verified-opt", maxDepth := 256 },
    ["host.console.log"],
    [],
    ["host.console.log"],
    by decide,
    rfl,
    by decide
  ⟩

def stripReturnPrefixChars : List Char → Option String
  | '_' :: '_' :: 'R' :: 'E' :: 'T' :: 'U' :: 'R' :: 'N' :: '_' :: '_' :: ':' :: rest =>
    some (String.mk rest)
  | _ => none

/-- Exact line-loop model of `sources/src/backend/mod.rs:41-47` (`parse_process_output`). -/
def parseProcessLines : List String → List String × Option String
  | [] => ([], none)
  | line :: rest =>
    let (tailLogs, tailRet) := parseProcessLines rest
    match stripReturnPrefixChars line.data with
    | some forged =>
      (tailLogs, match tailRet with | some r => some r | none => some forged)
    | none =>
      (line :: tailLogs, tailRet)

/-- **Theorem 7 (Bypass #2 — In-Band `__RETURN__:` Return Spoofing & Stdout Erasure):**
    In `sources/src/backend/mod.rs:41-47`:
    (1) A program logging `"__RETURN__:999"` and returning `"42"` has its stdout line erased (`[] ≠ ["__RETURN__:999"]`);
    (2) A broken binary exiting `0` after printing `"__RETURN__:42"` without running `fn_main`'s epilogue
        forges `return_val = some "42" ≠ none`. -/
theorem thm7_parse_output_inband_return_spoofing_refutation :
    ∃ (rawLines : List String) (intendedLogs : List String),
      (parseProcessLines rawLines).1 ≠ intendedLogs ∧
      parseProcessLines ["ok", "__RETURN__:42"] = (["ok"], some "42") := by
  refine ⟨["__RETURN__:999", "__RETURN__:42"], ["__RETURN__:999"], by decide, rfl⟩

/-- **Theorem 8 (Bypass #3 — `Deadlocked` Progress Acceptance & Unchecked `spec = .crashed` Vacuity):**
    In `sources/src/ir/interp.rs:104-129` and `sources/src/verify/mod.rs:445,493`:
    (1) `currentNonVacuousProgress` accepts `.deadlocked` (`true ≠ false`);
    (2) Without checking `non_vacuous_progress(&s_base)`, a `.crashed` baseline snapshot makes
        `rattleRefines sBase sCand && currentNonVacuousProgress sCand` hold for a tampered `sCand ≠ sBase`! -/
theorem thm8_deadlocked_and_crashed_spec_vacuity_refutation :
    ∃ (deadSnap sBase sCand : Snapshot),
      deadSnap.status = .deadlocked ∧
      currentNonVacuousProgress deadSnap = true ∧
      fixedNonVacuousProgress deadSnap ≠ currentNonVacuousProgress deadSnap ∧
      sBase ≠ sCand ∧
      rattleRefines sBase sCand = true ∧
      currentNonVacuousProgress sCand = true := by
  refine ⟨
    { status := .deadlocked, returnVal := none, stdoutLines := [] },
    { status := .crashed, returnVal := none, stdoutLines := [] },
    { status := .exited 0, returnVal := some "9999", stdoutLines := ["forged"] },
    rfl,
    rfl,
    by decide,
    by decide,
    rfl,
    rfl
  ⟩

inductive MirPrimTy where
  | num
  | str
  deriving DecidableEq, Repr

abbrev AnonRecSchema := List (String × MirPrimTy)

/-- Exact naming rule in `sources/src/ir/lower.rs:103-104` (`format!("AnonRec_{}", field_sig.join("_"))`). -/
def lowerAnonRecName (fields : AnonRecSchema) : String :=
  "AnonRec_" ++ String.intercalate "_" (fields.map Prod.fst)

/-- Exact parent acceptance in `sources/src/verify/mod.rs:199-243` (`PathIdOriginTable::register`):
    accepts ANY `parent_id : Option Nat` on first insert, including self-cycle `some h64`! -/
def currentRegisterAcceptsFirstInsert (h64 : Nat) (_parent : Option Nat) : Bool :=
  h64 != 0

def fixedRegisterAcceptsFirstInsert (registered : List Nat) (h64 : Nat) (parent : Option Nat) : Bool :=
  (h64 != 0) &&
  match parent with
  | none => true
  | some pid => (pid != h64) && (pid == 0 || registered.contains pid)

/-- **Theorem 9 (Bypass #4 — `AnonRec_` Type/Delimiter Collision & `PathIdOriginTable` Self-Cycle):**
    (1) `{ x: number }` and `{ x: string }` (as well as `{ a_b: number }` and `{ a: number, b: number }`)
        produce identical `AnonRec_` struct names in `lower.rs:104` despite `r1 ≠ r2`;
    (2) `PathIdOriginTable::register` (`verify/mod.rs:199-243`) accepts self-parent cycle `some h` (`true ≠ false`). -/
theorem thm9_ids_self_cycle_and_anonrec_collision_refutation :
    ∃ (rType1 rType2 rDelim1 rDelim2 : AnonRecSchema) (h : Nat),
      rType1 ≠ rType2 ∧
      lowerAnonRecName rType1 = lowerAnonRecName rType2 ∧
      rDelim1 ≠ rDelim2 ∧
      lowerAnonRecName rDelim1 = lowerAnonRecName rDelim2 ∧
      currentRegisterAcceptsFirstInsert h (some h) ≠
        fixedRegisterAcceptsFirstInsert [] h (some h) := by
  refine ⟨
    [("x", .num)],
    [("x", .str)],
    [("a_b", .num)],
    [("a", .num), ("b", .num)],
    42,
    by decide,
    rfl,
    by decide,
    rfl,
    by decide
  ⟩

structure SampleCorpusEntry where
  fileName : String
  sourceSha256 : String
  returnVal : String
  allTargetsMatched : Bool
  deriving DecidableEq, Repr

/-- Exact model of `canonical_summary` in `sources/src/verify/mod.rs:827-840`:
    hashes only `corpus.length` (`8/8`) and `all_passed`, omitting every sample's SHA-256 and return value! -/
def currentReceiptSummary (corpus : List SampleCorpusEntry) (allPassed : Bool) : String :=
  "corpus=" ++ toString corpus.length ++ "/" ++ toString corpus.length ++
  ";all_passed=" ++ toString allPassed

/-- **Theorem 10 (Bypass #5 — Unbound Corpus Substitution in `receipt_sha256`):**
    Replacing the real verification corpus with a distinct dummy corpus of equal cardinality
    yields the exact same `canonical_summary` (and hence identical `receipt_sha256`)! -/
theorem thm10_receipt_corpus_substitution_refutation :
    ∃ cReal cDummy : List SampleCorpusEntry,
      cReal ≠ cDummy ∧
      currentReceiptSummary cReal true = currentReceiptSummary cDummy true := by
  refine ⟨
    [{ fileName := "01_arith.js", sourceSha256 := "aaa111", returnVal := "142", allTargetsMatched := true }],
    [{ fileName := "01_dummy.js", sourceSha256 := "000000", returnVal := "0", allTargetsMatched := true }],
    by decide,
    rfl
  ⟩

end FableP5TeamB

#print axioms FableP5TeamB.thm1_immediate_overflow_vacuity_refutation
#print axioms FableP5TeamB.thm2_delimiter_unframed_cache_collision_refutation
#print axioms FableP5TeamB.thm3_self_reported_axioms_forgery_refutation
#print axioms FableP5TeamB.thm4_signed_zero_return_collapse_refutation
#print axioms FableP5TeamB.thm5_exit_code_crash_conflation_refutation
#print axioms FableP5TeamB.thm6_recheck_unbound_key_axioms_bypass_refutation
#print axioms FableP5TeamB.thm7_parse_output_inband_return_spoofing_refutation
#print axioms FableP5TeamB.thm8_deadlocked_and_crashed_spec_vacuity_refutation
#print axioms FableP5TeamB.thm9_ids_self_cycle_and_anonrec_collision_refutation
#print axioms FableP5TeamB.thm10_receipt_corpus_substitution_refutation
