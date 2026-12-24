/-
  Fable Phase 5 Team B — Red-Team False-Negative & Soundness-Gap Refutation Suite
  ===============================================================================
  Target: Phase 5 (`JsMirRefinement.lean` §4, `Phase5TeamA.lean`, `sources/src/verify/mod.rs`,
          `sources/src/verify/z3_smt.rs`, `sources/src/backend/mod.rs`,
          `sources/src/ir/interp.rs`, and `sources/src/verify/ab_duel.rs`)
  Toolchain: Core Lean 4 (`Init` prelude ONLY; zero imports, zero custom axioms,
             zero proof holes).

  Mechanically proves 18 existential refutation theorems (`∃ ..., ... ≠ ...`):
    * Part I  (Thms  1–10): Foundational Phase 5 threat-model refutations & regressions
                            against unguarded / partially-guarded models.
    * Part II (Thms 11–18): Deep red-team refutations exposing formal specification gaps in
                            `JsMirRefinement.lean` (§4) and `Phase5TeamA.lean` (§1–§6) AND
                            live implementation bypasses in `sources/src/verify/mod.rs`,
                            `sources/src/verify/z3_smt.rs`, `sources/src/backend/mod.rs`,
                            `sources/src/ir/interp.rs`, and `sources/src/verify/ab_duel.rs`.
-/

namespace FableP5TeamB

/-! =========================================================================
    Shared Phase 5 Snapshot & Refinement Models
    ========================================================================= -/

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

/-- Boolean model of `rattle_refines` over payload-erased `ExecStatus`. -/
def rattleRefines (spec tgt : Snapshot) : Bool :=
  match spec.status with
  | .crashed => true
  | _ =>
    match tgt.status with
    | .overflowed => isPrefixList tgt.stdoutLines spec.stdoutLines
    | _ =>
      match spec.status, tgt.status with
      | .panicked, .panicked =>
        spec.returnVal.isNone && tgt.returnVal.isNone && (spec.stdoutLines == tgt.stdoutLines)
      | _, _ =>
        (spec.status == tgt.status) &&
        (spec.returnVal == tgt.returnVal) &&
        (spec.stdoutLines == tgt.stdoutLines)

/-- Exact Boolean model of `Phase5TeamA.nonVacuousProgressBool` (`Phase5TeamA.lean:68-70`),
    which excludes only `.overflowed`, `.crashed`, and `.running`. -/
def currentNonVacuousProgress (tgt : Snapshot) : Bool :=
  match tgt.status with
  | .overflowed | .crashed | .running => false
  | _ => true

/-- Hardened `non_vacuous_progress` matching `sources/src/ir/interp.rs:128-138`:
    accepts ONLY `.exited 0` with `some _` return value, or `.panicked` with `none`. -/
def fixedNonVacuousProgress (tgt : Snapshot) : Bool :=
  match tgt.status, tgt.returnVal with
  | .exited 0, some _ => true
  | .panicked, none => true
  | _, _ => false

/-! =========================================================================
    Part I: Threat-Model Refutations & Guard Justifications (Thms 1–10)
    ========================================================================= -/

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
    `["a", "b"]`), whereas length-prefixed `seal_digest` separates them (`≠`). -/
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
    A `MirProgram` with `MirStmt::Print` in its body and `required_axioms = []` bypasses a
    header-only check (`true`), while `verify_axioms_against_allowlist` rejects it (`false ≠ true`). -/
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
  decide

/-- **Theorem 4 (IEEE-754 `-0.0` Return Collapse Refutation, Pure `Init` Kernel Reduction):**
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
    Exit code `139` (`SIGSEGV`) conflates with `.panicked` under `code != 0 => .panicked`,
    whereas `parse_process_output` maps `139` to `.crashed ≠ .panicked`. -/
theorem thm5_exit_code_crash_conflation_refutation :
    ∃ crashCode : UInt8,
      crashCode ≠ 101 ∧
      buggyNonZeroExitMap crashCode = .panicked ∧
      hardenedExitMap crashCode ≠ buggyNonZeroExitMap crashCode := by
  refine ⟨139, by decide, rfl, by decide⟩

/-- Models `Phase5TeamA.recheckVerdictIndependent` (`Phase5TeamA.lean:607-630`), which hashes
    `activeKey.allowed_axioms` into `sealDigest` yet checks `claimedOpt` only against the free
    caller `allowlist` without checking `key.allowedAxioms == allowlist` or `NeedsNoMore`. -/
def currentRecheckAxiomGate
    (_key : CacheKeyModel) (allowlist srcAxioms candAxioms : List String) : Bool :=
  candAxioms.all (fun ax => allowlist.contains ax) && (srcAxioms.length ≥ 0)

def fixedRecheckAxiomGate
    (key : CacheKeyModel) (allowlist srcAxioms candAxioms : List String) : Bool :=
  (key.allowedAxioms == allowlist) &&
  candAxioms.all (fun ax => key.allowedAxioms.contains ax) &&
  candAxioms.all (fun ax => srcAxioms.contains ax)

/-- **Theorem 6 (Refutation of `Phase5TeamA.recheckVerdictIndependent` Unbound `allowed_axioms` & `NeedsNoMore`):**
    In `Phase5TeamA.lean:607-630` (`recheckVerdictIndependent` / `recheck_dual_oracle_sound`), a
    verdict sealed with `allowed_axioms = []` AND escalating `candAxioms` from `[]` to
    `["host.console.log"]` is ACCEPTED (`true`) when `allowlist = ["host.console.log"]`, whereas
    the allowlist-bound + `NeedsNoMore` gate rejects it (`false ≠ true`). -/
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

/-- Exact forward line-loop model of LIVE `sources/src/backend/mod.rs:43-52` (`parse_process_output`). -/
def parseProcessLinesGo : List String → List String → Option String → List String × Option String
  | [], accLogs, curRet => (accLogs.reverse, curRet)
  | line :: rest, accLogs, curRet =>
    match stripReturnPrefixChars line.data with
    | some forged => parseProcessLinesGo rest accLogs (some forged)
    | none => parseProcessLinesGo rest (line :: accLogs) curRet

def parseProcessLines (lines : List String) : List String × Option String :=
  parseProcessLinesGo lines [] none

/-- **Theorem 7 (LIVE Rust Bypass — In-Band `__RETURN__:` Return Spoofing & Stdout Erasure):**
    In `sources/src/backend/mod.rs:43-52` (`parse_process_output`):
    (1) A program logging `"__RETURN__:999"` and returning `"42"` has its stdout line erased (`[] ≠ ["__RETURN__:999"]`);
    (2) A broken binary exiting `0` right after printing `"__RETURN__:999"` without executing `fn_main`'s
        epilogue forges `return_val = some "999" ≠ none`. -/
theorem thm7_parse_output_inband_return_spoofing_refutation :
    ∃ (rawLines earlyExitLines : List String) (intendedLogs : List String),
      (parseProcessLines rawLines).1 ≠ intendedLogs ∧
      (parseProcessLines earlyExitLines).2 ≠ none ∧
      parseProcessLines earlyExitLines = (["ok"], some "999") := by
  refine ⟨["__RETURN__:999", "__RETURN__:42"], ["ok", "__RETURN__:999"], ["__RETURN__:999"],
    by decide, by decide, rfl⟩

/-- **Theorem 8 (Refutation of `Phase5TeamA.NonVacuousProgress` & Unchecked `.crashed` Baseline):**
    In `Phase5TeamA.lean:65-70` and `Phase5TeamA.lean:626-629`:
    (1) `Phase5TeamA.nonVacuousProgressBool` (`currentNonVacuousProgress`) accepts `.deadlocked`,
        non-zero `.exited 139`, `.exited 0` with `returnVal = none`, and `.panicked` with
        `returnVal = some "spoof"`, whereas Rust `interp::non_vacuous_progress` (`interp.rs:128-138`,
        `fixedNonVacuousProgress`) rejects all four (`false ≠ true`);
    (2) Omitting `nonVacuousProgress sBase` in `Phase5TeamA.recheckVerdictIndependent` lets a
        `.crashed` baseline accept an arbitrary tampered `sCand ≠ sBase`. -/
theorem thm8_deadlocked_and_crashed_spec_vacuity_refutation :
    ∃ (deadSnap badExit noRet badPanic sBase sCand : Snapshot),
      currentNonVacuousProgress deadSnap = true ∧
      fixedNonVacuousProgress deadSnap ≠ currentNonVacuousProgress deadSnap ∧
      currentNonVacuousProgress badExit = true ∧
      fixedNonVacuousProgress badExit ≠ currentNonVacuousProgress badExit ∧
      currentNonVacuousProgress noRet = true ∧
      fixedNonVacuousProgress noRet ≠ currentNonVacuousProgress noRet ∧
      currentNonVacuousProgress badPanic = true ∧
      fixedNonVacuousProgress badPanic ≠ currentNonVacuousProgress badPanic ∧
      sBase ≠ sCand ∧
      rattleRefines sBase sCand = true ∧
      currentNonVacuousProgress sCand = true := by
  refine ⟨
    { status := .deadlocked, returnVal := none, stdoutLines := [] },
    { status := .exited 139, returnVal := none, stdoutLines := [] },
    { status := .exited 0, returnVal := none, stdoutLines := [] },
    { status := .panicked, returnVal := some "spoof", stdoutLines := [] },
    { status := .crashed, returnVal := none, stdoutLines := [] },
    { status := .exited 0, returnVal := some "9999", stdoutLines := ["forged"] },
    rfl, by decide,
    rfl, by decide,
    rfl, by decide,
    rfl, by decide,
    by decide, rfl, rfl
  ⟩

inductive MirPrimTy where
  | num
  | str
  deriving DecidableEq, Repr

abbrev AnonRecSchema := List (String × MirPrimTy)

def unprefixedAnonRecName (fields : AnonRecSchema) : String :=
  "AnonRec_" ++ String.intercalate "_" (fields.map Prod.fst)

/-- Exact model of `Phase5TeamA.registerAtomic` (`Phase5TeamA.lean:893-902`), which omits
    self-parent and unknown-parent guards and accepts `parent = some h64` on first insert. -/
def teamARegisterAtomicAcceptsFirstInsert (h64 : Nat) (_parent : Option Nat) : Bool :=
  h64 != 0

def fixedRegisterAcceptsFirstInsert (registered : List Nat) (h64 : Nat) (parent : Option Nat) : Bool :=
  (h64 != 0) &&
  match parent with
  | none => true
  | some pid => (pid != h64) && (pid == 0 || registered.contains pid)

/-- **Theorem 9 (Unprefixed `AnonRec_` Collision & `Phase5TeamA.registerAtomic` Self-Cycle Refutation):**
    (1) Unprefixed `AnonRec_` naming collides `{ x: number }` with `{ x: string }` and `{ a_b: number }`
        with `{ a: number, b: number }`;
    (2) `Phase5TeamA.registerAtomic` (`Phase5TeamA.lean:893-902`) accepts self-parent cycle `some h`
        (`true ≠ false`) and dangling unknown parent IDs (`some 999`). -/
theorem thm9_ids_self_cycle_and_anonrec_collision_refutation :
    ∃ (rType1 rType2 rDelim1 rDelim2 : AnonRecSchema) (h orphanPid : Nat),
      rType1 ≠ rType2 ∧
      unprefixedAnonRecName rType1 = unprefixedAnonRecName rType2 ∧
      rDelim1 ≠ rDelim2 ∧
      unprefixedAnonRecName rDelim1 = unprefixedAnonRecName rDelim2 ∧
      teamARegisterAtomicAcceptsFirstInsert h (some h) ≠
        fixedRegisterAcceptsFirstInsert [] h (some h) ∧
      teamARegisterAtomicAcceptsFirstInsert h (some orphanPid) ≠
        fixedRegisterAcceptsFirstInsert [] h (some orphanPid) := by
  refine ⟨
    [("x", .num)],
    [("x", .str)],
    [("a_b", .num)],
    [("a", .num), ("b", .num)],
    42,
    999,
    by decide, rfl,
    by decide, rfl,
    by decide,
    by decide
  ⟩

structure SampleCorpusEntry where
  fileName : String
  sourceSha256 : String
  returnVal : String
  allTargetsMatched : Bool
  deriving DecidableEq, Repr

def cardinalityOnlyReceiptSummary (corpus : List SampleCorpusEntry) (allPassed : Bool) : String :=
  "corpus=" ++ toString corpus.length ++ "/" ++ toString corpus.length ++
  ";all_passed=" ++ toString allPassed

/-- **Theorem 10 (Cardinality-Only Receipt Summary Corpus Substitution Refutation):**
    Hashing only `corpus.length` and `all_passed` collides distinct verification corpora. -/
theorem thm10_receipt_corpus_substitution_refutation :
    ∃ cReal cDummy : List SampleCorpusEntry,
      cReal ≠ cDummy ∧
      cardinalityOnlyReceiptSummary cReal true = cardinalityOnlyReceiptSummary cDummy true := by
  refine ⟨
    [{ fileName := "01_arith.js", sourceSha256 := "aaa111", returnVal := "142", allTargetsMatched := true }],
    [{ fileName := "01_dummy.js", sourceSha256 := "000000", returnVal := "0", allTargetsMatched := true }],
    by decide,
    rfl
  ⟩

/-! =========================================================================
    Part II: Deep Red-Team Refutations Against `JsMirRefinement.lean` (§4),
             `Phase5TeamA.lean` (§1–§6), and Live Rust Phase 5 (Thms 11–18)
    ========================================================================= -/

/-- Exact Lean mirror of `JsMirRefinement.Snapshot` (`JsMirRefinement.lean:217-220`),
    which omits `return_val` completely! -/
structure JsMirCoreSnapshot where
  status : ExecStatus
  trace  : List Int
  deriving DecidableEq, Repr

def projectToJsMirCore (s : Snapshot) (intTrace : List Int) : JsMirCoreSnapshot :=
  { status := s.status, trace := intTrace }

def jsMirCoreRefinesBool (spec tgt : JsMirCoreSnapshot) : Bool :=
  (spec.status == .crashed) ||
  ((tgt.status == .overflowed) && (tgt.trace.length ≤ spec.trace.length && spec.trace.take tgt.trace.length == tgt.trace)) ||
  (tgt == spec)

/-- **Theorem 11 (Refutation of `JsMirRefinement.lean` §4 — Missing `return_val` Blindness):**
    In `JsMirRefinement.lean:217-282`, `Snapshot` omits `return_val`, so `rattleRefines_nonVacuous_exact`
    proves `tgt = spec` over a projection where a miscompiled binary returning `"9999"` (or `"+0"`
    instead of `"-0"`) equals a specification returning `"42"` (`jsMirCoreRefinesBool = true`),
    whereas full `rattleRefines` rejects it (`false ≠ true`)! -/
theorem thm11_jsmir_refinement_return_erasure_refutation :
    ∃ (spec tgt : Snapshot) (tr : List Int),
      spec.status ≠ .crashed ∧
      tgt.status ≠ .overflowed ∧
      spec.returnVal ≠ tgt.returnVal ∧
      spec ≠ tgt ∧
      jsMirCoreRefinesBool (projectToJsMirCore spec tr) (projectToJsMirCore tgt tr) = true ∧
      rattleRefines spec tgt ≠
        jsMirCoreRefinesBool (projectToJsMirCore spec tr) (projectToJsMirCore tgt tr) := by
  refine ⟨
    { status := .exited 0, returnVal := some "42", stdoutLines := [] },
    { status := .exited 0, returnVal := some "9999", stdoutLines := [] },
    [1, 2],
    by decide, by decide, by decide, by decide, rfl, by decide
  ⟩

/-- Exact Lean mirror of Rust `ir::interp::ExecStatus` (`sources/src/ir/interp.rs:43-56`),
    retaining diagnostic payloads on `Panicked(String)`, `Overflowed(String)`, and `Crashed(String)`. -/
inductive RustExecStatus where
  | running
  | deadlocked
  | panicked (msg : String)
  | overflowed (msg : String)
  | exited (code : Int)
  | crashed (msg : String)
  deriving DecidableEq, Repr

structure RustExecSnapshot where
  status      : RustExecStatus
  returnVal   : Option String
  stdoutLines : List String
  deriving DecidableEq, Repr

/-- Exact line-by-line mirror of `sources/src/ir/interp.rs:104-122` (`rattle_refines`). -/
def rustRattleRefines (spec tgt : RustExecSnapshot) : Bool :=
  match spec.status with
  | .crashed _ => true
  | _ =>
    match tgt.status with
    | .overflowed _ => isPrefixList tgt.stdoutLines spec.stdoutLines
    | _ =>
      match spec.status, tgt.status with
      | .panicked _, .panicked _ =>
        spec.returnVal.isNone && tgt.returnVal.isNone && (spec.stdoutLines == tgt.stdoutLines)
      | _, _ =>
        (spec.status == tgt.status) &&
        (spec.returnVal == tgt.returnVal) &&
        (spec.stdoutLines == tgt.stdoutLines)

/-- Exact line-by-line mirror of `sources/src/ir/interp.rs:128-138` (`non_vacuous_progress`). -/
def rustNonVacuousProgress (tgt : RustExecSnapshot) : Bool :=
  match tgt.status with
  | .exited 0 => tgt.returnVal.isSome
  | .panicked _ => tgt.returnVal.isNone
  | _ => false

/-- **Theorem 12 (LIVE Rust vs `Phase5TeamA.lean` Mismatch — Non-Reflexivity & Distinct-Panic Collapse Failure):**
    Against `sources/src/ir/interp.rs:104-122` and `Phase5TeamA.lean:91-157`:
    (1) `rustRattleRefines` is NOT unconditionally reflexive (`rustRattleRefines sBad sBad = false ≠ true`),
        refuting `Phase5TeamA.isCompiledFrom_refl` on malformed `Panicked` snapshots (`returnVal = some _`);
    (2) Even when `rustNonVacuousProgress` holds on BOTH `sSpec` and `sTgt`, `rustRattleRefines sSpec sTgt = true`
        does NOT imply `sTgt = sSpec` (`(sTgt == sSpec) = false ≠ true`) because `Panicked("oob") ≠ Panicked("type")`,
        refuting `Phase5TeamA.isCompiledFrom_nonVacuous_collapse`'s exact structural equality over Rust `ExecSnapshot`! -/
theorem thm12_rust_rattle_refines_non_reflexive_and_panic_msg_collapse_refutation :
    ∃ (sBad sSpec sTgt : RustExecSnapshot),
      rustRattleRefines sBad sBad ≠ true ∧
      rustNonVacuousProgress sSpec = true ∧
      rustNonVacuousProgress sTgt = true ∧
      rustRattleRefines sSpec sTgt = true ∧
      sTgt ≠ sSpec ∧
      (sTgt == sSpec) ≠ rustRattleRefines sSpec sTgt := by
  refine ⟨
    { status := .panicked "trap", returnVal := some "corrupt", stdoutLines := [] },
    { status := .panicked "Array index 5 out of bounds", returnVal := none, stdoutLines := ["t1"] },
    { status := .panicked "Different panic message", returnVal := none, stdoutLines := ["t1"] },
    by decide, rfl, rfl, rfl, by decide, by decide
  ⟩

/-- Exact character recognizer of `sources/src/frontend/lexer.rs:203-207`:
    JS identifiers allow ASCII alphabetic, digits (after start), `'_'`, and `'$'`. -/
def isJsIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_' || c == '$'

def isJsIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

def isValidJsIdent (s : String) : Bool :=
  match s.data with
  | [] => false
  | c :: cs => isJsIdentStart c && cs.all isJsIdentCont

/-- Exact character-level mirror of `smt_ident_seg` in `sources/src/verify/z3_smt.rs:433-439`:
    maps every non-alphanumeric character (BOTH `'$'` and `'_'`!) to `'_'`! -/
def smtIdentSeg (s : String) : String :=
  let clean := String.mk (s.data.map (fun c => if c.isAlphanum then c else '_'))
  toString s.data.length ++ "_" ++ clean

/-- Exact UF symbol emitted by `SymEncoder::encode_expr` for `MirExpr::RecordGet` (`z3_smt.rs:738-742`). -/
def encodeRecordGetUf (recName fieldName : String) : String :=
  "uf_recget_" ++ smtIdentSeg recName ++ "_" ++ smtIdentSeg fieldName ++ "_F64"

/-- Z3 whole-function TV check (`z3_smt.rs:1268-1275`): returns `true` (`unsat`) when both
    functions encode to the identical SMT term! -/
def liveZ3TvAcceptsRecordGet (recName origField candField : String) : Bool :=
  encodeRecordGetUf recName origField == encodeRecordGetUf recName candField

def lookupRecordFieldVal (fields : List (String × Int)) (target : String) : Option Int :=
  match fields with
  | [] => none
  | (k, v) :: rest => if k == target then some v else lookupRecordFieldVal rest target

/-- **Theorem 13 (CRITICAL LIVE FALSE NEGATIVE — `smt_ident_seg` `'$'` vs `'_'` Collision Breaks Z3 TV & `recheck`):**
    In `sources/src/verify/z3_smt.rs:433-439, 738-742` and `sources/src/verify/mod.rs:447-488`:
    Both `"a$b"` and `"a_b"` are valid JS identifiers (`lexer.rs:203-207`), yet `smt_ident_seg("a$b") = "3_a_b" = smt_ident_seg("a_b")`!
    Consequently, `validate_function_opt_z3` encodes `return p.a$b` and corrupted `return p.a_b` to the
    BIT-IDENTICAL SMT UF symbol `"uf_recget_4_Pair_3_a_b_F64"`, returning `unsat` (`true`) even though
    evaluating the two functions on `{ a$b: 10, a_b: 999 }` yields `some 10 ≠ some 999` — DIRECTLY REFUTING
    the `hZ3Sound` assumption of `Phase5TeamA.recheck_full_gate_sound` (`Phase5TeamA.lean:808`) and
    bypassing `recheck_verdict_independent` (`mod.rs:462-486`) whenever `main()` does not hit that branch! -/
theorem thm13_z3_smt_ident_seg_dollar_underscore_dual_oracle_bypass_refutation :
    ∃ (fOrig fCand : String) (recFields : List (String × Int)),
      isValidJsIdent fOrig = true ∧
      isValidJsIdent fCand = true ∧
      fOrig ≠ fCand ∧
      smtIdentSeg fOrig = smtIdentSeg fCand ∧
      liveZ3TvAcceptsRecordGet "Pair" fOrig fCand = true ∧
      lookupRecordFieldVal recFields fOrig ≠ lookupRecordFieldVal recFields fCand := by
  refine ⟨"a$b", "a_b", [("a$b", 10), ("a_b", 999)],
    by decide, by decide, by decide, rfl, rfl, by decide⟩

structure RecheckAuditProg where
  idTag          : Nat
  declaredAxioms : List String
  hasBodyPrint   : Bool
  deriving DecidableEq, Repr

def bodyUsedList (p : RecheckAuditProg) : List String :=
  if p.hasBodyPrint then ["host.console.log"] else []

def effectiveList (p : RecheckAuditProg) : List String :=
  p.declaredAxioms ++ bodyUsedList p

def subsetBool (xs ys : List String) : Bool :=
  xs.all (fun x => ys.contains x)

/-- Exact mirror of the axiom + tier gate in BOTH `sources/src/verify/mod.rs:418-438` AND
    `Phase5TeamA.recheckAxiomAndTierGate` (`Phase5TeamA.lean:745-756`). -/
def liveRustAndTeamAAxiomTierGate
    (fresh claimed : RecheckAuditProg) (keyAllowed allowlist : List String) (optTier : String) : Bool :=
  let freshEff := effectiveList fresh
  let claimedEff := effectiveList claimed
  subsetBool keyAllowed allowlist &&
  subsetBool allowlist keyAllowed &&
  subsetBool freshEff allowlist &&
  subsetBool claimedEff allowlist &&
  subsetBool claimedEff freshEff &&
  (if optTier == "baseline" then claimed == fresh else true)

/-- Hardened gate additionally requiring `bodyUsed(claimed) ⊆ claimed.declaredAxioms` (honest manifest)
    AND restricting `optTier ∈ ["baseline", "verified-opt"]`. -/
def hardenedAxiomTierGate
    (fresh claimed : RecheckAuditProg) (keyAllowed allowlist : List String) (optTier : String) : Bool :=
  liveRustAndTeamAAxiomTierGate fresh claimed keyAllowed allowlist optTier &&
  subsetBool (bodyUsedList claimed) claimed.declaredAxioms &&
  (optTier == "baseline" || optTier == "verified-opt")

/-- **Theorem 14 (LIVE Bypass in `mod.rs:418-438` & `Phase5TeamA.recheckVerdictFull` — Wiped Manifest & Unvalidated `opt_tier`):**
    Both `recheck_verdict_independent` (`mod.rs:418-438`) and `Phase5TeamA.recheckVerdictFull` (`Phase5TeamA.lean:745-788`):
    (1) Accept (`true`) a tampered `claimed_opt_mir` that executes `MirStmt::Print` (`hasBodyPrint = true`)
        while wiping `claimed.declaredAxioms := []` (`declaredAxioms ≠ bodyUsedList`), certifying a lied
        in-memory `.verdict.axioms` manifest whenever `"host.console.log" ∈ allowlist`;
    (2) Accept (`true`) an arbitrary unknown `opt_tier = "baseline-bypass"` (`∉ ["baseline", "verified-opt"]`)
        with `claimed ≠ fresh`, bypassing the `"baseline"` identity lock (`false ≠ true`). -/
theorem thm14_recheck_wiped_declared_axioms_and_unvalidated_tier_refutation :
    ∃ (fresh wipedManifest diffClaimed : RecheckAuditProg) (allow : List String) (rogueTier : String),
      wipedManifest.hasBodyPrint = true ∧
      wipedManifest.declaredAxioms = [] ∧
      liveRustAndTeamAAxiomTierGate fresh wipedManifest allow allow "verified-opt" = true ∧
      hardenedAxiomTierGate fresh wipedManifest allow allow "verified-opt" ≠
        liveRustAndTeamAAxiomTierGate fresh wipedManifest allow allow "verified-opt" ∧
      diffClaimed ≠ fresh ∧
      rogueTier ≠ "baseline" ∧ rogueTier ≠ "verified-opt" ∧
      liveRustAndTeamAAxiomTierGate fresh diffClaimed allow allow rogueTier = true ∧
      hardenedAxiomTierGate fresh diffClaimed allow allow rogueTier ≠
        liveRustAndTeamAAxiomTierGate fresh diffClaimed allow allow rogueTier := by
  refine ⟨
    { idTag := 1, declaredAxioms := ["host.console.log"], hasBodyPrint := true },
    { idTag := 1, declaredAxioms := [], hasBodyPrint := true },
    { idTag := 2, declaredAxioms := ["host.console.log"], hasBodyPrint := true },
    ["host.console.log"],
    "baseline-bypass",
    rfl, rfl, rfl, by decide,
    by decide, by decide, by decide, rfl, by decide
  ⟩

/-- `JS-MIR` `MirStmt::Print` trace (`sources/src/ir/interp.rs:410-413`): 1 element per `Print`. -/
def mirPrintTrace (prints : List String) : List String := prints

/-- Raw stdout emitted by `Node.js` / `Clang++` / `.NET 9` (`cpp_emitter.rs:114, 354`) followed by
    `backend::parse_process_output` (`sources/src/backend/mod.rs:43-52`) splitting on `'\n'`. -/
def splitOnNewlineChars : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.mk cur.reverse]
  | '\n' :: rest, cur => String.mk cur.reverse :: splitOnNewlineChars rest []
  | c :: rest, cur => splitOnNewlineChars rest (c :: cur)

def simulateBackendStdoutParse (prints : List String) (retStr : String) : List String × Option String :=
  let raw := String.join (prints.map (fun s => s ++ "\n")) ++ "__RETURN__:" ++ retStr ++ "\n"
  parseProcessLines (splitOnNewlineChars raw.data [])

/-- **Theorem 15 (LIVE Bug in `backend/mod.rs:46` vs `ir/interp.rs:412` — Multi-Line `\n` Desync & Mid-String Injection):**
    (1) On `console.log("alpha\nbeta")`, `JS-MIR` (`interp.rs:412`) records `["alpha\nbeta"]` (1 entry),
        whereas `parse_process_output` (`backend/mod.rs:46`) splits on `'\n'` into `["alpha", "beta"]`
        (2 entries: `mirPrintTrace ≠ backendTrace`, breaking 4-way equivalence on multi-line strings AND
        conflating one `console.log("alpha\nbeta")` with two calls `console.log("alpha"); console.log("beta")`);
    (2) On `console.log("ok\n__RETURN__:999")` before an early exit without epilogue, the embedded newline
        injects a forged `__RETURN__:999` frame mid-string! -/
theorem thm15_parse_output_multiline_newline_desync_and_injection_refutation :
    ∃ (singleMulti twoSeparate : List String),
      singleMulti ≠ twoSeparate ∧
      mirPrintTrace singleMulti ≠ (simulateBackendStdoutParse singleMulti "0").1 ∧
      simulateBackendStdoutParse singleMulti "0" = simulateBackendStdoutParse twoSeparate "0" ∧
      parseProcessLines (splitOnNewlineChars ("ok\n__RETURN__:999\n").data []) = (["ok"], some "999") := by
  refine ⟨["alpha\nbeta"], ["alpha", "beta"], by decide, by decide, rfl, rfl⟩

structure FullCorpusSampleRun where
  sampleName        : String
  sourceSha256      : String
  returnVal         : String
  stdoutLines       : List String
  allTargetsMatched : Bool
  deriving DecidableEq, Repr

/-- Exact per-sample `canonical_summary` fragment in LIVE `sources/src/verify/mod.rs:887-897`
    AND `Phase5TeamA.encodeCorpusSample` (`Phase5TeamA.lean:1397-1400`):
    hashes ONLY `sampleName`, `returnVal`, and `stdoutLines.length` (`trace_lines`), omitting
    `sourceSha256` and the actual `stdoutLines` strings! -/
def encodeLiveModRsSampleSummary (r : FullCorpusSampleRun) : String :=
  "sample:" ++ toString r.sampleName.data.length ++ ":" ++ r.sampleName ++
  ":ret:" ++ toString r.returnVal.data.length ++ ":" ++ r.returnVal ++
  ":trace:" ++ toString r.stdoutLines.length ++ ";"

def encodeHardenedSampleSummary (r : FullCorpusSampleRun) : String :=
  encodeLiveModRsSampleSummary r ++
  "src_sha:" ++ toString r.sourceSha256.data.length ++ ":" ++ r.sourceSha256 ++ ";" ++
  String.join (r.stdoutLines.map (fun ln => "line:" ++ toString ln.data.length ++ ":" ++ ln ++ ";"))

/-- **Theorem 16 (LIVE Bypass in `mod.rs:868-898` & `Phase5TeamA.sealReceipt_injective` — Source & Stdout Substitution):**
    Even though `Phase5TeamA.encodeCanonicalReceipt_injective` (`Phase5TeamA.lean:1568`) is injective on
    `ReceiptPayload`, `mod.rs:887-897` projects each sample run by discarding `source_sha256` and
    replacing `stdout_lines` with its integer length `trace_lines`!
    Thus a real sample (`sourceSha256 = "sha_real"`, `stdoutLines = ["computed:142"]`) and a trojan stub
    with the same filename, return value, and line count (`sourceSha256 = "sha_trojan"`,
    `stdoutLines = ["TAMPERED:000"]`) produce the BIT-IDENTICAL `canonical_summary` and `receipt_sha256`,
    whereas `encodeHardenedSampleSummary` separates them (`≠`)! -/
theorem thm16_live_canonical_receipt_source_and_trace_collision_refutation :
    ∃ (runReal runTrojan : FullCorpusSampleRun),
      runReal.sourceSha256 ≠ runTrojan.sourceSha256 ∧
      runReal.stdoutLines ≠ runTrojan.stdoutLines ∧
      encodeLiveModRsSampleSummary runReal = encodeLiveModRsSampleSummary runTrojan ∧
      encodeHardenedSampleSummary runReal ≠ encodeHardenedSampleSummary runTrojan := by
  refine ⟨
    { sampleName := "01_arith.js", sourceSha256 := "sha_real_aaa", returnVal := "142",
      stdoutLines := ["computed:142"], allTargetsMatched := true },
    { sampleName := "01_arith.js", sourceSha256 := "sha_trojan_zzz", returnVal := "142",
      stdoutLines := ["TAMPERED:000"], allTargetsMatched := true },
    by decide, by decide, rfl, by decide
  ⟩

/-- Models `cpp_emitter.rs:42-48` looping `id_table.register("fn::" ++ name, None)`:
    because `PathIdOriginTable::register` (`mod.rs:231-256`) treats identical `(path, parent)` as
    idempotent `Ok`, duplicate function names `["fn::dup", "fn::dup"]` are ACCEPTED (`true`)! -/
def liveIdTableAcceptsSymbolList : List String → List String → Bool
  | [], _ => true
  | sym :: rest, seen =>
    if sym == "" then false
    else liveIdTableAcceptsSymbolList rest (if seen.contains sym then seen else sym :: seen)

def strictUniqueSymbolTableAccepts : List String → List String → Bool
  | [], _ => true
  | sym :: rest, seen =>
    if sym == "" || seen.contains sym then false
    else strictUniqueSymbolTableAccepts rest (sym :: seen)

/-- Models `PathIdOriginTable::register_truncated_6bit` (`mod.rs:261-277`), which omits the
    `canonical_path.is_empty()` check enforced by `register` (`mod.rs:206`). -/
def liveRegisterTrunc6BitAccepts (path : String) : Bool :=
  path.length ≥ 0

def hardenedRegisterTrunc6BitAccepts (path : String) : Bool :=
  path != ""

/-- Models `walk_ancestors_bounded` (`mod.rs:280-303` & `Phase5TeamA.walkAncestorsBounded`), which
    permits `0` (reserved root sentinel) as a start or mid-chain node with outgoing parent edge. -/
def liveWalkAcceptsChain (chain : List Nat) : Bool :=
  chain.length > 0

def rootSentinelWalkAcceptsChain (chain : List Nat) : Bool :=
  match chain.reverse with
  | [] => false
  | top :: below => !below.contains 0 && (top == 0 || top != 0)

/-- **Theorem 17 (LIVE `PathIdOriginTable` Gaps in `mod.rs:231-303`, `cpp_emitter.rs:42-48` & `Phase5TeamA.lean:941-1033`):**
    (1) Idempotent re-registration lets duplicate `[fn "dup", fn "dup"]` pass `cpp_emitter.rs:46-48` (`true ≠ false`);
    (2) `register_truncated_6bit("")` (`mod.rs:261-277`) accepts reserved empty root `""` (`true ≠ false`);
    (3) `walk_ancestors_bounded` (`mod.rs:280-303`) accepts a path `[1, 0, 2]` walking *through* reserved root `0` (`true ≠ false`). -/
theorem thm17_ids_duplicate_fn_accept_empty_trunc6_and_root0_walk_refutation :
    ∃ (dupSyms : List String) (emptyRoot : String) (chainThroughZero : List Nat),
      liveIdTableAcceptsSymbolList dupSyms [] = true ∧
      strictUniqueSymbolTableAccepts dupSyms [] ≠ liveIdTableAcceptsSymbolList dupSyms [] ∧
      emptyRoot = "" ∧
      liveRegisterTrunc6BitAccepts emptyRoot = true ∧
      hardenedRegisterTrunc6BitAccepts emptyRoot ≠ liveRegisterTrunc6BitAccepts emptyRoot ∧
      chainThroughZero = [1, 0, 2] ∧
      liveWalkAcceptsChain chainThroughZero = true ∧
      rootSentinelWalkAcceptsChain chainThroughZero ≠ liveWalkAcceptsChain chainThroughZero := by
  refine ⟨["fn::dup", "fn::dup"], "", [1, 0, 2],
    rfl, by decide, rfl, rfl, by decide, rfl, rfl, by decide⟩

/-- Exact model of `run_seeded_mir_fuzzer` (`sources/src/verify/mod.rs:509-549`):
    when `z3Available = false` (`z3_bin = None`), Z3 TV is skipped (fail-open!) AND line 536 checks
    only `rattle_refines(&s1, &s2) && non_vacuous_progress(&s2)` without `non_vacuous_progress(&s1)`! -/
def liveFuzzerIterationOk
    (z3Available : Bool) (z3Valid : Bool) (s1 s2 : Snapshot) : Bool :=
  (if z3Available then z3Valid else true) &&
  rattleRefines s1 s2 &&
  fixedNonVacuousProgress s2

def hardenedFuzzerIterationOk
    (z3Available : Bool) (z3Valid : Bool) (s1 s2 : Snapshot) : Bool :=
  z3Available && z3Valid &&
  fixedNonVacuousProgress s1 &&
  rattleRefines s1 s2 &&
  fixedNonVacuousProgress s2

/-- Models `duel_phase5` Team A (`sources/src/verify/ab_duel.rs:925-932`), which checks ONLY `unsat`
    without checking precondition `sat` (`Z3_T08..Z3_T12` have 0 `SAT` non-vacuity checks in `duel_phase5`),
    accepting a vacuously `unsat` theorem whose hypotheses are contradictory (`hypSat = false`)! -/
def liveDuelPhase5TheoremCheck (negGoalUnsat _hypSat : Bool) : Bool :=
  negGoalUnsat

def hardenedDuelPhase5TheoremCheck (negGoalUnsat hypSat : Bool) : Bool :=
  negGoalUnsat && hypSat

/-- **Theorem 18 (LIVE Gaps in `run_seeded_mir_fuzzer` `mod.rs:509-549` & `duel_phase5` `ab_duel.rs:918-960`):**
    (1) `run_seeded_mir_fuzzer` (`mod.rs:521, 536`) is fail-open when `z3_bin = None` AND omits
        `non_vacuous_progress(&s1)`, accepting (`true`) an unvalidated broken transform on a `.crashed`
        baseline (`s1 ≠ s2`), whereas `hardenedFuzzerIterationOk` rejects both (`false ≠ true`);
    (2) `duel_phase5` (`ab_duel.rs:925-932`) executes zero precondition-`SAT` checks for `Z3_T08..Z3_T12`,
        accepting (`true`) a vacuously `UNSAT` theorem with `hypSat = false` (`false ≠ true`). -/
theorem thm18_fuzzer_failopen_and_ab_duel_missing_sat_nonvacuity_refutation :
    ∃ (s1 s2 : Snapshot),
      s1 ≠ s2 ∧
      liveFuzzerIterationOk false false s1 s2 = true ∧
      hardenedFuzzerIterationOk false false s1 s2 ≠ liveFuzzerIterationOk false false s1 s2 ∧
      liveDuelPhase5TheoremCheck true false = true ∧
      hardenedDuelPhase5TheoremCheck true false ≠ liveDuelPhase5TheoremCheck true false := by
  refine ⟨
    { status := .crashed, returnVal := none, stdoutLines := [] },
    { status := .exited 0, returnVal := some "0", stdoutLines := [] },
    by decide, rfl, by decide, rfl, by decide
  ⟩

end FableP5TeamB

/-! =========================================================================
    Kernel Axiom Footprint Audit (`#print axioms` — Zero Custom Axioms, Zero Proof Holes)
    ========================================================================= -/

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
#print axioms FableP5TeamB.thm11_jsmir_refinement_return_erasure_refutation
#print axioms FableP5TeamB.thm12_rust_rattle_refines_non_reflexive_and_panic_msg_collapse_refutation
#print axioms FableP5TeamB.thm13_z3_smt_ident_seg_dollar_underscore_dual_oracle_bypass_refutation
#print axioms FableP5TeamB.thm14_recheck_wiped_declared_axioms_and_unvalidated_tier_refutation
#print axioms FableP5TeamB.thm15_parse_output_multiline_newline_desync_and_injection_refutation
#print axioms FableP5TeamB.thm16_live_canonical_receipt_source_and_trace_collision_refutation
#print axioms FableP5TeamB.thm17_ids_duplicate_fn_accept_empty_trunc6_and_root0_walk_refutation
#print axioms FableP5TeamB.thm18_fuzzer_failopen_and_ab_duel_missing_sat_nonvacuity_refutation
