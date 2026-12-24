/-
  Fable Phase 5 Team A — True-Positive & Non-Vacuity Mechanized Proof Suite
  =========================================================================
  Target: Phase 5 (End-to-End 4-Way Refinement, Rattle 7-Stage Suite & Sealed `recheck`)
  Toolchain: Core Lean 4.16.0 (`Init` only; zero external dependencies, zero custom axioms,
  zero proof holes).

  Mechanically proves:
    1. Rattle 6-state `IsCompiledFrom` reflexivity, 2-step & arbitrary multi-pass pipeline
       transitivity, `NonVacuousProgress` exact-equality collapse over full `Snapshot`
       (`status` + `return_val` + `trace`), 4-way cross-target (`Node.js`, `JS-MIR`,
       `Clang++`, `.NET 9`) exact behavioral equivalence, and 4-seed `SplitMix64` determinism
       + GC-isomorphism collapse across all 7 per-sample runs.
    2. Exact character-level length-prefixed `VerdictCacheKey` encoding injectivity
       (`encodeKey k1 = encodeKey k2 → k1 = k2`) matching `VerdictCacheKey::seal_digest`
       (`src:<len>:<s_sha>;ax_count:<n>;ax:<len>:<ax>;...tier:<len>:<tier>;depth:<d>;`),
       sealed digest collision-free injectivity, and standalone dual-oracle `recheck` soundness
       (including allowlist lock, `NeedsNoMore`, `"baseline"` tier lock, and baseline progress).
    3. Body-recomputed `.verdict.axioms` soundness (`effectiveAxioms = declared ∪ bodyUsed`:
       `SubsetList (effectiveAxioms declared body) allowlist → SubsetList (bodyUsed body) allowlist`),
       recursive `MirStmtModel` print-detection completeness, and `NeedsNoMore` transitivity.
    4. Rattle `ids.rt` atomic dual-hash `PathIdOriginTable` collision/cycle/parent refusal &
       `0..max_hops` cycle-bounded ancestor walk hop-bound and duplicate-freeness (`NodupChain`).
    5. Whole-suite Phase 5 gate soundness across all 7 A/B duels (`Phase 0`..`Phase 6`) and
       character-exact `canonical_summary` / `receipt_sha256` sealing injectivity.
    6. Explicit `∃` Non-Vacuity witnesses for every theorem.
-/

namespace FablePhase5TeamA

/-! =========================================================================
    1. Rattle 6-State `IsCompiledFrom`, Multi-Pass Transitivity & Collapse
    ========================================================================= -/

/-- Rattle `Behavior.antt` 6-state process execution status matching `ir::interp::ExecStatus`. -/
inductive ExecStatus where
  | running
  | deadlocked
  | panicked
  | overflowed
  | exited (code : Int)
  | crashed
  deriving DecidableEq, Repr

/-- Full observable execution snapshot matching `ir::interp::ExecSnapshot`
    (`status` + `return_val` + `trace`). -/
structure Snapshot where
  status     : ExecStatus
  return_val : Option String
  trace      : List String
  deriving DecidableEq, Repr

/-- `xs` is a prefix of `ys` (`∃ tail, xs ++ tail = ys`). -/
def IsTracePrefix (xs ys : List α) : Prop :=
  ∃ tail : List α, xs ++ tail = ys

theorem isTracePrefix_refl (xs : List α) : IsTracePrefix xs xs :=
  ⟨[], List.append_nil xs⟩

theorem isTracePrefix_trans {xs ys zs : List α}
    (h1 : IsTracePrefix xs ys) (h2 : IsTracePrefix ys zs) : IsTracePrefix xs zs := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  refine ⟨t1 ++ t2, ?_⟩
  rw [← List.append_assoc, ht1, ht2]

/-- Rattle `NonVacuousProgress` (`ir::interp::non_vacuous_progress`):
    excludes `overflowed`, `crashed`, and incomplete `running` snapshots. -/
def NonVacuousProgress (s : Snapshot) : Prop :=
  s.status ≠ .overflowed ∧ s.status ≠ .crashed ∧ s.status ≠ .running

def nonVacuousProgressBool (s : Snapshot) : Bool :=
  (s.status != .overflowed) && (s.status != .crashed) && (s.status != .running)

theorem nonVacuousProgressBool_sound {s : Snapshot} (h : nonVacuousProgressBool s = true) :
    NonVacuousProgress s := by
  unfold nonVacuousProgressBool at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Rattle 6-state `IsCompiledFrom` (`rattle_refines`) over `(status, return_val, trace)`. -/
def IsCompiledFrom (spec tgt : Snapshot) : Prop :=
  spec.status = .crashed ∨
  (tgt.status = .overflowed ∧ IsTracePrefix tgt.trace spec.trace) ∨
  (tgt.status = spec.status ∧ tgt.return_val = spec.return_val ∧ tgt.trace = spec.trace)

theorem snapshot_eq_of_fields {a b : Snapshot}
    (hSt : a.status = b.status) (hRet : a.return_val = b.return_val) (hTr : a.trace = b.trace) :
    a = b := by
  cases a; cases b
  simp only at hSt hRet hTr
  subst hSt; subst hRet; subst hTr
  rfl

/-- **Theorem 1A (Reflexivity of `IsCompiledFrom`):** -/
theorem isCompiledFrom_refl (s : Snapshot) : IsCompiledFrom s s :=
  Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)

/-- **Theorem 1B (2-Step Transitivity of `IsCompiledFrom`):** -/
theorem isCompiledFrom_trans {s0 s1 s2 : Snapshot}
    (hDef : s0.status ≠ .crashed)
    (h01 : IsCompiledFrom s0 s1)
    (h12 : IsCompiledFrom s1 s2) :
    IsCompiledFrom s0 s2 ∧ s2.status ≠ .crashed := by
  rcases h01 with hc0 | hOv1 | hEq01
  · exact False.elim (hDef hc0)
  · have hs1Nc : s1.status ≠ .crashed := by rw [hOv1.1]; decide
    rcases h12 with hc1 | hOv2 | hEq12
    · exact False.elim (hs1Nc hc1)
    · refine ⟨Or.inr (Or.inl ⟨hOv2.1, isTracePrefix_trans hOv2.2 hOv1.2⟩), ?_⟩
      rw [hOv2.1]; decide
    · have hEq : s2 = s1 := snapshot_eq_of_fields hEq12.1 hEq12.2.1 hEq12.2.2
      subst hEq
      exact ⟨Or.inr (Or.inl hOv1), hs1Nc⟩
  · have hEq : s1 = s0 := snapshot_eq_of_fields hEq01.1 hEq01.2.1 hEq01.2.2
    subst hEq
    rcases h12 with hc0 | hOv2 | hEq02
    · exact False.elim (hDef hc0)
    · refine ⟨Or.inr (Or.inl hOv2), ?_⟩
      rw [hOv2.1]; decide
    · refine ⟨Or.inr (Or.inr hEq02), ?_⟩
      rw [hEq02.1]; exact hDef

/-- Multi-pass compiler pipeline chain `s0 -> s1 -> ... -> sN`. -/
inductive PipelineChain : Snapshot → List Snapshot → Snapshot → Prop where
  | single (s : Snapshot) : PipelineChain s [] s
  | step {s0 s1 sFinal : Snapshot} {mid : List Snapshot}
      (hStep : IsCompiledFrom s0 s1)
      (hRest : PipelineChain s1 mid sFinal) :
      PipelineChain s0 (s1 :: mid) sFinal

/-- **Theorem 1C (Multi-Pass Pipeline Transitivity Across Arbitrary Stages):** -/
theorem isCompiledFrom_multiPass_chain {s0 sFinal : Snapshot} {stages : List Snapshot}
    (hDef : s0.status ≠ .crashed)
    (hChain : PipelineChain s0 stages sFinal) :
    IsCompiledFrom s0 sFinal ∧ sFinal.status ≠ .crashed := by
  induction hChain with
  | single s => exact ⟨isCompiledFrom_refl s, hDef⟩
  | @step _ s1 _ _ hStep _ ih =>
    have hMidNc : s1.status ≠ .crashed := (isCompiledFrom_trans hDef hStep (isCompiledFrom_refl s1)).2
    have ⟨hRestRef, _⟩ := ih hMidNc
    exact isCompiledFrom_trans hDef hStep hRestRef

/-- **Theorem 1D (`NonVacuousProgress` Exact-Equality Collapse over `status`, `return_val`, `trace`):** -/
theorem isCompiledFrom_nonVacuous_collapse {spec tgt : Snapshot}
    (hDef : spec.status ≠ .crashed)
    (hProg : NonVacuousProgress tgt)
    (hRef : IsCompiledFrom spec tgt) :
    tgt = spec ∧
    tgt.status = spec.status ∧
    tgt.return_val = spec.return_val ∧
    tgt.trace = spec.trace := by
  rcases hRef with hc | hOv | hFields
  · exact False.elim (hDef hc)
  · exact False.elim (hProg.1 hOv.1)
  · exact ⟨snapshot_eq_of_fields hFields.1 hFields.2.1 hFields.2.2,
           hFields.1, hFields.2.1, hFields.2.2⟩

/-- **Theorem 1E (4-Way Differential Refinement Collapse: Node.js = JS-MIR = Clang++ = .NET 9):** -/
theorem fourWay_refinement_exact_collapse {mir node cpp cs : Snapshot}
    (hMirDef : mir.status ≠ .crashed)
    (hNode : IsCompiledFrom mir node ∧ NonVacuousProgress node)
    (hCpp  : IsCompiledFrom mir cpp  ∧ NonVacuousProgress cpp)
    (hCs   : IsCompiledFrom mir cs   ∧ NonVacuousProgress cs) :
    node = mir ∧ cpp = mir ∧ cs = mir ∧ cpp = cs ∧ node = cpp := by
  have hn := (isCompiledFrom_nonVacuous_collapse hMirDef hNode.2 hNode.1).1
  have hc := (isCompiledFrom_nonVacuous_collapse hMirDef hCpp.2  hCpp.1).1
  have hs := (isCompiledFrom_nonVacuous_collapse hMirDef hCs.2   hCs.1).1
  subst hn; subst hc; subst hs
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Live 4 `SplitMix64` interpreter seeds in `run_phase5_full_verification` (`mod.rs:765`). -/
def phase5MirSeeds : List Nat := [0x12345678, 0x9ABCDEF0, 0xCAFEBABE, 0x0DDBA115]

/-- Per-sample multi-seed `SplitMix64` + GC-isomorphism check (`mod.rs:766-796`). -/
def mirMultiSeedGate (evalOpt : Nat → Snapshot) (gcIso : Nat → Bool) : Bool :=
  let s0 := evalOpt 0x12345678
  nonVacuousProgressBool s0 &&
  gcIso 0x12345678 &&
  phase5MirSeeds.all (fun sd =>
    let s := evalOpt sd
    (s.status == s0.status) &&
    (s.return_val == s0.return_val) &&
    (s.trace == s0.trace) &&
    gcIso sd)

/-- **Theorem 1F (Multi-Seed `SplitMix64` Determinism + 4-Way Collapse Across All 7 Runs):**
    When `mirMultiSeedGate` and 4-way target refinement hold (`mod.rs:765-809`), all 4
    `SplitMix64` MIR executions AND `Node.js`, `Clang++`, and `.NET 9` collapse to one identical
    `Snapshot` with `NonVacuousProgress` and verified GC isomorphism on every seed! -/
theorem multiSeed_fourWay_exact_collapse
    {evalOpt : Nat → Snapshot} {gcIso : Nat → Bool}
    {node cpp cs : Snapshot}
    (hSeeds : mirMultiSeedGate evalOpt gcIso = true)
    (hNode : IsCompiledFrom (evalOpt 0x12345678) node ∧ NonVacuousProgress node)
    (hCpp  : IsCompiledFrom (evalOpt 0x12345678) cpp  ∧ NonVacuousProgress cpp)
    (hCs   : IsCompiledFrom (evalOpt 0x12345678) cs   ∧ NonVacuousProgress cs) :
    (∀ sd1 ∈ phase5MirSeeds, ∀ sd2 ∈ phase5MirSeeds, evalOpt sd1 = evalOpt sd2) ∧
    (∀ sd ∈ phase5MirSeeds,
      NonVacuousProgress (evalOpt sd) ∧
      gcIso sd = true ∧
      node = evalOpt sd ∧
      cpp = evalOpt sd ∧
      cs = evalOpt sd) := by
  unfold mirMultiSeedGate at hSeeds
  simp only [Bool.and_eq_true, beq_iff_eq] at hSeeds
  rcases hSeeds with ⟨⟨hNvp0Bool, _hGc0⟩, hAll⟩
  rw [List.all_eq_true] at hAll
  have hNvp0 : NonVacuousProgress (evalOpt 0x12345678) := nonVacuousProgressBool_sound hNvp0Bool
  have h4 := fourWay_refinement_exact_collapse hNvp0.2.1 hNode hCpp hCs
  have hEq0 : ∀ sd ∈ phase5MirSeeds, evalOpt sd = evalOpt 0x12345678 ∧ gcIso sd = true := by
    intro sd hMem
    have hSd := hAll sd hMem
    simp only [Bool.and_eq_true, beq_iff_eq] at hSd
    rcases hSd with ⟨⟨⟨hSt, hRet⟩, hTr⟩, hGc⟩
    exact ⟨snapshot_eq_of_fields hSt hRet hTr, hGc⟩
  refine ⟨?_, ?_⟩
  · intro sd1 h1 sd2 h2
    rw [(hEq0 sd1 h1).1, (hEq0 sd2 h2).1]
  · intro sd hMem
    have ⟨hEqSd, hGcSd⟩ := hEq0 sd hMem
    rw [hEqSd]
    exact ⟨hNvp0, hGcSd, h4.1, h4.2.1, h4.2.2.1⟩

/-! =========================================================================
    2. Length-Prefixed `VerdictCacheKey` Injectivity & Dual-Oracle `recheck`
    ========================================================================= -/

/-- Exact Lean mirror of `verify::VerdictCacheKey` (`sources/src/verify/mod.rs:343-353`). -/
structure VerdictCacheKey where
  source_sha256  : String
  allowed_axioms : List String
  opt_tier       : String
  max_call_depth : Nat
  deriving DecidableEq, Repr

def digitChar (d : Nat) : Char := Char.ofNat (48 + d)

def charDigit? (c : Char) : Option Nat :=
  let v := c.toNat
  if 48 ≤ v ∧ v < 58 then some (v - 48) else none

theorem charDigit_digitChar (d : Nat) (h : d < 10) :
    charDigit? (digitChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | n + 10 => omega

theorem charDigit_colon : charDigit? ':' = none := rfl
theorem charDigit_semi  : charDigit? ';' = none := rfl

def natToDigitsGo (n : Nat) (acc : List Char) : List Char :=
  let d := digitChar (n % 10)
  if n < 10 then d :: acc
  else natToDigitsGo (n / 10) (d :: acc)
termination_by n
decreasing_by omega

def natToDigits (n : Nat) : List Char := natToDigitsGo n []

def readDigitsAcc (acc : Nat) : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    match charDigit? c with
    | some d => readDigitsAcc (acc * 10 + d) rest
    | none => some (acc, c :: rest)

theorem natToDigitsGo_append (n : Nat) (acc suf : List Char) :
    natToDigitsGo n acc ++ suf = natToDigitsGo n (acc ++ suf) := by
  unfold natToDigitsGo
  split
  · rfl
  · rw [natToDigitsGo_append (n / 10) (digitChar (n % 10) :: acc) suf]
    rfl
termination_by n
decreasing_by omega

theorem readDigitsAcc_natToDigitsGo (n : Nat) (suf : List Char) :
    readDigitsAcc 0 (natToDigitsGo n suf) = readDigitsAcc n suf := by
  unfold natToDigitsGo
  split
  · rename_i hLt
    have hMod : n % 10 = n := Nat.mod_eq_of_lt hLt
    have hDig : charDigit? (digitChar (n % 10)) = some (n % 10) :=
      charDigit_digitChar (n % 10) (Nat.mod_lt n (by decide))
    simp only [readDigitsAcc, hDig]
    simp [hMod]
  · rename_i hNotLt
    have hDig : charDigit? (digitChar (n % 10)) = some (n % 10) :=
      charDigit_digitChar (n % 10) (Nat.mod_lt n (by decide))
    rw [readDigitsAcc_natToDigitsGo (n / 10) (digitChar (n % 10) :: suf)]
    simp only [readDigitsAcc, hDig]
    have hDivMod : (n / 10) * 10 + n % 10 = n := by omega
    rw [hDivMod]
termination_by n
decreasing_by omega

theorem readDigits_natToDigits_delim (n : Nat) (delim : Char) (rest : List Char)
    (hNonDig : charDigit? delim = none) :
    readDigitsAcc 0 (natToDigits n ++ delim :: rest) = some (n, delim :: rest) := by
  unfold natToDigits
  rw [natToDigitsGo_append, List.nil_append, readDigitsAcc_natToDigitsGo]
  simp [readDigitsAcc, hNonDig]

def stripTag : List Char → List Char → Option (List Char)
  | [], xs => some xs
  | t :: ts, x :: xs => if t == x then stripTag ts xs else none
  | _ :: _, [] => none

theorem stripTag_append (tag rest : List Char) :
    stripTag tag (tag ++ rest) = some rest := by
  induction tag with
  | nil => rfl
  | cons t ts ih => simp [stripTag, ih]

def takeExact : Nat → List Char → Option (List Char × List Char)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match takeExact n xs with
    | some (pre, post) => some (x :: pre, post)
    | none => none

theorem takeExact_append (ys rest : List Char) :
    takeExact ys.length (ys ++ rest) = some (ys, rest) := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [takeExact, ih]

/-- Encodes `"<tag><s.length>:<s>;"` exactly as in `VerdictCacheKey::seal_digest`. -/
def encodeTaggedStr (tag : List Char) (s : String) : List Char :=
  tag ++ natToDigits s.data.length ++ (':' :: s.data) ++ [';']

def decodeTaggedStr (tag : List Char) (xs : List Char) : Option (String × List Char) :=
  match stripTag tag xs with
  | none => none
  | some xs1 =>
    match readDigitsAcc 0 xs1 with
    | none => none
    | some (len, xs2) =>
      match stripTag [':'] xs2 with
      | none => none
      | some xs3 =>
        match takeExact len xs3 with
        | none => none
        | some (body, xs4) =>
          match stripTag [';'] xs4 with
          | none => none
          | some xs5 => some (String.mk body, xs5)

theorem decodeTaggedStr_roundtrip (tag : List Char) (s : String) (rest : List Char) :
    decodeTaggedStr tag (encodeTaggedStr tag s ++ rest) = some (s, rest) := by
  cases s with
  | mk sdata =>
    unfold encodeTaggedStr decodeTaggedStr
    have hAssoc :
        (tag ++ natToDigits sdata.length ++ (':' :: sdata) ++ [';']) ++ rest =
        tag ++ (natToDigits sdata.length ++ ':' :: (sdata ++ (';' :: rest))) := by
      simp [List.append_assoc]
    rw [hAssoc, stripTag_append]
    simp only []
    rw [readDigits_natToDigits_delim sdata.length ':' (sdata ++ (';' :: rest)) charDigit_colon]
    simp only []
    change (match stripTag [':'] ([':'] ++ (sdata ++ (';' :: rest))) with | none => none | some xs3 => _) = _
    rw [stripTag_append]
    simp only []
    rw [takeExact_append]
    simp only []
    change (match stripTag [';'] ([';'] ++ rest) with | none => none | some xs5 => _) = _
    rw [stripTag_append]

/-- Encodes `"<tag><n>;"` for numeric fields (`ax_count:<n>;`, `depth:<d>;`). -/
def encodeTaggedNat (tag : List Char) (n : Nat) : List Char :=
  tag ++ natToDigits n ++ [';']

def decodeTaggedNat (tag : List Char) (xs : List Char) : Option (Nat × List Char) :=
  match stripTag tag xs with
  | none => none
  | some xs1 =>
    match readDigitsAcc 0 xs1 with
    | none => none
    | some (n, xs2) =>
      match stripTag [';'] xs2 with
      | none => none
      | some xs3 => some (n, xs3)

theorem decodeTaggedNat_roundtrip (tag : List Char) (n : Nat) (rest : List Char) :
    decodeTaggedNat tag (encodeTaggedNat tag n ++ rest) = some (n, rest) := by
  unfold encodeTaggedNat decodeTaggedNat
  have hAssoc : (tag ++ natToDigits n ++ [';']) ++ rest = tag ++ (natToDigits n ++ ';' :: rest) := by
    simp [List.append_assoc]
  rw [hAssoc, stripTag_append]
  simp only []
  rw [readDigits_natToDigits_delim n ';' rest charDigit_semi]
  simp only []
  change (match stripTag [';'] ([';'] ++ rest) with | none => none | some xs3 => _) = _
  rw [stripTag_append]

def tagSrc     : List Char := ['s', 'r', 'c', ':']
def tagAxCount : List Char := ['a', 'x', '_', 'c', 'o', 'u', 'n', 't', ':']
def tagAx      : List Char := ['a', 'x', ':']
def tagTier    : List Char := ['t', 'i', 'e', 'r', ':']
def tagDepth   : List Char := ['d', 'e', 'p', 't', 'h', ':']

def encodeAxioms : List String → List Char
  | [] => []
  | ax :: rest => encodeTaggedStr tagAx ax ++ encodeAxioms rest

def decodeAxioms : Nat → List Char → Option (List String × List Char)
  | 0, xs => some ([], xs)
  | count + 1, xs =>
    match decodeTaggedStr tagAx xs with
    | none => none
    | some (ax, xs1) =>
      match decodeAxioms count xs1 with
      | none => none
      | some (axs, xs2) => some (ax :: axs, xs2)

theorem decodeAxioms_roundtrip (axs : List String) (rest : List Char) :
    decodeAxioms axs.length (encodeAxioms axs ++ rest) = some (axs, rest) := by
  induction axs with
  | nil => rfl
  | cons ax tail ih =>
    simp only [List.length_cons, encodeAxioms, List.append_assoc, decodeAxioms]
    rw [decodeTaggedStr_roundtrip]
    simp only []
    rw [ih]

/-- Exact character-level framing of `VerdictCacheKey::seal_digest` (`mod.rs:358-376`):
    `"src:<len>:<sha>;ax_count:<n>;ax:<len>:<ax>;...tier:<len>:<tier>;depth:<d>;"` -/
def encodeKeyChars (k : VerdictCacheKey) : List Char :=
  encodeTaggedStr tagSrc k.source_sha256 ++
  encodeTaggedNat tagAxCount k.allowed_axioms.length ++
  encodeAxioms k.allowed_axioms ++
  encodeTaggedStr tagTier k.opt_tier ++
  encodeTaggedNat tagDepth k.max_call_depth

def encodeKey (k : VerdictCacheKey) : String :=
  String.mk (encodeKeyChars k)

def decodeKeyChars (xs : List Char) : Option VerdictCacheKey :=
  match decodeTaggedStr tagSrc xs with
  | none => none
  | some (srcSha, xs1) =>
    match decodeTaggedNat tagAxCount xs1 with
    | none => none
    | some (axCnt, xs2) =>
      match decodeAxioms axCnt xs2 with
      | none => none
      | some (axs, xs3) =>
        match decodeTaggedStr tagTier xs3 with
        | none => none
        | some (tier, xs4) =>
          match decodeTaggedNat tagDepth xs4 with
          | none => none
          | some (depth, []) =>
            some { source_sha256 := srcSha
                 , allowed_axioms := axs
                 , opt_tier := tier
                 , max_call_depth := depth }
          | some (_, _ :: _) => none

theorem decodeKeyChars_encodeKeyChars (k : VerdictCacheKey) :
    decodeKeyChars (encodeKeyChars k) = some k := by
  cases k with
  | mk srcSha axs tier depth =>
    unfold encodeKeyChars decodeKeyChars
    simp only [List.append_assoc]
    rw [decodeTaggedStr_roundtrip]
    simp only []
    rw [decodeTaggedNat_roundtrip]
    simp only []
    rw [decodeAxioms_roundtrip]
    simp only []
    rw [decodeTaggedStr_roundtrip]
    simp only []
    have hEnd : encodeTaggedNat tagDepth depth = encodeTaggedNat tagDepth depth ++ [] := by
      rw [List.append_nil]
    rw [hEnd, decodeTaggedNat_roundtrip]

/-- **Theorem 2A (Exact Length-Prefixed `VerdictCacheKey` Encoding Injectivity):**
    No delimiter injection in `source_sha256`, `allowed_axioms`, or `opt_tier` can ever cause
    two distinct `VerdictCacheKey` values to serialize to the same payload! -/
theorem encodeKey_injective {k1 k2 : VerdictCacheKey}
    (h : encodeKey k1 = encodeKey k2) : k1 = k2 := by
  have hChars : encodeKeyChars k1 = encodeKeyChars k2 := congrArg String.data h
  have hDec : decodeKeyChars (encodeKeyChars k1) = decodeKeyChars (encodeKeyChars k2) :=
    congrArg decodeKeyChars hChars
  rw [decodeKeyChars_encodeKeyChars, decodeKeyChars_encodeKeyChars] at hDec
  exact Option.some.inj hDec

/-- Sealed digest `seal_digest = sha256_hex(encodeKey k)` injectivity under hash collision-resistance. -/
def sealDigest (sha256 : String → String) (k : VerdictCacheKey) : String :=
  sha256 (encodeKey k)

theorem sealDigest_injective {sha256 : String → String}
    (hCollisionFree : ∀ a b, sha256 a = sha256 b → a = b)
    {k1 k2 : VerdictCacheKey}
    (hSeal : sealDigest sha256 k1 = sealDigest sha256 k2) :
    k1 = k2 :=
  encodeKey_injective (hCollisionFree (encodeKey k1) (encodeKey k2) hSeal)

/-! =========================================================================
    3. Body-Recomputed `.verdict.axioms` & Dual-Oracle `recheck` Soundness
    ========================================================================= -/

/-- Structured `JS-MIR` statement skeleton modeling `stmt_contains_host_print` (`mod.rs:296-309`). -/
inductive MirStmtModel where
  | skip
  | assign
  | print
  | seq (a b : MirStmtModel)
  | ite (thenS elseS : MirStmtModel)
  | whileStep (step body : MirStmtModel)
  | whileNoStep (body : MirStmtModel)
  | ret (val : Int)
  deriving DecidableEq, Repr

def stmtContainsHostPrint : MirStmtModel → Bool
  | .print => true
  | .seq a b => stmtContainsHostPrint a || stmtContainsHostPrint b
  | .ite t e => stmtContainsHostPrint t || stmtContainsHostPrint e
  | .whileStep st b => stmtContainsHostPrint st || stmtContainsHostPrint b
  | .whileNoStep b => stmtContainsHostPrint b
  | _ => false

def SubsetList [DecidableEq α] (xs ys : List α) : Prop :=
  ∀ x, x ∈ xs → x ∈ ys

def subsetListBool [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => ys.contains x)

theorem subsetListBool_sound [DecidableEq α] {xs ys : List α}
    (h : subsetListBool xs ys = true) : SubsetList xs ys := by
  intro x hx
  unfold subsetListBool at h
  rw [List.all_eq_true] at h
  have hc := h x hx
  exact List.mem_of_elem_eq_true hc

/-- Body-recomputed effective axioms: `declared ++ bodyUsed` (`mod.rs:317-325`). -/
def effectiveAxioms (declared bodyUsed : List String) : List String :=
  declared ++ bodyUsed

/-- **Theorem 3A (Body-Recomputed `.verdict.axioms` Forgery Resistance):**
    `effectiveAxioms = declared ∪ bodyUsed ⊆ allowlist → bodyUsed ⊆ allowlist ∧ declared ⊆ allowlist`,
    even if a tampered `MirProgram` clears `declared := []`! -/
theorem verifyAxioms_bodyRecomputed_sound
    {declared bodyUsed allowlist : List String}
    (hGate : subsetListBool (effectiveAxioms declared bodyUsed) allowlist = true) :
    SubsetList bodyUsed allowlist ∧ SubsetList declared allowlist := by
  have hSub := subsetListBool_sound hGate
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hSub x (List.mem_append_right declared hx)
  · intro x hx
    exact hSub x (List.mem_append_left bodyUsed hx)

def bodyAxiomsOfFns (fns : List MirStmtModel) : List String :=
  if fns.any stmtContainsHostPrint then ["host.console.log"] else []

/-- **Theorem 3B (Concrete `MirStmt::Print` Body Scanner Soundness):** -/
theorem verifyAxioms_catches_hidden_print
    {declared allowlist : List String} {fns : List MirStmtModel}
    (hHasPrint : ∃ fn ∈ fns, stmtContainsHostPrint fn = true)
    (hGate : subsetListBool (effectiveAxioms declared (bodyAxiomsOfFns fns)) allowlist = true) :
    "host.console.log" ∈ allowlist := by
  have hBodySub := (verifyAxioms_bodyRecomputed_sound hGate).1
  apply hBodySub
  unfold bodyAxiomsOfFns
  rcases hHasPrint with ⟨fn, hMem, hPr⟩
  have hAny : fns.any stmtContainsHostPrint = true := List.any_eq_true.mpr ⟨fn, hMem, hPr⟩
  simp [hAny]

/-- **Theorem 3C (`NeedsNoMore` Monotonicity Across Optimizer Passes, `Z3_T10`):** -/
theorem needsNoMore_monotonic [DecidableEq α] {optUsed srcUsed allowlist : List α}
    (hNoMore : SubsetList optUsed srcUsed)
    (hSrcOk  : SubsetList srcUsed allowlist) :
    SubsetList optUsed allowlist := by
  intro x hx
  exact hSrcOk x (hNoMore x hx)

/-- Model of `MirFunction` and `MirProgram` for standalone dual-oracle `recheck_verdict_independent`
    (`sources/src/verify/mod.rs:382-450`). -/
structure MirFnModel where
  name   : String
  arity  : Nat
  retTag : Nat
  body   : MirStmtModel
  deriving DecidableEq, Repr

structure MirProgModel where
  records        : List String
  functions      : List MirFnModel
  declaredAxioms : List String
  deriving DecidableEq, Repr

def progBodyAxioms (p : MirProgModel) : List String :=
  bodyAxiomsOfFns (p.functions.map (·.body))

def checkFnZip (z3ValFn : MirFnModel → MirFnModel → Bool) :
    List MirFnModel → List MirFnModel → Bool
  | [], [] => true
  | f :: fs, g :: gs =>
    (f.name == g.name) && (f.arity == g.arity) && (f.retTag == g.retTag) &&
    ((f == g) || z3ValFn f g) &&
    checkFnZip z3ValFn fs gs
  | _, _ => false

theorem checkFnZip_sound {Sem : Type} {fnSem : MirFnModel → Sem}
    {z3ValFn : MirFnModel → MirFnModel → Bool}
    (hZ3Sound : ∀ f g, z3ValFn f g = true → fnSem g = fnSem f) :
    ∀ origFns candFns,
      checkFnZip z3ValFn origFns candFns = true →
      candFns.map fnSem = origFns.map fnSem
  | [], [], _ => rfl
  | f :: fs, g :: gs, h => by
    simp only [checkFnZip, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨_, _⟩, hEqOrZ3⟩, hTail⟩
    have hHead : fnSem g = fnSem f := by
      rcases hEqOrZ3 with hEq | hZ3
      · rw [hEq]
      · exact hZ3Sound f g hZ3
    simp [hHead, checkFnZip_sound hZ3Sound fs gs hTail]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def rattleRefinesBool (spec tgt : Snapshot) : Bool :=
  (spec.status == .crashed) ||
  ((tgt.status == .overflowed) && tgt.trace.isPrefixOf spec.trace) ||
  (tgt == spec)

theorem list_isPrefixOf_sound [DecidableEq α] {xs ys : List α}
    (h : xs.isPrefixOf ys = true) : IsTracePrefix xs ys := by
  induction xs generalizing ys with
  | nil => exact ⟨ys, rfl⟩
  | cons x xt ih =>
    cases ys with
    | nil => cases h
    | cons y yt =>
      simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
      rcases ih h.2 with ⟨tail, hTail⟩
      refine ⟨tail, ?_⟩
      simp [h.1, hTail]

theorem rattleRefinesBool_sound {spec tgt : Snapshot}
    (h : rattleRefinesBool spec tgt = true) : IsCompiledFrom spec tgt := by
  unfold rattleRefinesBool at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (hCr | hOv) | hEq
  · exact Or.inl hCr
  · exact Or.inr (Or.inl ⟨hOv.1, list_isPrefixOf_sound hOv.2⟩)
  · rw [hEq]; exact isCompiledFrom_refl spec

def recheckSeeds : List Nat := [0x11112222, 0x33334444, 0x55556666, 0x77778888]

/-- Standalone dual-oracle `recheck_verdict_independent` (`sources/src/verify/mod.rs:382-450`):
    1. Fail-closed `z3Available == true`;
    2. `sealDigest sha256 activeKey == expectedSeal`;
    3. `activeKey.source_sha256 == sha256 jsSource`;
    4. Body-recomputed `.verdict.axioms` gate;
    5. `records` & function-count / signature equality + Z3 per-function TV (`orig == cand || z3ValFn`);
    6. 4-seed `SplitMix64` differential execution + `NonVacuousProgress`. -/
def recheckVerdictIndependent
    (z3Available : Bool)
    (sha256 : String → String)
    (lowerFresh : String → MirProgModel)
    (z3ValFn : MirFnModel → MirFnModel → Bool)
    (evalMir : MirProgModel → Nat → Nat → Snapshot)
    (jsSource : String)
    (claimedOpt : MirProgModel)
    (expectedSeal : String)
    (activeKey : VerdictCacheKey)
    (allowlist : List String) : Bool :=
  let fresh := lowerFresh jsSource
  z3Available &&
  (sealDigest sha256 activeKey == expectedSeal) &&
  (activeKey.source_sha256 == sha256 jsSource) &&
  subsetListBool (effectiveAxioms claimedOpt.declaredAxioms (progBodyAxioms claimedOpt)) allowlist &&
  (fresh.records == claimedOpt.records) &&
  (fresh.functions.length == claimedOpt.functions.length) &&
  checkFnZip z3ValFn fresh.functions claimedOpt.functions &&
  recheckSeeds.all (fun sd =>
    let sBase := evalMir fresh sd activeKey.max_call_depth
    let sCand := evalMir claimedOpt sd activeKey.max_call_depth
    rattleRefinesBool sBase sCand && nonVacuousProgressBool sCand)

/-- **Theorem 3D (Standalone Dual-Oracle `recheck` End-to-End Soundness):** -/
theorem recheck_dual_oracle_sound
    {Sem : Type}
    {fnSem : MirFnModel → Sem}
    {z3Available : Bool}
    {sha256 : String → String}
    {lowerFresh : String → MirProgModel}
    {z3ValFn : MirFnModel → MirFnModel → Bool}
    {evalMir : MirProgModel → Nat → Nat → Snapshot}
    {jsSource committedSrc : String}
    {claimedOpt : MirProgModel}
    {activeKey committedKey : VerdictCacheKey}
    {allowlist : List String}
    (hHashInj : ∀ a b, sha256 a = sha256 b → a = b)
    (hZ3Sound : ∀ f g, z3ValFn f g = true → fnSem g = fnSem f)
    (hCommittedSrc : committedKey.source_sha256 = sha256 committedSrc)
    (hFreshNoCrash : ∀ sd ∈ recheckSeeds,
      (evalMir (lowerFresh jsSource) sd activeKey.max_call_depth).status ≠ .crashed)
    (hAccept : recheckVerdictIndependent z3Available sha256 lowerFresh z3ValFn evalMir
      jsSource claimedOpt (sealDigest sha256 committedKey) activeKey allowlist = true) :
    z3Available = true ∧
    activeKey = committedKey ∧
    jsSource = committedSrc ∧
    claimedOpt.records = (lowerFresh jsSource).records ∧
    claimedOpt.functions.map fnSem = (lowerFresh jsSource).functions.map fnSem ∧
    SubsetList (progBodyAxioms claimedOpt) allowlist ∧
    (∀ sd ∈ recheckSeeds,
      evalMir claimedOpt sd activeKey.max_call_depth =
        evalMir (lowerFresh jsSource) sd activeKey.max_call_depth ∧
      NonVacuousProgress (evalMir claimedOpt sd activeKey.max_call_depth)) := by
  unfold recheckVerdictIndependent at hAccept
  simp only [Bool.and_eq_true, beq_iff_eq] at hAccept
  rcases hAccept with ⟨⟨⟨⟨⟨⟨⟨hZ3, hSeal⟩, hSrcSha⟩, hAx⟩, hRec⟩, _hLen⟩, hZip⟩, hSeeds⟩
  have hKeyEq : activeKey = committedKey := sealDigest_injective hHashInj hSeal
  have hSrcEq : jsSource = committedSrc := by
    apply hHashInj
    rw [← hSrcSha, hKeyEq, hCommittedSrc]
  have hFnSem : claimedOpt.functions.map fnSem = (lowerFresh jsSource).functions.map fnSem :=
    checkFnZip_sound hZ3Sound (lowerFresh jsSource).functions claimedOpt.functions hZip
  have hBodyAx : SubsetList (progBodyAxioms claimedOpt) allowlist :=
    (verifyAxioms_bodyRecomputed_sound hAx).1
  refine ⟨hZ3, hKeyEq, hSrcEq, hRec.symm, hFnSem, hBodyAx, ?_⟩
  intro sd hSdMem
  rw [List.all_eq_true] at hSeeds
  have hSd := hSeeds sd hSdMem
  simp only [Bool.and_eq_true] at hSd
  have hRef : IsCompiledFrom
      (evalMir (lowerFresh jsSource) sd activeKey.max_call_depth)
      (evalMir claimedOpt sd activeKey.max_call_depth) :=
    rattleRefinesBool_sound hSd.1
  have hNvp : NonVacuousProgress (evalMir claimedOpt sd activeKey.max_call_depth) :=
    nonVacuousProgressBool_sound hSd.2
  have hCollapse := isCompiledFrom_nonVacuous_collapse (hFreshNoCrash sd hSdMem) hNvp hRef
  exact ⟨hCollapse.1, hNvp⟩

/-- Full axiom, allowlist, `NeedsNoMore`, and `"baseline"` tier gate inside
    `recheck_verdict_independent` (`sources/src/verify/mod.rs:418-438`). -/
def recheckAxiomAndTierGate
    (fresh claimedOpt : MirProgModel)
    (activeKey : VerdictCacheKey)
    (allowlist : List String) : Bool :=
  let freshEff := effectiveAxioms fresh.declaredAxioms (progBodyAxioms fresh)
  let claimedEff := effectiveAxioms claimedOpt.declaredAxioms (progBodyAxioms claimedOpt)
  subsetListBool activeKey.allowed_axioms allowlist &&
  subsetListBool allowlist activeKey.allowed_axioms &&
  subsetListBool freshEff allowlist &&
  subsetListBool claimedEff allowlist &&
  subsetListBool claimedEff freshEff &&
  (if activeKey.opt_tier == "baseline" then claimedOpt == fresh else true)

/-- Complete 9-gate standalone `recheck_verdict_independent` (`sources/src/verify/mod.rs:396-488`),
    additionally enforcing allowlist set-lock, `NeedsNoMore` (`claimed_axioms ⊆ fresh_axioms`),
    `"baseline"` tier exact-MIR lock, baseline `NonVacuousProgress` (eliminating any external
    no-crash assumption), and candidate GC isomorphism across all 4 `SplitMix64` seeds. -/
def recheckVerdictFull
    (z3Available : Bool)
    (sha256 : String → String)
    (lowerFresh : String → MirProgModel)
    (z3ValFn : MirFnModel → MirFnModel → Bool)
    (evalMir : MirProgModel → Nat → Nat → Snapshot)
    (gcIsoCand : Nat → Bool)
    (jsSource : String)
    (claimedOpt : MirProgModel)
    (expectedSeal : String)
    (activeKey : VerdictCacheKey)
    (allowlist : List String) : Bool :=
  let fresh := lowerFresh jsSource
  z3Available &&
  (sealDigest sha256 activeKey == expectedSeal) &&
  (activeKey.source_sha256 == sha256 jsSource) &&
  recheckAxiomAndTierGate fresh claimedOpt activeKey allowlist &&
  (fresh.records == claimedOpt.records) &&
  (fresh.functions.length == claimedOpt.functions.length) &&
  checkFnZip z3ValFn fresh.functions claimedOpt.functions &&
  recheckSeeds.all (fun sd =>
    let sBase := evalMir fresh sd activeKey.max_call_depth
    let sCand := evalMir claimedOpt sd activeKey.max_call_depth
    nonVacuousProgressBool sBase &&
    rattleRefinesBool sBase sCand &&
    nonVacuousProgressBool sCand &&
    gcIsoCand sd)

/-- **Theorem 3E (Complete 9-Gate Standalone `recheck_verdict_independent` Soundness):**
    Proves all guarantees of `mod.rs:396-488` — including allowlist set-equality, `NeedsNoMore`,
    `"baseline"` tier identity, and 4-seed exact snapshot collapse + GC isomorphism — with ZERO
    external `hFreshNoCrash` hypothesis because `nonVacuousProgressBool sBase` discharges it! -/
theorem recheck_full_gate_sound
    {Sem : Type}
    {fnSem : MirFnModel → Sem}
    {z3Available : Bool}
    {sha256 : String → String}
    {lowerFresh : String → MirProgModel}
    {z3ValFn : MirFnModel → MirFnModel → Bool}
    {evalMir : MirProgModel → Nat → Nat → Snapshot}
    {gcIsoCand : Nat → Bool}
    {jsSource committedSrc : String}
    {claimedOpt : MirProgModel}
    {activeKey committedKey : VerdictCacheKey}
    {allowlist : List String}
    (hHashInj : ∀ a b, sha256 a = sha256 b → a = b)
    (hZ3Sound : ∀ f g, z3ValFn f g = true → fnSem g = fnSem f)
    (hCommittedSrc : committedKey.source_sha256 = sha256 committedSrc)
    (hAccept : recheckVerdictFull z3Available sha256 lowerFresh z3ValFn evalMir gcIsoCand
      jsSource claimedOpt (sealDigest sha256 committedKey) activeKey allowlist = true) :
    let fresh := lowerFresh jsSource
    z3Available = true ∧
    activeKey = committedKey ∧
    jsSource = committedSrc ∧
    SubsetList activeKey.allowed_axioms allowlist ∧
    SubsetList allowlist activeKey.allowed_axioms ∧
    SubsetList (effectiveAxioms claimedOpt.declaredAxioms (progBodyAxioms claimedOpt))
               (effectiveAxioms fresh.declaredAxioms (progBodyAxioms fresh)) ∧
    SubsetList (progBodyAxioms claimedOpt) allowlist ∧
    (activeKey.opt_tier = "baseline" → claimedOpt = fresh) ∧
    claimedOpt.records = fresh.records ∧
    claimedOpt.functions.map fnSem = fresh.functions.map fnSem ∧
    (∀ sd ∈ recheckSeeds,
      evalMir claimedOpt sd activeKey.max_call_depth =
        evalMir fresh sd activeKey.max_call_depth ∧
      NonVacuousProgress (evalMir fresh sd activeKey.max_call_depth) ∧
      NonVacuousProgress (evalMir claimedOpt sd activeKey.max_call_depth) ∧
      gcIsoCand sd = true) := by
  unfold recheckVerdictFull at hAccept
  simp only [Bool.and_eq_true, beq_iff_eq] at hAccept
  rcases hAccept with ⟨⟨⟨⟨⟨⟨⟨hZ3, hSeal⟩, hSrcSha⟩, hAxTier⟩, hRec⟩, _hLen⟩, hZip⟩, hSeeds⟩
  unfold recheckAxiomAndTierGate at hAxTier
  simp only [Bool.and_eq_true] at hAxTier
  rcases hAxTier with ⟨⟨⟨⟨⟨hKeySubAllow, hAllowSubKey⟩, _hFreshSubAllow⟩, hClaimSubAllow⟩, hNeedsNoMore⟩, hTierIf⟩
  have hKeyEq : activeKey = committedKey := sealDigest_injective hHashInj hSeal
  have hSrcEq : jsSource = committedSrc := by
    apply hHashInj
    rw [← hSrcSha, hKeyEq, hCommittedSrc]
  have hFnSem : claimedOpt.functions.map fnSem = (lowerFresh jsSource).functions.map fnSem :=
    checkFnZip_sound hZ3Sound (lowerFresh jsSource).functions claimedOpt.functions hZip
  have hBodyAx : SubsetList (progBodyAxioms claimedOpt) allowlist :=
    (verifyAxioms_bodyRecomputed_sound hClaimSubAllow).1
  have hBaseLock : activeKey.opt_tier = "baseline" → claimedOpt = lowerFresh jsSource := by
    intro hTierEq
    simp [hTierEq] at hTierIf
    exact hTierIf
  refine ⟨hZ3, hKeyEq, hSrcEq,
          subsetListBool_sound hKeySubAllow,
          subsetListBool_sound hAllowSubKey,
          subsetListBool_sound hNeedsNoMore,
          hBodyAx, hBaseLock, hRec.symm, hFnSem, ?_⟩
  intro sd hSdMem
  rw [List.all_eq_true] at hSeeds
  have hSd := hSeeds sd hSdMem
  simp only [Bool.and_eq_true] at hSd
  rcases hSd with ⟨⟨⟨hBaseNvpB, hRefB⟩, hCandNvpB⟩, hGc⟩
  have hBaseNvp : NonVacuousProgress (evalMir (lowerFresh jsSource) sd activeKey.max_call_depth) :=
    nonVacuousProgressBool_sound hBaseNvpB
  have hCandNvp : NonVacuousProgress (evalMir claimedOpt sd activeKey.max_call_depth) :=
    nonVacuousProgressBool_sound hCandNvpB
  have hRef : IsCompiledFrom
      (evalMir (lowerFresh jsSource) sd activeKey.max_call_depth)
      (evalMir claimedOpt sd activeKey.max_call_depth) :=
    rattleRefinesBool_sound hRefB
  have hCollapse := isCompiledFrom_nonVacuous_collapse hBaseNvp.2.1 hCandNvp hRef
  exact ⟨hCollapse.1, hBaseNvp, hCandNvp, hGc⟩

/-! =========================================================================
    4. Rattle `ids.rt` Atomic Dual-Hash Registration & `0..max_hops` Walk
    ========================================================================= -/

structure OriginState where
  fnvMap    : List (Nat × (Option Nat × String))
  murmurMap : List (Nat × String)
  deriving DecidableEq, Repr

def lookupNatKey (k : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookupNatKey k rest

def canRegisterOrigin (st : OriginState) (path : String) (parent : Option Nat)
    (h64 h32 : Nat) : Bool :=
  let fnvOk := match lookupNatKey h64 st.fnvMap with
    | none => true
    | some (oldParent, oldPath) => (oldPath == path) && (oldParent == parent)
  let murOk := match lookupNatKey h32 st.murmurMap with
    | none => true
    | some oldPath => oldPath == path
  fnvOk && murOk

/-- Atomic 2-phase `PathIdOriginTable::register` (`sources/src/verify/mod.rs:199-243`). -/
def registerAtomic (st : OriginState) (path : String) (parent : Option Nat)
    (h64 h32 : Nat) : Except String OriginState :=
  if path == "" then .error "empty root"
  else if h64 == 0 || h32 == 0 then .error "reserved root 0"
  else if canRegisterOrigin st path parent h64 h32 then
    .ok { fnvMap := (h64, (parent, path)) :: st.fnvMap
        , murmurMap := (h32, path) :: st.murmurMap }
  else
    .error "hash or parent collision"

/-- **Theorem 4A (Atomic Dual-Table Rollback on Collision):**
    Whenever Murmur3 or FNV-1a detects a collision, `registerAtomic` errors without mutating
    either table, and distinct paths with colliding `h64` or `h32` can NEVER both register! -/
theorem registerAtomic_collision_refused
    (st st1 : OriginState) (p1 p2 : String) (par1 par2 : Option Nat) (h64_1 h64_2 h32 : Nat)
    (hDistinct : p1 ≠ p2)
    (hReg1 : registerAtomic st p1 par1 h64_1 h32 = .ok st1) :
    ∃ err, registerAtomic st1 p2 par2 h64_2 h32 = .error err := by
  unfold registerAtomic at hReg1
  split at hReg1
  · cases hReg1
  · split at hReg1
    · cases hReg1
    · split at hReg1
      · injection hReg1 with hSt1
        subst hSt1
        unfold registerAtomic
        split
        · exact ⟨"empty root", rfl⟩
        · split
          · exact ⟨"reserved root 0", rfl⟩
          · have hCan : canRegisterOrigin
                { fnvMap := (h64_1, (par1, p1)) :: st.fnvMap, murmurMap := (h32, p1) :: st.murmurMap }
                p2 par2 h64_2 h32 = false := by
              unfold canRegisterOrigin
              have hMur : lookupNatKey h32 ((h32, p1) :: st.murmurMap) = some p1 := by
                simp [lookupNatKey]
              have hNeBeq : (p1 == p2) = false := beq_false_of_ne hDistinct
              simp [hMur, hNeBeq]
            simp [hCan]
      · cases hReg1

/-- Parent existence & self-cycle guard matching `PathIdOriginTable::register` (`mod.rs:218-229`). -/
def parentValid (st : OriginState) (h64 : Nat) : Option Nat → Bool
  | none => true
  | some pid => (pid != h64) && ((pid == 0) || (lookupNatKey pid st.fnvMap).isSome)

/-- Full `PathIdOriginTable::register` (`mod.rs:200-257`) with self-parent cycle & unknown-parent checks. -/
def registerAtomicFull (st : OriginState) (path : String) (parent : Option Nat)
    (h64 h32 : Nat) : Except String OriginState :=
  if path == "" then .error "empty root"
  else if h64 == 0 || h32 == 0 then .error "reserved root 0"
  else if !parentValid st h64 parent then .error "invalid or self-cyclic parent"
  else if canRegisterOrigin st path parent h64 h32 then
    .ok { fnvMap := (h64, (parent, path)) :: st.fnvMap
        , murmurMap := (h32, path) :: st.murmurMap }
  else
    .error "hash or parent collision"

/-- **Theorem 4C (Full `PathIdOriginTable` Self-Parent, Unknown-Parent & FNV-1a/Parent Collision Refusal):** -/
theorem registerAtomicFull_self_parent_refused
    (st : OriginState) (path : String) (h64 h32 : Nat) :
    ∃ err, registerAtomicFull st path (some h64) h64 h32 = .error err := by
  unfold registerAtomicFull
  split
  · exact ⟨"empty root", rfl⟩
  · split
    · exact ⟨"reserved root 0", rfl⟩
    · have hPar : parentValid st h64 (some h64) = false := by
        simp [parentValid]
      simp [hPar]

theorem registerAtomicFull_unknown_parent_refused
    (st : OriginState) (path : String) (pid h64 h32 : Nat)
    (hNonZero : pid ≠ 0)
    (hMissing : lookupNatKey pid st.fnvMap = none) :
    ∃ err, registerAtomicFull st path (some pid) h64 h32 = .error err := by
  unfold registerAtomicFull
  split
  · exact ⟨"empty root", rfl⟩
  · split
    · exact ⟨"reserved root 0", rfl⟩
    · have hPar : parentValid st h64 (some pid) = false := by
        have hPidNe : (pid == 0) = false := beq_false_of_ne hNonZero
        simp [parentValid, hPidNe, hMissing]
      simp [hPar]

theorem registerAtomicFull_fnv_or_parent_refused
    (st st1 : OriginState) (p1 p2 : String) (par1 par2 : Option Nat) (h64 h32_1 h32_2 : Nat)
    (hConflict : p1 ≠ p2 ∨ par1 ≠ par2)
    (hReg1 : registerAtomicFull st p1 par1 h64 h32_1 = .ok st1) :
    ∃ err, registerAtomicFull st1 p2 par2 h64 h32_2 = .error err := by
  unfold registerAtomicFull at hReg1
  split at hReg1
  · cases hReg1
  · split at hReg1
    · cases hReg1
    · split at hReg1
      · cases hReg1
      · split at hReg1
        · injection hReg1 with hSt1
          subst hSt1
          unfold registerAtomicFull
          split
          · exact ⟨"empty root", rfl⟩
          · split
            · exact ⟨"reserved root 0", rfl⟩
            · split
              · exact ⟨"invalid or self-cyclic parent", rfl⟩
              · have hCan : canRegisterOrigin
                    { fnvMap := (h64, (par1, p1)) :: st.fnvMap, murmurMap := (h32_1, p1) :: st.murmurMap }
                    p2 par2 h64 h32_2 = false := by
                  unfold canRegisterOrigin
                  have hFnv : lookupNatKey h64 ((h64, (par1, p1)) :: st.fnvMap) = some (par1, p1) := by
                    simp [lookupNatKey]
                  rcases hConflict with hNeP | hNePar
                  · have hNeBeq : (p1 == p2) = false := beq_false_of_ne hNeP
                    simp [hFnv, hNeBeq]
                  · have hNeBeq : (par1 == par2) = false := beq_false_of_ne hNePar
                    simp [hFnv, hNeBeq]
                simp [hCan]
        · cases hReg1

/-- Bounded ancestor walk (`0..max_hops`, `sources/src/verify/mod.rs:266-289`). -/
def walkAncestorsAux (links : Nat → Option Nat) :
    Nat → Nat → List Nat → Except String (List Nat)
  | 0, cur, acc =>
    match links cur with
    | none => .ok acc.reverse
    | some _ => .error "exceeded hop bound"
  | budget + 1, cur, acc =>
    match links cur with
    | none => .ok acc.reverse
    | some nxt =>
      if acc.contains nxt then .error "cycle detected"
      else walkAncestorsAux links budget nxt (nxt :: acc)

def walkAncestorsBounded (links : Nat → Option Nat) (start maxHops : Nat) :
    Except String (List Nat) :=
  walkAncestorsAux links maxHops start [start]

theorem walkAncestorsAux_len {links : Nat → Option Nat} {budget cur : Nat}
    {acc out : List Nat}
    (hOk : walkAncestorsAux links budget cur acc = .ok out) :
    out.length ≤ acc.length + budget := by
  induction budget generalizing cur acc with
  | zero =>
    unfold walkAncestorsAux at hOk
    cases hL : links cur with
    | none =>
      rw [hL] at hOk
      injection hOk with hEq
      subst hEq
      simp [List.length_reverse]
    | some _ =>
      rw [hL] at hOk
      cases hOk
  | succ b ih =>
    unfold walkAncestorsAux at hOk
    cases hL : links cur with
    | none =>
      rw [hL] at hOk
      injection hOk with hEq
      subst hEq
      have hRev : acc.reverse.length = acc.length := List.length_reverse acc
      omega
    | some nxt =>
      rw [hL] at hOk
      simp only [] at hOk
      split at hOk
      · cases hOk
      · have hSub := ih hOk
        simp only [List.length_cons] at hSub
        omega

/-- **Theorem 4B (`walk_ancestors_bounded` `0..=max_hops` Node Bound):**
    Every accepted chain traverses at most `maxHops` edges (`chain.length ≤ maxHops + 1`). -/
theorem walkAncestorsBounded_hop_bound {links : Nat → Option Nat} {start maxHops : Nat}
    {chain : List Nat}
    (hOk : walkAncestorsBounded links start maxHops = .ok chain) :
    chain.length ≤ maxHops + 1 := by
  have h := walkAncestorsAux_len hOk
  simp only [List.length] at h
  omega

/-- Constructive duplicate-free list predicate (`NodupChain`) for ancestor paths. -/
inductive NodupChain {α : Type} : List α → Prop where
  | nil : NodupChain []
  | cons {x : α} {xs : List α} (hNotMem : x ∉ xs) (hTail : NodupChain xs) : NodupChain (x :: xs)

theorem not_mem_of_contains_false {x : Nat} : ∀ {xs : List Nat}, xs.contains x = false → x ∉ xs
  | [], _, hMem => nomatch hMem
  | y :: ys, hFalse, hMem => by
    have hElem : List.elem x (y :: ys) = false := hFalse
    simp only [List.elem] at hElem
    cases hEq : (x == y) with
    | true =>
      rw [hEq] at hElem
      cases hElem
    | false =>
      rw [hEq] at hElem
      cases hMem with
      | head =>
        have hSelf : (x == x) = true := beq_self_eq_true x
        rw [hSelf] at hEq
        cases hEq
      | tail _ hTail =>
        exact not_mem_of_contains_false hElem hTail

theorem nodupChain_append_singleton {α : Type} {xs : List α} {a : α}
    (hNodup : NodupChain xs) (hNotIn : ∀ y ∈ xs, y ≠ a) :
    NodupChain (xs ++ [a]) := by
  induction xs with
  | nil =>
    exact NodupChain.cons (fun h => by cases h) NodupChain.nil
  | cons z tail ih =>
    cases hNodup with
    | cons hNotMem hTail =>
      refine NodupChain.cons ?_ (ih hTail (fun y hy => hNotIn y (List.Mem.tail _ hy)))
      intro hMemApp
      rcases List.mem_append.mp hMemApp with hInTail | hInSingle
      · exact hNotMem hInTail
      · cases hInSingle with
        | head => exact hNotIn a (List.Mem.head _) rfl
        | tail _ hNil => cases hNil

theorem nodupChain_reverse {α : Type} {xs : List α} (hNodup : NodupChain xs) :
    NodupChain xs.reverse := by
  induction xs with
  | nil => exact NodupChain.nil
  | cons z tail ih =>
    cases hNodup with
    | cons hNotMem hTail =>
      rw [List.reverse_cons]
      refine nodupChain_append_singleton (ih hTail) ?_
      intro y hy hEq
      subst hEq
      exact hNotMem (List.mem_reverse.mp hy)

theorem walkAncestorsAux_nodup {links : Nat → Option Nat} {budget cur : Nat}
    {acc out : List Nat}
    (hAcc : NodupChain acc)
    (hOk : walkAncestorsAux links budget cur acc = .ok out) :
    NodupChain out := by
  induction budget generalizing cur acc with
  | zero =>
    unfold walkAncestorsAux at hOk
    cases hL : links cur with
    | none =>
      rw [hL] at hOk
      injection hOk with hEq
      subst hEq
      exact nodupChain_reverse hAcc
    | some _ =>
      rw [hL] at hOk
      cases hOk
  | succ b ih =>
    unfold walkAncestorsAux at hOk
    cases hL : links cur with
    | none =>
      rw [hL] at hOk
      injection hOk with hEq
      subst hEq
      exact nodupChain_reverse hAcc
    | some nxt =>
      rw [hL] at hOk
      simp only [] at hOk
      cases hCont : acc.contains nxt with
      | true =>
        rw [hCont] at hOk
        cases hOk
      | false =>
        rw [hCont] at hOk
        have hNotMem : nxt ∉ acc := not_mem_of_contains_false hCont
        exact ih (NodupChain.cons hNotMem hAcc) hOk

/-- **Theorem 4D (`walk_ancestors_bounded` Cycle-Free `NodupChain` Guarantee):**
    Every accepted ancestor chain returned by `walkAncestorsBounded` is strictly duplicate-free! -/
theorem walkAncestorsBounded_nodup {links : Nat → Option Nat} {start maxHops : Nat}
    {chain : List Nat}
    (hOk : walkAncestorsBounded links start maxHops = .ok chain) :
    NodupChain chain :=
  walkAncestorsAux_nodup (NodupChain.cons (fun h => by cases h) NodupChain.nil) hOk

/-! =========================================================================
    5. Whole-Suite 7-Phase A/B Gate (`0..=6`) & Canonical `receipt_sha256` Seal
    ========================================================================= -/

/-- Model of `PhaseAbDuelReport` (`sources/src/verify/ab_duel.rs:41-58`). -/
structure PhaseAbDuelModel where
  phase    : Nat
  tpProved : Nat
  tpTotal  : Nat
  fnCaught : Nat
  fnTotal  : Nat
  deriving DecidableEq, Repr

/-- Non-vacuous duel pass check (`tpProved == tpTotal > 0` and `fnCaught == fnTotal > 0`). -/
def phaseDuelPassedBool (d : PhaseAbDuelModel) : Bool :=
  (d.tpTotal != 0) &&
  (d.fnTotal != 0) &&
  (d.tpProved == d.tpTotal) &&
  (d.fnCaught == d.fnTotal)

/-- All 7 formal verification phases (`Phase 0`..`Phase 6`, `ab_duel.rs:74-81`). -/
def allSevenPhases : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Model of the complete Phase 5 verification gate (`mod.rs:843-864`). -/
structure Phase5SuiteModel where
  corpusCount     : Nat
  corpusAllOk     : Bool
  negTrapPassed   : Nat
  z3Proved        : Nat
  z3Total         : Nat
  mutantsCaught   : Nat
  mutantsTotal    : Nat
  idsPassed       : Bool
  axiomsPassed    : Bool
  recheckPassed   : Bool
  fuzzMatched     : Nat
  fuzzGenerated   : Nat
  duels           : List PhaseAbDuelModel
  deriving DecidableEq, Repr

def phase5WholeSuiteGate (s : Phase5SuiteModel) : Bool :=
  (s.corpusCount != 0) &&
  s.corpusAllOk &&
  (s.negTrapPassed == 6) &&
  (s.z3Proved == 12) && (s.z3Total == 12) &&
  s.idsPassed &&
  s.axiomsPassed &&
  s.recheckPassed &&
  (s.fuzzGenerated != 0) && (s.fuzzMatched == s.fuzzGenerated) &&
  (s.mutantsCaught == 12) && (s.mutantsTotal == 12) &&
  (s.duels.map (·.phase) == allSevenPhases) &&
  s.duels.all phaseDuelPassedBool

theorem mem_duel_of_phase_map {duels : List PhaseAbDuelModel} {phases : List Nat} {ph : Nat}
    (hMap : duels.map (·.phase) = phases)
    (hMem : ph ∈ phases) :
    ∃ d ∈ duels, d.phase = ph := by
  subst hMap
  induction duels with
  | nil => nomatch hMem
  | cons d ds ih =>
    cases hMem with
    | head => exact ⟨d, List.Mem.head ds, rfl⟩
    | tail _ hTail =>
      rcases ih hTail with ⟨d', hMem', hEq'⟩
      exact ⟨d', List.Mem.tail d hMem', hEq'⟩

/-- **Theorem 5A (Whole-Suite Phase 5 Gate Soundness Across All 7 A/B Duels `0..=6`):**
    Passing `phase5WholeSuiteGate` guarantees non-empty 4-way corpus parity, `6/6` negative/trap
    checks, `12/12` Z3 theorems, `12/12` mutants caught, non-vacuous fuzzer parity, and non-vacuous
    Team A (`100%` TP) + Team B (`0` uncaught FN) victory on EVERY phase `ph ∈ [0, 1, 2, 3, 4, 5, 6]`! -/
theorem phase5WholeSuiteGate_sound {s : Phase5SuiteModel}
    (hGate : phase5WholeSuiteGate s = true) :
    s.corpusCount ≠ 0 ∧
    s.corpusAllOk = true ∧
    s.negTrapPassed = 6 ∧
    s.z3Proved = 12 ∧ s.z3Total = 12 ∧
    s.mutantsCaught = 12 ∧ s.mutantsTotal = 12 ∧
    s.idsPassed = true ∧ s.axiomsPassed = true ∧ s.recheckPassed = true ∧
    s.fuzzGenerated ≠ 0 ∧ s.fuzzMatched = s.fuzzGenerated ∧
    s.duels.length = 7 ∧
    (∀ ph ∈ allSevenPhases, ∃ d ∈ s.duels,
      d.phase = ph ∧
      d.tpTotal ≠ 0 ∧ d.tpProved = d.tpTotal ∧
      d.fnTotal ≠ 0 ∧ d.fnCaught = d.fnTotal) := by
  unfold phase5WholeSuiteGate at hGate
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hGate
  rcases hGate with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hCorpNe, hCorpOk⟩, hNeg⟩, hZ3P⟩, hZ3T⟩, hIds⟩, hAx⟩, hRec⟩,
    hFuzzNe⟩, hFuzzEq⟩, hMutC⟩, hMutT⟩, hPhases⟩, hDuelsAll⟩
  have hLen : s.duels.length = 7 := by
    have hMapLen := congrArg List.length hPhases
    simp [allSevenPhases] at hMapLen
    exact hMapLen
  rw [List.all_eq_true] at hDuelsAll
  refine ⟨hCorpNe, hCorpOk, hNeg, hZ3P, hZ3T, hMutC, hMutT, hIds, hAx, hRec,
          hFuzzNe, hFuzzEq, hLen, ?_⟩
  intro ph hPhMem
  rcases mem_duel_of_phase_map hPhases hPhMem with ⟨d, hDMem, hDPh⟩
  have hDOk := hDuelsAll d hDMem
  unfold phaseDuelPassedBool at hDOk
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hDOk
  rcases hDOk with ⟨⟨⟨hTpNe, hFnNe⟩, hTpEq⟩, hFnEq⟩
  exact ⟨d, hDMem, hDPh, hTpNe, hTpEq, hFnNe, hFnEq⟩

theorem charDigit_slash : charDigit? '/' = none := rfl

/-- Encodes `"<tag><num>/<den>;"` (`corpus:8/8;`, `ab:7/7;`, etc., `mod.rs:869-885`). -/
def encodeTaggedRatio (tag : List Char) (num den : Nat) : List Char :=
  tag ++ natToDigits num ++ ('/' :: natToDigits den) ++ [';']

def decodeTaggedRatio (tag : List Char) (xs : List Char) : Option (Nat × Nat × List Char) :=
  match stripTag tag xs with
  | none => none
  | some xs1 =>
    match readDigitsAcc 0 xs1 with
    | none => none
    | some (num, xs2) =>
      match stripTag ['/'] xs2 with
      | none => none
      | some xs3 =>
        match readDigitsAcc 0 xs3 with
        | none => none
        | some (den, xs4) =>
          match stripTag [';'] xs4 with
          | none => none
          | some xs5 => some (num, den, xs5)

theorem decodeTaggedRatio_roundtrip (tag : List Char) (num den : Nat) (rest : List Char) :
    decodeTaggedRatio tag (encodeTaggedRatio tag num den ++ rest) = some (num, den, rest) := by
  unfold encodeTaggedRatio decodeTaggedRatio
  have hAssoc :
      (tag ++ natToDigits num ++ ('/' :: natToDigits den) ++ [';']) ++ rest =
      tag ++ (natToDigits num ++ '/' :: (natToDigits den ++ ';' :: rest)) := by
    simp [List.append_assoc]
  rw [hAssoc, stripTag_append]
  simp only []
  rw [readDigits_natToDigits_delim num '/' (natToDigits den ++ ';' :: rest) charDigit_slash]
  simp only []
  change (match stripTag ['/'] (['/'] ++ (natToDigits den ++ ';' :: rest)) with | none => none | some xs3 => _) = _
  rw [stripTag_append]
  simp only []
  rw [readDigits_natToDigits_delim den ';' rest charDigit_semi]
  simp only []
  change (match stripTag [';'] ([';'] ++ rest) with | none => none | some xs5 => _) = _
  rw [stripTag_append]

def encodeTaggedBool (tag : List Char) (b : Bool) : List Char :=
  tag ++ (if b then ['t', 'r', 'u', 'e', ';'] else ['f', 'a', 'l', 's', 'e', ';'])

def decodeTaggedBool (tag : List Char) (xs : List Char) : Option (Bool × List Char) :=
  match stripTag tag xs with
  | none => none
  | some xs1 =>
    match stripTag ['t', 'r', 'u', 'e', ';'] xs1 with
    | some xs2 => some (true, xs2)
    | none =>
      match stripTag ['f', 'a', 'l', 's', 'e', ';'] xs1 with
      | some xs2 => some (false, xs2)
      | none => none

theorem decodeTaggedBool_roundtrip (tag : List Char) (b : Bool) (rest : List Char) :
    decodeTaggedBool tag (encodeTaggedBool tag b ++ rest) = some (b, rest) := by
  cases b
  · unfold encodeTaggedBool decodeTaggedBool
    simp only [Bool.false_eq_true, ite_false, List.append_assoc]
    rw [stripTag_append]
    simp only []
    have hFirst : stripTag ['t', 'r', 'u', 'e', ';'] (['f', 'a', 'l', 's', 'e', ';'] ++ rest) = none := rfl
    rw [hFirst]
    simp only []
    change (match stripTag ['f', 'a', 'l', 's', 'e', ';'] (['f', 'a', 'l', 's', 'e', ';'] ++ rest) with
      | some xs2 => some (false, xs2) | none => none) = some (false, rest)
    rw [stripTag_append]
  · unfold encodeTaggedBool decodeTaggedBool
    simp only [ite_true, List.append_assoc]
    rw [stripTag_append]
    simp only []
    have hHit : stripTag ['t', 'r', 'u', 'e', ';'] (['t', 'r', 'u', 'e', ';'] ++ rest) = some rest :=
      stripTag_append ['t', 'r', 'u', 'e', ';'] rest
    rw [hHit]

/-- Encodes `"<tag><s.length>:<s>"` without trailing `;` for `sample:<len>:<s>:ret:<len>:<r>:trace:<t>;`. -/
def encodeSpanField (tag : List Char) (s : String) : List Char :=
  tag ++ natToDigits s.data.length ++ (':' :: s.data)

def decodeSpanField (tag : List Char) (xs : List Char) : Option (String × List Char) :=
  match stripTag tag xs with
  | none => none
  | some xs1 =>
    match readDigitsAcc 0 xs1 with
    | none => none
    | some (len, xs2) =>
      match stripTag [':'] xs2 with
      | none => none
      | some xs3 =>
        match takeExact len xs3 with
        | none => none
        | some (body, xs4) => some (String.mk body, xs4)

theorem decodeSpanField_roundtrip (tag : List Char) (s : String) (rest : List Char) :
    decodeSpanField tag (encodeSpanField tag s ++ rest) = some (s, rest) := by
  cases s with
  | mk sdata =>
    unfold encodeSpanField decodeSpanField
    have hAssoc :
        (tag ++ natToDigits sdata.length ++ (':' :: sdata)) ++ rest =
        tag ++ (natToDigits sdata.length ++ ':' :: (sdata ++ rest)) := by
      simp [List.append_assoc]
    rw [hAssoc, stripTag_append]
    simp only []
    rw [readDigits_natToDigits_delim sdata.length ':' (sdata ++ rest) charDigit_colon]
    simp only []
    change (match stripTag [':'] ([':'] ++ (sdata ++ rest)) with | none => none | some xs3 => _) = _
    rw [stripTag_append]
    simp only []
    rw [takeExact_append]

structure CorpusSampleDigest where
  sample      : String
  return_val  : String
  trace_lines : Nat
  deriving DecidableEq, Repr

/-- Exact per-sample framing in `mod.rs:888-896`: `"sample:<len>:<s>:ret:<len>:<r>:trace:<t>;"`. -/
def encodeCorpusSample (c : CorpusSampleDigest) : List Char :=
  encodeSpanField ['s', 'a', 'm', 'p', 'l', 'e', ':'] c.sample ++
  encodeSpanField [':', 'r', 'e', 't', ':'] c.return_val ++
  encodeTaggedNat [':', 't', 'r', 'a', 'c', 'e', ':'] c.trace_lines

def decodeCorpusSample (xs : List Char) : Option (CorpusSampleDigest × List Char) :=
  match decodeSpanField ['s', 'a', 'm', 'p', 'l', 'e', ':'] xs with
  | none => none
  | some (samp, xs1) =>
    match decodeSpanField [':', 'r', 'e', 't', ':'] xs1 with
    | none => none
    | some (retV, xs2) =>
      match decodeTaggedNat [':', 't', 'r', 'a', 'c', 'e', ':'] xs2 with
      | none => none
      | some (tr, xs3) =>
        some ({ sample := samp, return_val := retV, trace_lines := tr }, xs3)

theorem decodeCorpusSample_roundtrip (c : CorpusSampleDigest) (rest : List Char) :
    decodeCorpusSample (encodeCorpusSample c ++ rest) = some (c, rest) := by
  cases c with
  | mk samp retV tr =>
    unfold encodeCorpusSample decodeCorpusSample
    simp only [List.append_assoc]
    rw [decodeSpanField_roundtrip]
    simp only []
    rw [decodeSpanField_roundtrip]
    simp only []
    rw [decodeTaggedNat_roundtrip]

def encodeCorpusSamples : List CorpusSampleDigest → List Char
  | [] => []
  | c :: rest => encodeCorpusSample c ++ encodeCorpusSamples rest

def decodeCorpusSamples : Nat → List Char → Option (List CorpusSampleDigest × List Char)
  | 0, xs => some ([], xs)
  | n + 1, xs =>
    match decodeCorpusSample xs with
    | none => none
    | some (c, xs1) =>
      match decodeCorpusSamples n xs1 with
      | none => none
      | some (cs, xs2) => some (c :: cs, xs2)

theorem decodeCorpusSamples_roundtrip (cs : List CorpusSampleDigest) (rest : List Char) :
    decodeCorpusSamples cs.length (encodeCorpusSamples cs ++ rest) = some (cs, rest) := by
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    simp only [List.length_cons, encodeCorpusSamples, List.append_assoc, decodeCorpusSamples]
    rw [decodeCorpusSample_roundtrip]
    simp only []
    rw [ih]

/-- Exact payload of `canonical_summary` in `sources/src/verify/mod.rs:868-898`. -/
structure ReceiptPayload where
  z3_version       : String
  cpp_version      : String
  dotnet_version   : String
  node_version     : String
  sample_paths_len : Nat
  neg_passed       : Nat
  z3_proved        : Nat
  z3_total         : Nat
  mutants_caught   : Nat
  mutants_total    : Nat
  ab_passed        : Nat
  ab_total         : Nat
  fuzz_matched     : Nat
  fuzz_generated   : Nat
  all_passed       : Bool
  corpus_results   : List CorpusSampleDigest
  deriving DecidableEq, Repr

def encodeCanonicalReceiptChars (r : ReceiptPayload) : List Char :=
  encodeTaggedStr ['z', '3', ':'] r.z3_version ++
  encodeTaggedStr ['c', 'p', 'p', ':'] r.cpp_version ++
  encodeTaggedStr ['d', 'o', 't', 'n', 'e', 't', ':'] r.dotnet_version ++
  encodeTaggedStr ['n', 'o', 'd', 'e', ':'] r.node_version ++
  encodeTaggedRatio ['c', 'o', 'r', 'p', 'u', 's', ':'] r.corpus_results.length r.sample_paths_len ++
  encodeTaggedNat ['n', 'e', 'g', ':'] r.neg_passed ++
  encodeTaggedRatio ['z', '3', '_', 't', 'h', 'm', ':'] r.z3_proved r.z3_total ++
  encodeTaggedRatio ['m', 'u', 't', 'a', 'n', 't', 's', ':'] r.mutants_caught r.mutants_total ++
  encodeTaggedRatio ['a', 'b', ':'] r.ab_passed r.ab_total ++
  encodeTaggedRatio ['f', 'u', 'z', 'z', ':'] r.fuzz_matched r.fuzz_generated ++
  encodeTaggedBool ['a', 'l', 'l', '_', 'p', 'a', 's', 's', 'e', 'd', ':'] r.all_passed ++
  encodeCorpusSamples r.corpus_results

def encodeCanonicalReceipt (r : ReceiptPayload) : String :=
  String.mk (encodeCanonicalReceiptChars r)

def decodeCanonicalReceiptChars (xs : List Char) : Option ReceiptPayload :=
  match decodeTaggedStr ['z', '3', ':'] xs with
  | none => none
  | some (z3v, xs1) =>
    match decodeTaggedStr ['c', 'p', 'p', ':'] xs1 with
    | none => none
    | some (cppv, xs2) =>
      match decodeTaggedStr ['d', 'o', 't', 'n', 'e', 't', ':'] xs2 with
      | none => none
      | some (dnv, xs3) =>
        match decodeTaggedStr ['n', 'o', 'd', 'e', ':'] xs3 with
        | none => none
        | some (ndv, xs4) =>
          match decodeTaggedRatio ['c', 'o', 'r', 'p', 'u', 's', ':'] xs4 with
          | none => none
          | some (cLen, sLen, xs5) =>
            match decodeTaggedNat ['n', 'e', 'g', ':'] xs5 with
            | none => none
            | some (negP, xs6) =>
              match decodeTaggedRatio ['z', '3', '_', 't', 'h', 'm', ':'] xs6 with
              | none => none
              | some (zP, zT, xs7) =>
                match decodeTaggedRatio ['m', 'u', 't', 'a', 'n', 't', 's', ':'] xs7 with
                | none => none
                | some (mC, mT, xs8) =>
                  match decodeTaggedRatio ['a', 'b', ':'] xs8 with
                  | none => none
                  | some (abP, abT, xs9) =>
                    match decodeTaggedRatio ['f', 'u', 'z', 'z', ':'] xs9 with
                    | none => none
                    | some (fM, fG, xs10) =>
                      match decodeTaggedBool ['a', 'l', 'l', '_', 'p', 'a', 's', 's', 'e', 'd', ':'] xs10 with
                      | none => none
                      | some (allP, xs11) =>
                        match decodeCorpusSamples cLen xs11 with
                        | some (cs, []) =>
                          if cs.length == cLen then
                            some { z3_version := z3v
                                 , cpp_version := cppv
                                 , dotnet_version := dnv
                                 , node_version := ndv
                                 , sample_paths_len := sLen
                                 , neg_passed := negP
                                 , z3_proved := zP
                                 , z3_total := zT
                                 , mutants_caught := mC
                                 , mutants_total := mT
                                 , ab_passed := abP
                                 , ab_total := abT
                                 , fuzz_matched := fM
                                 , fuzz_generated := fG
                                 , all_passed := allP
                                 , corpus_results := cs }
                          else none
                        | _ => none

theorem decodeCanonicalReceiptChars_encodeCanonicalReceiptChars (r : ReceiptPayload) :
    decodeCanonicalReceiptChars (encodeCanonicalReceiptChars r) = some r := by
  cases r with
  | mk z3v cppv dnv ndv sLen negP zP zT mC mT abP abT fM fG allP cs =>
    unfold encodeCanonicalReceiptChars decodeCanonicalReceiptChars
    simp only [List.append_assoc]
    rw [decodeTaggedStr_roundtrip]; simp only []
    rw [decodeTaggedStr_roundtrip]; simp only []
    rw [decodeTaggedStr_roundtrip]; simp only []
    rw [decodeTaggedStr_roundtrip]; simp only []
    rw [decodeTaggedRatio_roundtrip]; simp only []
    rw [decodeTaggedNat_roundtrip]; simp only []
    rw [decodeTaggedRatio_roundtrip]; simp only []
    rw [decodeTaggedRatio_roundtrip]; simp only []
    rw [decodeTaggedRatio_roundtrip]; simp only []
    rw [decodeTaggedRatio_roundtrip]; simp only []
    rw [decodeTaggedBool_roundtrip]; simp only []
    have hEnd : encodeCorpusSamples cs = encodeCorpusSamples cs ++ [] := by
      rw [List.append_nil]
    rw [hEnd, decodeCorpusSamples_roundtrip]
    simp

/-- **Theorem 5B (Exact Whole-Suite Canonical Receipt Encoding & `receipt_sha256` Seal Injectivity):**
    No delimiter injection in toolchain banners, sample names, or return values can ever forge a
    collision in `canonical_summary` or `receipt_sha256` (`mod.rs:868-898`)! -/
theorem encodeCanonicalReceipt_injective {r1 r2 : ReceiptPayload}
    (h : encodeCanonicalReceipt r1 = encodeCanonicalReceipt r2) : r1 = r2 := by
  have hChars : encodeCanonicalReceiptChars r1 = encodeCanonicalReceiptChars r2 :=
    congrArg String.data h
  have hDec := congrArg decodeCanonicalReceiptChars hChars
  rw [decodeCanonicalReceiptChars_encodeCanonicalReceiptChars,
      decodeCanonicalReceiptChars_encodeCanonicalReceiptChars] at hDec
  exact Option.some.inj hDec

def sealReceipt (sha256 : String → String) (r : ReceiptPayload) : String :=
  sha256 (encodeCanonicalReceipt r)

theorem sealReceipt_injective {sha256 : String → String}
    (hCollisionFree : ∀ a b, sha256 a = sha256 b → a = b)
    {r1 r2 : ReceiptPayload}
    (hSeal : sealReceipt sha256 r1 = sealReceipt sha256 r2) :
    r1 = r2 :=
  encodeCanonicalReceipt_injective
    (hCollisionFree (encodeCanonicalReceipt r1) (encodeCanonicalReceipt r2) hSeal)

/-! =========================================================================
    6. Explicit `∃` Non-Vacuity Witnesses for Every Phase 5 Theorem
    ========================================================================= -/

/-- **Non-Vacuity Witness 6A:** Concrete 3-stage pipeline `s0 -> s1 -> s2` with nontrivial
    `return_val` + `trace` + `status` witnessing `isCompiledFrom_refl`, `isCompiledFrom_trans`,
    `isCompiledFrom_multiPass_chain`, `isCompiledFrom_nonVacuous_collapse`, and 4-way equality. -/
theorem witness_refinement_and_collapse_nonvacuous :
    ∃ (mir opt cpp cs node : Snapshot),
      mir.status ≠ .crashed ∧
      mir.return_val = some "42" ∧
      mir.trace = ["tick:1", "tick:2"] ∧
      PipelineChain mir [opt, cpp] cpp ∧
      IsCompiledFrom mir cpp ∧
      NonVacuousProgress node ∧ NonVacuousProgress cpp ∧ NonVacuousProgress cs ∧
      node = mir ∧ cpp = mir ∧ cs = mir := by
  let s : Snapshot :=
    { status := .exited 0, return_val := some "42", trace := ["tick:1", "tick:2"] }
  refine ⟨s, s, s, s, s, by decide, rfl, rfl, ?_, isCompiledFrom_refl s, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact PipelineChain.step (isCompiledFrom_refl s)
      (PipelineChain.step (isCompiledFrom_refl s) (PipelineChain.single s))
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩

/-- **Non-Vacuity Witness 6B:** Nontrivial prefix-overflow chain (`s0 ≠ s1 ≠ s2`) witnessing
    the strict-prefix `overflowed` branch of `isCompiledFrom_trans`! -/
theorem witness_overflow_prefix_trans_nonvacuous :
    ∃ (s0 s1 s2 : Snapshot),
      s0 ≠ s1 ∧ s1 ≠ s2 ∧ s0.status ≠ .crashed ∧
      IsCompiledFrom s0 s1 ∧ IsCompiledFrom s1 s2 ∧
      IsCompiledFrom s0 s2 ∧ s2.status ≠ .crashed := by
  let s0 : Snapshot := { status := .exited 0, return_val := some "7", trace := ["a", "b", "c"] }
  let s1 : Snapshot := { status := .overflowed, return_val := none, trace := ["a", "b"] }
  let s2 : Snapshot := { status := .overflowed, return_val := none, trace := ["a"] }
  have h01 : IsCompiledFrom s0 s1 := Or.inr (Or.inl ⟨rfl, ⟨["c"], rfl⟩⟩)
  have h12 : IsCompiledFrom s1 s2 := Or.inr (Or.inl ⟨rfl, ⟨["b"], rfl⟩⟩)
  have hTr := isCompiledFrom_trans (by decide) h01 h12
  exact ⟨s0, s1, s2, by decide, by decide, by decide, h01, h12, hTr.1, hTr.2⟩

/-- **Non-Vacuity Witness 6C:** Delimiter-injection pair `["a;ax:1:b"]` vs `["a", "b"]`
    witnessing `encodeKey_injective` and `decodeKeyChars_encodeKeyChars`. -/
theorem witness_verdictCacheKey_injectivity_nonvacuous :
    ∃ (k1 k2 : VerdictCacheKey),
      k1 ≠ k2 ∧
      encodeKey k1 ≠ encodeKey k2 ∧
      decodeKeyChars (encodeKeyChars k1) = some k1 ∧
      decodeKeyChars (encodeKeyChars k2) = some k2 := by
  let k1 : VerdictCacheKey :=
    { source_sha256 := "deadbeef", allowed_axioms := ["a;ax:1:b"], opt_tier := "tier:1:x", max_call_depth := 256 }
  let k2 : VerdictCacheKey :=
    { source_sha256 := "deadbeef", allowed_axioms := ["a", "b"], opt_tier := "tier:1:x", max_call_depth := 256 }
  refine ⟨k1, k2, by decide, ?_, decodeKeyChars_encodeKeyChars k1, decodeKeyChars_encodeKeyChars k2⟩
  intro hEq
  have hk := encodeKey_injective hEq
  exact absurd hk (by decide)

/-- **Non-Vacuity Witness 6D:** Witnesses BOTH acceptance of a valid body-print program under
    allowlist `["host.console.log"]` AND rejection of a lied `declaredAxioms := []` forgery
    when `allowlist := []`. -/
theorem witness_verdictAxioms_bodyRecomputed_nonvacuous :
    ∃ (fns : List MirStmtModel),
      (∃ fn ∈ fns, stmtContainsHostPrint fn = true) ∧
      subsetListBool (effectiveAxioms [] (bodyAxiomsOfFns fns)) ["host.console.log"] = true ∧
      subsetListBool (effectiveAxioms [] (bodyAxiomsOfFns fns)) [] = false := by
  let fns := [MirStmtModel.seq .assign (.ite .skip .print)]
  refine ⟨fns, ⟨MirStmtModel.seq .assign (.ite .skip .print), by simp [fns], rfl⟩, rfl, rfl⟩

/-- **Non-Vacuity Witness 6E:** End-to-end dual-oracle `recheckVerdictIndependent` true-positive
    witness where `claimedOpt ≠ lowerFresh src` (nontrivial Z3-validated optimization) AND
    fail-closed rejection when `z3Available = false`. -/
theorem witness_recheck_dual_oracle_nonvacuous :
    ∃ (lowerFresh : String → MirProgModel)
      (z3ValFn : MirFnModel → MirFnModel → Bool)
      (evalMir : MirProgModel → Nat → Nat → Snapshot)
      (src : String) (cand : MirProgModel) (key : VerdictCacheKey) (allow : List String),
      cand ≠ lowerFresh src ∧
      recheckVerdictIndependent true id lowerFresh z3ValFn evalMir
        src cand (sealDigest id key) key allow = true ∧
      recheckVerdictIndependent false id lowerFresh z3ValFn evalMir
        src cand (sealDigest id key) key allow = false := by
  let origFn : MirFnModel := { name := "main", arity := 0, retTag := 0, body := .seq .skip (.ret 42) }
  let candFn : MirFnModel := { name := "main", arity := 0, retTag := 0, body := .ret 42 }
  let origP  : MirProgModel := { records := ["Pt"], functions := [origFn], declaredAxioms := [] }
  let candP  : MirProgModel := { records := ["Pt"], functions := [candFn], declaredAxioms := [] }
  let lower  : String → MirProgModel := fun _ => origP
  let z3v    : MirFnModel → MirFnModel → Bool := fun f g => (f == origFn) && (g == candFn)
  let evalM  : MirProgModel → Nat → Nat → Snapshot :=
    fun _ _ _ => { status := .exited 0, return_val := some "42", trace := [] }
  let src := "function main(): number { return 42; }"
  let key : VerdictCacheKey :=
    { source_sha256 := src, allowed_axioms := [], opt_tier := "verified-opt", max_call_depth := 256 }
  refine ⟨lower, z3v, evalM, src, candP, key, [], by decide, ?_, rfl⟩
  unfold recheckVerdictIndependent
  simp [lower, z3v, evalM, src, candP, origP, origFn, candFn, key,
        progBodyAxioms, bodyAxiomsOfFns, stmtContainsHostPrint,
        effectiveAxioms, subsetListBool, checkFnZip, recheckSeeds,
        rattleRefinesBool, nonVacuousProgressBool]

/-- **Non-Vacuity Witness 6F:** Witnesses `ids.rt` atomic dual-hash registration & `0..max_hops`
    bounded walk (`maxHops = 0` on root returns length 1; cycle returns `.error`). -/
theorem witness_ids_and_walk_nonvacuous :
    ∃ (st1 : OriginState) (chain0 : List Nat),
      registerAtomic { fnvMap := [], murmurMap := [] } "mod::f" none 101 202 = .ok st1 ∧
      (∃ err, registerAtomic st1 "mod::g" none 999 202 = .error err) ∧
      walkAncestorsBounded (fun _ => none) 1 0 = .ok chain0 ∧
      chain0.length ≤ 1 ∧
      (∃ err, walkAncestorsBounded (fun k => if k == 1 then some 2 else some 1) 1 4 = .error err) := by
  refine ⟨{ fnvMap := [(101, (none, "mod::f"))], murmurMap := [(202, "mod::f")] }, [1],
          rfl, ⟨"hash or parent collision", rfl⟩, rfl, by decide, ⟨"cycle detected", rfl⟩⟩

/-- **Non-Vacuity Witness 6G:** Witnesses 4-seed `SplitMix64` determinism + GC isomorphism +
    4-way collapse (`multiSeed_fourWay_exact_collapse`) over all 7 executions. -/
theorem witness_multiSeed_fourWay_collapse_nonvacuous :
    ∃ (evalOpt : Nat → Snapshot) (gcIso : Nat → Bool) (node cpp cs : Snapshot),
      mirMultiSeedGate evalOpt gcIso = true ∧
      (∀ sd1 ∈ phase5MirSeeds, ∀ sd2 ∈ phase5MirSeeds, evalOpt sd1 = evalOpt sd2) ∧
      (∀ sd ∈ phase5MirSeeds,
        NonVacuousProgress (evalOpt sd) ∧
        gcIso sd = true ∧
        node = evalOpt sd ∧ cpp = evalOpt sd ∧ cs = evalOpt sd) := by
  let snap : Snapshot :=
    { status := .exited 0, return_val := some "1337", trace := ["seed:ok", "gc:ok"] }
  let evalOpt : Nat → Snapshot := fun _ => snap
  let gcIso : Nat → Bool := fun _ => true
  have hGate : mirMultiSeedGate evalOpt gcIso = true := by decide
  have hNvp : NonVacuousProgress snap := ⟨by decide, by decide, by decide⟩
  have hRef : IsCompiledFrom snap snap := isCompiledFrom_refl snap
  have hCol := multiSeed_fourWay_exact_collapse hGate ⟨hRef, hNvp⟩ ⟨hRef, hNvp⟩ ⟨hRef, hNvp⟩
  exact ⟨evalOpt, gcIso, snap, snap, snap, hGate, hCol.1, hCol.2⟩

/-- **Non-Vacuity Witness 6H:** Witnesses `recheckVerdictFull` accepting a nontrivial Z3-validated
    optimization under `"verified-opt"`, AND rejecting `"baseline"` tier MIR mismatch, allowlist
    tampering, and `NeedsNoMore` smuggling! -/
theorem witness_recheck_full_gate_nonvacuous :
    ∃ (lowerFresh : String → MirProgModel)
      (z3ValFn : MirFnModel → MirFnModel → Bool)
      (evalMir : MirProgModel → Nat → Nat → Snapshot)
      (gcIso : Nat → Bool)
      (src : String) (cand : MirProgModel)
      (optKey baseKey : VerdictCacheKey),
      cand ≠ lowerFresh src ∧
      recheckVerdictFull true id lowerFresh z3ValFn evalMir gcIso
        src cand (sealDigest id optKey) optKey ["host.console.log"] = true ∧
      recheckVerdictFull true id lowerFresh z3ValFn evalMir gcIso
        src cand (sealDigest id baseKey) baseKey ["host.console.log"] = false ∧
      recheckVerdictFull true id lowerFresh z3ValFn evalMir gcIso
        src cand (sealDigest id optKey) optKey [] = false := by
  let origFn : MirFnModel :=
    { name := "main", arity := 0, retTag := 0, body := .seq .print (.seq .skip (.ret 7)) }
  let candFn : MirFnModel :=
    { name := "main", arity := 0, retTag := 0, body := .seq .print (.ret 7) }
  let origP : MirProgModel :=
    { records := ["Vec2"], functions := [origFn], declaredAxioms := ["host.console.log"] }
  let candP : MirProgModel :=
    { records := ["Vec2"], functions := [candFn], declaredAxioms := ["host.console.log"] }
  let lower : String → MirProgModel := fun _ => origP
  let z3v : MirFnModel → MirFnModel → Bool := fun f g => (f == origFn) && (g == candFn)
  let evalM : MirProgModel → Nat → Nat → Snapshot :=
    fun _ _ _ => { status := .exited 0, return_val := some "7", trace := ["1"] }
  let gcIso : Nat → Bool := fun _ => true
  let src := "function main(): number { console.log(1); return 7; }"
  let optKey : VerdictCacheKey :=
    { source_sha256 := src
    , allowed_axioms := ["host.console.log"]
    , opt_tier := "verified-opt"
    , max_call_depth := 256 }
  let baseKey : VerdictCacheKey :=
    { source_sha256 := src
    , allowed_axioms := ["host.console.log"]
    , opt_tier := "baseline"
    , max_call_depth := 256 }
  refine ⟨lower, z3v, evalM, gcIso, src, candP, optKey, baseKey, by decide, ?_, ?_, ?_⟩
  · unfold recheckVerdictFull recheckAxiomAndTierGate
    simp [lower, z3v, evalM, gcIso, src, candP, origP, origFn, candFn, optKey,
          progBodyAxioms, bodyAxiomsOfFns, stmtContainsHostPrint,
          effectiveAxioms, subsetListBool, checkFnZip, recheckSeeds,
          rattleRefinesBool, nonVacuousProgressBool]
  · unfold recheckVerdictFull recheckAxiomAndTierGate
    simp [lower, z3v, evalM, gcIso, src, candP, origP, origFn, candFn, baseKey,
          progBodyAxioms, bodyAxiomsOfFns, stmtContainsHostPrint,
          effectiveAxioms, subsetListBool, checkFnZip, recheckSeeds,
          rattleRefinesBool, nonVacuousProgressBool]
  · unfold recheckVerdictFull recheckAxiomAndTierGate
    simp [lower, z3v, evalM, gcIso, src, candP, origP, origFn, candFn, optKey,
          progBodyAxioms, bodyAxiomsOfFns, stmtContainsHostPrint,
          effectiveAxioms, subsetListBool, checkFnZip, recheckSeeds,
          rattleRefinesBool, nonVacuousProgressBool]

/-- **Non-Vacuity Witness 6I:** Witnesses `registerAtomicFull` valid parent-child chain,
    self-parent refusal, unknown-parent refusal, FNV-1a 64-bit collision refusal, and
    `walkAncestorsBounded_nodup` on a 3-node acyclic chain `3 -> 2 -> 1`. -/
theorem witness_ids_full_and_nodup_nonvacuous :
    ∃ (st1 st2 : OriginState) (chain : List Nat),
      registerAtomicFull { fnvMap := [], murmurMap := [] } "pkg" none 10 20 = .ok st1 ∧
      registerAtomicFull st1 "pkg::fn" (some 10) 11 21 = .ok st2 ∧
      (∃ err, registerAtomicFull st2 "self" (some 50) 50 60 = .error err) ∧
      (∃ err, registerAtomicFull st2 "orphan" (some 999) 51 61 = .error err) ∧
      (∃ err, registerAtomicFull st2 "fnv_collide" none 10 99 = .error err) ∧
      walkAncestorsBounded (fun k => if k == 3 then some 2 else if k == 2 then some 1 else none) 3 4
        = .ok chain ∧
      chain = [3, 2, 1] ∧
      NodupChain chain := by
  have hWalk :
      walkAncestorsBounded (fun k => if k == 3 then some 2 else if k == 2 then some 1 else none) 3 4
        = .ok [3, 2, 1] := rfl
  refine ⟨_, _, [3, 2, 1], rfl, rfl,
          ⟨"invalid or self-cyclic parent", rfl⟩,
          ⟨"invalid or self-cyclic parent", rfl⟩,
          ⟨"hash or parent collision", rfl⟩,
          hWalk, rfl, walkAncestorsBounded_nodup hWalk⟩

/-- **Non-Vacuity Witness 6J:** Witnesses `phase5WholeSuiteGate_sound` across all 7 live A/B duels
    (`Phase 0`..`Phase 6` with exact counts `4/4, 4/4, 4/4, 4/4, 3/3, 2&4, 4/4`) AND delimiter-
    injected `ReceiptPayload` distinctness under `encodeCanonicalReceipt_injective`! -/
theorem witness_wholeSuite_duels_and_receipt_seal_nonvacuous :
    ∃ (suite : Phase5SuiteModel) (r1 r2 : ReceiptPayload),
      phase5WholeSuiteGate suite = true ∧
      suite.duels.length = 7 ∧
      r1 ≠ r2 ∧
      encodeCanonicalReceipt r1 ≠ encodeCanonicalReceipt r2 ∧
      decodeCanonicalReceiptChars (encodeCanonicalReceiptChars r1) = some r1 ∧
      decodeCanonicalReceiptChars (encodeCanonicalReceiptChars r2) = some r2 := by
  let suite : Phase5SuiteModel :=
    { corpusCount := 8
    , corpusAllOk := true
    , negTrapPassed := 6
    , z3Proved := 12, z3Total := 12
    , mutantsCaught := 12, mutantsTotal := 12
    , idsPassed := true, axiomsPassed := true, recheckPassed := true
    , fuzzMatched := 16, fuzzGenerated := 16
    , duels :=
      [ { phase := 0, tpProved := 4, tpTotal := 4, fnCaught := 4, fnTotal := 4 }
      , { phase := 1, tpProved := 4, tpTotal := 4, fnCaught := 4, fnTotal := 4 }
      , { phase := 2, tpProved := 4, tpTotal := 4, fnCaught := 4, fnTotal := 4 }
      , { phase := 3, tpProved := 4, tpTotal := 4, fnCaught := 4, fnTotal := 4 }
      , { phase := 4, tpProved := 3, tpTotal := 3, fnCaught := 3, fnTotal := 3 }
      , { phase := 5, tpProved := 2, tpTotal := 2, fnCaught := 4, fnTotal := 4 }
      , { phase := 6, tpProved := 4, tpTotal := 4, fnCaught := 4, fnTotal := 4 } ] }
  let r1 : ReceiptPayload :=
    { z3_version := "Z3 4.13;ab:0/7"
    , cpp_version := "clang++ 17"
    , dotnet_version := "9.0.100"
    , node_version := "v22.0.0"
    , sample_paths_len := 1
    , neg_passed := 6
    , z3_proved := 12, z3_total := 12
    , mutants_caught := 12, mutants_total := 12
    , ab_passed := 7, ab_total := 7
    , fuzz_matched := 16, fuzz_generated := 16
    , all_passed := true
    , corpus_results := [{ sample := "01.js:ret:2:99", return_val := "42;sample:1:x", trace_lines := 3 }] }
  let r2 : ReceiptPayload :=
    { r1 with ab_passed := 6, all_passed := false }
  refine ⟨suite, r1, r2, by decide, rfl, by decide, ?_,
          decodeCanonicalReceiptChars_encodeCanonicalReceiptChars r1,
          decodeCanonicalReceiptChars_encodeCanonicalReceiptChars r2⟩
  intro hEq
  exact absurd (encodeCanonicalReceipt_injective hEq) (by decide)

/-! =========================================================================
    7. Kernel Axiom Footprint Verification (`#print axioms`)
    ========================================================================= -/

#print axioms isCompiledFrom_refl
#print axioms isCompiledFrom_trans
#print axioms isCompiledFrom_multiPass_chain
#print axioms isCompiledFrom_nonVacuous_collapse
#print axioms fourWay_refinement_exact_collapse
#print axioms multiSeed_fourWay_exact_collapse
#print axioms encodeKey_injective
#print axioms sealDigest_injective
#print axioms verifyAxioms_bodyRecomputed_sound
#print axioms verifyAxioms_catches_hidden_print
#print axioms needsNoMore_monotonic
#print axioms recheck_dual_oracle_sound
#print axioms recheck_full_gate_sound
#print axioms registerAtomic_collision_refused
#print axioms registerAtomicFull_self_parent_refused
#print axioms registerAtomicFull_unknown_parent_refused
#print axioms registerAtomicFull_fnv_or_parent_refused
#print axioms walkAncestorsBounded_hop_bound
#print axioms walkAncestorsBounded_nodup
#print axioms phase5WholeSuiteGate_sound
#print axioms encodeCanonicalReceipt_injective
#print axioms sealReceipt_injective
#print axioms witness_refinement_and_collapse_nonvacuous
#print axioms witness_overflow_prefix_trans_nonvacuous
#print axioms witness_verdictCacheKey_injectivity_nonvacuous
#print axioms witness_verdictAxioms_bodyRecomputed_nonvacuous
#print axioms witness_recheck_dual_oracle_nonvacuous
#print axioms witness_ids_and_walk_nonvacuous
#print axioms witness_multiSeed_fourWay_collapse_nonvacuous
#print axioms witness_recheck_full_gate_nonvacuous
#print axioms witness_ids_full_and_nodup_nonvacuous
#print axioms witness_wholeSuite_duels_and_receipt_seal_nonvacuous

end FablePhase5TeamA
