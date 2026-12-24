/-
  Phase 6 Red-Team Adversarial Existential Refutation Suite (`Phase6TeamB.lean`)
  ==============================================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide` ONLY), zero proof
  placeholders, zero user-declared postulates, English-only documentation.

  Mechanically proves machine-checked existential refutation theorems
  (`∃ ..., ... ≠ ...` and false-accept / completeness-failure witnesses) across:

    Part I  (Theorems 01–11): Formal Refutations for All 12 Round-Trip Threat
            Classes (`VF_01..VF_12`, Shadow-Comment Desync, Uncoupled `0x90`
            Pool Mutation, Overlong `0xFF + <255` `compact.rt` Malleability,
            Mixed `LF`+`CRLF` Normalization Corruption, Trojan-Source Bidi
            Comment Smuggling, Cross-Nested `"[ ( ] )"` & Underflowing `") ("`
            Dyck vs Scalar Counter `RT_Z10`, Stub Converter Outline Erasure,
            Seal Tampering, Cross-Target Diamond Drift, `ClaimsOriginTable`
            Collision & Cycle Divergence Without Brent's Guard, and Gate `Q2`
            Dead-Branch Z3 Vacuity).

    Part II (Theorems 12–20): Concrete Existential Refutations for 9 Real Bugs,
            Decompiler Failures, and Verifier False Negatives Uncovered in
            `sources/src/backend/roundtrip.rs`, `sources/roundtrip-verify/`,
            `sources/src/verify/rattle_roundtrip.rs`, and
            `docs/verification-plan/phase6-roundtrip/RoundtripBijection.lean`:
      - B1 (`roundtrip.rs:1162-1166`): `split_top_level_delim` `<` inside `(...)`
        increments `depth_a`, swallowing `,` in `[a < 5, true]` / `f(a < 5, 1)`!
      - B2 (`roundtrip.rs:1448-1455`): `parse_cpp_type` `inner.rfind('(')` crashes
        on higher-order closures `(f: (x: number) => number) => number`!
      - B3 (`net_outline.rs:40-48`, `roundtrip.rs:1490,2452`): `split_and_parse_footer`
        raw `src.find("// @babel-js-roundtrip-v1 ")` splits inside JS string literals!
      - B4 (`roundtrip.rs:1747,1623,1389-1420`): C++ double-strip deletes real
        `return "";` after an exiting statement & keeps synthetic `return 0.0;`
        after `while (true) { return 1; }`!
      - B5 (`invisible.rs:38,86-110,188`, `roundtrip.rs:399`): ECMA-262 `LineTerminator`
        desync on `U+2028` (LS), `U+2029` (PS), and bare `\r` (`0x0D`) inside `//`
        comments — zero violations in `audit_invisible_characters`, omitted in C++/C#,
        yet executed as live code in standard JS engines!
      - B6 (`net_outline.rs:263-292,321-359`): `verify_outline_and_coverage_floor`
        checks raw substring `.contains(...)` without `ByteRole::LiveCode` (allowing
        `// struct Rec_Box { fn_helper(` comment spoofing by stub converters!), while
        `extract_js_top_outline` fails on inline comments `function/*c*/main()` and
        `type Box = /*c*/ { x: number };`!
      - B7 (`net_outline.rs:414-426`): `verify_compact_payload_and_seal` `crlf_mode`
        check is vacuous on 0-newline single-line JS and mixed `LF`+`CRLF` JS!
      - B8 (`codecs.rs:343-345`, `net_outline.rs:429-491`, `roundtrip.rs:891-931`):
        `RoundtripSealInputs::compute_seal_sha256` `.sort(); .dedup()` allows
        duplicate/unsorted `BJR1` `declared_axioms` payload malleability with
        identical SHA-256 seal, and `declared_axioms` is never checked against
        `re_mir.required_axioms`!
      - B9 (`smt_meta.rs:132`, `rattle_roundtrip.rs:605-612,756-769`,
        `RoundtripBijection.lean:24-28`): Gate `Q1` `.contains(pn)` prefix spoofing
        (`"p_1"` in `"(p_10 neg_goal)"`), uncompiled round-trip footer files in
        `RV-RT-4`, unbound corpus `receipt_sha256`, and `Nat` vs `u32` `2^32` wrap!
-/

import Std.Tactic.BVDecide

namespace FableP6TeamB

abbrev Byte := UInt8
abbrev Bytes := List Byte

/-! ============================================================================
    PART I: Formal Existential Refutations for Threat Classes `VF_01`..`VF_12`
    ============================================================================ -/

-- ----------------------------------------------------------------------------
-- 1. `VF_01` & `VF_02`: C++20 / C# 13 Byte-Identity Drift False Acceptance
--    (`sources/roundtrip-verify/src/lib.rs:216-235`)
-- ----------------------------------------------------------------------------

/-- Models `VerifierDoor` step 7 (`lib.rs:216-235`) checking exact `[u8] == [u8]`
    parity alongside semantic AST equivalence. -/
def doorByteIdentityGate
    (origJs recCpp recCs : Bytes)
    (semEqual : Bool)
    (skipCppVf01 skipCsVf02 : Bool) : Bool :=
  semEqual &&
  (skipCppVf01 || decide (origJs = recCpp)) &&
  (skipCsVf02 || decide (origJs = recCs))

/-- **Theorem 01 (`VF_01` / `VF_02` — Trailing-Trivia & BOM Drift Refutation):**
    There exist original JS bytes and recovered C++20/C# 13 JS outputs that are
    semantically equivalent (`semEqual = true`), yet differ byte-for-byte
    (appended space `0x20` vs dropped trailing LF `0x0A`), which `VF_01`/`VF_02`
    falsely accept (`true ≠ false`). -/
theorem thm01_vf01_vf02_byte_identity_drift_false_accept :
    ∃ (origJs recCpp recCs : Bytes),
      origJs ≠ recCpp ∧
      origJs ≠ recCs ∧
      doorByteIdentityGate origJs recCpp origJs true true false = true ∧
      doorByteIdentityGate origJs origJs recCs true false true = true ∧
      doorByteIdentityGate origJs recCpp origJs true false false = false ∧
      doorByteIdentityGate origJs origJs recCs true false false = false ∧
      doorByteIdentityGate origJs recCpp origJs true true false ≠
        doorByteIdentityGate origJs recCpp origJs true false false := by
  refine ⟨[102, 10], [102, 10, 32], [102],
    by decide, by decide, rfl, rfl, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 2. `VF_07`: Shadow-Comment Desync Without Live-Body Re-Emission Lock
--    (`RoundtripBijection.lean:224-244`, `lib.rs:200-213`)
-- ----------------------------------------------------------------------------

structure DesyncArtifact where
  liveReturnConst : Nat
  stashedOrigJs : Bytes
  deriving DecidableEq, Repr

def evalJsConst (js : Bytes) : Nat :=
  js.foldl (fun acc b => acc + b.toNat) 0

def emitLiveConst (js : Bytes) : Nat :=
  evalJsConst js

/-- Naive footer-only reverse decoder (equivalent to disabling `VF_07` live-body
    re-emission parity when seal is recomputed by an attacker). -/
def reverseFooterOnly (art : DesyncArtifact) : Option Bytes :=
  some art.stashedOrigJs

/-- Hardened reverse decoder enforcing `emitLiveConst recovered == art.liveReturnConst`. -/
def reverseWithLiveLock (art : DesyncArtifact) : Option Bytes :=
  let cand := art.stashedOrigJs
  if emitLiveConst cand == art.liveReturnConst then some cand else none

/-- **Theorem 02 (`VF_07` — Shadow-Comment Desync False-Accept Witness):**
    Mutating `liveReturnConst` (`40 -> 999`) while keeping `stashedOrigJs` intact
    causes `reverseFooterOnly` (`VF_07` disabled) to return `some origJs` even
    though live target execution (`999`) diverges from `evalJsConst origJs` (`40`),
    whereas `reverseWithLiveLock` rejects it (`none ≠ some origJs`). -/
theorem thm02_vf07_shadow_comment_desync_without_live_lock :
    ∃ (origJs : Bytes) (tampered : DesyncArtifact),
      tampered.stashedOrigJs = origJs ∧
      tampered.liveReturnConst ≠ evalJsConst origJs ∧
      reverseFooterOnly tampered = some origJs ∧
      reverseWithLiveLock tampered = none ∧
      reverseFooterOnly tampered ≠ reverseWithLiveLock tampered := by
  refine ⟨[40], { liveReturnConst := 999, stashedOrigJs := [40] },
    rfl, by decide, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 3. Uncoupled `0x90` Raw-Bytes vs `0x81` MIR-Pool-Coupled Token Mutation
--    (`roundtrip.rs:647-662, 718-755`, `net_outline.rs:474-477`)
-- ----------------------------------------------------------------------------

inductive TokEncoding where
  | poolRef (idx : Nat)
  | raw0x90 (raw : Bytes)
  deriving DecidableEq, Repr

abbrev MirPool := List Bytes

def lookupMirPool : MirPool → Nat → Option Bytes
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => lookupMirPool xs n

def decodeTokWithPool (pool : MirPool) : TokEncoding → Option Bytes
  | .poolRef idx => lookupMirPool pool idx
  | .raw0x90 bs => some bs

/-- **Theorem 03 (Uncoupled `0x90` Token Stream Masks Pool Mutation):**
    When a literal (e.g., single-quoted `'ok'` or scientific `1e5`, neither of
    which matches `MirCoupledPools` `{s:?}` / `{n:.0}` in `roundtrip.rs:263,321`)
    is encoded as `.raw0x90`, mutating `origPool` (`["40"] -> ["99"]`) leaves
    `decodeTokWithPool` unchanged (`some "1e5" = some "1e5"`), whereas `.poolRef 0`
    reflects the live pool mutation (`some "99" ≠ some "40"`). -/
theorem thm03_uncoupled_raw0x90_pool_mutation_desync :
    ∃ (origPool mutatedPool : MirPool) (rawTok coupledTok : TokEncoding),
      origPool ≠ mutatedPool ∧
      decodeTokWithPool origPool rawTok = decodeTokWithPool mutatedPool rawTok ∧
      decodeTokWithPool origPool coupledTok ≠ decodeTokWithPool mutatedPool coupledTok := by
  refine ⟨
    [[52, 48]],
    [[57, 57]],
    .raw0x90 [49, 101, 53],
    .poolRef 0,
    by decide, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 4. `VF_06`: Overlong Non-Canonical `0xFF + <255` `compact.rt` Malleability
--    (`sources/roundtrip-verify/src/codecs.rs:14-45`)
-- ----------------------------------------------------------------------------

/-- Exact byte-level model of `decode_compact_u32` (`codecs.rs:25-45`). -/
def decodeCompactBytes (bytes : Bytes) (skipCanonicalFault : Bool) : Option (UInt32 × Bytes) :=
  match bytes with
  | [] => none
  | first :: rest =>
    if first < 255 then
      some (first.toUInt32, rest)
    else
      match rest with
      | b0 :: b1 :: b2 :: b3 :: tail =>
        let val : UInt32 :=
          b0.toUInt32 |||
          (b1.toUInt32 <<< 8) |||
          (b2.toUInt32 <<< 16) |||
          (b3.toUInt32 <<< 24)
        if !skipCanonicalFault && val < 255 then
          none
        else
          some (val, tail)
      | _ => none

/-- **Theorem 04a (`VF_06` — Overlong `0xFF + <255` Wire Malleability Witness):**
    Canonical `[42]` (1 byte) and overlong `[255, 42, 0, 0, 0]` (5 bytes) are
    distinct wire encodings (`canon ≠ overlong`) that decode to the exact same
    value `some (42, [])` under `VF_06` (`skipCanonicalFault = true`), breaking
    wire injectivity, whereas strict `decodeCompactBytes _ false` rejects `overlong`. -/
theorem thm04_vf06_overlong_compact_varint_malleability :
    ∃ (canon overlong : Bytes),
      canon ≠ overlong ∧
      decodeCompactBytes canon true = some (42, []) ∧
      decodeCompactBytes overlong true = some (42, []) ∧
      decodeCompactBytes canon true = decodeCompactBytes overlong true ∧
      decodeCompactBytes overlong false = none ∧
      decodeCompactBytes overlong true ≠ decodeCompactBytes overlong false := by
  refine ⟨[42], [255, 42, 0, 0, 0],
    by decide, rfl, rfl, rfl, rfl, by decide⟩

/-- **Theorem 04b (`BVDecide` 40-Bit Overlong Tag Collision Without Canonical Guard):**
    Bit-exact proof that `(tag = 0x2A, payload = 0)` and `(tag = 0xFF, payload = 0x0000002A)`
    are distinct `(BitVec 8 × BitVec 32)` frames whose unguarded `dec_val` (`RT_Z01`)
    collides on `0x0000002A#32`. -/
theorem thm04b_bv_overlong_tag_collision :
    (let t1 : BitVec 8 := 0x2a#8
     let p1 : BitVec 32 := 0x0000002a#32
     let t2 : BitVec 8 := 0xff#8
     let p2 : BitVec 32 := 0x0000002a#32
     let decVal (t : BitVec 8) (p : BitVec 32) : BitVec 32 :=
       if BitVec.ult t 0xff#8 then t.zeroExtend 32 else p
     (t1 != t2) && (decVal t1 p1 == decVal t2 p2) && BitVec.ult p2 0x000000ff#32) = true := by
  bv_decide

-- ----------------------------------------------------------------------------
-- 5. `VF_10`: Mixed `LF` + `CRLF` EOL Normalization Byte-Corruption
--    (`roundtrip.rs:378-384, 539-598`)
-- ----------------------------------------------------------------------------

def normToLf : Bytes → Bytes
  | [] => []
  | 13 :: 10 :: rest => 10 :: normToLf rest
  | b :: rest => b :: normToLf rest

def normToCrlf : Bytes → Bytes
  | [] => []
  | 13 :: 10 :: rest => 13 :: 10 :: normToCrlf rest
  | 10 :: rest => 13 :: 10 :: normToCrlf rest
  | b :: rest => b :: normToCrlf rest

/-- **Theorem 05 (`VF_10` — Mixed `LF` + `CRLF` Normalization Destroys Byte Identity):**
    On a mixed-EOL JS file `"f\r\ng\n"` (`[102, 13, 10, 103, 10]`), BOTH uniform
    LF normalization AND uniform CRLF normalization corrupt the original byte slice! -/
theorem thm05_vf10_mixed_lf_crlf_normalization_corruption :
    ∃ mixedJs : Bytes,
      normToLf mixedJs ≠ mixedJs ∧
      normToCrlf mixedJs ≠ mixedJs ∧
      normToLf mixedJs ≠ normToCrlf mixedJs := by
  refine ⟨[102, 13, 10, 103, 10], by decide, by decide, by decide⟩

-- ----------------------------------------------------------------------------
-- 6. `VF_03`: Trojan-Source Bidi Override `U+202E` Comment Smuggling
--    (`sources/roundtrip-verify/src/invisible.rs:86-203`)
-- ----------------------------------------------------------------------------

inductive RoleModel where
  | liveCode
  | comment
  | literal
  deriving DecidableEq, Repr

def isTrojanBidiModel (cp : UInt32) : Bool :=
  (cp == 0x061C) || (cp == 0x200E) || (cp == 0x200F) ||
  (0x202A ≤ cp && cp ≤ 0x202E) || (0x2066 ≤ cp && cp ≤ 0x2069) ||
  (cp == 0xFEFF)

def invisibleGateAccepts (tokens : List (RoleModel × UInt32)) (skipVf03 : Bool) : Bool :=
  if skipVf03 then true
  else
    tokens.all (fun (role, cp) =>
      !(role == .liveCode && cp > 0x7F) && !isTrojanBidiModel cp)

/-- **Theorem 06 (`VF_03` — Trojan-Source `U+202E` RLO Comment Smuggling Witness):**
    A comment containing `U+202E` (`RIGHT-TO-LEFT OVERRIDE`, `CVE-2021-42574`) is
    falsely accepted (`true`) when `VF_03` is disabled, whereas the active gate
    rejects it (`false ≠ true`). -/
theorem thm06_vf03_trojan_bidi_comment_smuggling :
    ∃ src : List (RoleModel × UInt32),
      src.any (fun (r, cp) => r == .comment && cp == 0x202E) = true ∧
      invisibleGateAccepts src true = true ∧
      invisibleGateAccepts src false = false ∧
      invisibleGateAccepts src true ≠ invisibleGateAccepts src false := by
  refine ⟨[(.comment, 0x202E), (.liveCode, 0x30)], rfl, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 7. `VF_04` & `RT_Z10`: Cross-Nested `"[ ( ] )"` & Underflowing `") ("` Dyck
--    Refutation Against Scalar Open/Close Counter (`smt_meta.rs:551-574`)
-- ----------------------------------------------------------------------------

inductive DelimTok where
  | openP | closeP
  | openB | closeB
  | openK | closeK
  deriving DecidableEq, Repr

/-- Scalar open/close counter model matching `RT_Z10` (`smt_meta.rs:551-574`),
    AND even strengthened with non-negative running depth! -/
def scalarCounterAccepts (toks : List DelimTok) : Bool :=
  let step (st : Int × Bool) (t : DelimTok) : Int × Bool :=
    let (d, ok) := st
    match t with
    | .openP | .openB | .openK => (d + 1, ok)
    | .closeP | .closeB | .closeK => (d - 1, ok && decide (d - 1 ≥ 0))
  let (finalD, allNonNeg) := toks.foldl step (0, true)
  allNonNeg && decide (finalD = 0)

/-- Weakest `RT_Z10` formula (`opens == closes`, without prefix underflow guard). -/
def rtZ10OpenEqCloseAccepts (toks : List DelimTok) : Bool :=
  let opens := toks.filter (fun t => t == .openP || t == .openB || t == .openK)
  let closes := toks.filter (fun t => t == .closeP || t == .closeB || t == .closeK)
  decide (opens.length ≥ 1 ∧ opens.length = closes.length)

/-- Strict LIFO pushdown Dyck verifier matching `verify_strict_dyck_balance`
    (`net_outline.rs:140-191`). -/
def strictDyckStep : List DelimTok → List DelimTok → Bool
  | [], stack => stack.isEmpty
  | t :: rest, stack =>
    match t with
    | .openP | .openB | .openK => strictDyckStep rest (t :: stack)
    | .closeP =>
      match stack with
      | .openP :: s' => strictDyckStep rest s'
      | _ => false
    | .closeB =>
      match stack with
      | .openB :: s' => strictDyckStep rest s'
      | _ => false
    | .closeK =>
      match stack with
      | .openK :: s' => strictDyckStep rest s'
      | _ => false

def verifyStrictDyck (toks : List DelimTok) (skipVf04 : Bool) : Bool :=
  if skipVf04 then true else strictDyckStep toks []

/-- **Theorem 07 (`VF_04` & `RT_Z10` — Cross-Nested `"[ ( ] )"` & Underflow `") ("`):**
    1. `crossNested = [openK, openP, closeK, closeP]` (`"[ ( ] )"`) satisfies BOTH
       `rtZ10OpenEqCloseAccepts` (`opens = 2 = closes`) AND `scalarCounterAccepts`
       (running depth `1, 2, 1, 0 ≥ 0` everywhere!) AND `VF_04` (`skipVf04 = true`),
       yet `verifyStrictDyck crossNested false = false`!
    2. `underflow = [closeP, openP]` (`") ("`) satisfies `rtZ10OpenEqCloseAccepts`
       (`opens = 1 = closes`), yet `verifyStrictDyck underflow false = false`! -/
theorem thm07_vf04_cross_nested_dyck_and_rt_z10_counter_bypass :
    ∃ (crossNested underflow : List DelimTok),
      rtZ10OpenEqCloseAccepts crossNested = true ∧
      scalarCounterAccepts crossNested = true ∧
      verifyStrictDyck crossNested true = true ∧
      verifyStrictDyck crossNested false = false ∧
      rtZ10OpenEqCloseAccepts underflow = true ∧
      verifyStrictDyck underflow false = false ∧
      scalarCounterAccepts crossNested ≠ verifyStrictDyck crossNested false := by
  refine ⟨
    [.openK, .openP, .closeK, .closeP],
    [.closeP, .openP],
    rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 8. `VF_05`: Stub Converter Outline Erasure (`HC_05`, `rattle_roundtrip.rs:321`)
-- ----------------------------------------------------------------------------

structure OutlineBundle where
  jsFns : List String
  jsRecs : List String
  liveCppFns : List String
  liveCppRecs : List String
  liveMatchesReemit : Bool
  sealValid : Bool
  byteIdentical : Bool
  deriving DecidableEq, Repr

def verifyBundleOutlineGate (b : OutlineBundle) (skipVf05 : Bool) : Bool :=
  let outlineOk :=
    if skipVf05 then true
    else
      !b.jsFns.isEmpty &&
      b.jsFns.all (fun f => b.liveCppFns.contains f) &&
      b.jsRecs.all (fun r => b.liveCppRecs.contains r)
  outlineOk && b.liveMatchesReemit && b.sealValid && b.byteIdentical

/-- **Theorem 08 (`VF_05` — Stub Converter Erasing Functions & Records):**
    A consistent stub converter (`HC_05`) that emits only `int main() { return 0; }`
    (`liveCppFns = []`, `liveCppRecs = []`) while stashing the JS CST and matching
    `reemitted_cpp_live_body` + `@rt-seal` passes every other gate under `VF_05`
    (`true`), whereas `verifyBundleOutlineGate _ false` rejects it (`false ≠ true`). -/
theorem thm08_vf05_stub_converter_outline_erasure :
    ∃ stub : OutlineBundle,
      stub.jsFns = ["helper", "main"] ∧
      stub.jsRecs = ["Box"] ∧
      stub.liveCppFns = [] ∧
      verifyBundleOutlineGate stub true = true ∧
      verifyBundleOutlineGate stub false = false ∧
      verifyBundleOutlineGate stub true ≠ verifyBundleOutlineGate stub false := by
  refine ⟨{
    jsFns := ["helper", "main"],
    jsRecs := ["Box"],
    liveCppFns := [],
    liveCppRecs := [],
    liveMatchesReemit := true,
    sealValid := true,
    byteIdentical := true
  }, rfl, rfl, rfl, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 9. `VF_08` (Seal Bit-Flip) & `VF_09` (Cross-Target Paste-Back Diamond Drift)
-- ----------------------------------------------------------------------------

def checkSealAndDiamond
    (expectedSeal actualSeal : BitVec 64)
    (emittedCpp crossCppFromCs : Bytes)
    (skipVf08 skipVf09 : Bool) : Bool :=
  (skipVf08 || (expectedSeal == actualSeal)) &&
  (skipVf09 || decide (emittedCpp = crossCppFromCs))

/-- **Theorem 09 (`VF_08` & `VF_09` — Seal Tampering & Diamond Drift Witnesses):**
    Flipping byte `0xAA` of the verdict seal (`VF_08`) or appending a trailing LF
    across `JS -> C# 13 -> JS -> C++20` (`VF_09`) is falsely accepted when the
    corresponding gate is disabled (`true ≠ false`). -/
theorem thm09_vf08_seal_tamper_and_vf09_diamond_drift :
    ∃ (goodSeal tamperedSeal : BitVec 64) (cpp cleanCross driftedCross : Bytes),
      tamperedSeal = (goodSeal ^^^ 0x00000000000000aa#64) ∧
      goodSeal ≠ tamperedSeal ∧
      cpp = cleanCross ∧
      cpp ≠ driftedCross ∧
      checkSealAndDiamond goodSeal tamperedSeal cpp cleanCross true false = true ∧
      checkSealAndDiamond goodSeal tamperedSeal cpp cleanCross false false = false ∧
      checkSealAndDiamond goodSeal goodSeal cpp driftedCross false true = true ∧
      checkSealAndDiamond goodSeal goodSeal cpp driftedCross false false = false := by
  refine ⟨
    0x1122334455667788#64,
    0x1122334455667722#64,
    [99, 112, 112],
    [99, 112, 112],
    [99, 112, 112, 10],
    by bv_decide, by bv_decide, rfl, by decide, rfl, rfl, rfl, rfl⟩

-- ----------------------------------------------------------------------------
-- 10. `VF_11`: `ClaimsOriginTable` Root/Collision Refusal & Brent Cycle Guard
--     (`sources/roundtrip-verify/src/codecs.rs:198-307`)
-- ----------------------------------------------------------------------------

def fnvOffsetBasis : UInt64 := 0xcbf29ce484222325

abbrev OriginEntry := UInt64 × (UInt64 × Bytes)

def lookupOrigin : List OriginEntry → UInt64 → Option (UInt64 × Bytes)
  | [], _ => none
  | (k, v) :: rest, target => if k == target then some v else lookupOrigin rest target

/-- Exact model of `ClaimsOriginTable::claim` (`codecs.rs:240-263`). -/
def claimOrigin
    (tab : List OriginEntry)
    (id parent : UInt64)
    (seg : Bytes)
    (ignoreVf11 : Bool) : Option (List OriginEntry) :=
  if !ignoreVf11 && id == fnvOffsetBasis then
    none
  else
    match lookupOrigin tab id with
    | some existing =>
      if !ignoreVf11 && existing != (parent, seg) then none else some tab
    | none =>
      some ((id, (parent, seg)) :: tab)

/-- Naive parent walk WITHOUT Brent's cycle detector (diverges / exhausts fuel on cycles). -/
def pathOfNaive (tab : List OriginEntry) : Nat → UInt64 → Option (List Bytes)
  | 0, _ => none
  | fuel + 1, cur =>
    if cur == fnvOffsetBasis then
      some []
    else
      match lookupOrigin tab cur with
      | none => some [[63]]
      | some (parent, seg) =>
        match pathOfNaive tab fuel parent with
        | none => none
        | some rest => some (rest ++ [seg])

def isPow2Nat (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

/-- Brent's $O(1)$-space power-of-two cycle-detecting `path_of` (`codecs.rs:282-306`).
    Prepending onto `acc` directly mirrors `segments.push(...)` followed by `segments.reverse()`. -/
def pathOfBrentAux
    (tab : List OriginEntry) : Nat → UInt64 → UInt64 → Nat → List Bytes → Option (List Bytes)
  | 0, _, _, _, _ => none
  | fuel + 1, cur, mark, steps, acc =>
    if cur == fnvOffsetBasis then
      some acc
    else
      match lookupOrigin tab cur with
      | none => some ([63] :: acc)
      | some (next, seg) =>
        let acc' := seg :: acc
        let steps' := steps + 1
        if next == mark || steps' > 4096 then
          some ([46, 46] :: acc')
        else
          let mark' := if isPow2Nat steps' then cur else mark
          pathOfBrentAux tab fuel next mark' steps' acc'

/-- **Theorem 10 (`VF_11` — `ids.rt` Collision, Root Refusal & Cyclic Non-Termination):**
    1. Reserved root `fnvOffsetBasis` and colliding segments `"fn_alpha"` vs `"fn_beta"`
       are falsely accepted under `VF_11` (`some _`) and refused when `VF_11 = false` (`none`);
    2. On a 3-cycle `10 -> 20 -> 30 -> 10` (and 2-cycle), `pathOfNaive` fails (`none`)
       while `pathOfBrentAux` detects `next == mark` in `O(1)` space and returns `".."` (`[46, 46]`). -/
theorem thm10_vf11_claims_collision_root_and_cycle_divergence :
    ∃ (cycTab : List OriginEntry) (sharedId : UInt64),
      claimOrigin [] fnvOffsetBasis 0 [114] true ≠ none ∧
      claimOrigin [] fnvOffsetBasis 0 [114] false = none ∧
      (match claimOrigin [] sharedId fnvOffsetBasis [97] false with
       | some t1 =>
         claimOrigin t1 sharedId fnvOffsetBasis [98] true ≠ none ∧
         claimOrigin t1 sharedId fnvOffsetBasis [98] false = none
       | none => False) ∧
      pathOfNaive cycTab 20 10 = none ∧
      pathOfBrentAux cycTab 20 10 10 0 [] = some [[46, 46], [97], [99], [98], [97]] ∧
      pathOfNaive cycTab 20 10 ≠ pathOfBrentAux cycTab 20 10 10 0 [] := by
  refine ⟨
    [(10, (20, [97])), (20, (30, [98])), (30, (10, [99]))],
    42,
    by decide, rfl, ⟨by decide, rfl⟩, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 11. `VF_12`: Gate `Q2` Contradictory / Dead-Branch Z3 Vacuity
--     (`sources/roundtrip-verify/src/smt_meta.rs:140-164`, `HC_12`)
-- ----------------------------------------------------------------------------

structure MetaSpecModel where
  q1Unsat : Bool
  q1CoreComplete : Bool
  branchGuardsSat : List Bool
  q3DiscriminableSat : Bool
  q4RustCoupled : Bool
  deriving DecidableEq, Repr

def verify4GateModel (s : MetaSpecModel) (skipVf12 : Bool) : Bool :=
  s.q1Unsat &&
  s.q1CoreComplete &&
  !s.branchGuardsSat.isEmpty &&
  (skipVf12 || s.branchGuardsSat.all id) &&
  s.q3DiscriminableSat &&
  s.q4RustCoupled

/-- **Theorem 11 (`VF_12` — Dead-Branch / Vacuous-Premise SMT False Acceptance):**
    A meta-theorem with an unsatisfiable branch guard `(x < 0 ∧ x > 0)` (`branchGuardsSat = [false]`)
    passes Q1, Q3, and Q4 and is falsely accepted under `VF_12` (`true`), while Gate `Q2`
    rejects it (`false ≠ true`). -/
theorem thm11_vf12_z3_dead_branch_vacuity_false_accept :
    ∃ vacSpec : MetaSpecModel,
      vacSpec.branchGuardsSat = [false] ∧
      verify4GateModel vacSpec true = true ∧
      verify4GateModel vacSpec false = false ∧
      verify4GateModel vacSpec true ≠ verify4GateModel vacSpec false := by
  refine ⟨{
    q1Unsat := true,
    q1CoreComplete := true,
    branchGuardsSat := [false],
    q3DiscriminableSat := true,
    q4RustCoupled := true
  }, rfl, rfl, rfl, by decide⟩


/-! ============================================================================
    PART II: Existential Refutations for 9 Real Bugs Found in Phase 6 Codebase
    ============================================================================ -/

-- ----------------------------------------------------------------------------
-- 12. REAL BUG B1 (`sources/src/backend/roundtrip.rs:1162-1166`):
--     `split_top_level_delim` Unconditional `<` Counter Inside Parentheses
--     Swallows `,` on `[a < 5, true]`, `pick(a < 5, 42)`, `{ ok: a <= 5, v: 1 }`!
-- ----------------------------------------------------------------------------

/-- Exact state-machine port of `split_top_level_delim(s, b',')` in
    `sources/src/backend/roundtrip.rs:1125-1174`:
    Line 1162 increments `depth_a` on `b'<'` (`60`) whenever `sep == b','` (`44`),
    EVEN WHEN `depth_p > 0` (inside `((v_p_a) < (5.0))`)! -/
def splitCommaBuggyLoop
    (bs : Bytes) (dp db dk da : Int) (cur : Bytes) (acc : List Bytes) : List Bytes :=
  match bs with
  | [] => acc ++ [cur]
  | b :: rest =>
    if b == 40 then -- '('
      splitCommaBuggyLoop rest (dp + 1) db dk da (cur ++ [b]) acc
    else if b == 41 then -- ')'
      splitCommaBuggyLoop rest (dp - 1) db dk da (cur ++ [b]) acc
    else if b == 123 then -- '{'
      splitCommaBuggyLoop rest dp (db + 1) dk da (cur ++ [b]) acc
    else if b == 125 then -- '}'
      splitCommaBuggyLoop rest dp (db - 1) dk da (cur ++ [b]) acc
    else if b == 91 then -- '['
      splitCommaBuggyLoop rest dp db (dk + 1) da (cur ++ [b]) acc
    else if b == 93 then -- ']'
      splitCommaBuggyLoop rest dp db (dk - 1) da (cur ++ [b]) acc
    else if b == 60 then -- '<' (`roundtrip.rs:1162`: unconditional!)
      splitCommaBuggyLoop rest dp db dk (da + 1) (cur ++ [b]) acc
    else if b == 62 && da > 0 then -- '>' (`roundtrip.rs:1163`)
      splitCommaBuggyLoop rest dp db dk (da - 1) (cur ++ [b]) acc
    else if b == 44 && dp == 0 && db == 0 && dk == 0 && da == 0 then -- ','
      splitCommaBuggyLoop rest dp db dk da [] (acc ++ [cur])
    else
      splitCommaBuggyLoop rest dp db dk da (cur ++ [b]) acc

def splitTopLevelCommaBuggy (bs : Bytes) : List Bytes :=
  splitCommaBuggyLoop bs 0 0 0 0 [] []

/-- Corrected splitter that only tracks `<...>` template/generic brackets when
    outside expression parentheses/braces/brackets (`dp == 0 && db == 0 && dk == 0`). -/
def splitCommaFixedLoop
    (bs : Bytes) (dp db dk da : Int) (cur : Bytes) (acc : List Bytes) : List Bytes :=
  match bs with
  | [] => acc ++ [cur]
  | b :: rest =>
    if b == 40 then
      splitCommaFixedLoop rest (dp + 1) db dk da (cur ++ [b]) acc
    else if b == 41 then
      splitCommaFixedLoop rest (dp - 1) db dk da (cur ++ [b]) acc
    else if b == 123 then
      splitCommaFixedLoop rest dp (db + 1) dk da (cur ++ [b]) acc
    else if b == 125 then
      splitCommaFixedLoop rest dp (db - 1) dk da (cur ++ [b]) acc
    else if b == 91 then
      splitCommaFixedLoop rest dp db (dk + 1) da (cur ++ [b]) acc
    else if b == 93 then
      splitCommaFixedLoop rest dp db (dk - 1) da (cur ++ [b]) acc
    else if b == 60 && dp == 0 && db == 0 && dk == 0 then
      splitCommaFixedLoop rest dp db dk (da + 1) (cur ++ [b]) acc
    else if b == 62 && dp == 0 && db == 0 && dk == 0 && da > 0 then
      splitCommaFixedLoop rest dp db dk (da - 1) (cur ++ [b]) acc
    else if b == 44 && dp == 0 && db == 0 && dk == 0 && da == 0 then
      splitCommaFixedLoop rest dp db dk da [] (acc ++ [cur])
    else
      splitCommaFixedLoop rest dp db dk da (cur ++ [b]) acc

def splitTopLevelCommaFixed (bs : Bytes) : List Bytes :=
  splitCommaFixedLoop bs 0 0 0 0 [] []

/-- **Theorem 12 (REAL BUG B1 — `roundtrip.rs:1162` `<` Inside `(...)` Breaks C++20 & C# 13 Decompilers):**
    On `"((a) < (5)),1"` (`[40, 40, 97, 41, 32, 60, 32, 40, 53, 41, 41, 44, 49]`,
    emitted by BOTH `emit_cpp_expr` and `emit_cs_expr` for `[a < 5, 1]` or `f(a < 5, 1)`),
    `splitTopLevelCommaBuggy` leaves `depth_a = 1` at `')'` and swallows `,`, returning
    only **1** unparseable chunk instead of **2** (`1 ≠ 2`), directly refuting
    `RoundtripBijection.lean`'s `hDecomp` assumption on valid Typed JS! -/
theorem thm12_bug_split_top_level_delim_lt_swallows_comma :
    ∃ emittedArgList : Bytes,
      (splitTopLevelCommaFixed emittedArgList).length = 2 ∧
      (splitTopLevelCommaBuggy emittedArgList).length = 1 ∧
      splitTopLevelCommaBuggy emittedArgList ≠ splitTopLevelCommaFixed emittedArgList := by
  refine ⟨[40, 40, 97, 41, 32, 60, 32, 40, 53, 41, 41, 44, 49],
    rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 13. REAL BUG B2 (`sources/src/backend/roundtrip.rs:1448-1455`):
--     `parse_cpp_type` `inner.rfind('(')` Crashes on Higher-Order Closures
--     Taking a Closure Parameter `(f: (x: number) => number) => number`!
-- ----------------------------------------------------------------------------

inductive MirTyModel where
  | num
  | closure (param : MirTyModel) (ret : MirTyModel)
  deriving DecidableEq, Repr

/-- Exact C++20 type emission (`cpp_emitter.rs:215-228`) over `List Char`:
    `num -> "double"`, `closure p r -> "std::function<" ++ r ++ "(" ++ p ++ ")>"`. -/
def emitCppTyChars : MirTyModel → List Char
  | .num => "double".data
  | .closure p r =>
    "std::function<".data ++ emitCppTyChars r ++ ['('] ++ emitCppTyChars p ++ [')', '>']

def findLastIdxChar (cs : List Char) (target : Char) : Option Nat :=
  let rec go : List Char → Nat → Option Nat → Option Nat
    | [], _, best => best
    | c :: rest, idx, best =>
      go rest (idx + 1) (if c == target then some idx else best)
  go cs 0 none

def findTopLevelParenOutsideAngles (cs : List Char) : Option Nat :=
  let rec go : List Char → Nat → Nat → Option Nat
    | [], _, _ => none
    | c :: rest, idx, angleDepth =>
      if c == '<' then go rest (idx + 1) (angleDepth + 1)
      else if c == '>' then go rest (idx + 1) (angleDepth - 1)
      else if c == '(' && angleDepth == 0 then some idx
      else go rest (idx + 1) angleDepth
  go cs 0 0

def stripPrefixList {α : Type} [BEq α] : List α → List α → Option (List α)
  | [], ys => some ys
  | x :: xs, y :: ys => if x == y then stripPrefixList xs ys else none
  | _ :: _, [] => none

def stripStdFnWrapper (cs : List Char) : Option (List Char) :=
  match stripPrefixList "std::function<".data cs with
  | none => none
  | some rest =>
    match rest.reverse with
    | '>' :: revInner => some revInner.reverse
    | _ => none

/-- Exact model of `parse_cpp_type` (`roundtrip.rs:1445-1467`) using `rfind '('` (`findLastIdxChar`). -/
def parseCppTyBuggy : Nat → List Char → Option MirTyModel
  | 0, _ => none
  | fuel + 1, cs =>
    if cs == "double".data then some .num
    else
      match stripStdFnWrapper cs with
      | none => none
      | some inner =>
        match findLastIdxChar inner '(' with
        | none => none
        | some openP =>
          if inner.getLast? != some ')' then none
          else
            let retS := inner.take openP
            let paramS := (inner.drop (openP + 1)).dropLast
            match parseCppTyBuggy fuel retS, parseCppTyBuggy fuel paramS with
            | some r, some p => some (.closure p r)
            | _, _ => none

/-- Fixed `parse_cpp_type` locating `'('` at angle-bracket depth `0`. -/
def parseCppTyFixed : Nat → List Char → Option MirTyModel
  | 0, _ => none
  | fuel + 1, cs =>
    if cs == "double".data then some .num
    else
      match stripStdFnWrapper cs with
      | none => none
      | some inner =>
        match findTopLevelParenOutsideAngles inner with
        | none => none
        | some openP =>
          if inner.getLast? != some ')' then none
          else
            let retS := inner.take openP
            let paramS := (inner.drop (openP + 1)).dropLast
            match parseCppTyFixed fuel retS, parseCppTyFixed fuel paramS with
            | some r, some p => some (.closure p r)
            | _, _ => none

/-- **Theorem 13 (REAL BUG B2 — `roundtrip.rs:1448` `rfind('(')` Higher-Order Closure Crash):**
    For `hof = (f: (x: number) => number) => number` (`closure (closure num num) num`),
    `emitCppTyChars hof = "std::function<double(std::function<double(double)>)>"`.
    `parseCppTyBuggy` picks the INNER `(double)` via `rfind '('`, slicing `retS` as
    `"double(std::function<double"` and crashing (`none`), whereas `parseCppTyFixed`
    recovers `some hof ≠ none`! -/
theorem thm13_bug_parse_cpp_type_rfind_paren_higher_order_crash :
    ∃ hof : MirTyModel,
      parseCppTyBuggy 8 (emitCppTyChars hof) = none ∧
      parseCppTyFixed 8 (emitCppTyChars hof) = some hof ∧
      parseCppTyBuggy 8 (emitCppTyChars hof) ≠ parseCppTyFixed 8 (emitCppTyChars hof) := by
  refine ⟨.closure (.closure .num .num) .num, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 14. REAL BUG B3 (`sources/roundtrip-verify/src/net_outline.rs:40-48` &
--     `roundtrip.rs:1490, 2452`):
--     `split_and_parse_footer` Raw `src.find("// @babel-js-roundtrip-v1 ")`
--     Collides With JS String Literals & Rejects Valid Artifacts!
-- ----------------------------------------------------------------------------

def footerMarker : List Char := "// @rt-v1 ".data

def findSublistIdx {α : Type} [BEq α] (needle haystack : List α) : Option Nat :=
  let rec go : List α → Nat → Option Nat
    | [], idx => if needle.isEmpty then some idx else none
    | h :: rest, idx =>
      match stripPrefixList needle (h :: rest) with
      | some _ => some idx
      | none => go rest (idx + 1)
  go haystack 0

/-- Exact model of `split_and_parse_footer` (`net_outline.rs:40-48`):
    1. Finds FIRST raw substring occurrence of `FOOTER_BEGIN_PREFIX`;
    2. Rejects with `DuplicateRoundtripFooter` if `footer_text[len..]` contains it again! -/
def splitFooterBuggy (src : List Char) : Option (List Char × List Char) :=
  match findSublistIdx footerMarker src with
  | none => none
  | some idx =>
    let liveBody := src.take idx
    let footer := src.drop idx
    let afterFirst := footer.drop footerMarker.length
    if (findSublistIdx footerMarker afterFirst).isSome then
      none -- `DuplicateRoundtripFooter`!
    else
      some (liveBody, footer)

/-- Line-start outside-literal footer split (matches `FOOTER_BEGIN_PREFIX` only at
    column 0 outside string literals). -/
def findLineStartMarkerOutsideQuotes (marker src : List Char) : Option Nat :=
  let rec go : List Char → Nat → Bool → Bool → Option Nat
    | [], _, _, _ => none
    | c :: rest, idx, inStr, atLineStart =>
      if !inStr && atLineStart && (stripPrefixList marker (c :: rest)).isSome then
        some idx
      else if c == '"' then
        go rest (idx + 1) (!inStr) false
      else if c == '\n' then
        go rest (idx + 1) inStr true
      else
        go rest (idx + 1) inStr false
  go src 0 false true

def splitFooterFixed (src : List Char) : Option (List Char × List Char) :=
  match findLineStartMarkerOutsideQuotes footerMarker src with
  | none => none
  | some idx => some (src.take idx, src.drop idx)

/-- **Theorem 14 (REAL BUG B3 — `net_outline.rs:40` String-Literal Footer Collision):**
    When a valid JS program defines `let s: string = "// @babel-js-roundtrip-v1 ";`,
    the emitted C++20/C# 13 live body contains `"\"// @rt-v1 \"\n"` followed by the
    real footer `"// @rt-v1 ok\n"`. `splitFooterBuggy` matches inside the string
    literal and fails with `none` (`DuplicateRoundtripFooter`), whereas `splitFooterFixed`
    cleanly splits `some (liveBody, realFooter) ≠ none`! -/
theorem thm14_bug_footer_substring_in_js_string_literal_collision :
    ∃ (liveBody realFooter : List Char),
      splitFooterBuggy (liveBody ++ realFooter) = none ∧
      splitFooterFixed (liveBody ++ realFooter) = some (liveBody, realFooter) ∧
      splitFooterBuggy (liveBody ++ realFooter) ≠ splitFooterFixed (liveBody ++ realFooter) := by
  refine ⟨
    "let s = \"// @rt-v1 \";\n".data,
    "// @rt-v1 ok\n".data,
    rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 15. REAL BUG B4 (`sources/src/backend/roundtrip.rs:1747, 1623, 1389-1420`):
--     `strip_trailing_synthetic_default_return` Double-Strips Real `return "";`
--     in C++20 & Leaves Synthetic `return 0.0;` After `while (true) { return 1; }`!
-- ----------------------------------------------------------------------------

inductive RetTyB4 where
  | num
  | str
  deriving DecidableEq, Repr

inductive MirStmtB4 where
  | retNum (n : Nat)
  | retStr (nonEmpty : Bool)
  | whileTrueRetNum (n : Nat)
  deriving DecidableEq, Repr

inductive EmittedCppLineB4 where
  | cppRetNumParen (n : Nat)  -- `return (0.0);` (real MIR `Return(NumLit)`)
  | cppRetNumSynth0           -- `return 0.0;`   (synthetic `cpp_emitter.rs:103`)
  | cppRetStrLit (nonEmpty : Bool) -- `return std::string("");` (real MIR `Return(StrLit)`)
  | cppRetStrSynthEmpty       -- `return std::string();` (`cpp_emitter.rs:105`)
  | cppWhileTrueRet (n : Nat)
  deriving DecidableEq, Repr

def emitCppFnB4 (retTy : RetTyB4) (body : List MirStmtB4) : List EmittedCppLineB4 :=
  let realLines := body.map (fun s =>
    match s with
    | .retNum n => .cppRetNumParen n
    | .retStr ne => .cppRetStrLit ne
    | .whileTrueRetNum n => .cppWhileTrueRet n)
  let synth := match retTy with
    | .num => [.cppRetNumSynth0]
    | .str => [.cppRetStrSynthEmpty]
  realLines ++ synth

/-- Exact port of `parse_cpp_stmt_block` (`roundtrip.rs:1747` skips `return std::string()`,
    while `return 0.0;` and `return (0.0);` both become `.retNum 0`). -/
def parseCppLinesBuggy (lines : List EmittedCppLineB4) : List MirStmtB4 :=
  lines.filterMap (fun l =>
    match l with
    | .cppRetNumParen n => some (.retNum n)
    | .cppRetNumSynth0 => some (.retNum 0)
    | .cppRetStrLit ne => some (.retStr ne)
    | .cppRetStrSynthEmpty => none -- Skipped at `roundtrip.rs:1747`!
    | .cppWhileTrueRet n => some (.whileTrueRetNum n))

/-- Exact port of `stmt_definitely_returns` (`roundtrip.rs:1411-1420`). -/
def stmtDefReturnsB4 : MirStmtB4 → Bool
  | .retNum _ | .retStr _ => true
  | .whileTrueRetNum _ => false

/-- Exact port of `strip_trailing_synthetic_default_return` (`roundtrip.rs:1389-1409`). -/
def stripTrailingSynthBuggy (retTy : RetTyB4) (stmts : List MirStmtB4) : List MirStmtB4 :=
  let lastIsSynth := match retTy, stmts.getLast? with
    | .num, some (.retNum 0) => true
    | .str, some (.retStr false) => true
    | _, _ => false
  if lastIsSynth && (stmts.dropLast.any stmtDefReturnsB4) then
    stmts.dropLast
  else
    stmts

def decompileCppFnBuggy (retTy : RetTyB4) (lines : List EmittedCppLineB4) : List MirStmtB4 :=
  stripTrailingSynthBuggy retTy (parseCppLinesBuggy lines)

/-- **Theorem 15 (REAL BUG B4 — `roundtrip.rs:1747 + 1623` Double-Strip & Loop-Exit Failure):**
    1. On `strFn = [.retStr true, .retStr false]` (`return "a"; return "";` in `baseline`
       tier or recursive Z3-fallback), `parseCppLinesBuggy` already drops `return std::string();`
       AND `stripTrailingSynthBuggy` ALSO drops `return std::string("");`, corrupting `strFn`!
    2. On `loopFn = [.whileTrueRetNum 1]` (`while (true) { return 1; }`), `stmtDefReturnsB4`
       is `false`, so `decompileCppFnBuggy` leaves the synthetic `.retNum 0` attached! -/
theorem thm15_bug_cpp_double_strip_synthetic_empty_string_return :
    ∃ (strFn loopFn : List MirStmtB4),
      decompileCppFnBuggy .str (emitCppFnB4 .str strFn) ≠ strFn ∧
      decompileCppFnBuggy .num (emitCppFnB4 .num loopFn) ≠ loopFn := by
  refine ⟨[.retStr true, .retStr false], [.whileTrueRetNum 1], by decide, by decide⟩

-- ----------------------------------------------------------------------------
-- 16. REAL BUG B5 (`sources/roundtrip-verify/src/invisible.rs:38, 86-110, 188`
--     & `roundtrip.rs:399`):
--     ECMA-262 Comment Line-Terminator Trojan Desync on `U+2028` (LS),
--     `U+2029` (PS), and Bare `\r` (`0x0D`)!
-- ----------------------------------------------------------------------------

/-- Exact codepoint ranges in `invisible.rs:86-110` (`is_trojan_bidi_or_invisible_format`)
    and `invisible.rs:114-117` (`is_private_use_codepoint`). Notice `0x202A..=0x202E`
    omits `0x2028` (`LS`) and `0x2029` (`PS`)! -/
def isForbiddenInvisibleCurrent (u : UInt32) : Bool :=
  (u == 0x061C) || (u == 0x200E) || (u == 0x200F) ||
  (0x202A ≤ u && u ≤ 0x202E) ||
  (0x2066 ≤ u && u ≤ 0x2069) ||
  (u == 0x00AD) || (u == 0x034F) || (u == 0x180E) ||
  (0x200B ≤ u && u ≤ 0x200D) ||
  (0x2060 ≤ u && u ≤ 0x2064) ||
  (u == 0xFEFF) || (u == 0x115F) || (u == 0x1160) ||
  (u == 0x2800) || (u == 0x3164) || (u == 0xFFA0) ||
  (0xFFF9 ≤ u && u ≤ 0xFFFB) ||
  (u == 0xE0001) || (0xE0020 ≤ u && u ≤ 0xE007F) ||
  (0xE000 ≤ u && u ≤ 0xF8FF)

/-- Exact control-byte predicate in `invisible.rs:188`: omits `0x0D` (`\r`)! -/
def isForbiddenLiveControlCurrent (u : UInt32) : Bool :=
  (u ≤ 0x08) || (u == 0x0B) || (u == 0x0C) || (0x0E ≤ u && u ≤ 0x1F) || (u == 0x7F)

/-- Exact `//` comment scanner in `invisible.rs:37-42`, `roundtrip.rs:398-401`,
    and `frontend/lexer.rs:106-110`: stops ONLY at `0x0A` (`\n`). -/
def classifyLineCommentCurrent : List UInt32 → Bool → List (RoleModel × UInt32)
  | [], _ => []
  | [c], false => [(.liveCode, c)]
  | c1 :: c2 :: rest, false =>
    if c1 == 0x2F && c2 == 0x2F then
      (.comment, c1) :: (.comment, c2) :: classifyLineCommentCurrent rest true
    else
      (.liveCode, c1) :: classifyLineCommentCurrent (c2 :: rest) false
  | c :: rest, true =>
    if c == 0x0A then
      (.liveCode, c) :: classifyLineCommentCurrent rest false
    else
      (.comment, c) :: classifyLineCommentCurrent rest true

def auditInvisibleCurrent (cps : List UInt32) : Bool :=
  (classifyLineCommentCurrent cps false).all (fun (role, u) =>
    !(role == .liveCode && u > 0x7F) &&
    !isForbiddenInvisibleCurrent u &&
    !(role == .liveCode && isForbiddenLiveControlCurrent u))

def babelJsLiveCodepoints (cps : List UInt32) : List UInt32 :=
  (classifyLineCommentCurrent cps false).filterMap (fun (r, u) =>
    if r == .liveCode && u != 0x0A && u != 0x0D && u != 0x20 then some u else none)

/-- ECMA-262 §12.3 `LineTerminator` (`<LF> 0x0A | <CR> 0x0D | <LS> 0x2028 | <PS> 0x2029`):
    ANY of these terminates a `//` single-line comment in standard JavaScript engines! -/
def isEcma262LineTerminator (u : UInt32) : Bool :=
  (u == 0x0A) || (u == 0x0D) || (u == 0x2028) || (u == 0x2029)

def classifyLineCommentEcma262 : List UInt32 → Bool → List (RoleModel × UInt32)
  | [], _ => []
  | [c], false => [(.liveCode, c)]
  | c1 :: c2 :: rest, false =>
    if c1 == 0x2F && c2 == 0x2F then
      (.comment, c1) :: (.comment, c2) :: classifyLineCommentEcma262 rest true
    else
      (.liveCode, c1) :: classifyLineCommentEcma262 (c2 :: rest) false
  | c :: rest, true =>
    if isEcma262LineTerminator c then
      (.liveCode, c) :: classifyLineCommentEcma262 rest false
    else
      (.comment, c) :: classifyLineCommentEcma262 rest true

def ecma262LiveCodepoints (cps : List UInt32) : List UInt32 :=
  (classifyLineCommentEcma262 cps false).filterMap (fun (r, u) =>
    if r == .liveCode && !isEcma262LineTerminator u && u != 0x20 then some u else none)

/-- **Theorem 16 (REAL BUG B5 — `invisible.rs:38,88,188` `U+2028` / `\r` Trojan Comment Split):**
    Both `lsTrojan = "//\u{2028}X\n"` (`[0x2F, 0x2F, 0x2028, 0x58, 0x0A]`) and
    `crTrojan = "//\rX\n"` (`[0x2F, 0x2F, 0x0D, 0x58, 0x0A]`):
    1. Pass `auditInvisibleCurrent` with **zero** violations (`true`),
    2. Yield **empty** `babelJsLiveCodepoints = []` (omitted from C++20/C# 13),
    3. Yield **live** `ecma262LiveCodepoints = [0x58]` (`'X'`) in ECMA-262 / Node.js
       after round-tripping back to `.js` (`[] ≠ [0x58]`)! -/
theorem thm16_bug_invisible_gate_ls_ps_cr_comment_line_terminator_trojan :
    ∃ (lsTrojan crTrojan : List UInt32),
      auditInvisibleCurrent lsTrojan = true ∧
      babelJsLiveCodepoints lsTrojan = [] ∧
      ecma262LiveCodepoints lsTrojan = [0x58] ∧
      babelJsLiveCodepoints lsTrojan ≠ ecma262LiveCodepoints lsTrojan ∧
      auditInvisibleCurrent crTrojan = true ∧
      babelJsLiveCodepoints crTrojan = [] ∧
      ecma262LiveCodepoints crTrojan = [0x58] ∧
      babelJsLiveCodepoints crTrojan ≠ ecma262LiveCodepoints crTrojan := by
  refine ⟨
    [0x2F, 0x2F, 0x2028, 0x58, 0x0A],
    [0x2F, 0x2F, 0x0D, 0x58, 0x0A],
    rfl, rfl, rfl, by decide,
    rfl, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 17. REAL BUG B6 (`sources/roundtrip-verify/src/net_outline.rs:263-292, 321-359`):
--     1) `verify_outline_and_coverage_floor` Raw `.contains` Accepts Comment-Spoofed
--        Stub C++20/C# 13 Bodies (`// struct Rec_Box { fn_helper(`)!
--     2) `extract_js_top_outline` Fails on Inline Comments `function/*c*/main()`!
-- ----------------------------------------------------------------------------

/-- Exact model of `verify_outline_and_coverage_floor` (`net_outline.rs:321-359`):
    checks raw substring containment over `cppLiveBody` WITHOUT filtering out
    `ByteRole.comment` or `ByteRole.literal`! -/
def verifyOutlineSubstringCurrent
    (reqSyms : List (List Char))
    (cppTaggedLines : List (RoleModel × List Char)) : Bool :=
  let rawAll : List Char := (cppTaggedLines.map Prod.snd).flatten
  reqSyms.all (fun sym => (findSublistIdx sym rawAll).isSome)

/-- Role-aware outline check inspecting ONLY `RoleModel.liveCode` segments. -/
def verifyOutlineLiveCodeOnly
    (reqSyms : List (List Char))
    (cppTaggedLines : List (RoleModel × List Char)) : Bool :=
  let liveOnly : List Char :=
    (cppTaggedLines.filterMap (fun (r, cs) => if r == .liveCode then some cs else none)).flatten
  reqSyms.all (fun sym => (findSublistIdx sym liveOnly).isSome)

def isIdentCharB6 (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '$'

/-- Exact port of `extract_js_top_outline`'s `word == "function"` name scan
    (`net_outline.rs:264-273`): advances `k` ONLY across `is_ascii_whitespace`,
    stopping dead if `/*c*/` (`RoleModel.comment`) sits between `function` and `main`! -/
def extractFnAfterKeywordCurrent (afterFn : List (RoleModel × Char)) : Option (List Char) :=
  let rest := afterFn.dropWhile (fun (_, c) => c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let nameChars := (rest.takeWhile (fun (_, c) => isIdentCharB6 c)).map Prod.snd
  if nameChars.isEmpty then none else some nameChars

/-- Role-aware scan skipping both whitespace AND `RoleModel.comment` trivia. -/
def extractFnAfterKeywordFixed (afterFn : List (RoleModel × Char)) : Option (List Char) :=
  let rest := afterFn.dropWhile (fun (r, c) =>
    r == .comment || c == ' ' || c == '\t' || c == '\n' || c == '\r')
  let nameChars :=
    (rest.takeWhile (fun (r, c) => r == .liveCode && isIdentCharB6 c)).map Prod.snd
  if nameChars.isEmpty then none else some nameChars

/-- **Theorem 17 (REAL BUG B6 — `net_outline.rs:264,329` Comment Spoofing & Inline-Comment Blindness):**
    1. A stub C++20 body with `// struct Rec_Box { fn_helper( fn_main(` in a comment
       and only `int main() { return 0; }` in live code is **falsely accepted** (`true`)
       by `verifyOutlineSubstringCurrent` while rejected (`false`) by `verifyOutlineLiveCodeOnly`;
    2. Valid Typed JS `function/*c*/main()` yields `none` (`0` functions -> false
       `CoverageFloorViolation`!) under `extractFnAfterKeywordCurrent` vs `some "main"`! -/
theorem thm17_bug_net_outline_comment_spoofing_and_inline_comment_blindness :
    ∃ (reqSyms : List (List Char))
      (spoofedStubCpp : List (RoleModel × List Char))
      (inlineCommentJs : List (RoleModel × Char)),
      verifyOutlineSubstringCurrent reqSyms spoofedStubCpp = true ∧
      verifyOutlineLiveCodeOnly reqSyms spoofedStubCpp = false ∧
      verifyOutlineSubstringCurrent reqSyms spoofedStubCpp ≠
        verifyOutlineLiveCodeOnly reqSyms spoofedStubCpp ∧
      extractFnAfterKeywordCurrent inlineCommentJs = none ∧
      extractFnAfterKeywordFixed inlineCommentJs = some "main".data ∧
      extractFnAfterKeywordCurrent inlineCommentJs ≠
        extractFnAfterKeywordFixed inlineCommentJs := by
  refine ⟨
    ["int main()".data, "fn_helper(".data, "struct Rec_Box {".data],
    [(.comment, "// struct Rec_Box { fn_helper( fn_main(\n".data),
     (.liveCode, "int main() { return 0; }\n".data)],
    [(.comment, '/'), (.comment, '*'), (.comment, '*'), (.comment, '/'),
     (.liveCode, 'm'), (.liveCode, 'a'), (.liveCode, 'i'), (.liveCode, 'n')],
    rfl, rfl, by decide, rfl, rfl, by decide⟩

-- ----------------------------------------------------------------------------
-- 18. REAL BUG B7 (`sources/roundtrip-verify/src/net_outline.rs:408-426`):
--     `verify_compact_payload_and_seal` `crlf_mode` Check Is Vacuous on Both
--     Single-Line (`0` Newlines) and Mixed `LF`+`CRLF` JS Files!
-- ----------------------------------------------------------------------------

def hasCrlfBytes : Bytes → Bool
  | 13 :: 10 :: _ => true
  | _ :: rest => hasCrlfBytes rest
  | [] => false

def hasBareLfBytes (bs : Bytes) : Bool :=
  let rec go : Bytes → Option Byte → Bool
    | [], _ => false
    | b :: rest, prev =>
      if b == 10 && prev != some 13 then true
      else go rest (some b)
  go bs none

/-- Exact port of `net_outline.rs:420-425`:
    rejects ONLY `(actual_has_crlf && !actual_has_bare_lf && !crlf_mode)` and
    `(actual_has_bare_lf && !actual_has_crlf && crlf_mode)`. -/
def eolModeCheckCurrent (origJs : Bytes) (declaredCrlfMode : Bool) : Bool :=
  let actualCrlf := hasCrlfBytes origJs
  let actualBareLf := hasBareLfBytes origJs
  if actualCrlf && !actualBareLf && !declaredCrlfMode then false
  else if actualBareLf && !actualCrlf && declaredCrlfMode then false
  else true

/-- Exact canonical `crlf_mode` definition from `roundtrip.rs:384`
    (`let crlf_mode = has_crlf && !has_bare_lf;`). -/
def eolModeCheckExact (origJs : Bytes) (declaredCrlfMode : Bool) : Bool :=
  let expected := hasCrlfBytes origJs && !hasBareLfBytes origJs
  declaredCrlfMode == expected

/-- **Theorem 18 (REAL BUG B7 — `net_outline.rs:420-425` Forged `crlf_mode = true` Accepted):**
    On BOTH a single-line JS file `"return 0;"` (zero newlines) AND a mixed-EOL JS file
    `"a\r\nb\n"`, `roundtrip.rs:384` defines `crlf_mode = false`, yet a hostile payload
    forging `crlf_mode = true` is **falsely accepted** (`true ≠ false`) by `eolModeCheckCurrent`! -/
theorem thm18_bug_eol_flag_vacuity_on_single_line_and_mixed_eol :
    ∃ (singleLineJs mixedEolJs : Bytes),
      eolModeCheckExact singleLineJs true = false ∧
      eolModeCheckCurrent singleLineJs true = true ∧
      eolModeCheckExact mixedEolJs true = false ∧
      eolModeCheckCurrent mixedEolJs true = true ∧
      eolModeCheckCurrent singleLineJs true ≠ eolModeCheckExact singleLineJs true ∧
      eolModeCheckCurrent mixedEolJs true ≠ eolModeCheckExact mixedEolJs true := by
  refine ⟨[114, 48, 59], [97, 13, 10, 98, 10],
    rfl, rfl, rfl, rfl, by decide, by decide⟩

-- ----------------------------------------------------------------------------
-- 19. REAL BUG B8 (`codecs.rs:343-345`, `net_outline.rs:429-491`,
--     `roundtrip.rs:891-931`):
--     1) `RoundtripSealInputs::compute_seal_sha256` `.sort(); .dedup()` Creates
--        Zero-Key `@rt-data` Payload Malleability Under Identical `@rt-seal`!
--     2) `declared_axioms` Is Never Checked Against `re_mir.required_axioms`!
-- ----------------------------------------------------------------------------

def dedupSortedBytes : List Bytes → List Bytes
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if x == y then dedupSortedBytes (y :: rest)
    else x :: dedupSortedBytes (y :: rest)

def insertSortedBytes (x : Bytes) : List Bytes → List Bytes
  | [] => [x]
  | y :: ys =>
    if x == y || x.length < y.length then x :: y :: ys
    else y :: insertSortedBytes x ys

def sortAndDedupAxioms (axs : List Bytes) : List Bytes :=
  dedupSortedBytes (axs.foldr insertSortedBytes [])

/-- Models `BJR1` binary payload framing of `declared_axioms` (`roundtrip.rs:614-619`,
    `net_outline.rs:429-439`): encodes `ax_count` followed by each framed entry verbatim. -/
def encodeBjr1AxiomSection (axs : List Bytes) : Bytes :=
  axs.length.toUInt8 :: (axs.map (fun a => a.length.toUInt8 :: a)).flatten

/-- Models `RoundtripSealInputs::compute_seal_sha256` (`codecs.rs:343-350`):
    sorts and deduplicates `allowed_axioms` BEFORE hashing! -/
def computeSealPreimageAxiomSection (axs : List Bytes) : Bytes :=
  let canon := sortAndDedupAxioms axs
  canon.length.toUInt8 :: (canon.map (fun a => a.length.toUInt8 :: a)).flatten

/-- Exact model of `reverse_cpp_to_js` (`roundtrip.rs:891-931`): verifies `seal` against
    `declared_axioms` from `BJR1`, then checks `re_mir == recovered_mir`, WITHOUT checking
    `declared_axioms == re_mir.required_axioms`! -/
def reverseAxiomCheckCurrent
    (payloadAxioms sealAxioms actualMirAxioms : List Bytes) : Bool :=
  let _ := actualMirAxioms
  computeSealPreimageAxiomSection payloadAxioms ==
    computeSealPreimageAxiomSection sealAxioms

def reverseAxiomCheckFixed
    (payloadAxioms sealAxioms actualMirAxioms : List Bytes) : Bool :=
  (encodeBjr1AxiomSection payloadAxioms == computeSealPreimageAxiomSection sealAxioms) &&
  decide (payloadAxioms = actualMirAxioms)

/-- **Theorem 19 (REAL BUG B8 — `codecs.rs:344-345` Seal `dedup` Collision & Axiom Forgery):**
    1. Duplicating `"log"` (`[[108, 111, 103]]` vs `[[108, 111, 103], [108, 111, 103]]`)
       produces **distinct** `BJR1` `@rt-data` payloads (`encodeBjr1AxiomSection ax1 ≠ encodeBjr1AxiomSection axDup`)
       with the **exact same** `RoundtripSealInputs` SHA-256 preimage (`computeSealPreimageAxiomSection`),
       so mutating `@rt-data` without changing `@rt-seal` passes BOTH `VerifierDoor` and `reverse_cpp_to_js`!
    2. Forging `forgedAx = ["exfil"]` on a pure program (`actualMirAxioms = []`) with a
       matching seal is **falsely accepted** by `reverseAxiomCheckCurrent` (`true ≠ false`)! -/
theorem thm19_bug_seal_axiom_dedup_malleability_and_unverified_axioms :
    ∃ (ax1 axDup forgedAx actualPure : List Bytes),
      encodeBjr1AxiomSection ax1 ≠ encodeBjr1AxiomSection axDup ∧
      computeSealPreimageAxiomSection ax1 = computeSealPreimageAxiomSection axDup ∧
      forgedAx ≠ actualPure ∧
      reverseAxiomCheckCurrent axDup ax1 ax1 = true ∧
      reverseAxiomCheckFixed axDup ax1 ax1 = false ∧
      reverseAxiomCheckCurrent forgedAx forgedAx actualPure = true ∧
      reverseAxiomCheckFixed forgedAx forgedAx actualPure = false := by
  refine ⟨
    [[108, 111, 103]],
    [[108, 111, 103], [108, 111, 103]],
    [[101, 120, 102, 105, 108]],
    [],
    by decide, rfl, by decide, rfl, rfl, rfl, rfl⟩

-- ----------------------------------------------------------------------------
-- 20. REAL BUG B9 (`smt_meta.rs:132`, `RoundtripBijection.lean:24-28`,
--     & `rattle_roundtrip.rs:605-612, 756-769`):
--     1) Gate `Q1` `q1_core.contains(pn)` Substring Prefix Spoofing (`"p_1"` in `"p_10"`)!
--     2) `RoundtripBijection.lean` Unbounded `Nat` `[255, v]` vs `u32` `2^32` Wrap!
--     3) `RV-RT-4` Uncompiled Footer Artifact & Unbound Corpus `receipt_sha256`!
-- ----------------------------------------------------------------------------

/-- Exact model of `smt_meta.rs:130-132`: `q1_core.contains(pn)` substring test. -/
def q1UnsatCoreSubstringBuggy (coreOutput : List Char) (premiseNames : List (List Char)) : Bool :=
  (findSublistIdx "neg_goal".data coreOutput).isSome &&
  premiseNames.all (fun pn => (findSublistIdx pn coreOutput).isSome)

/-- Exact token-membership check over parsed `(get-unsat-core)` atoms. -/
def q1UnsatCoreExactTokens (coreAtoms : List (List Char)) (premiseNames : List (List Char)) : Bool :=
  coreAtoms.contains "neg_goal".data &&
  premiseNames.all (fun pn => coreAtoms.contains pn)

/-- `RoundtripBijection.lean:24-28` unbounded `Nat` encoder vs 32-bit `u32` LE wire codec
    when an unguarded `Nat -> u32` truncation hits `v = 2^32` (`4294967296`). -/
def leanSpecEncodeNat (v : Nat) : List Nat :=
  if v < 255 then [v] else [255, v]

def leanSpecDecodeNat : List Nat → Option Nat
  | [b] => if b < 255 then some b else none
  | [255, v] => if v < 255 then none else some v
  | _ => none

def rustTruncatedU32LongFrame (v : Nat) : Bytes :=
  let v32 : UInt32 := UInt32.ofNat (v % 4294967296)
  [255,
   (v32 &&& 0xFF).toUInt8,
   ((v32 >>> 8) &&& 0xFF).toUInt8,
   ((v32 >>> 16) &&& 0xFF).toUInt8,
   ((v32 >>> 24) &&& 0xFF).toUInt8]

/-- Exact aggregate receipt summary model of `rattle_roundtrip.rs:756-769`
    (omits sample hashes and names). -/
def phase6AggregateSummary (sampleHashes : List UInt64) (allPassed : Bool) : Nat × Bool :=
  (sampleHashes.length, allPassed)

/-- **Theorem 20 (REAL BUG B9 — Meta-Gate `Q1` Prefix Spoof, `2^32` Frame Gap & Runner Seal):**
    1. Unused premise `"p_1"` is absent from `coreAtoms = ["p_10", "neg_goal"]`, yet
       `q1UnsatCoreSubstringBuggy "(p_10 neg_goal)" ["p_1", "p_10"] = true` while
       `q1UnsatCoreExactTokens` returns `false` (`true ≠ false`);
    2. At `v = 4294967296` (`2^32`), `RoundtripBijection.lean`'s unbounded `Nat` model
       returns `some 4294967296`, whereas 32-bit modular LE framing produces
       `[255, 0, 0, 0, 0]`, which `decodeCompactBytes _ false` rejects (`none`);
    3. Distinct corpus SHA-256 vectors `[0xAAA, 0xBBB] ≠ [0x000, 0x000]` collide on
       `phase6AggregateSummary` (`rattle_roundtrip.rs:756-769`)! -/
theorem thm20_bug_q1_unsat_core_prefix_spoof_and_compact_u32_overflow :
    ∃ (coreStr : List Char) (coreAtoms premises : List (List Char))
      (vOverflow : Nat) (corpusA corpusB : List UInt64),
      q1UnsatCoreSubstringBuggy coreStr premises = true ∧
      q1UnsatCoreExactTokens coreAtoms premises = false ∧
      q1UnsatCoreSubstringBuggy coreStr premises ≠ q1UnsatCoreExactTokens coreAtoms premises ∧
      leanSpecDecodeNat (leanSpecEncodeNat vOverflow) = some vOverflow ∧
      decodeCompactBytes (rustTruncatedU32LongFrame vOverflow) false = none ∧
      corpusA ≠ corpusB ∧
      phase6AggregateSummary corpusA true = phase6AggregateSummary corpusB true := by
  refine ⟨
    "(p_10 neg_goal)".data,
    ["p_10".data, "neg_goal".data],
    ["p_1".data, "p_10".data],
    4294967296,
    [0xAAA, 0xBBB],
    [0x000, 0x000],
    rfl, rfl, by decide,
    rfl, rfl,
    by decide, rfl⟩

end FableP6TeamB

-- ============================================================================
-- Machine-Checked Kernel Axiom Audit (`0` Custom Axioms, `0` Proof Holes)
-- ============================================================================

#print axioms FableP6TeamB.thm01_vf01_vf02_byte_identity_drift_false_accept
#print axioms FableP6TeamB.thm02_vf07_shadow_comment_desync_without_live_lock
#print axioms FableP6TeamB.thm03_uncoupled_raw0x90_pool_mutation_desync
#print axioms FableP6TeamB.thm04_vf06_overlong_compact_varint_malleability
#print axioms FableP6TeamB.thm04b_bv_overlong_tag_collision
#print axioms FableP6TeamB.thm05_vf10_mixed_lf_crlf_normalization_corruption
#print axioms FableP6TeamB.thm06_vf03_trojan_bidi_comment_smuggling
#print axioms FableP6TeamB.thm07_vf04_cross_nested_dyck_and_rt_z10_counter_bypass
#print axioms FableP6TeamB.thm08_vf05_stub_converter_outline_erasure
#print axioms FableP6TeamB.thm09_vf08_seal_tamper_and_vf09_diamond_drift
#print axioms FableP6TeamB.thm10_vf11_claims_collision_root_and_cycle_divergence
#print axioms FableP6TeamB.thm11_vf12_z3_dead_branch_vacuity_false_accept
#print axioms FableP6TeamB.thm12_bug_split_top_level_delim_lt_swallows_comma
#print axioms FableP6TeamB.thm13_bug_parse_cpp_type_rfind_paren_higher_order_crash
#print axioms FableP6TeamB.thm14_bug_footer_substring_in_js_string_literal_collision
#print axioms FableP6TeamB.thm15_bug_cpp_double_strip_synthetic_empty_string_return
#print axioms FableP6TeamB.thm16_bug_invisible_gate_ls_ps_cr_comment_line_terminator_trojan
#print axioms FableP6TeamB.thm17_bug_net_outline_comment_spoofing_and_inline_comment_blindness
#print axioms FableP6TeamB.thm18_bug_eol_flag_vacuity_on_single_line_and_mixed_eol
#print axioms FableP6TeamB.thm19_bug_seal_axiom_dedup_malleability_and_unverified_axioms
#print axioms FableP6TeamB.thm20_bug_q1_unsat_core_prefix_spoof_and_compact_u32_overflow
