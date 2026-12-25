/-
  BabelJs.Converse — 11 Closed `Prop` Bidirectional Converse Discrimination, `Descriptions ↔ Validator` Adequacy,
  and `statement-faults` Meta-Theorems (`C01`..`C11`).
  Imports ONLY `BabelJs.Model`, `BabelJs.Descriptions`, `BabelJs.Validator`, and `BabelJs.Theorems` (zero proof imports!).
-/
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator
import BabelJs.Theorems

namespace BabelJs.Converse

/-- `C01`: Symmetric C++20 & C# 13 Converse IEEE-754 `-0.0` Erase Discrimination (`VF13` / `M02`) —
    erasing `(-0.0)` to `+0.0` in EITHER C++20 or C# 13 flips `1 / z` from `-Infinity` to `+Infinity`
    and is rejected by `checkExprFourWay none`! -/
def C01_ConverseSignedZeroAddPosZeroDiscriminates : Prop :=
  ∃ (je : JsExpr) (me : MirExpr) (ceGood ceBad : CppExpr) (cseGood cseBad : CsExpr),
    checkExprFourWay none [] je me ceGood cseGood = true ∧
    checkExprFourWay none [] je me ceBad cseGood = false ∧
    checkExprFourWay none [] je me ceGood cseBad = false ∧
    evalJsExpr { inputX := .finite 0, inputY := .finite 0 } [] je = .val .negInf ∧
    evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] ceBad = .val .posInf ∧
    evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] cseBad = .val .posInf

/-- `C02`: Symmetric C++20 & C# 13 Converse Unsigned `>>>` vs Signed `>>` & Unmasked Shift `>= 32` UB (`VF14` / `M06`, `M07`) —
    lowering `-1 >>> 0` as signed `>>` evaluates to `-1` instead of `4294967295` in both C++20 and C# 13,
    and unmasked shift by `32` triggers `.crashedUb` (`[expr.shift]` UB), all rejected by `checkExprFourWay none`! -/
def C02_ConverseUnsignedVsSignedShiftDiscriminates : Prop :=
  ∃ (je : JsExpr) (me : MirExpr) (ceGood ceSignedBad ceUbBad : CppExpr) (cseGood cseSignedBad : CsExpr),
    checkExprFourWay none [] je me ceGood cseGood = true ∧
    checkExprFourWay none [] je me ceSignedBad cseGood = false ∧
    checkExprFourWay none [] je me ceUbBad cseGood = false ∧
    checkExprFourWay none [] je me ceGood cseSignedBad = false ∧
    evalJsExpr { inputX := .finite 0, inputY := .finite 0 } [] je = .val (.finite 4294967295) ∧
    evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] ceSignedBad = .val (.finite (-1)) ∧
    evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] cseSignedBad = .val (.finite (-1)) ∧
    evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] ceUbBad = .crashedUb

/-- `C03`: Symmetric C++20 & C# 13 Converse Non-Commutative Parameter-Order Swap Discrimination (`VF15`) —
    swapping `(lhs, rhs) -> (rhs, lhs)` on `a - b` evaluates to `-7` instead of `7` on `(10, 3)` in both
    C++20 and C# 13 and is rejected by `checkExprFourWay none`! -/
def C03_ConverseParamSwapAndSubOrderDiscriminates : Prop :=
  ∃ (je : JsExpr) (me : MirExpr) (ceGood ceBad : CppExpr) (cseGood cseBad : CsExpr),
    checkExprFourWay none [] je me ceGood cseGood = true ∧
    checkExprFourWay none [] je me ceBad cseGood = false ∧
    checkExprFourWay none [] je me ceGood cseBad = false ∧
    evalJsExpr { inputX := .finite 0, inputY := .finite 0 } [] je = .val (.finite 7) ∧
    evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] ceBad = .val (.finite (-7)) ∧
    evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] cseBad = .val (.finite (-7))

/-- `C04`: Symmetric C++20 & C# 13 Converse Shadow-Comment Desync Operational Discrimination (`VF07`) —
    mutating live executable C++20 / C# 13 statements (`return 999`) while keeping stashed `BJR1` comments
    causes concrete operational divergence (`some (.finite 999)` vs `some (.finite 37)`) AND is rejected by
    `reverseCppChecked`, `reverseCsChecked`, and `verifyConversionBundle none`! -/
def C04_ConverseShadowCommentDesyncDiscriminates : Prop :=
  ∃ (bTampered : ConversionBundle),
    verifyConversionBundle none bTampered = false ∧
    reverseCppChecked (fun _ => some sampleControlBundle.cppUnit) bTampered.cppUnit = none ∧
    reverseCsChecked (fun _ => some sampleControlBundle.csUnit) bTampered.csUnit = none ∧
    (evalJsUnit { inputX := .finite 0, inputY := .finite 0 } bTampered.jsUnit).returnVal = some (.finite 37) ∧
    (evalCpp20Unit { inputX := .finite 0, inputY := .finite 0 } bTampered.cppUnit).returnVal = some (.finite 999) ∧
    (evalCSharp13Unit { inputX := .finite 0, inputY := .finite 0 } bTampered.csUnit).returnVal = some (.finite 999)

/-- `C05`: Symmetric C++20 & C# 13 Converse `const` Reassignment Crash & Stale Value-Copy Closure Capture (`VF12` / `M09`) —
    (1) lowering `const` as mutable silently overwrites (`99`) in C++20/C# 13 instead of `.crashed` (`TypeError`), and
    (2) copying a mutated closure variable by value returns `25` instead of `30` in both C++20 and C# 13 — all rejected! -/
def C05_ConverseConstReassignAndMutableCaptureDiscriminates : Prop :=
  (∃ (jConstStmts : List JsStmt) (mStmts : List MirStmt) (cGood cMutBad : List CppStmt) (csGood csMutBad : List CsStmt),
    checkStmtsFourWay none [] jConstStmts mStmts cGood csGood = true ∧
    checkStmtsFourWay none [] jConstStmts mStmts cMutBad csGood = false ∧
    checkStmtsFourWay none [] jConstStmts mStmts cGood csMutBad = false ∧
    (evalJsStmts { inputX := .finite 0, inputY := .finite 0 } [] [] jConstStmts).status = .crashed ∧
    (evalCppStmts { inputX := .finite 0, inputY := .finite 0 } [] [] cMutBad).returnVal = some (.finite 99) ∧
    (evalCsStmts { inputX := .finite 0, inputY := .finite 0 } [] [] csMutBad).returnVal = some (.finite 99)) ∧
  (∃ (jCloStmts : List JsStmt) (mClo : List MirStmt) (cGood cBad : List CppStmt) (csGood csBad : List CsStmt),
    checkStmtsFourWay none [] jCloStmts mClo cGood csGood = true ∧
    checkStmtsFourWay none [] jCloStmts mClo cBad csGood = false ∧
    checkStmtsFourWay none [] jCloStmts mClo cGood csBad = false ∧
    (evalJsStmts { inputX := .finite 0, inputY := .finite 0 } [] [] jCloStmts).returnVal = some (.finite 30) ∧
    (evalCppStmts { inputX := .finite 0, inputY := .finite 0 } [] [] cBad).returnVal = some (.finite 25) ∧
    (evalCsStmts { inputX := .finite 0, inputY := .finite 0 } [] [] csBad).returnVal = some (.finite 25))

/-- `C06`: `statement-faults` `LOUD = 0` Meta-Theorem across all 35 Hostile Probes (`HP_01..HP_35`)! -/
def C06_HostileSuiteLoudZero : Prop :=
  hostileProbes.length = 35 ∧
  ∀ (hp : HostileProbe), hp ∈ hostileProbes → evalHostileProbe none hp = false

/-- `C07`: `statement-faults` `NOW_SEEN_BY_NOBODY = 0` Meta-Theorem across all 16 `VerifierFault`s (`VF01..VF16`)! -/
def C07_AllSixteenVerifierFaultsWitnessed : Prop :=
  VerifierFault.all.length = 16 ∧
  ∀ (vf : VerifierFault), vf ∈ VerifierFault.all →
    ∃ (hp : HostileProbe),
      hp ∈ hostileProbes ∧
      evalHostileProbe none hp = false ∧
      evalHostileProbe (some vf) hp = true

/-- `C08`: Converse Comment-Spoofed Outline, Cross-Nested Dyck `[ ( ] )`, & Negative/OOB `.panickedTrap` Discrimination (`VF04`, `VF05`, `VF15`) —
    cross-nested `[ ( ] )` is rejected by `validateDyckLifoGate none`, negative/OOB array indices deterministically
    produce `.panickedTrap` across JS, C++20, and C# 13, and comment-spoofed `["fn_main"]` is rejected by `VF05`! -/
def C08_ConverseCommentSpoofAndCrossDyckDiscriminates : Prop :=
  let crossNested := [DelimTok.openD .bracket, .openD .paren, .closeD .bracket, .closeD .paren]
  validateDyckLifoGate none crossNested crossNested crossNested = false ∧
  evalJsExpr { inputX := .finite 0, inputY := .finite 0 } [] (.arrGet [.finite 42] (.lit (.finite (-1)))) = .panickedTrap ∧
  evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] (.cppArrGet [.finite 42] true (.cppNum (.finite 1) false)) = .panickedTrap ∧
  evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] (.csJsRtArrGet [.finite 42] true (.csNum (.finite 1) false)) = .panickedTrap ∧
  ∃ (hp : HostileProbe),
    hp ∈ hostileProbes ∧
    evalHostileProbe none hp = false ∧
    evalHostileProbe (some .VF05DisableLiveOutlineAndCoverageFloor) hp = true

/-- `C09`: Zero-`Validator`-TCB `Descriptions ↔ Validator` Bidirectional Adequacy (`Rattle` `X86.Descriptions` Pattern) —
    for ALL `b : ConversionBundle` and ALL `tb : TargetOriginPairBundle`, `verifyConversionBundle none b` and
    `verifyTargetOriginPair none tb` equal their `Descriptions` counterparts (which import ONLY `BabelJs.Model`!). -/
def C09_PureDescriptionsIffValidatorAdequacy : Prop :=
  (∀ (b : ConversionBundle),
    verifyConversionBundle none b = Descriptions.pureConversionBundleCorrectBool b) ∧
  (∀ (tb : TargetOriginPairBundle),
    verifyTargetOriginPair none tb = Descriptions.pureTargetOriginPairCorrectBool tb)

/-- `C10`: Converse Target-Origin (`C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13`) Live-JS Shadow-Desync Operational Discrimination —
    mutating live decompiled JS (`return 999`) while keeping `origin-cpp20` / `origin-csharp13` footers causes concrete
    operational divergence (`some (.finite 999)` vs `some (.finite 42)`) AND is rejected by `verifyTargetOriginPair none`
    and both `reverseJsToTargetChecked` directions! -/
def C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate : Prop :=
  ∃ (tbTampered : TargetOriginPairBundle),
    verifyTargetOriginPair none tbTampered = false ∧
    reverseJsToTargetChecked false (fun _ => some sampleTargetOriginPair.jsFromCpp.liveJs) tbTampered.jsFromCpp = none ∧
    reverseJsToTargetChecked true (fun _ => some sampleTargetOriginPair.jsFromCs.liveJs) tbTampered.jsFromCs = none ∧
    (evalJsUnit { inputX := .finite 0, inputY := .finite 0 } tbTampered.jsFromCpp.liveJs).returnVal = some (.finite 999) ∧
    (evalCpp20Unit { inputX := .finite 0, inputY := .finite 0 } tbTampered.origCpp.unit).returnVal = some (.finite 42) ∧
    (evalCSharp13Unit { inputX := .finite 0, inputY := .finite 0 } tbTampered.origCs.unit).returnVal = some (.finite 42)

/-- `C11`: Converse C++20 Hardware FMA Contraction (`fpContractOff = false`) vs IEEE-754 Unfused Two-Rounding Discrimination (`RC-20`) —
    on `(1 + 2^-30) * (1 - 2^-30) + (-1.0)`, `evalJsMulAddProbe = .finite 0`, `evalCsMulAddProbe = .finite 0`,
    and `evalCppMulAddProbe true = .finite 0`, whereas omitting `#pragma STDC FP_CONTRACT OFF` (`false`) yields
    `-2^-60 ≠ .finite 0` and is rejected by `checkFpContractOff none`! -/
def C11_ConverseFpContractFmaFusionDiscriminates : Prop :=
  checkFpContractOff none true = true ∧
  checkFpContractOff none false = false ∧
  evalJsMulAddProbe = .finite 0 ∧
  evalCsMulAddProbe = .finite 0 ∧
  evalCppMulAddProbe true = .finite 0 ∧
  evalCppMulAddProbe false ≠ .finite 0

end BabelJs.Converse
