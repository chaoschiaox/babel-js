/-
  BabelJs.Converse — 8 Closed `Prop` Bidirectional Converse Discrimination & `statement-faults`
  Meta-Theorems (`C01`..`C08`).
  Imports ONLY `BabelJs.Model`, `BabelJs.Validator`, and `BabelJs.Theorems` (zero proof imports!).
-/
import BabelJs.Model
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

/-- `C06`: `statement-faults` `LOUD = 0` Meta-Theorem across all 31 Hostile Probes (`HP_01..HP_31`)! -/
def C06_HostileSuiteLoudZero : Prop :=
  hostileProbes.length = 31 ∧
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

end BabelJs.Converse
