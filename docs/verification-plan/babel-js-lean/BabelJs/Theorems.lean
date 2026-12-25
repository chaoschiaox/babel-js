/-
  BabelJs.Theorems — 23 Closed `Prop` Specification Statements (`T01`..`T23`, Zero Proof Imports!)
  Every statement imports ONLY `BabelJs.Model`, `BabelJs.Descriptions`, and `BabelJs.Validator`.
-/
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator

namespace BabelJs.Theorems

/-- `T01`: Invisible & Trojan Line-Terminator Gate (`CV-1`, `VF03`) —
    accepted bundles contain zero BiDi controls, zero-width characters, `U+2028`/`U+2029` line separators,
    bare `0x0D` CR terminators, or non-ASCII live-code bytes across JS, C++20, and C# 13. -/
def T01_InvisibleAndLineTermGateSound : Prop :=
  ∀ (jsInv cppInv csInv : List InvisibleFinding),
    validateInvisibleGate none jsInv cppInv csInv = true →
    jsInv = [] ∧ cppInv = [] ∧ csInv = []

/-- `T02`: Lossless `BJR1` CST Partition, BOM/CRLF Flag Bijection, & Axiom Self-Containment (`CV-2`, `VF10`) —
    encoding any `LosslessCst` against `MirPools` and decoding recovers exact `renderLosslessCst cst` bytes
    while preserving every declared axiom in `encodeBjr1Payload`. -/
def T02_LosslessCstAndBomEolExact : Prop :=
  ∀ (cst : LosslessCst) (pools : MirPools) (ax : List String),
    decodeBjr1PayloadToBytes pools (encodeBjr1Payload cst pools ax) = some (renderLosslessCst cst) ∧
    ((encodeBjr1Payload cst pools ax).declaredAxioms.all ax.contains &&
     ax.all (encodeBjr1Payload cst pools ax).declaredAxioms.contains) = true

/-- `T03`: 4-Way Statement Lowering, `const`/`let` Polarity, & Mutable `Cell_<T>` Closure Capture (`CV-3`, `VF12`) —
    `checkStmtsFourWay none []` guarantees identical 6-state `ExecOutcome` across JS, `JS-MIR`, C++20, and C# 13. -/
def T03_ConstLetPolarityAndCellCaptureSound : Prop :=
  ∀ (env : EvalEnv) (jStmts : List JsStmt) (mStmts : List MirStmt)
    (cStmts : List CppStmt) (csStmts : List CsStmt),
    checkStmtsFourWay none [] jStmts mStmts cStmts csStmts = true →
    evalMirStmts env [] [] mStmts = evalJsStmts env [] [] jStmts ∧
    evalCppStmts env [] [] cStmts = evalJsStmts env [] [] jStmts ∧
    evalCsStmts env [] [] csStmts = evalJsStmts env [] [] jStmts

/-- `T04`: IEEE-754 Signed-Zero (`-0.0` vs `+0.0`) & `NaN` 4-Way Preservation (`CV-3`, `VF13`) —
    `checkNumCorresponding none` preserves exact bit-level `JsNum` values across `JS-MIR`, C++20, and C# 13, and `x + (-0.0) = x`. -/
def T04_Ieee754SignedZeroAndNaNSound : Prop :=
  ∀ (v mv cv csv : JsNum) (cppNz csNz : Bool),
    checkNumCorresponding none v mv cv csv cppNz csNz = true →
    jsNumAdd v .negZero = v ∧
    evalMirExpr { inputX := .finite 0, inputY := .finite 0 } [] (.mirLit mv) = .val v ∧
    evalCppExpr { inputX := .finite 0, inputY := .finite 0 } [] (.cppNum cv cppNz) = .val v ∧
    evalCsExpr { inputX := .finite 0, inputY := .finite 0 } [] (.csNum csv csNz) = .val v

/-- `T05`: ECMA-262 `ToInt32`/`ToUint32` Shift-Mask (`< 32`) UB-Freedom & Unsigned `>>>` 4-Way Parity (`CV-3`, `VF14`) —
    `jsShiftCount31` is strictly `< 32` for all inputs, and `checkExprFourWay none` guarantees 4-way parity and zero C++20 shift UB. -/
def T05_BitwiseToInt32ShiftMaskSound : Prop :=
  (∀ (y : JsNum), jsShiftCount31 y < 32) ∧
  (∀ (env : EvalEnv) (op : BitOp) (jl jr : JsExpr) (ml mr : MirExpr)
    (cl cr : CppExpr) (csl csr : CsExpr) (cmask csmask : Bool),
    checkExprFourWay none []
      (.bit op jl jr) (.mirBit op ml mr)
      (.cppBitIntrinsic op cmask cl cr) (.csJsRtBit op csmask csl csr) = true →
    evalMirExpr env [] (.mirBit op ml mr) = evalJsExpr env [] (.bit op jl jr) ∧
    evalCppExpr env [] (.cppBitIntrinsic op cmask cl cr) = evalJsExpr env [] (.bit op jl jr) ∧
    evalCsExpr env [] (.csJsRtBit op csmask csl csr) = evalJsExpr env [] (.bit op jl jr))

/-- `T06`: Ordered 4-Way Expression, Non-Commutative `sub`, & Bounds-Checked Array Trap Soundness (`CV-3`, `VF15`) —
    `checkExprFourWay none []` guarantees exact `ExprRes` parity (including deterministic `panickedTrap` on OOB). -/
def T06_OrderedExprAndBoundsTrapSound : Prop :=
  ∀ (env : EvalEnv) (je : JsExpr) (me : MirExpr) (ce : CppExpr) (cse : CsExpr),
    checkExprFourWay none [] je me ce cse = true →
    evalMirExpr env [] me = evalJsExpr env [] je ∧
    evalCppExpr env [] ce = evalJsExpr env [] je ∧
    evalCsExpr env [] cse = evalJsExpr env [] je

/-- `T07`: Prefix-Free `'Z'`-Escaped Identifier Left-Inverse Bijection & C++20 `"__"`-Freedom (`Phase 4/6`) —
    `validateIdentSanitizedZ raw = true`, `unsanitizeIdentZ (sanitizeIdentZ raw) = some raw`, and
    `containsDoubleUnderscore (95 :: sanitizeIdentZ raw) = false` for ALL `raw : List UInt8`! -/
def T07_ZEscapedIdentBijectionAndNoDoubleUnderscore : Prop :=
  ∀ (raw : List UInt8),
    validateIdentSanitizedZ raw = true ∧
    unsanitizeIdentZ (sanitizeIdentZ raw) = some raw ∧
    containsDoubleUnderscore (95 :: sanitizeIdentZ raw) = false

/-- `T08`: NUL-Safe C++20 `std::string(lit, len)` & `U+2028`-Safe C# 13 `\uXXXX` String Gate (`Phase 4/6`) —
    `validateStringLiteralsGate` guarantees exact `List StrScalar` recovery across both C++20 (`evalCppStrConstructor`)
    and C# 13 Roslyn (`roslynDecodeCsStr`) for arbitrary strings containing `0x00` NUL and `U+2028`! -/
def T08_StringEscapingNulAndLineSepExact : Prop :=
  ∀ (jsStrs : List (List StrScalar)) (cppStrs : List CppStrConstructor) (csStrs : List (List CsStrToken)),
    validateStringLiteralsGate jsStrs cppStrs csStrs = true →
    cppStrs.map evalCppStrConstructor = jsStrs ∧
    csStrs.map roslynDecodeCsStr = jsStrs.map some

/-- `T09`: `"The Net"` `LiveCode`-Only Outline & Non-Vacuous Coverage Floor (`CV-3`, `VF05`) —
    `verifyConversionBundle none b = true` guarantees non-empty JS functions, entry `main`/`Main`, and
    every declared function & record struct/class present in live C++20 and C# 13 code. -/
def T09_NonVacuousProgressAndOutlineFloor : Prop :=
  ∀ (b : ConversionBundle),
    verifyConversionBundle none b = true →
    b.jsUnit.declaredFns ≠ [] ∧
    b.cppUnit.hasEntryMain = true ∧
    b.csUnit.hasEntryMain = true ∧
    (∀ (f : String), f ∈ b.jsUnit.declaredFns →
      expectedFnSymbol f ∈ b.cppUnit.liveFnSymbols ∧
      expectedFnSymbol f ∈ b.csUnit.liveFnSymbols) ∧
    (∀ (r : String × List String), r ∈ b.jsUnit.declaredRecs →
      (expectedRecSymbol r.1, r.2) ∈ b.cppUnit.liveRecStructs ∧
      (expectedRecSymbol r.1, r.2) ∈ b.csUnit.liveRecClasses)

/-- `T10`: Master `VerifierDoor` 4-Way Semantic Refinement & `nonVacuousProgress` Conservation (`JS == JS-MIR == C++20 == C# 13`) —
    any bundle accepted by `verifyConversionBundle none` preserves exact operational behavior and `nonVacuousProgress` across all 4 engines! -/
def T10_VerifierDoorFourWayRefinementSound : Prop :=
  ∀ (b : ConversionBundle),
    verifyConversionBundle none b = true →
    FourWaySemanticallyEqual b.jsUnit b.mirUnit b.cppUnit b.csUnit ∧
    (∀ (env : EvalEnv),
      nonVacuousProgress (evalMirUnit env b.mirUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit) ∧
      nonVacuousProgress (evalCpp20Unit env b.cppUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit) ∧
      nonVacuousProgress (evalCSharp13Unit env b.csUnit) = nonVacuousProgress (evalJsUnit env b.jsUnit))

/-- `T11`: Coupled Lens `PutGet` + `GetPut` Byte-Identical Round-Trip (`JS <-> C++20` & `JS <-> C# 13`, `CV-4`) —
    `compileJsToTargets` followed by live MIR decompilation (`decompileCppStmtsToMir` / `decompileCsStmtsToMir`) and
    `reverseCppChecked` / `reverseCsChecked` (with zero caller-supplied pools!) recovers `mir.stmts` and `js.rawBytes` bit-for-bit! -/
def T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip : Prop :=
  ∀ (parseJsBytes : List UInt8 → Option JsUnit) (js : JsUnit),
    parseJsBytes js.rawBytes = some js →
    let out := compileJsToTargets js
    let mir := out.1
    let cpp := out.2.1
    let cs := out.2.2
    decompileCppStmtsToMir cpp.stmts = some mir.stmts ∧
    decompileCsStmtsToMir cs.stmts = some mir.stmts ∧
    reverseCppChecked (fun bs => Option.map (fun u => (compileJsToTargets u).2.1) (parseJsBytes bs)) cpp = some js.rawBytes ∧
    reverseCsChecked (fun bs => Option.map (fun u => (compileJsToTargets u).2.2) (parseJsBytes bs)) cs = some js.rawBytes

/-- `T12`: Cross-Target Commuting Diamond, Re-Emit Lock, & Byte-Identity Conservation (`CV-4`, `VF01`, `VF02`, `VF07`, `VF09`) —
    every verified bundle satisfies byte-exact C++20/C# 13 JS recovery, live-body re-emission lock, and cross-target diamond equality. -/
def T12_CrossTargetDiamondCommutesAndIdempotent : Prop :=
  ∀ (b : ConversionBundle),
    verifyConversionBundle none b = true →
    b.recoveredJsFromCpp = b.jsUnit.rawBytes ∧
    b.recoveredJsFromCs = b.jsUnit.rawBytes ∧
    stripLiveFooterCpp b.cppUnit = stripLiveFooterCpp b.reemittedCppLive ∧
    stripLiveFooterCs b.csUnit = stripLiveFooterCs b.reemittedCsLive ∧
    b.crossTargetCppFromCs = b.cppUnit

/-- `T13`: Symmetric C++20 & C# 13 Shadow-Comment Desync / Live-Target Tamper Refusal (`VF07`) —
    if `reverseCppChecked` or `reverseCsChecked` accepts a target artifact, `reemit recBytes` produces a live
    target body identical to `stripLiveFooterCpp cpp` / `stripLiveFooterCs cs` (any live-body edit is rejected!). -/
def T13_LiveTargetTamperAndShadowDesyncRefused : Prop :=
  (∀ (reemitCpp : List UInt8 → Option Cpp20Unit) (cpp : Cpp20Unit) (recBytes : List UInt8),
    reverseCppChecked reemitCpp cpp = some recBytes →
    ∃ (reCpp : Cpp20Unit),
      reemitCpp recBytes = some reCpp ∧
      stripLiveFooterCpp reCpp = stripLiveFooterCpp cpp) ∧
  (∀ (reemitCs : List UInt8 → Option CSharp13Unit) (cs : CSharp13Unit) (recBytes : List UInt8),
    reverseCsChecked reemitCs cs = some recBytes →
    ∃ (reCs : CSharp13Unit),
      reemitCs recBytes = some reCs ∧
      stripLiveFooterCs reCs = stripLiveFooterCs cs)

/-- `T14`: Full `UInt32` (1-Byte `< 255` & 5-Byte `255 ≤ n < 2^32`) `compact.rt` Canonical Bijection (`CV-2`, `VF06`) —
    proves prefix-noninterfering round-trip and `validateCompactVarintFrames none` acceptance for ALL `n : UInt32`,
    and strict rejection of every overlong `0xFF + <255` encoding! -/
def T14_CompactVarintCanonicalSound : Prop :=
  (∀ (n : UInt32) (rem : List UInt8),
    validateCompactVarintFrames none [encodeCompactU32 n] = true ∧
    decodeCompactU32 (encodeCompactU32 n ++ rem) false = some (n, rem)) ∧
  (∀ (b0 b1 b2 b3 : UInt8) (rem : List UInt8),
    b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 < 255 →
    validateCompactVarintFrames none [[255, b0, b1, b2, b3]] = false ∧
    decodeCompactU32 (255 :: b0 :: b1 :: b2 :: b3 :: rem) false = none)

/-- `T15`: `ids.rt` `ClaimsOriginTable` Universal Reserved-Root & Collision Refusal (`CV-5`, `VF11`) —
    `fnv64OffsetBasis` (`0xcbf29ce484222325`) is refused at ANY table position under ALL fault modes,
    never accepted by `claimOriginSlot`, and distinct-origin collisions are refused by `verifyItemClaimsTable none`. -/
def T15_ClaimsOriginCollisionAndRootRefusalSound : Prop :=
  (∀ (prefixClaims suffixClaims : List (Nat × String)) (orig : String) (vfOpt : Option VerifierFault),
    verifyItemClaimsTable vfOpt (prefixClaims ++ [(fnv64OffsetBasis, orig)] ++ suffixClaims) = false) ∧
  (∀ (tbl outTbl : List (Nat × String)) (iid : Nat) (orig : String) (ign : Bool),
    claimOriginSlot tbl iid orig ign = some outTbl →
    iid ≠ fnv64OffsetBasis ∧
    claimOriginSlot outTbl iid orig ign = some outTbl ∧
    (∀ (k : Nat),
      lookupOrigin outTbl k =
        if iid == k && (lookupOrigin tbl iid).isNone then some orig else lookupOrigin tbl k)) ∧
  (∀ (iid : Nat) (originA originB : String),
    originA ≠ originB →
    verifyItemClaimsTable none [(iid, originA), (iid, originB)] = false ∧
    (match claimOriginSlot [] iid originA false with
     | none => none
     | some tbl1 => claimOriginSlot tbl1 iid originB false) = none)

/-- `T16`: `.verdict.axioms` Unconditional Body Accuracy, Strict Sorted-Uniqueness, & Dual C++20/C# 13 Seal Parity (`CV-6`, `VF08`) —
    every verified bundle unconditionally has body-accurate, strictly sorted/unique `requiredAxioms`, sealed C++20 & C# 13 footers
    with matching `declaredAxioms`, and every required axiom in `allowlistedAxioms`! -/
def T16_VerdictAxiomsNeedsNoMoreSound : Prop :=
  ∀ (b : ConversionBundle),
    verifyConversionBundle none b = true →
    b.mirUnit.requiredAxioms = computeRequiredAxioms b.mirUnit.stmts ∧
    isStrictlySortedUniqueStrings b.mirUnit.requiredAxioms = true ∧
    (∃ (fc : Bjr1Footer) (fcs : Bjr1Footer),
      b.cppUnit.footerOpt = some fc ∧
      b.csUnit.footerOpt = some fcs ∧
      fc.sealValid = true ∧
      fcs.sealValid = true ∧
      fc.payload.declaredAxioms = b.mirUnit.requiredAxioms ∧
      fcs.payload.declaredAxioms = b.mirUnit.requiredAxioms) ∧
    (∀ (ax : String), ax ∈ b.mirUnit.requiredAxioms → ax ∈ b.allowlistedAxioms)

/-- `T17`: Symmetric C++20 & C# 13 Footer-Less Target `paste-back` Authoring (`C++20 / C# 13 -> Typed JS -> C++20 / C# 13`, `CV-4`, `VF16`) —
    `verifyPasteBackBundle none` guarantees live MIR decompilation convergence, canonical fixed-point idempotence, and
    operational equivalence across BOTH C++20 and C# 13! -/
def T17_TargetPasteBackAuthoringSound : Prop :=
  ∀ (pb : PasteBackBundle) (env : EvalEnv),
    verifyPasteBackBundle none pb = true →
    pb.reemittedCpp = pb.authoredCpp ∧
    pb.reemittedCs = pb.authoredCs ∧
    pb.recompiledJs = pb.decompiledJs ∧
    decompileCppStmtsToMir pb.authoredCpp.stmts = decompileCsStmtsToMir pb.authoredCs.stmts ∧
    evalCpp20Unit env pb.authoredCpp = evalJsUnit env pb.decompiledJs ∧
    evalCSharp13Unit env pb.authoredCs = evalJsUnit env pb.decompiledJs

/-- `T18`: Rattle Untrusted-`advice` + `VerifierDoor` + Fail-Closed Baseline Fallback 4-Way Soundness —
    for ANY arbitrary or adversarial converter `advice : JsUnit → ConversionBundle`,
    `JS-MIR`, `C++20`, and `C# 13` pipeline outputs ALL equal `evalJsUnit env js`! -/
def T18_UntrustedAdviceFallbackPipelineSound : Prop :=
  ∀ (advice : JsUnit → ConversionBundle) (js : JsUnit) (env : EvalEnv),
    evalMirPipeline env (runVerifiedPipeline advice js) = evalJsUnit env js ∧
    evalCppPipeline env (runVerifiedPipeline advice js) = evalJsUnit env js ∧
    evalCsPipeline env (runVerifiedPipeline advice js) = evalJsUnit env js

/-- `T19`: `# control` Non-Vacuous Acceptance of Structural `canonicalAdvice` & Symmetric `paste-back` —
    `runVerifiedPipeline canonicalAdvice sampleControlJs` selects `.acceptedBundle sampleControlBundle`,
    `verifyPasteBackBundle none samplePasteBackBundle = true`, and both C++20 & C# 13 achieve `nonVacuousProgress = true` (`returnVal = 37`, `trace = [9]`)! -/
def T19_ControlCorpusNonVacuousAcceptance : Prop :=
  runVerifiedPipeline canonicalAdvice sampleControlJs = .acceptedBundle sampleControlBundle ∧
  verifyPasteBackBundle none samplePasteBackBundle = true ∧
  nonVacuousProgress (evalCpp20Unit { inputX := .finite 0, inputY := .finite 0 } sampleControlBundle.cppUnit) = true ∧
  evalCpp20Unit { inputX := .finite 0, inputY := .finite 0 } sampleControlBundle.cppUnit =
    { status := .exitedZero, returnVal := some (.finite 37), trace := [.finite 9] } ∧
  evalCSharp13Unit { inputX := .finite 0, inputY := .finite 0 } sampleControlBundle.csUnit =
    { status := .exitedZero, returnVal := some (.finite 37), trace := [.finite 9] }

/-- `T20`: Many-to-One Constant-Folded Optimization Round-Trip (`sampleUnfoldedJs ≠ sampleFoldedJs`) —
    two byte-distinct `.js` files (CRLF+BOM+comment `(10+20)*3` vs LF `90`) emit identical live C++20 & C# 13
    executable bodies while BOTH pass `verifyConversionBundle none` and recover their distinct `.js` bytes! -/
def T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip : Prop :=
  sampleUnfoldedJs.rawBytes ≠ sampleFoldedJs.rawBytes ∧
  stripLiveFooterCpp (canonicalAdvice sampleUnfoldedJs).cppUnit =
    stripLiveFooterCpp (canonicalAdvice sampleFoldedJs).cppUnit ∧
  stripLiveFooterCs (canonicalAdvice sampleUnfoldedJs).csUnit =
    stripLiveFooterCs (canonicalAdvice sampleFoldedJs).csUnit ∧
  verifyConversionBundle none (canonicalAdvice sampleUnfoldedJs) = true ∧
  verifyConversionBundle none (canonicalAdvice sampleFoldedJs) = true

/-- `T21`: Symmetric Target-Origin (`C++20 -> JS -> C++20` `BJC1` & `C# 13 -> JS -> C# 13` `BJN1`) Byte-Identical
    Source Round-Trip & `#pragma STDC FP_CONTRACT OFF` 4-Way Unfused IEEE-754 Soundness —
    verified target-origin pairs recover `origCpp.rawBytes` and `origCs.rawBytes` byte-for-byte, lock live JS bodies,
    preserve 4-way operational semantics, and eliminate ARM64/x86 FMA contraction drift! -/
def T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip : Prop :=
  ∀ (tb : TargetOriginPairBundle) (env : EvalEnv),
    verifyTargetOriginPair none tb = true →
    tb.recoveredCppBytes = tb.origCpp.rawBytes ∧
    tb.recoveredCsBytes = tb.origCs.rawBytes ∧
    tb.jsFromCpp.liveJs = tb.reemittedJsFromCppLive ∧
    tb.jsFromCs.liveJs = tb.reemittedJsFromCsLive ∧
    evalCppMulAddProbe tb.origCpp.hasFpContractOffPragma = evalJsMulAddProbe ∧
    evalCpp20Unit env tb.origCpp.unit = evalJsUnit env tb.jsFromCpp.liveJs ∧
    evalCSharp13Unit env tb.origCs.unit = evalJsUnit env tb.jsFromCs.liveJs

/-- `T22`: Target-Origin Live-JS Shadow-Desync / Tamper Refusal (`origin-cpp20` & `origin-csharp13`, `VF07`) —
    if `reverseJsToTargetChecked` accepts a coupled JS artifact (`origin-cpp20` or `origin-csharp13`),
    `recBytes` is decoded from `buildTargetOriginPoolsFromLiveJs art.liveJs` and `reemitJs recBytes = some art.liveJs`! -/
def T22_TargetOriginLiveJsTamperRefused : Prop :=
  ∀ (isCs : Bool) (reemitJs : List UInt8 → Option JsUnit) (art : CoupledJsFromTarget) (recBytes : List UInt8),
    reverseJsToTargetChecked isCs reemitJs art = some recBytes →
    art.originFooter.targetLang = (if isCs then "origin-csharp13" else "origin-cpp20") ∧
    decodeBjr1PayloadToBytes (buildTargetOriginPoolsFromLiveJs art.liveJs) art.originFooter.payload = some recBytes ∧
    reemitJs recBytes = some art.liveJs

/-- `T23`: Target-Origin Pool-Coupled `PutGet` + `GetPut` Exact Byte Recovery (`C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13`) —
    converting any `Cpp20OriginUnit` (`BJC1`) or `CSharp13OriginUnit` (`BJN1`) to coupled JS and reversing via
    `reverseJsToTargetChecked` (rebuilding `MirPools` solely from `liveJs`!) recovers `cppOrig.rawBytes` and `csOrig.rawBytes`! -/
def T23_TargetOriginPutGetExactBytes : Prop :=
  ∀ (decompCppBytes decompCsBytes : List UInt8 → Option JsUnit)
    (cppOrig : Cpp20OriginUnit) (csOrig : CSharp13OriginUnit) (liveJs : JsUnit),
    decompCppBytes cppOrig.rawBytes = some liveJs →
    decompCsBytes csOrig.rawBytes = some liveJs →
    reverseJsToTargetChecked false decompCppBytes (convertCppOriginToJs cppOrig liveJs) = some cppOrig.rawBytes ∧
    reverseJsToTargetChecked true decompCsBytes (convertCsOriginToJs csOrig liveJs) = some csOrig.rawBytes

end BabelJs.Theorems
