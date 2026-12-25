/-
  BabelJs.Validator — Zero-Shared-Code Executable Verifier Specification (`CV-1`..`CV-10`),
  Relational 4-Way Lowering Net, Pool-Coupled `BJR1` `compact.rt` Codec, Live Target Decompilers,
  Footer-Less `paste-back` Validator, Structural `canonicalAdvice` Compiler, and 24-Probe
  `statement-faults` Cross-Matrix (`VF01`..`VF16`).

  Zero axioms, zero `sorryAx`, `autoImplicit = false`. Imports ONLY `BabelJs.Model`.
-/
import BabelJs.Model

namespace BabelJs

/-! ## 1. `CV-1`: Invisible & Trojan Line-Terminator Gate (`VF03`) -/

def checkInvisibleClean (findings : List InvisibleFinding) : Bool :=
  findings.isEmpty

def validateInvisibleGate (fault : Option VerifierFault) (jsInv cppInv csInv : List InvisibleFinding) : Bool :=
  if fault == some .VF03DisableInvisibleAndLineTermGate then true
  else checkInvisibleClean jsInv && checkInvisibleClean cppInv && checkInvisibleClean csInv

/-! ## 2. `CV-3`: Strict LIFO Pushdown Dyck Verifier (`VF04`) -/

def stepDyckStack : List DelimKind → List DelimTok → Bool
  | stk, [] => stk.isEmpty
  | stk, .codeAtom :: rest => stepDyckStack stk rest
  | stk, .openD k :: rest => stepDyckStack (k :: stk) rest
  | [], .closeD _ :: _ => false
  | top :: stkRest, .closeD k :: rest =>
    if top == k then stepDyckStack stkRest rest else false

def validateDyckLifoGate (fault : Option VerifierFault) (jsD cppD csD : List DelimTok) : Bool :=
  if fault == some .VF04DisableStrictDyckLifoCheck then true
  else stepDyckStack [] jsD && stepDyckStack [] cppD && stepDyckStack [] csD

/-! ## 3. `CV-3`: `"The Net"` `LiveCode`-Only Outline & Coverage Floor (`VF05`) -/

def sanitizeSymbolStr (raw : String) : String :=
  stringOfAsciiBytes (sanitizeIdentZ (asciiBytesOfString raw))

def validateIdentSanitizedZ (raw : List UInt8) : Bool :=
  unsanitizeIdentZ (sanitizeIdentZ raw) == some raw &&
  !containsDoubleUnderscore (95 :: sanitizeIdentZ raw)

def validateStringLiteralsGate
    (jsStrs : List (List StrScalar))
    (cppStrs : List CppStrConstructor)
    (csStrs : List (List CsStrToken)) : Bool :=
  cppStrs == jsStrs.map emitCppStrSafe &&
  csStrs == jsStrs.map emitCsStrSafe

def expectedFnSymbol (jsFn : String) : String :=
  "fn_" ++ sanitizeSymbolStr jsFn

def expectedRecSymbol (jsRec : String) : String :=
  "Rec_" ++ sanitizeSymbolStr jsRec

def validateOutlineFloorGate (fault : Option VerifierFault)
    (js : JsUnit) (cpp : Cpp20Unit) (cs : CSharp13Unit) : Bool :=
  if fault == some .VF05DisableLiveOutlineAndCoverageFloor then true
  else
    !js.declaredFns.isEmpty &&
    cpp.hasEntryMain &&
    cs.hasEntryMain &&
    js.declaredFns.all (fun f =>
      let sym := expectedFnSymbol f
      cpp.liveFnSymbols.contains sym && cs.liveFnSymbols.contains sym) &&
    js.declaredRecs.all (fun (r, flds) =>
      let rsym := expectedRecSymbol r
      cpp.liveRecStructs.contains (rsym, flds) && cs.liveRecClasses.contains (rsym, flds))

/-! ## 4. `CV-2` & `CV-5`: Pool-Coupled `BJR1` `compact.rt` Codec & Seal/Axiom Audit (`VF06`, `VF08`, `VF10`) -/

def lookupBytesPool : List (List UInt8) → Nat → Option (List UInt8)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => lookupBytesPool xs k

def findBytesPoolAux : List (List UInt8) → List UInt8 → Nat → Option Nat
  | [], _, _ => none
  | x :: xs, target, idx => if x == target then some idx else findBytesPoolAux xs target (idx + 1)

def findBytesPool (pool : List (List UInt8)) (target : List UInt8) : Option Nat :=
  findBytesPoolAux pool target 0

def canonicalKwTable : List (UInt8 × List UInt8) := [
  (0x01, asciiBytesOfString "let"),
  (0x02, asciiBytesOfString "const"),
  (0x03, asciiBytesOfString "function"),
  (0x04, asciiBytesOfString "return"),
  (0x05, asciiBytesOfString "("),
  (0x06, asciiBytesOfString ")"),
  (0x07, asciiBytesOfString "{"),
  (0x08, asciiBytesOfString "}"),
  (0x09, asciiBytesOfString ";")
]

def findKwOpcode : List (UInt8 × List UInt8) → List UInt8 → Option UInt8
  | [], _ => none
  | (op, bs) :: rest, target => if bs == target then some op else findKwOpcode rest target

def lookupKwOpcode : List (UInt8 × List UInt8) → UInt8 → Option (List UInt8)
  | [], _ => none
  | (op, bs) :: rest, target => if op == target then some bs else lookupKwOpcode rest target

def encodeCstPieceBjr1 (pools : MirPools) (p : CstPiece) : EncodedCstPiece :=
  match findKwOpcode canonicalKwTable p.tokenBytes with
  | some op => { leadingTrivia := p.leadingTrivia, code := .kwOp op }
  | none =>
    match findBytesPool pools.idents p.tokenBytes with
    | some idx => { leadingTrivia := p.leadingTrivia, code := .identPoolRef idx }
    | none =>
      match findBytesPool pools.nums p.tokenBytes with
      | some idx => { leadingTrivia := p.leadingTrivia, code := .numPoolRef idx }
      | none =>
        match findBytesPool pools.strs p.tokenBytes with
        | some idx => { leadingTrivia := p.leadingTrivia, code := .strPoolRef idx }
        | none => { leadingTrivia := p.leadingTrivia, code := .rawFramed p.tokenBytes }

def decodeCstPieceBjr1 (pools : MirPools) (ep : EncodedCstPiece) : Option CstPiece :=
  match ep.code with
  | .kwOp op =>
    match lookupKwOpcode canonicalKwTable op with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .identPoolRef idx =>
    match lookupBytesPool pools.idents idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .numPoolRef idx =>
    match lookupBytesPool pools.nums idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .strPoolRef idx =>
    match lookupBytesPool pools.strs idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .rawFramed bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }

def decodeCstPiecesBjr1 (pools : MirPools) : List EncodedCstPiece → Option (List CstPiece)
  | [] => some []
  | ep :: rest =>
    match decodeCstPieceBjr1 pools ep, decodeCstPiecesBjr1 pools rest with
    | some p, some ps => some (p :: ps)
    | _, _ => none

def validateCompactVarintFrames (fault : Option VerifierFault) (frames : List (List UInt8)) : Bool :=
  let skipCanon := fault == some .VF06DisableCanonicalCompactVarintCheck
  frames.all fun fr =>
    match decodeCompactU32 fr skipCanon with
    | some (_, []) => true
    | _ => false

def encodeBjr1Payload (cst : LosslessCst) (pools : MirPools) (axioms : List String) : Bjr1Payload :=
  { flags := packBjr1Flags cst.crlfMode cst.hasBom
  , declaredAxioms := axioms
  , encodedPieces := cst.pieces.map (encodeCstPieceBjr1 pools)
  , trailingTrivia := cst.trailingTrivia
  , varintFrames := [encodeCompactU32 (UInt32.ofNat cst.pieces.length)] }

def decodeBjr1PayloadToBytes (pools : MirPools) (pay : Bjr1Payload) : Option (List UInt8) :=
  match unpackBjr1Flags pay.flags, decodeCstPiecesBjr1 pools pay.encodedPieces with
  | some (crlfMode, hasBom), some pieces =>
    some (renderLosslessCst { hasBom, crlfMode, pieces, trailingTrivia := pay.trailingTrivia })
  | _, _ => none

def isStrictlySortedUniqueStrings : List String → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictlySortedUniqueStrings (b :: rest)

def countMirPoolRefs : List EncodedCstPiece → Nat
  | [] => 0
  | ep :: rest =>
    let cur := match ep.code with
      | .identPoolRef _ | .numPoolRef _ | .strPoolRef _ => 1
      | _ => 0
    cur + countMirPoolRefs rest

def validateFooterEnvelopeWithTier (fault : Option VerifierFault)
    (cst : LosslessCst) (reqAxioms : List String) (allowlist : List String)
    (expectedTarget : String) (allowPasteBackTier : Bool) (footerOpt : Option Bjr1Footer) : Bool :=
  match footerOpt with
  | none => false
  | some f =>
    let tierOk :=
      if allowPasteBackTier then f.optTier == "paste-back"
      else (f.optTier == "verified-opt" || f.optTier == "baseline")
    f.targetLang == expectedTarget &&
    tierOk &&
    !f.payload.varintFrames.isEmpty &&
    validateCompactVarintFrames fault f.payload.varintFrames &&
    (if fault == some .VF10DisableEolAndBomPreservationCheck then true
     else isConsistentCrlfFlag cst && f.payload.flags == packBjr1Flags cst.crlfMode cst.hasBom) &&
    (if fault == some .VF08DisableVerdictSealAndAxiomOrderCheck then true
     else
       f.sealValid &&
       isStrictlySortedUniqueStrings f.payload.declaredAxioms &&
       f.payload.declaredAxioms == reqAxioms &&
       reqAxioms.all allowlist.contains) &&
    (f.payload.encodedPieces.isEmpty || countMirPoolRefs f.payload.encodedPieces > 0)

def validateFooterEnvelope (fault : Option VerifierFault)
    (cst : LosslessCst) (reqAxioms : List String) (allowlist : List String)
    (expectedTarget : String) (footerOpt : Option Bjr1Footer) : Bool :=
  validateFooterEnvelopeWithTier fault cst reqAxioms allowlist expectedTarget false footerOpt

/-! ## 5. `CV-3`: Relational 4-Way Expression & Statement Lowering Net (`VF12`, `VF13`, `VF14`, `VF15`) -/

def addVPrefix (s : String) : String := ⟨'v' :: '_' :: s.data⟩

def stripVPrefix (s : String) : Option String :=
  match s.data with
  | 'v' :: '_' :: rest => some ⟨rest⟩
  | _ => none

def expectedMirVar (jsVar : String) : String :=
  if jsVar == "inputX" then "p_inputX"
  else if jsVar == "inputY" then "p_inputY"
  else ⟨'m' :: '_' :: jsVar.data⟩

def expectedTargetVar (jsVar : String) : String :=
  addVPrefix (expectedMirVar jsVar)

def checkNumCorresponding (fault : Option VerifierFault)
    (jv mv cv csv : JsNum) (cppNegZ csNegZ : Bool) : Bool :=
  if fault == some .VF13DisableSignedZeroAndNaNCheck then
    jsNumStrictEq jv mv && jsNumStrictEq jv cv && jsNumStrictEq jv csv
  else
    isCanonicalJsNum jv &&
    jsNumBitEq jv mv &&
    jsNumBitEq jv cv &&
    jsNumBitEq jv csv &&
    (match jv with
     | .negZero => cppNegZ && csNegZ
     | _ => true)

def lookupVarBoxed : List (String × Bool) → String → Option Bool
  | [], _ => none
  | (k, b) :: rest, target => if k == target then some b else lookupVarBoxed rest target

def checkExprFourWay (fault : Option VerifierFault) (varBoxing : List (String × Bool)) :
    JsExpr → MirExpr → CppExpr → CsExpr → Bool
  | .lit jv, .mirLit mv, .cppNum cv cppNz, .csNum csv csNz =>
    checkNumCorresponding fault jv mv cv csv cppNz csNz
  | .var jn, .mirVar mn, .cppVar cn, .csVar csn =>
    let inParam := jn == "inputX" || jn == "inputY"
    let unboxedOk := inParam || lookupVarBoxed varBoxing jn == some false
    unboxedOk && mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn
  | .var jn, .mirCellGet mn, .cppFieldVal cn, .csFieldVal csn =>
    lookupVarBoxed varBoxing jn == some true &&
    mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn
  | .arith jop jl jr, .mirArith mop ml mr, .cppArith cop cl cr, .csArith csop csl csr =>
    jop == mop && jop == cop && jop == csop &&
    checkExprFourWay fault varBoxing jl ml cl csl &&
    checkExprFourWay fault varBoxing jr mr cr csr
  | .bit jop jl jr, .mirBit mop ml mr, .cppBitIntrinsic cop cmask cl cr, .csJsRtBit csop csmask csl csr =>
    let opOk :=
      if fault == some .VF14DisableShiftMaskAndUnsignedShiftCheck then true
      else (jop == mop && jop == cop && jop == csop && cmask && csmask)
    opOk &&
    checkExprFourWay fault varBoxing jl ml cl csl &&
    checkExprFourWay fault varBoxing jr mr cr csr
  | .arrGet jelems jidx, .mirArrGetChecked melems midx, .cppArrGet celems cchk cidx, .csJsRtArrGet cselems cschk csidx =>
    jelems == melems && jelems == celems && jelems == cselems &&
    cchk && cschk &&
    checkExprFourWay fault varBoxing jidx midx cidx csidx
  | .callSub2 jp1 jp2 ja1 ja2, .mirCallSub2 mp1 mp2 ma1 ma2, .cppCallSub2 cp1 cp2 ca1 ca2, .csCallSub2 csp1 csp2 csa1 csa2 =>
    let paramOk :=
      if fault == some .VF15DisableParamOrderAndRecordLayoutCheck then
        jp1 != jp2 && mp1 != mp2 && cp1 != cp2 && csp1 != csp2
      else
        jp1 != jp2 && jp1 == mp1 && jp2 == mp2 && jp1 == cp1 && jp2 == cp2 && jp1 == csp1 && jp2 == csp2
    paramOk &&
    checkExprFourWay fault varBoxing ja1 ma1 ca1 csa1 &&
    checkExprFourWay fault varBoxing ja2 ma2 ca2 csa2
  | _, _, _, _ => false

def checkStmtStepFourWay (fault : Option VerifierFault) (varBoxing : List (String × Bool))
    (js : JsStmt) (ms : MirStmt) (cpps : CppStmt) (css : CsStmt)
    (tailAllEmpty : Bool) (recCall : List (String × Bool) → Bool) : Bool :=
  match js with
  | .varDecl jn jConst false jInit =>
    match ms with
    | .mirLetVal mn mImm mInit =>
      match cpps with
      | .cppLetVal cn cConst cInit =>
        match css with
        | .csLetVal csn csRo csInit =>
          let polOk :=
            if fault == some .VF12DisableConstLetAndCapturePolarityCheck then true
            else (jConst == mImm && jConst == cConst && jConst == csRo)
          jn != "inputX" && jn != "inputY" &&
          polOk &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          checkExprFourWay fault varBoxing jInit mInit cInit csInit &&
          recCall ((jn, false) :: varBoxing)
        | _ => false
      | _ => false
    | _ => false
  | .varDecl jn jConst true jInit =>
    match ms with
    | .mirAllocCell mn mImm mInit =>
      match cpps with
      | .cppLetSharedCell cn cConst cInit =>
        match css with
        | .csLetCellObj csn csRo csInit =>
          jn != "inputX" && jn != "inputY" &&
          !jConst && !mImm && !cConst && !csRo &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          checkExprFourWay fault varBoxing jInit mInit cInit csInit &&
          recCall ((jn, true) :: varBoxing)
        | _ => false
      | _ => false
    | _ => false
  | .assignVar jn jRhs =>
    match ms with
    | .mirAssignVal mn mRhs =>
      match cpps with
      | .cppAssign cn cRhs =>
        match css with
        | .csAssign csn csRhs =>
          lookupVarBoxed varBoxing jn == some false &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          checkExprFourWay fault varBoxing jRhs mRhs cRhs csRhs &&
          recCall varBoxing
        | _ => false
      | _ => false
    | .mirCellSet mn mRhs =>
      match cpps with
      | .cppCellWrite cn cRhs =>
        match css with
        | .csCellWrite csn csRhs =>
          lookupVarBoxed varBoxing jn == some true &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          checkExprFourWay fault varBoxing jRhs mRhs cRhs csRhs &&
          recCall varBoxing
        | _ => false
      | _ => false
    | _ => false
  | .bumpCapturedTwice jn jDelta =>
    match ms with
    | .mirCloBumpTwice mn mBug mDelta =>
      match cpps with
      | .cppLambdaBumpTwice cn cBug cDelta =>
        match css with
        | .csFuncBumpTwice csn csBug csDelta =>
          let capOk :=
            if fault == some .VF12DisableConstLetAndCapturePolarityCheck then true
            else (!mBug && !cBug && !csBug)
          capOk &&
          lookupVarBoxed varBoxing jn == some true &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          jDelta == mDelta && jDelta == cDelta && jDelta == csDelta &&
          recCall varBoxing
        | _ => false
      | _ => false
    | _ => false
  | .countOddForContinue jn jLim jRunStep =>
    match ms with
    | .mirWhileContinueOdd mn mLim mStepRuns =>
      match cpps with
      | .cppForContinueOdd cn cLim cHasStep =>
        match css with
        | .csForContinueOdd csn csLim csHasStep =>
          lookupVarBoxed varBoxing jn == some false &&
          jRunStep && mStepRuns && cHasStep && csHasStep &&
          jLim == mLim && jLim == cLim && jLim == csLim &&
          mn == expectedMirVar jn && cn == expectedTargetVar jn && csn == expectedTargetVar jn &&
          recCall varBoxing
        | _ => false
      | _ => false
    | _ => false
  | .printExpr je =>
    match ms with
    | .mirPrint me =>
      match cpps with
      | .cppCoutPrint ce =>
        match css with
        | .csWriteLine cse =>
          checkExprFourWay fault varBoxing je me ce cse &&
          recCall varBoxing
        | _ => false
      | _ => false
    | _ => false
  | .ret je =>
    match ms with
    | .mirRet me =>
      match cpps with
      | .cppReturn ce =>
        match css with
        | .csReturn cse =>
          checkExprFourWay fault varBoxing je me ce cse && tailAllEmpty
        | _ => false
      | _ => false
    | _ => false

def checkStmtsFourWay (fault : Option VerifierFault) (varBoxing : List (String × Bool)) :
    List JsStmt → List MirStmt → List CppStmt → List CsStmt → Bool
  | [], mStmts, cStmts, csStmts =>
    mStmts.isEmpty && cStmts.isEmpty && csStmts.isEmpty
  | js :: jrest, mStmts, cStmts, csStmts =>
    match mStmts with
    | [] => false
    | ms :: mrest =>
      match cStmts with
      | [] => false
      | cpps :: cpprest =>
        match csStmts with
        | [] => false
        | css :: csrest =>
          checkStmtStepFourWay fault varBoxing js ms cpps css
            (jrest.isEmpty && mrest.isEmpty && cpprest.isEmpty && csrest.isEmpty)
            (fun vb' => checkStmtsFourWay fault vb' jrest mrest cpprest csrest)

def stmtListUsesPrint : List MirStmt → Bool
  | [] => false
  | .mirPrint _ :: _ => true
  | _ :: rest => stmtListUsesPrint rest

def computeRequiredAxioms (stmts : List MirStmt) : List String :=
  if stmtListUsesPrint stmts then ["host.console.log"] else []

/-! ## 6. Structural `canonicalAdvice` Forward Compiler & Live Target Decompilers -/

def lowerJsExprToMir (varBoxing : List (String × Bool)) : JsExpr → MirExpr
  | .lit v => .mirLit v
  | .var nm =>
    if lookupVarBoxed varBoxing nm == some true then .mirCellGet (expectedMirVar nm)
    else .mirVar (expectedMirVar nm)
  | .arith op l r => .mirArith op (lowerJsExprToMir varBoxing l) (lowerJsExprToMir varBoxing r)
  | .bit op l r => .mirBit op (lowerJsExprToMir varBoxing l) (lowerJsExprToMir varBoxing r)
  | .arrGet elems idx => .mirArrGetChecked elems (lowerJsExprToMir varBoxing idx)
  | .callSub2 p1 p2 a1 a2 =>
    .mirCallSub2 p1 p2 (lowerJsExprToMir varBoxing a1) (lowerJsExprToMir varBoxing a2)

def emitMirExprToCpp : MirExpr → CppExpr
  | .mirLit v => .cppNum v (v == .negZero)
  | .mirVar slot => .cppVar (addVPrefix slot)
  | .mirCellGet slot => .cppFieldVal (addVPrefix slot)
  | .mirArith op l r => .cppArith op (emitMirExprToCpp l) (emitMirExprToCpp r)
  | .mirBit op l r => .cppBitIntrinsic op true (emitMirExprToCpp l) (emitMirExprToCpp r)
  | .mirArrGetChecked elems idx => .cppArrGet elems true (emitMirExprToCpp idx)
  | .mirCallSub2 p1 p2 a1 a2 => .cppCallSub2 p1 p2 (emitMirExprToCpp a1) (emitMirExprToCpp a2)

def emitMirExprToCs : MirExpr → CsExpr
  | .mirLit v => .csNum v (v == .negZero)
  | .mirVar slot => .csVar (addVPrefix slot)
  | .mirCellGet slot => .csFieldVal (addVPrefix slot)
  | .mirArith op l r => .csArith op (emitMirExprToCs l) (emitMirExprToCs r)
  | .mirBit op l r => .csJsRtBit op true (emitMirExprToCs l) (emitMirExprToCs r)
  | .mirArrGetChecked elems idx => .csJsRtArrGet elems true (emitMirExprToCs idx)
  | .mirCallSub2 p1 p2 a1 a2 => .csCallSub2 p1 p2 (emitMirExprToCs a1) (emitMirExprToCs a2)

def lowerJsStmtsToMir (varBoxing : List (String × Bool)) : List JsStmt → List MirStmt
  | [] => []
  | s :: rest =>
    match s with
    | .varDecl nm isConst false init =>
      .mirLetVal (expectedMirVar nm) isConst (lowerJsExprToMir varBoxing init) ::
        lowerJsStmtsToMir ((nm, false) :: varBoxing) rest
    | .varDecl nm isConst true init =>
      .mirAllocCell (expectedMirVar nm) isConst (lowerJsExprToMir varBoxing init) ::
        lowerJsStmtsToMir ((nm, true) :: varBoxing) rest
    | .assignVar nm rhs =>
      let mrhs := lowerJsExprToMir varBoxing rhs
      let hd :=
        if lookupVarBoxed varBoxing nm == some true then .mirCellSet (expectedMirVar nm) mrhs
        else .mirAssignVal (expectedMirVar nm) mrhs
      hd :: lowerJsStmtsToMir varBoxing rest
    | .bumpCapturedTwice nm delta =>
      .mirCloBumpTwice (expectedMirVar nm) false delta :: lowerJsStmtsToMir varBoxing rest
    | .countOddForContinue nm lim runStep =>
      .mirWhileContinueOdd (expectedMirVar nm) lim runStep :: lowerJsStmtsToMir varBoxing rest
    | .printExpr e =>
      .mirPrint (lowerJsExprToMir varBoxing e) :: lowerJsStmtsToMir varBoxing rest
    | .ret e =>
      [.mirRet (lowerJsExprToMir varBoxing e)]

def emitMirStmtsToCpp : List MirStmt → List CppStmt
  | [] => []
  | s :: rest =>
    match s with
    | .mirLetVal slot imm init => .cppLetVal (addVPrefix slot) imm (emitMirExprToCpp init) :: emitMirStmtsToCpp rest
    | .mirAllocCell slot imm init => .cppLetSharedCell (addVPrefix slot) imm (emitMirExprToCpp init) :: emitMirStmtsToCpp rest
    | .mirAssignVal slot rhs => .cppAssign (addVPrefix slot) (emitMirExprToCpp rhs) :: emitMirStmtsToCpp rest
    | .mirCellSet slot rhs => .cppCellWrite (addVPrefix slot) (emitMirExprToCpp rhs) :: emitMirStmtsToCpp rest
    | .mirCloBumpTwice slot bug d => .cppLambdaBumpTwice (addVPrefix slot) bug d :: emitMirStmtsToCpp rest
    | .mirWhileContinueOdd slot lim st => .cppForContinueOdd (addVPrefix slot) lim st :: emitMirStmtsToCpp rest
    | .mirPrint e => .cppCoutPrint (emitMirExprToCpp e) :: emitMirStmtsToCpp rest
    | .mirRet e => .cppReturn (emitMirExprToCpp e) :: emitMirStmtsToCpp rest

def emitMirStmtsToCs : List MirStmt → List CsStmt
  | [] => []
  | s :: rest =>
    match s with
    | .mirLetVal slot imm init => .csLetVal (addVPrefix slot) imm (emitMirExprToCs init) :: emitMirStmtsToCs rest
    | .mirAllocCell slot imm init => .csLetCellObj (addVPrefix slot) imm (emitMirExprToCs init) :: emitMirStmtsToCs rest
    | .mirAssignVal slot rhs => .csAssign (addVPrefix slot) (emitMirExprToCs rhs) :: emitMirStmtsToCs rest
    | .mirCellSet slot rhs => .csCellWrite (addVPrefix slot) (emitMirExprToCs rhs) :: emitMirStmtsToCs rest
    | .mirCloBumpTwice slot bug d => .csFuncBumpTwice (addVPrefix slot) bug d :: emitMirStmtsToCs rest
    | .mirWhileContinueOdd slot lim st => .csForContinueOdd (addVPrefix slot) lim st :: emitMirStmtsToCs rest
    | .mirPrint e => .csWriteLine (emitMirExprToCs e) :: emitMirStmtsToCs rest
    | .mirRet e => .csReturn (emitMirExprToCs e) :: emitMirStmtsToCs rest

def natDecimalBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, n, acc => UInt8.ofNat (48 + (n % 10)) :: acc
  | fuel + 1, n, acc =>
    if n < 10 then UInt8.ofNat (48 + n) :: acc
    else natDecimalBytesAux fuel (n / 10) (UInt8.ofNat (48 + (n % 10)) :: acc)

def natDecimalBytes (n : Nat) : List UInt8 :=
  natDecimalBytesAux n n []

def extractExprNumTokens : MirExpr → List (List UInt8)
  | .mirLit (.finite n) =>
    if n >= 0 then [natDecimalBytes n.toNat]
    else [45 :: natDecimalBytes n.natAbs]
  | .mirLit _ => []
  | .mirVar _ | .mirCellGet _ => []
  | .mirArith _ l r | .mirBit _ l r | .mirCallSub2 _ _ l r =>
    extractExprNumTokens l ++ extractExprNumTokens r
  | .mirArrGetChecked _ idx => extractExprNumTokens idx

def extractStmtsNumTokens : List MirStmt → List (List UInt8)
  | [] => []
  | s :: rest =>
    let hd := match s with
      | .mirLetVal _ _ init | .mirAllocCell _ _ init => extractExprNumTokens init
      | .mirAssignVal _ rhs | .mirCellSet _ rhs => extractExprNumTokens rhs
      | .mirCloBumpTwice _ _ (.finite n) =>
        if n >= 0 then [natDecimalBytes n.toNat] else []
      | .mirCloBumpTwice _ _ _ => []
      | .mirWhileContinueOdd _ lim _ => [natDecimalBytes lim]
      | .mirPrint e | .mirRet e => extractExprNumTokens e
    hd ++ extractStmtsNumTokens rest

def stripCharPrefix : List Char → List Char → Option (List Char)
  | [], s => some s
  | p :: ps, c :: cs => if p == c then stripCharPrefix ps cs else none
  | _ :: _, [] => none

def stripTargetSymPrefix (pfx : String) (sym : String) : String :=
  match stripCharPrefix pfx.data sym.data with
  | some rest =>
    let san : String := ⟨rest⟩
    match unsanitizeIdentZ (asciiBytesOfString san) with
    | some raw => stringOfAsciiBytes raw
    | none => san
  | none => sym

def buildPoolsFromTargetOutline (fnSyms : List String) (recSyms : List String) (mStmts : List MirStmt) : MirPools :=
  let idents :=
    (fnSyms.map (stripTargetSymPrefix "fn_") ++ recSyms.map (stripTargetSymPrefix "Rec_") ++
      fnSyms ++ recSyms).map asciiBytesOfString
  let nums := extractStmtsNumTokens mStmts
  { idents, nums, strs := [] }

def buildTargetOriginPoolsFromLiveJs (liveJs : JsUnit) : MirPools :=
  let mStmts := lowerJsStmtsToMir [] liveJs.stmts
  let fnSyms := liveJs.declaredFns.map expectedFnSymbol
  let recSyms := liveJs.declaredRecs.map (fun (r, _) => expectedRecSymbol r)
  buildPoolsFromTargetOutline fnSyms recSyms mStmts

def checkFpContractOff (fault : Option VerifierFault) (fpContractOff : Bool) : Bool :=
  if fault == some .VF05DisableLiveOutlineAndCoverageFloor then true
  else fpContractOff

def stripLiveFooterCpp (c : Cpp20Unit) : Cpp20Unit := { c with footerOpt := none }
def stripLiveFooterCs (c : CSharp13Unit) : CSharp13Unit := { c with footerOpt := none }

/-- Decompile live C++20 AST back into `MirStmt` list (without reading any footer!). -/
def decompileCppExprToMir : CppExpr → Option MirExpr
  | .cppNum v nz =>
    if v == .negZero && !nz then some (.mirLit (.finite 0)) else some (.mirLit v)
  | .cppVar vSym => Option.map .mirVar (stripVPrefix vSym)
  | .cppFieldVal vSym => Option.map .mirCellGet (stripVPrefix vSym)
  | .cppArith op l r => do
    let ml ← decompileCppExprToMir l
    let mr ← decompileCppExprToMir r
    some (.mirArith op ml mr)
  | .cppBitIntrinsic op masked l r =>
    if !masked then none
    else do
      let ml ← decompileCppExprToMir l
      let mr ← decompileCppExprToMir r
      some (.mirBit op ml mr)
  | .cppArrGet elems chk idx =>
    if !chk then none
    else do
      let midx ← decompileCppExprToMir idx
      some (.mirArrGetChecked elems midx)
  | .cppCallSub2 p1 p2 a1 a2 => do
    let ma1 ← decompileCppExprToMir a1
    let ma2 ← decompileCppExprToMir a2
    some (.mirCallSub2 p1 p2 ma1 ma2)

def decompileCppStmtsToMir : List CppStmt → Option (List MirStmt)
  | [] => some []
  | s :: rest => do
    let tail ← decompileCppStmtsToMir rest
    match s with
    | .cppLetVal vSym isC init => do
      let slot ← stripVPrefix vSym
      let mi ← decompileCppExprToMir init
      some (.mirLetVal slot isC mi :: tail)
    | .cppLetSharedCell vSym isC init => do
      let slot ← stripVPrefix vSym
      let mi ← decompileCppExprToMir init
      some (.mirAllocCell slot isC mi :: tail)
    | .cppAssign vSym rhs => do
      let slot ← stripVPrefix vSym
      let mr ← decompileCppExprToMir rhs
      some (.mirAssignVal slot mr :: tail)
    | .cppCellWrite vSym rhs => do
      let slot ← stripVPrefix vSym
      let mr ← decompileCppExprToMir rhs
      some (.mirCellSet slot mr :: tail)
    | .cppLambdaBumpTwice vSym bug d => do
      let slot ← stripVPrefix vSym
      some (.mirCloBumpTwice slot bug d :: tail)
    | .cppForContinueOdd vSym lim st => do
      let slot ← stripVPrefix vSym
      some (.mirWhileContinueOdd slot lim st :: tail)
    | .cppCoutPrint e => do
      let me ← decompileCppExprToMir e
      some (.mirPrint me :: tail)
    | .cppReturn e => do
      let me ← decompileCppExprToMir e
      some (.mirRet me :: tail)

def decompileCsExprToMir : CsExpr → Option MirExpr
  | .csNum v nz =>
    if v == .negZero && !nz then some (.mirLit (.finite 0)) else some (.mirLit v)
  | .csVar vSym => Option.map .mirVar (stripVPrefix vSym)
  | .csFieldVal vSym => Option.map .mirCellGet (stripVPrefix vSym)
  | .csArith op l r => do
    let ml ← decompileCsExprToMir l
    let mr ← decompileCsExprToMir r
    some (.mirArith op ml mr)
  | .csJsRtBit op masked l r =>
    if !masked then none
    else do
      let ml ← decompileCsExprToMir l
      let mr ← decompileCsExprToMir r
      some (.mirBit op ml mr)
  | .csJsRtArrGet elems chk idx =>
    if !chk then none
    else do
      let midx ← decompileCsExprToMir idx
      some (.mirArrGetChecked elems midx)
  | .csCallSub2 p1 p2 a1 a2 => do
    let ma1 ← decompileCsExprToMir a1
    let ma2 ← decompileCsExprToMir a2
    some (.mirCallSub2 p1 p2 ma1 ma2)

def decompileCsStmtsToMir : List CsStmt → Option (List MirStmt)
  | [] => some []
  | s :: rest => do
    let tail ← decompileCsStmtsToMir rest
    match s with
    | .csLetVal vSym isRo init => do
      let slot ← stripVPrefix vSym
      let mi ← decompileCsExprToMir init
      some (.mirLetVal slot isRo mi :: tail)
    | .csLetCellObj vSym isRo init => do
      let slot ← stripVPrefix vSym
      let mi ← decompileCsExprToMir init
      some (.mirAllocCell slot isRo mi :: tail)
    | .csAssign vSym rhs => do
      let slot ← stripVPrefix vSym
      let mr ← decompileCsExprToMir rhs
      some (.mirAssignVal slot mr :: tail)
    | .csCellWrite vSym rhs => do
      let slot ← stripVPrefix vSym
      let mr ← decompileCsExprToMir rhs
      some (.mirCellSet slot mr :: tail)
    | .csFuncBumpTwice vSym bug d => do
      let slot ← stripVPrefix vSym
      some (.mirCloBumpTwice slot bug d :: tail)
    | .csForContinueOdd vSym lim st => do
      let slot ← stripVPrefix vSym
      some (.mirWhileContinueOdd slot lim st :: tail)
    | .csWriteLine e => do
      let me ← decompileCsExprToMir e
      some (.mirPrint me :: tail)
    | .csReturn e => do
      let me ← decompileCsExprToMir e
      some (.mirRet me :: tail)

/-- Structural `JS -> JS-MIR` unit compiler. -/
def compileMirUnit (js : JsUnit) : MirUnit :=
  let mStmts := lowerJsStmtsToMir [] js.stmts
  let reqAx := computeRequiredAxioms mStmts
  let fnSyms := js.declaredFns.map expectedFnSymbol
  let recNames := (js.declaredRecs.map (fun (r, fs) => (expectedRecSymbol r, fs))).map Prod.fst
  let pools := buildPoolsFromTargetOutline fnSyms recNames mStmts
  { records := js.declaredRecs
  , functions := js.declaredFns
  , stmts := mStmts
  , pools
  , requiredAxioms := reqAx }

/-- Structural `JS -> C++20` round-trip unit compiler. -/
def compileCppUnit (js : JsUnit) : Cpp20Unit :=
  let mir := compileMirUnit js
  let pay := encodeBjr1Payload js.cst mir.pools mir.requiredAxioms
  { hasEntryMain := true
  , liveFnSymbols := js.declaredFns.map expectedFnSymbol
  , liveRecStructs := js.declaredRecs.map (fun (r, fs) => (expectedRecSymbol r, fs))
  , commentSpoofedSymbols := []
  , emittedStrings := js.stringScalars.map emitCppStrSafe
  , stmts := emitMirStmtsToCpp mir.stmts
  , dyckTokens := [.openD .paren, .closeD .paren, .openD .brace, .closeD .brace]
  , invisible := []
  , footerOpt := some { targetLang := "cpp20", optTier := "verified-opt", sealValid := true, payload := pay } }

/-- Structural `JS -> C# 13` round-trip unit compiler. -/
def compileCsUnit (js : JsUnit) : CSharp13Unit :=
  let mir := compileMirUnit js
  let pay := encodeBjr1Payload js.cst mir.pools mir.requiredAxioms
  { hasEntryMain := true
  , liveFnSymbols := js.declaredFns.map expectedFnSymbol
  , liveRecClasses := js.declaredRecs.map (fun (r, fs) => (expectedRecSymbol r, fs))
  , commentSpoofedSymbols := []
  , emittedStrings := js.stringScalars.map emitCsStrSafe
  , stmts := emitMirStmtsToCs mir.stmts
  , dyckTokens := [.openD .paren, .closeD .paren, .openD .brace, .closeD .brace]
  , invisible := []
  , footerOpt := some { targetLang := "csharp13", optTier := "verified-opt", sealValid := true, payload := pay } }

/-- Structural forward compiler producing `(MirUnit, Cpp20Unit, CSharp13Unit)` from `JsUnit`. -/
def compileJsToTargets (js : JsUnit) : MirUnit × Cpp20Unit × CSharp13Unit :=
  (compileMirUnit js, compileCppUnit js, compileCsUnit js)

/-- Coupled reverse pipeline `C++20 -> JS bytes` (`PutGet` + `GetPut` live-body lock, rebuilding pools from decompiled MIR!). -/
def reverseCppChecked (reemitOracle : List UInt8 → Option Cpp20Unit) (cpp : Cpp20Unit) : Option (List UInt8) :=
  match cpp.footerOpt, decompileCppStmtsToMir cpp.stmts with
  | some footer, some mStmts =>
    if footer.targetLang != "cpp20" || !footer.sealValid || !validateCompactVarintFrames none footer.payload.varintFrames then
      none
    else
      let pools := buildPoolsFromTargetOutline cpp.liveFnSymbols (cpp.liveRecStructs.map Prod.fst) mStmts
      match decodeBjr1PayloadToBytes pools footer.payload with
      | none => none
      | some jsBytes =>
        match reemitOracle jsBytes with
        | none => none
        | some reCpp =>
          if stripLiveFooterCpp reCpp == stripLiveFooterCpp cpp then some jsBytes else none
  | _, _ => none

/-- Coupled reverse pipeline `C# 13 -> JS bytes` (`PutGet` + `GetPut` live-body lock, rebuilding pools from decompiled MIR!). -/
def reverseCsChecked (reemitOracle : List UInt8 → Option CSharp13Unit) (cs : CSharp13Unit) : Option (List UInt8) :=
  match cs.footerOpt, decompileCsStmtsToMir cs.stmts with
  | some footer, some mStmts =>
    if footer.targetLang != "csharp13" || !footer.sealValid || !validateCompactVarintFrames none footer.payload.varintFrames then
      none
    else
      let pools := buildPoolsFromTargetOutline cs.liveFnSymbols (cs.liveRecClasses.map Prod.fst) mStmts
      match decodeBjr1PayloadToBytes pools footer.payload with
      | none => none
      | some jsBytes =>
        match reemitOracle jsBytes with
        | none => none
        | some reCs =>
          if stripLiveFooterCs reCs == stripLiveFooterCs cs then some jsBytes else none
  | _, _ => none

/-! ## 7. Master `VerifierDoor` (`verifyConversionBundle`) & `paste-back` (`verifyPasteBackBundle`) -/

def verifyClaimsAux (ign : Bool) (tbl : List (Nat × String)) : List (Nat × String) → Bool
  | [] => true
  | (iid, orig) :: rest =>
    match claimOriginSlot tbl iid orig ign with
    | none => false
    | some tbl' => verifyClaimsAux ign tbl' rest

def verifyItemClaimsTable (fault : Option VerifierFault) (claims : List (Nat × String)) : Bool :=
  verifyClaimsAux (fault == some .VF11DisableItemIdCollisionRefusal) [] claims

def verifyConversionBundle (fault : Option VerifierFault) (b : ConversionBundle) : Bool :=
  let reqAx := computeRequiredAxioms b.mirUnit.stmts
  validateInvisibleGate fault b.jsUnit.invisible b.cppUnit.invisible b.csUnit.invisible &&
  validateDyckLifoGate fault b.jsUnit.dyckTokens b.cppUnit.dyckTokens b.csUnit.dyckTokens &&
  validateOutlineFloorGate fault b.jsUnit b.cppUnit b.csUnit &&
  validateStringLiteralsGate b.jsUnit.stringScalars b.cppUnit.emittedStrings b.csUnit.emittedStrings &&
  validateFooterEnvelope fault b.jsUnit.cst reqAx b.allowlistedAxioms "cpp20" b.cppUnit.footerOpt &&
  validateFooterEnvelope fault b.jsUnit.cst reqAx b.allowlistedAxioms "csharp13" b.csUnit.footerOpt &&
  (if fault == some .VF08DisableVerdictSealAndAxiomOrderCheck then true
   else b.mirUnit.requiredAxioms == reqAx) &&
  verifyItemClaimsTable fault b.itemClaims &&
  checkStmtsFourWay fault [] b.jsUnit.stmts b.mirUnit.stmts b.cppUnit.stmts b.csUnit.stmts &&
  (if fault == some .VF07DisableLiveBodyReemitLock then true
   else
     stripLiveFooterCpp b.cppUnit == stripLiveFooterCpp b.reemittedCppLive &&
     stripLiveFooterCs b.csUnit == stripLiveFooterCs b.reemittedCsLive) &&
  (if fault == some .VF01DisableCppByteIdentityCheck then true
   else b.jsUnit.rawBytes == b.recoveredJsFromCpp) &&
  (if fault == some .VF02DisableCsharpByteIdentityCheck then true
   else b.jsUnit.rawBytes == b.recoveredJsFromCs) &&
  (if fault == some .VF09DisableCrossTargetDiamondCheck then true
   else b.crossTargetCppFromCs == b.cppUnit)

/-- Verify direct footer-less `C++20 / C# 13 -> Typed JS -> C++20 / C# 13` `paste-back` authoring (`VF16`). -/
def verifyPasteBackBundle (fault : Option VerifierFault) (pb : PasteBackBundle) : Bool :=
  let (expMir, reCppFromJs, reCsFromJs) := compileJsToTargets pb.decompiledJs
  pb.authoredCpp.footerOpt.isNone &&
  pb.authoredCs.footerOpt.isNone &&
  checkInvisibleClean pb.authoredCpp.invisible &&
  checkInvisibleClean pb.authoredCs.invisible &&
  checkInvisibleClean pb.decompiledJs.invisible &&
  stepDyckStack [] pb.authoredCpp.dyckTokens &&
  stepDyckStack [] pb.authoredCs.dyckTokens &&
  stepDyckStack [] pb.decompiledJs.dyckTokens &&
  pb.authoredCpp.hasEntryMain &&
  pb.authoredCs.hasEntryMain &&
  !pb.decompiledJs.declaredFns.isEmpty &&
  decompileCppStmtsToMir pb.authoredCpp.stmts == some expMir.stmts &&
  decompileCsStmtsToMir pb.authoredCs.stmts == some expMir.stmts &&
  checkStmtsFourWay fault []
    pb.decompiledJs.stmts
    expMir.stmts
    pb.authoredCpp.stmts
    pb.authoredCs.stmts &&
  (if fault == some .VF16DisablePasteBackFixedPointCheck then true
   else
     stripLiveFooterCpp reCppFromJs == pb.authoredCpp &&
     stripLiveFooterCs reCsFromJs == pb.authoredCs &&
     pb.reemittedCpp == pb.authoredCpp &&
     pb.reemittedCs == pb.authoredCs &&
     pb.recompiledJs == pb.decompiledJs)

/-- Structural `canonicalAdvice` compiler (zero input-specific table lookup!). -/
def canonicalAdvice (js : JsUnit) : ConversionBundle :=
  let (mir, cpp, cs) := compileJsToTargets js
  let raw := js.rawBytes
  { jsUnit := js
  , mirUnit := mir
  , cppUnit := cpp
  , csUnit := cs
  , recoveredJsFromCpp := raw
  , recoveredJsFromCs := raw
  , reemittedCppLive := stripLiveFooterCpp cpp
  , reemittedCsLive := stripLiveFooterCs cs
  , crossTargetCppFromCs := cpp
  , allowlistedAxioms := ["host.console.log"]
  , itemClaims := [(42001, js.relPath)] }

/-- Rattle untrusted-`advice` + `VerifierDoor` + fail-closed baseline fallback pipeline (`T18`). -/
def runVerifiedPipeline (advice : JsUnit → ConversionBundle) (js : JsUnit) : PipelineResult :=
  let cand := advice js
  if cand.jsUnit == js && verifyConversionBundle none cand then
    .acceptedBundle cand
  else
    .fallbackBaselineJs js

/-! ## 8. Canonical Control Corpus Units (`T19`, `T20`, `T17`) & 35 Hostile Probes (`C06`, `C07`) -/

def sampleControlJs : JsUnit := {
  relPath := "samples/01_control_full.js"
  cst := {
    hasBom := true
    crlfMode := true
    pieces := [
      { leadingTrivia := [47, 47, 32, 111, 107, 13, 10], tokenBytes := asciiBytesOfString "function" },
      { leadingTrivia := [32], tokenBytes := asciiBytesOfString "main" }
    ]
    trailingTrivia := [13, 10]
  }
  declaredFns := ["main"]
  declaredRecs := [("Point", ["x", "y"])]
  stringScalars := [[.asciiPrintable 111, .nulByte, .unicodeLineSep2028]]
  stmts := [
    .varDecl "kScale" true false (.lit (.finite 10)),
    .varDecl "acc" false true (.lit (.finite 20)),
    .bumpCapturedTwice "acc" (.finite 5),
    .varDecl "oddSum" false false (.lit (.finite 0)),
    .countOddForContinue "oddSum" 6 true,
    .varDecl "negZ" true false (.arith .add (.lit .negZero) (.lit .negZero)),
    .varDecl "shifted" true false (.bit .shrUnsigned (.lit (.finite (-1))) (.lit (.finite 0))),
    .printExpr (.var "oddSum"),
    .ret (.arith .add (.var "acc") (.callSub2 "lhs" "rhs" (.var "kScale") (.lit (.finite 3))))
  ]
  dyckTokens := [.openD .paren, .closeD .paren, .openD .brace, .openD .bracket, .closeD .bracket, .closeD .brace]
  invisible := []
}

def sampleControlBundle : ConversionBundle := canonicalAdvice sampleControlJs

/-- Two distinct `.js` byte sequences (`sampleUnfoldedJs.rawBytes ≠ sampleFoldedJs.rawBytes`)
    that compile to the IDENTICAL optimized live C++20 & C# 13 bodies while round-tripping byte-identically! -/
def sampleUnfoldedJs : JsUnit := {
  relPath := "samples/unfolded_crlf_bom.js"
  cst := {
    hasBom := true
    crlfMode := true
    pieces := [
      { leadingTrivia := [47, 47, 32, 111, 107, 13, 10], tokenBytes := asciiBytesOfString "function" },
      { leadingTrivia := [32], tokenBytes := asciiBytesOfString "main" },
      { leadingTrivia := [32], tokenBytes := asciiBytesOfString "(" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "90" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString ")" }
    ]
    trailingTrivia := [13, 10]
  }
  declaredFns := ["main"]
  declaredRecs := []
  stmts := [.ret (.lit (.finite 90))]
  dyckTokens := [.openD .paren, .closeD .paren, .openD .brace, .closeD .brace]
  invisible := []
}

def sampleFoldedJs : JsUnit := {
  relPath := "samples/folded_lf_clean.js"
  cst := {
    hasBom := false
    crlfMode := false
    pieces := [
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "function" },
      { leadingTrivia := [32], tokenBytes := asciiBytesOfString "main" },
      { leadingTrivia := [32], tokenBytes := asciiBytesOfString "90" }
    ]
    trailingTrivia := [10]
  }
  declaredFns := ["main"]
  declaredRecs := []
  stmts := [.ret (.lit (.finite 90))]
  dyckTokens := [.openD .brace, .closeD .brace]
  invisible := []
}

def samplePasteBackBundle : PasteBackBundle :=
  let js : JsUnit := {
    relPath := "authored/paste_back.js"
    cst := {
      hasBom := false
      crlfMode := false
      pieces := [
        { leadingTrivia := [], tokenBytes := asciiBytesOfString "function" },
        { leadingTrivia := [32], tokenBytes := asciiBytesOfString "main" }
      ]
      trailingTrivia := [10]
    }
    declaredFns := ["main"]
    declaredRecs := []
    stmts := [
      .varDecl "x" false false (.lit (.finite 40)),
      .assignVar "x" (.arith .add (.var "x") (.lit (.finite 2))),
      .ret (.var "x")
    ]
    dyckTokens := [.openD .brace, .closeD .brace]
    invisible := []
  }
  let (_, cppWithFooter, csWithFooter) := compileJsToTargets js
  let authoredCpp := stripLiveFooterCpp cppWithFooter
  let authoredCs := stripLiveFooterCs csWithFooter
  { authoredCpp
  , authoredCs
  , decompiledJs := js
  , reemittedCpp := authoredCpp
  , reemittedCs := authoredCs
  , recompiledJs := js }

/-- Hostile probe variants exercising all 16 `VerifierFault`s (`HP_01`..`HP_35`). -/
def convertCppOriginToJs (cppOrig : Cpp20OriginUnit) (liveJs : JsUnit) : CoupledJsFromTarget :=
  let pools := buildTargetOriginPoolsFromLiveJs liveJs
  let reqAx := computeRequiredAxioms (lowerJsStmtsToMir [] liveJs.stmts)
  let pay := encodeBjr1Payload cppOrig.cst pools reqAx
  { liveJs
  , originFooter := { targetLang := "origin-cpp20", optTier := "paste-back", sealValid := true, payload := pay } }

def convertCsOriginToJs (csOrig : CSharp13OriginUnit) (liveJs : JsUnit) : CoupledJsFromTarget :=
  let pools := buildTargetOriginPoolsFromLiveJs liveJs
  let reqAx := computeRequiredAxioms (lowerJsStmtsToMir [] liveJs.stmts)
  let pay := encodeBjr1Payload csOrig.cst pools reqAx
  { liveJs
  , originFooter := { targetLang := "origin-csharp13", optTier := "paste-back", sealValid := true, payload := pay } }

/-- Coupled reverse pipeline `JS (origin-cpp20 / origin-csharp13) -> C++20 / C# 13 bytes`,
    rebuilding pools SOLELY from live `art.liveJs` and enforcing mandatory live-JS `PutGet` lock! -/
def reverseJsToTargetChecked (isCs : Bool) (reemitJsOracle : List UInt8 → Option JsUnit) (art : CoupledJsFromTarget) : Option (List UInt8) :=
  let expectedTarget := if isCs then "origin-csharp13" else "origin-cpp20"
  if art.originFooter.targetLang != expectedTarget || art.originFooter.optTier != "paste-back" ||
     !art.originFooter.sealValid || !validateCompactVarintFrames none art.originFooter.payload.varintFrames then
    none
  else
    let pools := buildTargetOriginPoolsFromLiveJs art.liveJs
    match decodeBjr1PayloadToBytes pools art.originFooter.payload with
    | none => none
    | some targetBytes =>
      match reemitJsOracle targetBytes with
      | none => none
      | some reJs =>
        if reJs == art.liveJs then some targetBytes else none

def sampleTargetOriginPair : TargetOriginPairBundle :=
  let pb := samplePasteBackBundle
  let cppCst : LosslessCst := {
    hasBom := true
    crlfMode := true
    pieces := [
      { leadingTrivia := [47, 47, 32, 99, 112, 112, 13, 10], tokenBytes := asciiBytesOfString "fn_main" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "(" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString ")" }
    ]
    trailingTrivia := [13, 10]
  }
  let csCst : LosslessCst := {
    hasBom := true
    crlfMode := true
    pieces := [
      { leadingTrivia := [47, 47, 32, 99, 115, 13, 10], tokenBytes := asciiBytesOfString "fn_main" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "(" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString ")" }
    ]
    trailingTrivia := [13, 10]
  }
  let origCpp : Cpp20OriginUnit := {
    relPath := "authored/origin.cpp"
    cst := cppCst
    unit := { pb.authoredCpp with liveFnSymbols := ["fn_main"] }
  }
  let origCs : CSharp13OriginUnit := {
    relPath := "authored/origin.cs"
    cst := csCst
    unit := { pb.authoredCs with liveFnSymbols := ["fn_main"] }
  }
  let jsFromCpp := convertCppOriginToJs origCpp pb.decompiledJs
  let jsFromCs := convertCsOriginToJs origCs pb.decompiledJs
  { origCpp
  , origCs
  , jsFromCpp
  , jsFromCs
  , recoveredCppBytes := origCpp.rawBytes
  , recoveredCsBytes := origCs.rawBytes
  , reemittedJsFromCppLive := pb.decompiledJs
  , reemittedJsFromCsLive := pb.decompiledJs }

def sampleFoldedTargetOriginPair : TargetOriginPairBundle :=
  let jsF := sampleFoldedJs
  let acpp := stripLiveFooterCpp (compileCppUnit jsF)
  let acs := stripLiveFooterCs (compileCsUnit jsF)
  let cppCst : LosslessCst := {
    hasBom := false
    crlfMode := false
    pieces := [
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "fn_main" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "90" }
    ]
    trailingTrivia := [10]
  }
  let csCst : LosslessCst := {
    hasBom := false
    crlfMode := false
    pieces := [
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "fn_main" },
      { leadingTrivia := [], tokenBytes := asciiBytesOfString "90" }
    ]
    trailingTrivia := [10]
  }
  let origCpp : Cpp20OriginUnit := {
    relPath := "authored/folded.cpp"
    cst := cppCst
    unit := { acpp with liveFnSymbols := ["fn_main"] }
    hasFpContractOffPragma := true
  }
  let origCs : CSharp13OriginUnit := {
    relPath := "authored/folded.cs"
    cst := csCst
    unit := { acs with liveFnSymbols := ["fn_main"] }
  }
  let jsFromCpp := convertCppOriginToJs origCpp jsF
  let jsFromCs := convertCsOriginToJs origCs jsF
  { origCpp
  , origCs
  , jsFromCpp
  , jsFromCs
  , recoveredCppBytes := origCpp.rawBytes
  , recoveredCsBytes := origCs.rawBytes
  , reemittedJsFromCppLive := jsF
  , reemittedJsFromCsLive := jsF }

inductive HostileKind where
  | bundle (b : ConversionBundle)
  | pasteBack (pb : PasteBackBundle)
  | targetOrigin (tb : TargetOriginPairBundle)
  deriving DecidableEq, Repr

structure HostileProbe where
  id : String
  kind : HostileKind
  deriving DecidableEq, Repr

def verifyTargetOriginPair (fault : Option VerifierFault) (tb : TargetOriginPairBundle) : Bool :=
  let expMirCpp := lowerJsStmtsToMir [] tb.jsFromCpp.liveJs.stmts
  let expMirCs := lowerJsStmtsToMir [] tb.jsFromCs.liveJs.stmts
  let reqAxCpp := computeRequiredAxioms expMirCpp
  let reqAxCs := computeRequiredAxioms expMirCs
  let poolsCpp := buildTargetOriginPoolsFromLiveJs tb.jsFromCpp.liveJs
  let poolsCs := buildTargetOriginPoolsFromLiveJs tb.jsFromCs.liveJs
  checkFpContractOff fault tb.origCpp.hasFpContractOffPragma &&
  validateInvisibleGate fault tb.jsFromCpp.liveJs.invisible tb.origCpp.unit.invisible tb.origCs.unit.invisible &&
  checkInvisibleClean tb.jsFromCs.liveJs.invisible &&
  validateDyckLifoGate fault tb.jsFromCpp.liveJs.dyckTokens tb.origCpp.unit.dyckTokens tb.origCs.unit.dyckTokens &&
  stepDyckStack [] tb.jsFromCs.liveJs.dyckTokens &&
  validateOutlineFloorGate fault tb.jsFromCpp.liveJs tb.origCpp.unit tb.origCs.unit &&
  validateOutlineFloorGate fault tb.jsFromCs.liveJs tb.origCpp.unit tb.origCs.unit &&
  validateStringLiteralsGate tb.jsFromCpp.liveJs.stringScalars tb.origCpp.unit.emittedStrings tb.origCs.unit.emittedStrings &&
  validateStringLiteralsGate tb.jsFromCs.liveJs.stringScalars tb.origCpp.unit.emittedStrings tb.origCs.unit.emittedStrings &&
  tb.origCpp.unit.footerOpt.isNone &&
  tb.origCs.unit.footerOpt.isNone &&
  validateFooterEnvelopeWithTier fault tb.origCpp.cst reqAxCpp ["host.console.log"] "origin-cpp20" true (some tb.jsFromCpp.originFooter) &&
  decodeBjr1PayloadToBytes poolsCpp tb.jsFromCpp.originFooter.payload == some tb.recoveredCppBytes &&
  validateFooterEnvelopeWithTier fault tb.origCs.cst reqAxCs ["host.console.log"] "origin-csharp13" true (some tb.jsFromCs.originFooter) &&
  decodeBjr1PayloadToBytes poolsCs tb.jsFromCs.originFooter.payload == some tb.recoveredCsBytes &&
  checkStmtsFourWay fault [] tb.jsFromCpp.liveJs.stmts expMirCpp tb.origCpp.unit.stmts tb.origCs.unit.stmts &&
  checkStmtsFourWay fault [] tb.jsFromCs.liveJs.stmts expMirCs tb.origCpp.unit.stmts tb.origCs.unit.stmts &&
  (if fault == some .VF07DisableLiveBodyReemitLock then true
   else
     tb.jsFromCpp.liveJs == tb.reemittedJsFromCppLive &&
     tb.jsFromCs.liveJs == tb.reemittedJsFromCsLive) &&
  (if fault == some .VF09DisableCrossTargetDiamondCheck then true
   else tb.jsFromCpp.liveJs == tb.jsFromCs.liveJs) &&
  (if fault == some .VF01DisableCppByteIdentityCheck then true
   else tb.origCpp.rawBytes == tb.recoveredCppBytes) &&
  (if fault == some .VF02DisableCsharpByteIdentityCheck then true
   else tb.origCs.rawBytes == tb.recoveredCsBytes)

def evalHostileProbe (fault : Option VerifierFault) (hp : HostileProbe) : Bool :=
  match hp.kind with
  | .bundle b => verifyConversionBundle fault b
  | .pasteBack pb => verifyPasteBackBundle fault pb
  | .targetOrigin tb => verifyTargetOriginPair fault tb

private def mkMutatedControl (f : ConversionBundle → ConversionBundle) : HostileKind :=
  .bundle (f sampleControlBundle)

private def eraseNegZeroInCppExpr : CppExpr → CppExpr
  | .cppNum .negZero _ => .cppNum .negZero false
  | .cppArith op l r => .cppArith op (eraseNegZeroInCppExpr l) (eraseNegZeroInCppExpr r)
  | other => other

private def swapCallParamsInCppExpr : CppExpr → CppExpr
  | .cppCallSub2 p1 p2 a1 a2 => .cppCallSub2 p2 p1 a1 a2
  | .cppArith op l r => .cppArith op (swapCallParamsInCppExpr l) (swapCallParamsInCppExpr r)
  | other => other

def hostileProbes : List HostileProbe :=
  let base := sampleControlBundle
  let cppFooter := match base.cppUnit.footerOpt with
    | some f => f
    | none => { targetLang := "cpp20", optTier := "verified-opt", sealValid := true, payload := { flags := 0, declaredAxioms := [], encodedPieces := [], trailingTrivia := [] } }
  let csFooter := match base.csUnit.footerOpt with
    | some f => f
    | none => { targetLang := "csharp13", optTier := "verified-opt", sealValid := true, payload := { flags := 0, declaredAxioms := [], encodedPieces := [], trailingTrivia := [] } }
  [
    -- HP_01 (`VF01`): C++20 recovered JS byte drift (appended trailing space)
    { id := "HP_01_CppByteDrift"
      kind := mkMutatedControl fun b => { b with recoveredJsFromCpp := b.recoveredJsFromCpp ++ [32] } },
    -- HP_02 (`VF02`): C# 13 recovered JS byte drift (dropped byte)
    { id := "HP_02_CsByteDrift"
      kind := mkMutatedControl fun b => { b with recoveredJsFromCs := b.recoveredJsFromCs.drop 1 } },
    -- HP_03 (`VF03`): Trojan bidi control `U+202E` smuggled into C++20 comment
    { id := "HP_03_TrojanBidiComment"
      kind := mkMutatedControl fun b =>
        let c' := { b.cppUnit with invisible := [{ kind := .bidiControl, inLiveCode := false, lineNo := 1 }] }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_04 (`VF03`): ECMA-262 `U+2028` Line Separator Trojan comment smuggling
    { id := "HP_04_LineSep2028Trojan"
      kind := mkMutatedControl fun b =>
        let j' := { b.jsUnit with invisible := [{ kind := .lineSeparator2028_2029, inLiveCode := false, lineNo := 2 }] }
        { b with jsUnit := j' } },
    -- HP_05 (`VF03`): Bare CR (`0x0D` without `0x0A`) comment terminator desync
    { id := "HP_05_BareCrTerminator"
      kind := mkMutatedControl fun b =>
        let cs' := { b.csUnit with invisible := [{ kind := .bareCr0x0D, inLiveCode := false, lineNo := 1 }] }
        { b with csUnit := cs', reemittedCsLive := stripLiveFooterCs cs' } },
    -- HP_06 (`VF04`): Cross-nested `[ ( ] )` Dyck pushdown violation (same open/close count!)
    { id := "HP_06_CrossNestedDyck"
      kind := mkMutatedControl fun b =>
        let badDyck := [DelimTok.openD .bracket, .openD .paren, .closeD .bracket, .closeD .paren]
        let c' := { b.cppUnit with dyckTokens := badDyck }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_07 (`VF04`): Unclosed `{` at EOF
    { id := "HP_07_UnclosedBraceEof"
      kind := mkMutatedControl fun b =>
        let c' := { b.cppUnit with dyckTokens := [.openD .brace] }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_08 (`VF05`): Comment-spoofed stub converter (`liveFnSymbols = []`, `commentSpoofedSymbols = ["fn_main"]`)
    { id := "HP_08_CommentSpoofedOutlineStub"
      kind := mkMutatedControl fun b =>
        let c' := { b.cppUnit with liveFnSymbols := [], commentSpoofedSymbols := ["fn_main"] }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_09 (`VF05`): Erased record struct `Rec_Point` from live C# 13 classes
    { id := "HP_09_MissingRecordClassCs"
      kind := mkMutatedControl fun b =>
        let cs' := { b.csUnit with liveRecClasses := [] }
        { b with csUnit := cs', reemittedCsLive := stripLiveFooterCs cs' } },
    -- HP_10 (`VF06`): Non-canonical overlong `[255, 2, 0, 0, 0]` `compact.rt` varint frame in `BJR1`
    { id := "HP_10_OverlongCompactVarint"
      kind := mkMutatedControl fun b =>
        let f' := { cppFooter with payload := { cppFooter.payload with varintFrames := [[255, 2, 0, 0, 0]] } }
        let c' := { b.cppUnit with footerOpt := some f' }
        { b with cppUnit := c', crossTargetCppFromCs := c' } },
    -- HP_11 (`VF07`): Shadow-comment desync (`reemittedCppLive` executable stmts differ from `cppUnit`!)
    { id := "HP_11_ShadowCommentLiveCppDesync"
      kind := mkMutatedControl fun b =>
        { b with reemittedCppLive := { stripLiveFooterCpp b.cppUnit with stmts := [.cppReturn (.cppNum (.finite 999) false)] } } },
    -- HP_12 (`VF08`): Tampered `RoundtripSealInputs` SHA-256 (`sealValid = false`)
    { id := "HP_12_TamperedVerdictSeal"
      kind := mkMutatedControl fun b =>
        let f' := { csFooter with sealValid := false }
        { b with csUnit := { b.csUnit with footerOpt := some f' } } },
    -- HP_13 (`VF08`): Duplicate / unsorted `declaredAxioms` malleability attack
    { id := "HP_13_DuplicateAxiomsMalleability"
      kind := mkMutatedControl fun b =>
        let pay' := { cppFooter.payload with declaredAxioms := ["host.console.log", "host.console.log"] }
        let f' := { cppFooter with payload := pay' }
        let c' := { b.cppUnit with footerOpt := some f' }
        { b with cppUnit := c', crossTargetCppFromCs := c' } },
    -- HP_14 (`VF09`): Cross-target `JS -> C# 13 -> JS -> C++20` diamond drift
    { id := "HP_14_CrossTargetDiamondDrift"
      kind := mkMutatedControl fun b =>
        { b with crossTargetCppFromCs := { b.cppUnit with stmts := [.cppReturn (.cppNum (.finite 999) false)] } } },
    -- HP_15 (`VF10`): CRLF+BOM source falsely marked as LF-no-BOM (`flags = 0`)
    { id := "HP_15_BomCrlfFlagCleared"
      kind := mkMutatedControl fun b =>
        let pay' := { cppFooter.payload with flags := 0 }
        let f' := { cppFooter with payload := pay' }
        let c' := { b.cppUnit with footerOpt := some f' }
        { b with cppUnit := c', crossTargetCppFromCs := c' } },
    -- HP_16 (`VF11`): Reserved root `fnv64OffsetBasis` claimed in `ids.rt` `ClaimsOriginTable`
    { id := "HP_16_ReservedFnvBasisClaim"
      kind := mkMutatedControl fun b =>
        { b with itemClaims := [(fnv64OffsetBasis, "rogue_root.js")] } },
    -- HP_17 (`VF11`): Non-adjacent distinct-origin 64-bit `ItemId` hash collision in `ClaimsOriginTable` (`R25-CRIT-L-02`)
    { id := "HP_17_ItemIdHashCollision"
      kind := mkMutatedControl fun b =>
        { b with itemClaims := [(777, "fn_alpha.js"), (888, "mid_entry.js"), (777, "fn_beta_collide.js")] } },
    -- HP_18 (`VF12`): `const kScale` lowered as mutable `let` (`isConst = false` in C++20)
    { id := "HP_18_ConstLoweredAsMutableVar"
      kind := mkMutatedControl fun b =>
        let badCppStmts := match b.cppUnit.stmts with
          | .cppLetVal sym _ init :: rest => .cppLetVal sym false init :: rest
          | other => other
        let c' := { b.cppUnit with stmts := badCppStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_19 (`VF12`): Stale value-copy closure capture (`byValueBug = true` instead of shared `Cell_<T>`)
    { id := "HP_19_StaleValueCopyClosureCapture"
      kind := mkMutatedControl fun b =>
        let fixCpp := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppLambdaBumpTwice sym _ d => .cppLambdaBumpTwice sym true d
          | other => other
        let c' := { b.cppUnit with stmts := fixCpp }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_20 (`VF13`): IEEE-754 `-0.0` sign bit erased (`emitsNegZeroParen = false`, emitting `+0.0`!)
    { id := "HP_20_NegativeZeroSignErased"
      kind := mkMutatedControl fun b =>
        let badStmts := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppLetVal sym ic init => .cppLetVal sym ic (eraseNegZeroInCppExpr init)
          | other => other
        let c' := { b.cppUnit with stmts := badStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_21 (`VF14`): Unmasked shift / signed `>>` substituted for unsigned `>>>` (`-1 >>> 0 -> -1`)
    { id := "HP_21_UnsignedShiftLoweredAsSigned"
      kind := mkMutatedControl fun b =>
        let corruptShift : CppExpr → CppExpr
          | .cppBitIntrinsic .shrUnsigned _ l r => .cppBitIntrinsic .shrSigned false l r
          | other => other
        let badStmts := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppLetVal sym ic init => .cppLetVal sym ic (corruptShift init)
          | other => other
        let c' := { b.cppUnit with stmts := badStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_22 (`VF15`): Swapped parameter names `(lhs, rhs) -> (rhs, lhs)` on non-commutative `sub`
    { id := "HP_22_SwappedCallableParams"
      kind := mkMutatedControl fun b =>
        let badStmts := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppReturn e => .cppReturn (swapCallParamsInCppExpr e)
          | other => other
        let c' := { b.cppUnit with stmts := badStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_23 (`VF16`): `paste-back` non-idempotent target drift (`reemittedCpp != authoredCpp`)
    { id := "HP_23_PasteBackNonIdempotentDrift"
      kind := .pasteBack { samplePasteBackBundle with
        reemittedCpp := { samplePasteBackBundle.authoredCpp with stmts := [.cppReturn (.cppNum (.finite 999) false)] } } },
    -- HP_24 (`VF08`): Unlisted foreign host axiom (`"host.fs.exfil"`) smuggled into `mirUnit`
    { id := "HP_24_UnlistedForeignHostAxiom"
      kind := mkMutatedControl fun b =>
        { b with mirUnit := { b.mirUnit with requiredAxioms := ["host.fs.exfil"] } } },
    -- HP_25 (`R20-CRIT-L-01`): Unchecked `.cppArrGet` OOB UB (`boundsChecked = false`) rejected by `checkExprFourWay`
    { id := "HP_25_UncheckedCppArrGetBounds"
      kind := mkMutatedControl fun b =>
        let elems := [JsNum.finite 11, .finite 22]
        let j' := { b.jsUnit with stmts := .varDecl "arrElem" true false (.arrGet elems (.lit (.finite 0))) :: b.jsUnit.stmts }
        let m' := { b.mirUnit with stmts := .mirLetVal "m_arrElem" true (.mirArrGetChecked elems (.mirLit (.finite 0))) :: b.mirUnit.stmts }
        let c' := { b.cppUnit with stmts := .cppLetVal "v_m_arrElem" true (.cppArrGet elems false (.cppNum (.finite 0) false)) :: b.cppUnit.stmts }
        let cs' := { b.csUnit with stmts := .csLetVal "v_m_arrElem" true (.csJsRtArrGet elems true (.csNum (.finite 0) false)) :: b.csUnit.stmts }
        { b with
          jsUnit := j'
          mirUnit := m'
          cppUnit := c'
          csUnit := cs'
          reemittedCppLive := stripLiveFooterCpp c'
          reemittedCsLive := stripLiveFooterCs cs'
          crossTargetCppFromCs := c' } },
    -- HP_26 (`R20-CRIT-L-01`): Forged C++20 `stdout` print expression (`.cppCoutPrint 999` vs `.printExpr oddSum`)
    { id := "HP_26_StdoutPrintTargetDrift"
      kind := mkMutatedControl fun b =>
        let badStmts := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppCoutPrint _ => .cppCoutPrint (.cppNum (.finite 999) false)
          | other => other
        let c' := { b.cppUnit with stmts := badStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_27 (`R20-CRIT-L-01`): Omitted `for`-loop step on `continue` (`hasStepClause = false` -> infinite-loop `overflowed`)
    { id := "HP_27_ForContinueMissingStepInfiniteLoop"
      kind := mkMutatedControl fun b =>
        let badStmts := b.cppUnit.stmts.map fun s =>
          match s with
          | .cppForContinueOdd sym lim _ => .cppForContinueOdd sym lim false
          | other => other
        let c' := { b.cppUnit with stmts := badStmts }
        { b with cppUnit := c', reemittedCppLive := stripLiveFooterCpp c', crossTargetCppFromCs := c' } },
    -- HP_28 (`R25-CRIT-L-01`): C# 13 `BJR1` footer `declaredAxioms` mismatch (`[]` vs `requiredAxioms`)
    { id := "HP_28_CsFooterDeclaredAxiomsMismatch"
      kind := mkMutatedControl fun b =>
        let pay' := { csFooter.payload with declaredAxioms := [] }
        let f' := { csFooter with payload := pay' }
        { b with csUnit := { b.csUnit with footerOpt := some f' } } },
    -- HP_29 (`R27-CRIT-01`): Symmetric C# 13 unchecked `.csJsRtArrGet` OOB (`boundsChecked = false`)
    { id := "HP_29_UncheckedCsArrGetBounds"
      kind := mkMutatedControl fun b =>
        let elems := [JsNum.finite 11, .finite 22]
        let j' := { b.jsUnit with stmts := .varDecl "arrElem" true false (.arrGet elems (.lit (.finite 0))) :: b.jsUnit.stmts }
        let m' := { b.mirUnit with stmts := .mirLetVal "m_arrElem" true (.mirArrGetChecked elems (.mirLit (.finite 0))) :: b.mirUnit.stmts }
        let c' := { b.cppUnit with stmts := .cppLetVal "v_m_arrElem" true (.cppArrGet elems true (.cppNum (.finite 0) false)) :: b.cppUnit.stmts }
        let cs' := { b.csUnit with stmts := .csLetVal "v_m_arrElem" true (.csJsRtArrGet elems false (.csNum (.finite 0) false)) :: b.csUnit.stmts }
        { b with
          jsUnit := j'
          mirUnit := m'
          cppUnit := c'
          csUnit := cs'
          reemittedCppLive := stripLiveFooterCpp c'
          reemittedCsLive := stripLiveFooterCs cs'
          crossTargetCppFromCs := c' } },
    -- HP_30 (`R27-CRIT-01`): Symmetric C# 13 omitted `for`-loop step on `continue` (`hasStepClause = false` -> `overflowed`)
    { id := "HP_30_CsForContinueMissingStepInfiniteLoop"
      kind := mkMutatedControl fun b =>
        let badStmts := b.csUnit.stmts.map fun s =>
          match s with
          | .csForContinueOdd sym lim _ => .csForContinueOdd sym lim false
          | other => other
        let cs' := { b.csUnit with stmts := badStmts }
        { b with csUnit := cs', reemittedCsLive := stripLiveFooterCs cs' } },
    -- HP_31 (`R27-CRIT-01`): Unescaped raw `0x0A` LF control byte inside C# 13 string literal (`Roslyn CS1010`)
    { id := "HP_31_CsRawNewlineCtrlByteString"
      kind := mkMutatedControl fun b =>
        let j' := { b.jsUnit with stringScalars := [[.ctrlByte 10]] }
        let c' := { b.cppUnit with emittedStrings := [.cstrNullTerminated [.ctrlByte 10]] }
        let cs' := { b.csUnit with emittedStrings := [[.rawChar (.ctrlByte 10)]] }
        { b with
          jsUnit := j'
          cppUnit := c'
          csUnit := cs'
          reemittedCppLive := stripLiveFooterCpp c'
          reemittedCsLive := stripLiveFooterCs cs'
          crossTargetCppFromCs := c' } },
    -- HP_32 (`R36-A-HIGH-01` & `R36-A-HIGH-02`): Target-origin C++20 missing `#pragma STDC FP_CONTRACT OFF` (`VF05`)
    { id := "HP_32_TargetOriginCppMissingFpContractOff"
      kind := .targetOrigin {
        sampleTargetOriginPair with
        origCpp := { sampleTargetOriginPair.origCpp with hasFpContractOffPragma := false } } },
    -- HP_33 (`R36-A-HIGH-02`): Target-origin `BJC1` tampered SHA-256 seal (`VF08`)
    { id := "HP_33_TargetOriginTamperedBjc1Seal"
      kind := .targetOrigin {
        sampleTargetOriginPair with
        jsFromCpp := {
          sampleTargetOriginPair.jsFromCpp with
          originFooter := { sampleTargetOriginPair.jsFromCpp.originFooter with sealValid := false } } } },
    -- HP_34 (`R36-A-HIGH-02` & `R36-B-CRIT-05`): Target-origin `BJC1` uncoupled `.rawFramed`-only payload (`0` MIR pool refs)
    { id := "HP_34_TargetOriginZeroMirPoolRefs"
      kind :=
        let to0 := sampleTargetOriginPair
        let rawPieces := to0.origCpp.cst.pieces.map fun p =>
          { leadingTrivia := p.leadingTrivia, code := .rawFramed p.tokenBytes : EncodedCstPiece }
        let badPay := { to0.jsFromCpp.originFooter.payload with encodedPieces := rawPieces }
        .targetOrigin {
          to0 with
          jsFromCpp := { to0.jsFromCpp with originFooter := { to0.jsFromCpp.originFooter with payload := badPay } } } },
    -- HP_35 (`R36-A-MED-01`): Target-origin `crlfMode = false` flag lie on CRLF source bytes (`VF10`)
    { id := "HP_35_TargetOriginCrlfFlagInconsistency"
      kind :=
        let to0 := sampleTargetOriginPair
        let badCst := { to0.origCpp.cst with crlfMode := false }
        .targetOrigin {
          to0 with
          origCpp := { to0.origCpp with cst := badCst } } }
  ]

end BabelJs
