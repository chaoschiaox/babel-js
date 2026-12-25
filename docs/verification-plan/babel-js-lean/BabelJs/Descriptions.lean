/-
  BabelJs.Descriptions — Zero-Validator-TCB Relational Specification (`Rattle` `X86.Descriptions` Pattern).

  Imports ONLY `BabelJs.Model` (`Init` + `Model` — ZERO imports of `BabelJs.Validator`,
  enforced mechanically in the transitive import DAG of both `Proved.lean` and `Recheck.lean`).
  Defines `PureConversionBundleCorrect` and `PureTargetOriginPairCorrect` purely over `BabelJs.Model`.
-/
import BabelJs.Model

namespace BabelJs.Descriptions
open BabelJs

def pureStepDyck : List DelimKind → List DelimTok → Bool
  | stk, [] => stk.isEmpty
  | stk, .codeAtom :: rest => pureStepDyck stk rest
  | stk, .openD k :: rest => pureStepDyck (k :: stk) rest
  | [], .closeD _ :: _ => false
  | top :: stkRest, .closeD k :: rest =>
    if top == k then pureStepDyck stkRest rest else false

def pureSanitizeStr (raw : String) : String :=
  stringOfAsciiBytes (sanitizeIdentZ (asciiBytesOfString raw))

def pureExpectedFnSym (jsFn : String) : String :=
  "fn_" ++ pureSanitizeStr jsFn

def pureExpectedRecSym (jsRec : String) : String :=
  "Rec_" ++ pureSanitizeStr jsRec

def pureAddVPrefix (s : String) : String := ⟨'v' :: '_' :: s.data⟩

def pureExpectedMirVar (jsVar : String) : String :=
  if jsVar == "inputX" then "p_inputX"
  else if jsVar == "inputY" then "p_inputY"
  else ⟨'m' :: '_' :: jsVar.data⟩

def pureExpectedTargetVar (jsVar : String) : String :=
  pureAddVPrefix (pureExpectedMirVar jsVar)

def pureStrictlySortedUnique : List String → Bool
  | [] => true
  | a :: rest => rest.all (fun b => decide (a < b)) && pureStrictlySortedUnique rest

def pureCountPoolRefs : List EncodedCstPiece → Nat
  | [] => 0
  | ep :: rest =>
    let c := match ep.code with
      | .identPoolRef _ | .numPoolRef _ | .strPoolRef _ => 1
      | _ => 0
    c + pureCountPoolRefs rest

def pureVarintFramesCanonical (frames : List (List UInt8)) : Bool :=
  frames.all fun fr =>
    match decodeCompactU32 fr false with
    | some (_, []) => true
    | _ => false

def pureFooterValid
    (cst : LosslessCst) (reqAx allowlist : List String)
    (expectedTarget : String) (allowPasteBackTier : Bool)
    (footerOpt : Option Bjr1Footer) : Bool :=
  match footerOpt with
  | none => false
  | some f =>
    let tierOk :=
      if allowPasteBackTier then f.optTier == "paste-back"
      else (f.optTier == "verified-opt" || f.optTier == "baseline")
    f.targetLang == expectedTarget &&
    tierOk &&
    !f.payload.varintFrames.isEmpty &&
    pureVarintFramesCanonical f.payload.varintFrames &&
    isConsistentCrlfFlag cst &&
    f.payload.flags == packBjr1Flags cst.crlfMode cst.hasBom &&
    f.sealValid &&
    pureStrictlySortedUnique f.payload.declaredAxioms &&
    f.payload.declaredAxioms == reqAx &&
    reqAx.all allowlist.contains &&
    (f.payload.encodedPieces.isEmpty || pureCountPoolRefs f.payload.encodedPieces > 0)

/-- Declarative pairwise origin-consistency & reserved-root freedom (`0` calls to `claimOriginSlot`!). -/
def pureClaimsRelational : List (Nat × String) → Bool
  | [] => true
  | (iid, orig) :: rest =>
    (iid != fnv64OffsetBasis) &&
    rest.all (fun (j, o2) => iid != j || orig == o2) &&
    pureClaimsRelational rest

def pureLookupBoxed : List (String × Bool) → String → Option Bool
  | [], _ => none
  | (k, b) :: rest, target => if k == target then some b else pureLookupBoxed rest target

def pureNumMatches (jv mv cv csv : JsNum) (cppNz csNz : Bool) : Bool :=
  isCanonicalJsNum jv &&
  jsNumBitEq jv mv &&
  jsNumBitEq jv cv &&
  jsNumBitEq jv csv &&
  (match jv with
   | .negZero => cppNz && csNz
   | _ => true)

def pureExprMatchesFourWay (vb : List (String × Bool)) :
    JsExpr → MirExpr → CppExpr → CsExpr → Bool
  | .lit jv, .mirLit mv, .cppNum cv cppNz, .csNum csv csNz =>
    pureNumMatches jv mv cv csv cppNz csNz
  | .var jn, .mirVar mn, .cppVar cn, .csVar csn =>
    let inParam := jn == "inputX" || jn == "inputY"
    (inParam || pureLookupBoxed vb jn == some false) &&
    mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn
  | .var jn, .mirCellGet mn, .cppFieldVal cn, .csFieldVal csn =>
    pureLookupBoxed vb jn == some true &&
    mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn
  | .arith jop jl jr, .mirArith mop ml mr, .cppArith cop cl cr, .csArith csop csl csr =>
    jop == mop && jop == cop && jop == csop &&
    pureExprMatchesFourWay vb jl ml cl csl &&
    pureExprMatchesFourWay vb jr mr cr csr
  | .bit jop jl jr, .mirBit mop ml mr, .cppBitIntrinsic cop cmask cl cr, .csJsRtBit csop csmask csl csr =>
    (jop == mop && jop == cop && jop == csop && cmask && csmask) &&
    pureExprMatchesFourWay vb jl ml cl csl &&
    pureExprMatchesFourWay vb jr mr cr csr
  | .arrGet jelems jidx, .mirArrGetChecked melems midx, .cppArrGet celems cchk cidx, .csJsRtArrGet cselems cschk csidx =>
    jelems == melems && jelems == celems && jelems == cselems &&
    cchk && cschk &&
    pureExprMatchesFourWay vb jidx midx cidx csidx
  | .callSub2 jp1 jp2 ja1 ja2, .mirCallSub2 mp1 mp2 ma1 ma2, .cppCallSub2 cp1 cp2 ca1 ca2, .csCallSub2 csp1 csp2 csa1 csa2 =>
    (jp1 != jp2 && jp1 == mp1 && jp2 == mp2 && jp1 == cp1 && jp2 == cp2 && jp1 == csp1 && jp2 == csp2) &&
    pureExprMatchesFourWay vb ja1 ma1 ca1 csa1 &&
    pureExprMatchesFourWay vb ja2 ma2 ca2 csa2
  | _, _, _, _ => false

def pureStmtStepFourWay (vb : List (String × Bool))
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
          jn != "inputX" && jn != "inputY" &&
          (jConst == mImm && jConst == cConst && jConst == csRo) &&
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          pureExprMatchesFourWay vb jInit mInit cInit csInit &&
          recCall ((jn, false) :: vb)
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
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          pureExprMatchesFourWay vb jInit mInit cInit csInit &&
          recCall ((jn, true) :: vb)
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
          pureLookupBoxed vb jn == some false &&
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          pureExprMatchesFourWay vb jRhs mRhs cRhs csRhs &&
          recCall vb
        | _ => false
      | _ => false
    | .mirCellSet mn mRhs =>
      match cpps with
      | .cppCellWrite cn cRhs =>
        match css with
        | .csCellWrite csn csRhs =>
          pureLookupBoxed vb jn == some true &&
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          pureExprMatchesFourWay vb jRhs mRhs cRhs csRhs &&
          recCall vb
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
          (!mBug && !cBug && !csBug) &&
          pureLookupBoxed vb jn == some true &&
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          jDelta == mDelta && jDelta == cDelta && jDelta == csDelta &&
          recCall vb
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
          pureLookupBoxed vb jn == some false &&
          jRunStep && mStepRuns && cHasStep && csHasStep &&
          jLim == mLim && jLim == cLim && jLim == csLim &&
          mn == pureExpectedMirVar jn && cn == pureExpectedTargetVar jn && csn == pureExpectedTargetVar jn &&
          recCall vb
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
          pureExprMatchesFourWay vb je me ce cse && recCall vb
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
          pureExprMatchesFourWay vb je me ce cse && tailAllEmpty
        | _ => false
      | _ => false
    | _ => false

def pureStmtsMatchFourWay (vb : List (String × Bool)) :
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
          pureStmtStepFourWay vb js ms cpps css
            (jrest.isEmpty && mrest.isEmpty && cpprest.isEmpty && csrest.isEmpty)
            (fun vb' => pureStmtsMatchFourWay vb' jrest mrest cpprest csrest)

def pureUsesPrint : List MirStmt → Bool
  | [] => false
  | .mirPrint _ :: _ => true
  | _ :: rest => pureUsesPrint rest

def pureReqAxioms (stmts : List MirStmt) : List String :=
  if pureUsesPrint stmts then ["host.console.log"] else []

def pureStripFooterCpp (c : Cpp20Unit) : Cpp20Unit :=
  { c with footerOpt := none }

def pureStripFooterCs (cs : CSharp13Unit) : CSharp13Unit :=
  { cs with footerOpt := none }

/-- Executable Boolean view of `PureConversionBundleCorrect` (`Zero-Validator-TCB`, `Model`-only). -/
def pureConversionBundleCorrectBool (b : ConversionBundle) : Bool :=
  let reqAx := pureReqAxioms b.mirUnit.stmts
  (b.jsUnit.invisible.isEmpty && b.cppUnit.invisible.isEmpty && b.csUnit.invisible.isEmpty) &&
  (pureStepDyck [] b.jsUnit.dyckTokens && pureStepDyck [] b.cppUnit.dyckTokens && pureStepDyck [] b.csUnit.dyckTokens) &&
  (!b.jsUnit.declaredFns.isEmpty && b.cppUnit.hasEntryMain && b.csUnit.hasEntryMain &&
    b.jsUnit.declaredFns.all (fun f =>
      let sym := pureExpectedFnSym f
      b.cppUnit.liveFnSymbols.contains sym && b.csUnit.liveFnSymbols.contains sym) &&
    b.jsUnit.declaredRecs.all (fun (r, flds) =>
      let rsym := pureExpectedRecSym r
      b.cppUnit.liveRecStructs.contains (rsym, flds) && b.csUnit.liveRecClasses.contains (rsym, flds))) &&
  (b.cppUnit.emittedStrings == b.jsUnit.stringScalars.map emitCppStrSafe &&
    b.csUnit.emittedStrings == b.jsUnit.stringScalars.map emitCsStrSafe) &&
  pureFooterValid b.jsUnit.cst reqAx b.allowlistedAxioms "cpp20" false b.cppUnit.footerOpt &&
  pureFooterValid b.jsUnit.cst reqAx b.allowlistedAxioms "csharp13" false b.csUnit.footerOpt &&
  (b.mirUnit.requiredAxioms == reqAx) &&
  pureClaimsRelational b.itemClaims &&
  pureStmtsMatchFourWay [] b.jsUnit.stmts b.mirUnit.stmts b.cppUnit.stmts b.csUnit.stmts &&
  (pureStripFooterCpp b.cppUnit == pureStripFooterCpp b.reemittedCppLive &&
    pureStripFooterCs b.csUnit == pureStripFooterCs b.reemittedCsLive) &&
  (b.jsUnit.rawBytes == b.recoveredJsFromCpp) &&
  (b.jsUnit.rawBytes == b.recoveredJsFromCs) &&
  (b.crossTargetCppFromCs == b.cppUnit)

/-- Zero-`Validator`-TCB relational specification of a valid `JS <=> C++20 / C# 13` `ConversionBundle`. -/
def PureConversionBundleCorrect (b : ConversionBundle) : Prop :=
  pureConversionBundleCorrectBool b = true

def pureLowerJsExprToMir (vb : List (String × Bool)) : JsExpr → MirExpr
  | .lit v => .mirLit v
  | .var nm =>
    if pureLookupBoxed vb nm == some true then .mirCellGet (pureExpectedMirVar nm)
    else .mirVar (pureExpectedMirVar nm)
  | .arith op l r => .mirArith op (pureLowerJsExprToMir vb l) (pureLowerJsExprToMir vb r)
  | .bit op l r => .mirBit op (pureLowerJsExprToMir vb l) (pureLowerJsExprToMir vb r)
  | .arrGet elems idx => .mirArrGetChecked elems (pureLowerJsExprToMir vb idx)
  | .callSub2 p1 p2 a1 a2 => .mirCallSub2 p1 p2 (pureLowerJsExprToMir vb a1) (pureLowerJsExprToMir vb a2)

def pureLowerJsStmtsToMir (vb : List (String × Bool)) : List JsStmt → List MirStmt
  | [] => []
  | s :: rest =>
    match s with
    | .varDecl nm isConst false init =>
      .mirLetVal (pureExpectedMirVar nm) isConst (pureLowerJsExprToMir vb init) ::
        pureLowerJsStmtsToMir ((nm, false) :: vb) rest
    | .varDecl nm isConst true init =>
      .mirAllocCell (pureExpectedMirVar nm) isConst (pureLowerJsExprToMir vb init) ::
        pureLowerJsStmtsToMir ((nm, true) :: vb) rest
    | .assignVar nm rhs =>
      let mrhs := pureLowerJsExprToMir vb rhs
      let hd :=
        if pureLookupBoxed vb nm == some true then .mirCellSet (pureExpectedMirVar nm) mrhs
        else .mirAssignVal (pureExpectedMirVar nm) mrhs
      hd :: pureLowerJsStmtsToMir vb rest
    | .bumpCapturedTwice nm delta =>
      .mirCloBumpTwice (pureExpectedMirVar nm) false delta :: pureLowerJsStmtsToMir vb rest
    | .countOddForContinue nm lim runStep =>
      .mirWhileContinueOdd (pureExpectedMirVar nm) lim runStep :: pureLowerJsStmtsToMir vb rest
    | .printExpr e =>
      .mirPrint (pureLowerJsExprToMir vb e) :: pureLowerJsStmtsToMir vb rest
    | .ret e =>
      [.mirRet (pureLowerJsExprToMir vb e)]

def pureNatDecBytesFuel : Nat → Nat → List UInt8
  | 0, n => [UInt8.ofNat (48 + (n % 10))]
  | fuel + 1, n =>
    if n < 10 then [UInt8.ofNat (48 + n)]
    else pureNatDecBytesFuel fuel (n / 10) ++ [UInt8.ofNat (48 + (n % 10))]

def pureNatDecBytes (n : Nat) : List UInt8 :=
  pureNatDecBytesFuel n n

def pureExprNumTokens : MirExpr → List (List UInt8)
  | .mirLit (.finite n) =>
    if n >= 0 then [pureNatDecBytes n.toNat]
    else [45 :: pureNatDecBytes n.natAbs]
  | .mirLit _ => []
  | .mirVar _ | .mirCellGet _ => []
  | .mirArith _ l r | .mirBit _ l r | .mirCallSub2 _ _ l r =>
    pureExprNumTokens l ++ pureExprNumTokens r
  | .mirArrGetChecked _ idx => pureExprNumTokens idx

def pureStmtsNumTokens : List MirStmt → List (List UInt8)
  | [] => []
  | s :: rest =>
    let hd := match s with
      | .mirLetVal _ _ init | .mirAllocCell _ _ init => pureExprNumTokens init
      | .mirAssignVal _ rhs | .mirCellSet _ rhs => pureExprNumTokens rhs
      | .mirCloBumpTwice _ _ (.finite n) =>
        if n >= 0 then [pureNatDecBytes n.toNat] else []
      | .mirCloBumpTwice _ _ _ => []
      | .mirWhileContinueOdd _ lim _ => [pureNatDecBytes lim]
      | .mirPrint e | .mirRet e => pureExprNumTokens e
    hd ++ pureStmtsNumTokens rest

def pureStripCharPfx : List Char → List Char → Option (List Char)
  | [], s => some s
  | p :: ps, c :: cs => if p == c then pureStripCharPfx ps cs else none
  | _ :: _, [] => none

def pureStripTargetSymPfx (pfx : String) (sym : String) : String :=
  match pureStripCharPfx pfx.data sym.data with
  | some rest =>
    let san : String := ⟨rest⟩
    match unsanitizeIdentZ (asciiBytesOfString san) with
    | some raw => stringOfAsciiBytes raw
    | none => san
  | none => sym

def pureTargetOriginPools (liveJs : JsUnit) : MirPools :=
  let mStmts := pureLowerJsStmtsToMir [] liveJs.stmts
  let fnSyms := liveJs.declaredFns.map pureExpectedFnSym
  let recSyms := liveJs.declaredRecs.map (fun (r, _) => pureExpectedRecSym r)
  let idents :=
    (fnSyms.map (pureStripTargetSymPfx "fn_") ++ recSyms.map (pureStripTargetSymPfx "Rec_") ++
      fnSyms ++ recSyms).map asciiBytesOfString
  { idents
  , nums := pureStmtsNumTokens mStmts
  , strs := [] }

def pureLookupBytesPool : List (List UInt8) → Nat → Option (List UInt8)
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => pureLookupBytesPool xs k

def pureCanonicalKwTable : List (UInt8 × List UInt8) := [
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

def pureLookupKwOpcode : List (UInt8 × List UInt8) → UInt8 → Option (List UInt8)
  | [], _ => none
  | (op, bs) :: rest, target => if op == target then some bs else pureLookupKwOpcode rest target

def pureDecodeCstPiece (pools : MirPools) (ep : EncodedCstPiece) : Option CstPiece :=
  match ep.code with
  | .kwOp op =>
    match pureLookupKwOpcode pureCanonicalKwTable op with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .identPoolRef idx =>
    match pureLookupBytesPool pools.idents idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .numPoolRef idx =>
    match pureLookupBytesPool pools.nums idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .strPoolRef idx =>
    match pureLookupBytesPool pools.strs idx with
    | some bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }
    | none => none
  | .rawFramed bs => some { leadingTrivia := ep.leadingTrivia, tokenBytes := bs }

def pureDecodeCstPiecesTail (pools : MirPools) (acc : List CstPiece) : List EncodedCstPiece → Option (List CstPiece)
  | [] => some acc.reverse
  | ep :: rest =>
    match pureDecodeCstPiece pools ep with
    | some p => pureDecodeCstPiecesTail pools (p :: acc) rest
    | none => none

def pureDecodeBjr1PayloadToBytes (pools : MirPools) (pay : Bjr1Payload) : Option (List UInt8) :=
  match unpackBjr1Flags pay.flags, pureDecodeCstPiecesTail pools [] pay.encodedPieces with
  | some (crlfMode, hasBom), some pieces =>
    some (renderLosslessCst { hasBom, crlfMode, pieces, trailingTrivia := pay.trailingTrivia })
  | _, _ => none

def pureOutlineValid (j : JsUnit) (c : Cpp20Unit) (cs : CSharp13Unit) : Bool :=
  !j.declaredFns.isEmpty && c.hasEntryMain && cs.hasEntryMain &&
  j.declaredFns.all (fun f =>
    let sym := pureExpectedFnSym f
    c.liveFnSymbols.contains sym && cs.liveFnSymbols.contains sym) &&
  j.declaredRecs.all (fun (r, flds) =>
    let rsym := pureExpectedRecSym r
    c.liveRecStructs.contains (rsym, flds) && cs.liveRecClasses.contains (rsym, flds))

/-- Executable Boolean view of `PureTargetOriginPairCorrect` (`Zero-Validator-TCB`, `Model`-only). -/
def pureTargetOriginPairCorrectBool (tb : TargetOriginPairBundle) : Bool :=
  let expMirCpp := pureLowerJsStmtsToMir [] tb.jsFromCpp.liveJs.stmts
  let expMirCs := pureLowerJsStmtsToMir [] tb.jsFromCs.liveJs.stmts
  let reqAxCpp := pureReqAxioms expMirCpp
  let reqAxCs := pureReqAxioms expMirCs
  let poolsCpp := pureTargetOriginPools tb.jsFromCpp.liveJs
  let poolsCs := pureTargetOriginPools tb.jsFromCs.liveJs
  tb.origCpp.hasFpContractOffPragma &&
  (tb.jsFromCpp.liveJs.invisible.isEmpty && tb.origCpp.unit.invisible.isEmpty && tb.origCs.unit.invisible.isEmpty) &&
  tb.jsFromCs.liveJs.invisible.isEmpty &&
  (pureStepDyck [] tb.jsFromCpp.liveJs.dyckTokens && pureStepDyck [] tb.origCpp.unit.dyckTokens && pureStepDyck [] tb.origCs.unit.dyckTokens) &&
  pureStepDyck [] tb.jsFromCs.liveJs.dyckTokens &&
  pureOutlineValid tb.jsFromCpp.liveJs tb.origCpp.unit tb.origCs.unit &&
  pureOutlineValid tb.jsFromCs.liveJs tb.origCpp.unit tb.origCs.unit &&
  (tb.origCpp.unit.emittedStrings == tb.jsFromCpp.liveJs.stringScalars.map emitCppStrSafe &&
    tb.origCs.unit.emittedStrings == tb.jsFromCpp.liveJs.stringScalars.map emitCsStrSafe) &&
  (tb.origCpp.unit.emittedStrings == tb.jsFromCs.liveJs.stringScalars.map emitCppStrSafe &&
    tb.origCs.unit.emittedStrings == tb.jsFromCs.liveJs.stringScalars.map emitCsStrSafe) &&
  tb.origCpp.unit.footerOpt.isNone &&
  tb.origCs.unit.footerOpt.isNone &&
  pureFooterValid tb.origCpp.cst reqAxCpp ["host.console.log"] "origin-cpp20" true (some tb.jsFromCpp.originFooter) &&
  pureDecodeBjr1PayloadToBytes poolsCpp tb.jsFromCpp.originFooter.payload == some tb.recoveredCppBytes &&
  pureFooterValid tb.origCs.cst reqAxCs ["host.console.log"] "origin-csharp13" true (some tb.jsFromCs.originFooter) &&
  pureDecodeBjr1PayloadToBytes poolsCs tb.jsFromCs.originFooter.payload == some tb.recoveredCsBytes &&
  pureStmtsMatchFourWay [] tb.jsFromCpp.liveJs.stmts expMirCpp tb.origCpp.unit.stmts tb.origCs.unit.stmts &&
  pureStmtsMatchFourWay [] tb.jsFromCs.liveJs.stmts expMirCs tb.origCpp.unit.stmts tb.origCs.unit.stmts &&
  (tb.jsFromCpp.liveJs == tb.reemittedJsFromCppLive &&
    tb.jsFromCs.liveJs == tb.reemittedJsFromCsLive) &&
  (tb.jsFromCpp.liveJs == tb.jsFromCs.liveJs) &&
  (tb.origCpp.rawBytes == tb.recoveredCppBytes) &&
  (tb.origCs.rawBytes == tb.recoveredCsBytes)

/-- Zero-`Validator`-TCB relational specification of symmetric target-origin
    `C++20 -> JS -> C++20` (`BJC1`) and `C# 13 -> JS -> C# 13` (`BJN1`) source byte-identity. -/
def PureTargetOriginPairCorrect (tb : TargetOriginPairBundle) : Prop :=
  pureTargetOriginPairCorrectBool tb = true

end BabelJs.Descriptions
