/-
  Main.lean — Zero-Shared-State Live Rust ↔ Lean Differential Bridge (`babel-js-live`, `CV-10`)
  Supports:
  - `CONTROL` (`T19`: `runVerifiedPipeline canonicalAdvice sampleControlJs`)
  - `FOLDED_PAIR` (`T20`: `sampleUnfoldedJs` vs `sampleFoldedJs`)
  - `PASTEBACK|<reemitEq>|<invClean>|<dyckOk>` (`T17` footer-less C++20 -> JS -> C++20)
  - `PROBE|<fault>|<0..34>` (`35 × 17 = 595` `statement-faults` cross-matrix cells)
  - `VARINT|<skipCanon>|<csv_bytes>` (`T14` `compact.rt` 1-byte, 5-byte, overlong, truncated)
  - `CLAIM|<ignoreFault>|<id:orig,...>` (`T15` `ids.rt` `fnv64OffsetBasis` & collision refusal)
  - `IDENT_Z|<csv_bytes>` (`T07` `'Z'`-escaped identifier round-trip & `"__"`-freedom)
  - `DYCK|<skipFault>|<tokens>` (`VF04` LIFO pushdown stack)
-/
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator

open BabelJs

namespace BabelJsLive

def parseNatOpt (s : String) : Option Nat := s.trim.toNat?

def parseBool01 (s : String) : Option Bool :=
  match s.trim with
  | "0" | "false" => some false
  | "1" | "true" => some true
  | _ => none

def parseFaultOpt (s : String) : Option (Option VerifierFault) :=
  let t := s.trim
  if t == "none" then some none
  else
    match t.toNat? with
    | some idx =>
      match VerifierFault.all[idx]? with
      | some vf => some (some vf)
      | none => none
    | none => none

def parseCsvBytes (s : String) : Option (List UInt8) :=
  if s.trim.isEmpty || s.trim == "-" then some []
  else
    (s.trim.splitOn ",").mapM fun p => do
      let n ← p.trim.toNat?
      if n < 256 then some (UInt8.ofNat n) else none

def parseDyckStr (s : String) : List DelimTok :=
  s.toList.map fun ch =>
    match ch with
    | '(' => .openD .paren
    | ')' => .closeD .paren
    | '[' => .openD .bracket
    | ']' => .closeD .bracket
    | '{' => .openD .brace
    | '}' => .closeD .brace
    | _ => .codeAtom

private def stripRightZerosChars (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '0')).reverse

private def stripLeftZerosChars (cs : List Char) : List Char :=
  let rest := cs.dropWhile (· == '0')
  if rest.isEmpty then ['0'] else rest

def parseJsNum (s : String) : Option JsNum :=
  let t := s.trim
  if t == "NaN" then some .nan
  else if t == "Inf" || t == "Infinity" || t == "+Infinity" then some .posInf
  else if t == "-Inf" || t == "-Infinity" then some .negInf
  else
    let isNeg := t.startsWith "-"
    let unsigned := if isNeg || t.startsWith "+" then t.drop 1 else t
    let expSplit := (unsigned.map Char.toLower).splitOn "e"
    match expSplit with
    | [_] | [_, _] =>
      let (mantPart, exp10Opt) : String × Option Int :=
        if expSplit.length == 1 then (unsigned, some 0)
        else
          let ePos := (unsigned.data.takeWhile (fun c => c != 'e' && c != 'E')).length
          let mPart := String.mk (unsigned.data.take ePos)
          let eRaw := String.mk (unsigned.data.drop (ePos + 1))
          let eNeg := eRaw.startsWith "-"
          let eDigitsRaw := if eNeg || eRaw.startsWith "+" then eRaw.drop 1 else eRaw
          if eDigitsRaw.isEmpty || !eDigitsRaw.data.all Char.isDigit then
            (mPart, none)
          else
            let eTrimmed := String.mk (stripLeftZerosChars eDigitsRaw.data)
            if eTrimmed == "0" then
              (mPart, some 0)
            else if eTrimmed.length > 18 then
              (mPart, some (if eNeg then -1000000000 else 1000000000))
            else
              match eTrimmed.toNat? with
              | some en => (mPart, some (if eNeg then -Int.ofNat en else Int.ofNat en))
              | none => (mPart, none)
      let evalSigDigitsExact (allDigitsRaw : List Char) (fracLen : Nat) (exp10 : Int) : Option JsNum :=
        let sigAll := allDigitsRaw.dropWhile (· == '0')
        if sigAll.isEmpty then
          some (if isNeg then .negZero else .finite 0)
        else
          -- Exact scientific exponent `sciExp10` such that `value = d_0.d_1... * 10^sciExp10` (`1 <= d_0 <= 9`):
          let sciExp10 : Int := exp10 - Int.ofNat fracLen + Int.ofNat sigAll.length - 1
          if sciExp10 > 309 then
            some (if isNeg then .negInf else .posInf)
          else if sciExp10 < -325 then
            some (if isNeg then .negZero else .finite 0)
          else
            -- `[R33-A-HIGH-01]` & `[R33-B-HIGH-01]`: Every exact IEEE-754 `binary64` midpoint `m * 2^e`
            -- (`e >= -1075`, odd `m < 2^54`) terminates in `<= 768` significant decimal digits!
            -- Keeping `1100` significant digits plus an exact sticky `'1'` at digit `1101` when any dropped
            -- trailing digit is non-zero is 100% bit-exact for arbitrary-length decimal literals in `O(N)`!
            let (keptSig, stickyAdded) : List Char × Bool :=
              if sigAll.length <= 1100 then
                (sigAll, false)
              else
                let lead1100 := sigAll.take 1100
                let hasSticky := (sigAll.drop 1100).any (· != '0')
                if hasSticky then (lead1100 ++ ['1'], true) else (lead1100, false)
            let droppedCount : Nat := sigAll.length - (if stickyAdded then 1101 else keptSig.length)
            let trimmedSig := stripRightZerosChars keptSig
            let trailingZerosStripped : Nat := keptSig.length - trimmedSig.length
            let netExp10 : Int :=
              exp10 - Int.ofNat fracLen + Int.ofNat droppedCount + Int.ofNat trailingZerosStripped -
                (if stickyAdded then 0 else 0)
            match (String.mk trimmedSig).toNat? with
            | some totalNum =>
              if netExp10 == 0 && totalNum <= 9007199254740991 then
                let v := Int.ofNat totalNum
                some (.finite (if isNeg then -v else v))
              else
                let num := if netExp10 >= 0 then totalNum * (10 ^ netExp10.toNat) else totalNum
                let den := if netExp10 >= 0 then 1 else 10 ^ netExp10.natAbs
                some (fromIeee64Bits (packRatIeee64 isNeg num den))
            | none => none
      match exp10Opt, mantPart.splitOn "." with
      | some exp10, [iStrRaw] =>
        if iStrRaw.isEmpty || !iStrRaw.data.all Char.isDigit then none
        else evalSigDigitsExact iStrRaw.data 0 exp10
      | some exp10, [iStrRaw, fStrRaw] =>
        if (iStrRaw.isEmpty && fStrRaw.isEmpty) ||
           !iStrRaw.data.all Char.isDigit || !fStrRaw.data.all Char.isDigit then
          none
        else evalSigDigitsExact (iStrRaw.data ++ fStrRaw.data) fStrRaw.length exp10
      | _, _ => none
    | _ => none

private def formatEcma262Dec (neg : Bool) (rawDigits : Nat) (k10 : Int) (prec : Nat) : String :=
  let (normDigits, normK10, normPrec) :=
    if rawDigits >= 10 ^ prec then (1, k10 + 1, 1) else (rawDigits, k10, prec)
  let _ := normPrec
  let trimmedChars := stripRightZerosChars (toString normDigits).data
  let sDigits := if trimmedChars.isEmpty then "0" else String.mk trimmedChars
  let m : Int := Int.ofNat sDigits.length
  let nExp : Int := normK10 + 1
  let body :=
    if nExp > 0 && nExp <= 21 then
      let nNat := nExp.toNat
      if m <= nExp then
        sDigits ++ String.mk (List.replicate (nNat - sDigits.length) '0')
      else
        String.mk (sDigits.data.take nNat) ++ "." ++ String.mk (sDigits.data.drop nNat)
    else if nExp <= 0 && nExp > -6 then
      let zPad := (-nExp).toNat
      "0." ++ String.mk (List.replicate zPad '0') ++ sDigits
    else
      let mant :=
        if sDigits.length <= 1 then sDigits
        else String.mk (sDigits.data.take 1) ++ "." ++ String.mk (sDigits.data.drop 1)
      let expVal := nExp - 1
      let expSign := if expVal >= 0 then "+" else "-"
      s!"{mant}e{expSign}{expVal.natAbs}"
  if neg then "-" ++ body else body

private def findShortestIeee64DecAux (bits : UInt64) (neg : Bool) (num den : Nat) (k10 : Int) :
    Nat → Nat → String
  | 0, _ =>
    let decExp : Int := k10 - 16
    let sNum := if decExp >= 0 then num else num * (10 ^ decExp.natAbs)
    let sDen := if decExp >= 0 then den * (10 ^ decExp.toNat) else den
    let q := sNum / sDen
    let r := sNum % sDen
    let d17 := if r * 2 > sDen || (r * 2 == sDen && q % 2 == 1) then q + 1 else q
    formatEcma262Dec neg d17 k10 17
  | fuel + 1, prec =>
    let decExp : Int := k10 - Int.ofNat prec + 1
    let sNum := if decExp >= 0 then num else num * (10 ^ decExp.natAbs)
    let sDen := if decExp >= 0 then den * (10 ^ decExp.toNat) else den
    let q := sNum / sDen
    let r := sNum % sDen
    let dNear := if r * 2 > sDen || (r * 2 == sDen && q % 2 == 1) then q + 1 else q
    let dAlt := if dNear == q then q + 1 else q
    let rtNum := if decExp >= 0 then dNear * (10 ^ decExp.toNat) else dNear
    let rtDen := if decExp >= 0 then 1 else 10 ^ decExp.natAbs
    if packRatIeee64 neg rtNum rtDen == bits then
      formatEcma262Dec neg dNear k10 prec
    else
      let altNum := if decExp >= 0 then dAlt * (10 ^ decExp.toNat) else dAlt
      if packRatIeee64 neg altNum rtDen == bits then
        formatEcma262Dec neg dAlt k10 prec
      else
        findShortestIeee64DecAux bits neg num den k10 fuel (prec + 1)

private def fmtIeee64Shortest (bits : UInt64) : String :=
  let (neg, sig, exp2) := unpackFiniteNonZeroIeee64 bits
  if sig == 0 then
    if neg then "-0" else "0"
  else
    let num := if exp2 >= 0 then sig * (2 ^ exp2.toNat) else sig
    let den := if exp2 >= 0 then 1 else 2 ^ exp2.natAbs
    let approxLog2 : Int := Int.ofNat (natBitLen sig) - 1 + exp2
    let kGuess : Int := (approxLog2 * 30103).tdiv 100000
    let gePow10 (k : Int) : Bool :=
      if k >= 0 then num >= den * (10 ^ k.toNat) else num * (10 ^ k.natAbs) >= den
    let k10 : Int :=
      if gePow10 (kGuess + 2) then kGuess + 2
      else if gePow10 (kGuess + 1) then kGuess + 1
      else if gePow10 kGuess then kGuess
      else if gePow10 (kGuess - 1) then kGuess - 1
      else kGuess - 2
    findShortestIeee64DecAux bits neg num den k10 16 1

def fmtJsNum (vRaw : JsNum) : String :=
  match canonicalizeJsNum vRaw with
  | .negZero => "-0"
  | .nan => "NaN"
  | .posInf => "Infinity"
  | .negInf => "-Infinity"
  | .finite n => toString n
  | .ieeeNonInt bits => fmtIeee64Shortest bits

def parseArithOp (s : String) : Option ArithBinOp :=
  match s.trim with
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "div" => some .divSign
  | "eq" => some .strictEq
  | _ => none

def parseBitOp (s : String) : Option BitOp :=
  match s.trim with
  | "and" => some .bitAnd
  | "or" => some .bitOr
  | "xor" => some .bitXor
  | "shl" => some .shl
  | "shr_s" => some .shrSigned
  | "shr_u" => some .shrUnsigned
  | _ => none

def evalBatchLine (line : String) : String :=
  let cols := line.trim.splitOn "|"
  match cols with
  | ["CONTROL"] =>
    let res := runVerifiedPipeline canonicalAdvice sampleControlJs
    let env0 : EvalEnv := { inputX := .finite 0, inputY := .finite 0 }
    let cOut := evalCpp20Unit env0 sampleControlBundle.cppUnit
    let csOut := evalCSharp13Unit env0 sampleControlBundle.csUnit
    let ok :=
      res == .acceptedBundle sampleControlBundle &&
      nonVacuousProgress cOut &&
      cOut == csOut &&
      cOut.returnVal == some (.finite 37) &&
      cOut.trace == [.finite 9]
    s!"OK|{ok}"
  | ["FOLDED_PAIR"] =>
    let u := canonicalAdvice sampleUnfoldedJs
    let f := canonicalAdvice sampleFoldedJs
    let ok :=
      sampleUnfoldedJs.rawBytes != sampleFoldedJs.rawBytes &&
      stripLiveFooterCpp u.cppUnit == stripLiveFooterCpp f.cppUnit &&
      stripLiveFooterCs u.csUnit == stripLiveFooterCs f.csUnit &&
      verifyConversionBundle none u &&
      verifyConversionBundle none f
    s!"OK|{ok}"
  | ["PASTEBACK", faultStr, reemitEqS, invCleanS, dyckOkS] =>
    match parseFaultOpt faultStr, parseBool01 reemitEqS, parseBool01 invCleanS, parseBool01 dyckOkS with
    | some fault, some reEq, some invClean, some dyckOk =>
      let base := samplePasteBackBundle
      let inv := if invClean then [] else [{ kind := .bidiControl, inLiveCode := false, lineNo := 1 }]
      let dyck := if dyckOk then base.authoredCpp.dyckTokens else [.openD .bracket, .openD .paren, .closeD .bracket, .closeD .paren]
      let authCpp := { base.authoredCpp with invisible := inv, dyckTokens := dyck }
      let authCs := { base.authoredCs with invisible := inv, dyckTokens := dyck }
      let decJs := { base.decompiledJs with dyckTokens := dyck }
      let reCpp := if reEq then authCpp else { authCpp with stmts := [.cppReturn (.cppNum (.finite 999) false)] }
      let reCs := if reEq then authCs else { authCs with stmts := [.csReturn (.csNum (.finite 999) false)] }
      let pb : PasteBackBundle := {
        authoredCpp := authCpp
        authoredCs := authCs
        decompiledJs := decJs
        reemittedCpp := reCpp
        reemittedCs := reCs
        recompiledJs := decJs
      }
      s!"OK|{verifyPasteBackBundle fault pb}"
    | _, _, _, _ => "ERR|bad_pasteback_args"
  | ["EVAL_ARITH", opS, lhsS, rhsS] =>
    match parseArithOp opS, parseJsNum lhsS, parseJsNum rhsS with
    | some op, some l, some r => s!"OK|{fmtJsNum (evalArithBin op l r)}"
    | _, _, _ => "ERR|bad_arith_args"
  | ["EVAL_BIT", opS, lhsS, rhsS] =>
    match parseBitOp opS, parseJsNum lhsS, parseJsNum rhsS with
    | some op, some l, some r => s!"OK|{fmtJsNum (evalBitOp op l r)}"
    | _, _, _ => "ERR|bad_bit_args"
  | ["EVAL_ARR", idxS] =>
    match parseJsNum idxS with
    | some idxV =>
      let elems := [JsNum.finite 11, .finite 22, .finite 33]
      let env0 : EvalEnv := { inputX := .finite 0, inputY := .finite 0 }
      let jOut := evalJsExpr env0 [] (.arrGet elems (.lit idxV))
      let mOut := evalMirExpr env0 [] (.mirArrGetChecked elems (.mirLit idxV))
      let cOut := evalCppExpr env0 [] (.cppArrGet elems true (.cppNum idxV (idxV == .negZero)))
      let csOut := evalCsExpr env0 [] (.csJsRtArrGet elems true (.csNum idxV (idxV == .negZero)))
      if jOut == mOut && jOut == cOut && jOut == csOut then
        match jOut with
        | .val v => s!"OK|val:{fmtJsNum v}"
        | .panickedTrap => "OK|panicked"
        | .crashedUb => "OK|crashed"
      else "ERR|four_way_arr_mismatch"
    | none => "ERR|bad_arr_idx"
  | ["PROBE", faultStr, idxStr] =>
    match parseFaultOpt faultStr, parseNatOpt idxStr with
    | some fault, some idx =>
      match hostileProbes[idx]? with
      | some hp => s!"OK|{hp.id}|{evalHostileProbe fault hp}"
      | none => "ERR|bad_probe_idx"
    | _, _ => "ERR|bad_probe_args"
  | ["VARINT", skipStr, bytesStr] =>
    match parseBool01 skipStr, parseCsvBytes bytesStr with
    | some sk, some bs =>
      match decodeCompactU32 bs sk with
      | some (v, rem) => s!"OK|some:{v.toNat}:{rem.length}"
      | none => "OK|none"
    | _, _ => "ERR|bad_varint_args"
  | ["CLAIM", ignStr, pairsStr] =>
    match parseBool01 ignStr with
    | none => "ERR|bad_claim_ign"
    | some ign =>
      let entries := if pairsStr.trim.isEmpty || pairsStr.trim == "-" then [] else pairsStr.trim.splitOn ","
      let step (acc : Option (List (Nat × String))) (ent : String) : Option (List (Nat × String)) := do
        let tbl ← acc
        match ent.splitOn ":" with
        | [idS, orig] =>
          let iid ← idS.toNat?
          claimOriginSlot tbl iid orig ign
        | _ => none
      match entries.foldl step (some []) with
      | some _ => "OK|accepted"
      | none => "OK|refused"
  | ["IDENT_Z", bytesStr] =>
    match parseCsvBytes bytesStr with
    | some raw =>
      let san := sanitizeIdentZ raw
      let noDouble := !containsDoubleUnderscore (95 :: san)
      let decOk := unsanitizeIdentZ san == some raw
      let sanStr := stringOfAsciiBytes san
      s!"OK|{sanStr}|{noDouble}|{decOk}"
    | none => "ERR|bad_ident_bytes"
  | ["DYCK", faultStr, srcStr] =>
    match parseFaultOpt faultStr with
    | some fault =>
      let toks := parseDyckStr srcStr
      s!"OK|{validateDyckLifoGate fault toks toks toks}"
    | none => "ERR|bad_dyck_fault"
  | ["TARGET_ORIGIN", faultStr, cppBytesEqS, csBytesEqS, liveJsEqS, fpOffS] =>
    match parseFaultOpt faultStr, parseBool01 cppBytesEqS, parseBool01 csBytesEqS, parseBool01 liveJsEqS, parseBool01 fpOffS with
    | some fault, some cppBytesEq, some csBytesEq, some liveJsEq, some fpOff =>
      let base := sampleTargetOriginPair
      let origCpp := { base.origCpp with hasFpContractOffPragma := fpOff }
      let recCpp := if cppBytesEq then base.recoveredCppBytes else base.recoveredCppBytes ++ [32]
      let recCs := if csBytesEq then base.recoveredCsBytes else base.recoveredCsBytes ++ [32]
      let jsFromCpp :=
        if cppBytesEq then base.jsFromCpp
        else
          let pay' := { base.jsFromCpp.originFooter.payload with trailingTrivia := base.jsFromCpp.originFooter.payload.trailingTrivia ++ [32] }
          { base.jsFromCpp with originFooter := { base.jsFromCpp.originFooter with payload := pay' } }
      let jsFromCs :=
        if csBytesEq then base.jsFromCs
        else
          let pay' := { base.jsFromCs.originFooter.payload with trailingTrivia := base.jsFromCs.originFooter.payload.trailingTrivia ++ [32] }
          { base.jsFromCs with originFooter := { base.jsFromCs.originFooter with payload := pay' } }
      let reJsCpp := if liveJsEq then base.reemittedJsFromCppLive else { base.reemittedJsFromCppLive with stmts := [.ret (.lit (.finite 999))] }
      let tb : TargetOriginPairBundle := {
        base with
        origCpp := origCpp
        jsFromCpp := jsFromCpp
        jsFromCs := jsFromCs
        recoveredCppBytes := recCpp
        recoveredCsBytes := recCs
        reemittedJsFromCppLive := reJsCpp
      }
      let ver := verifyTargetOriginPair fault tb
      let descEq := if fault.isNone then ver == Descriptions.pureTargetOriginPairCorrectBool tb else true
      s!"OK|{ver}|{descEq}"
    | _, _, _, _, _ => "ERR|bad_target_origin_args"
  | ["FP_CONTRACT", fpOffS] =>
    match parseBool01 fpOffS with
    | some fpOff =>
      s!"OK|{checkFpContractOff none fpOff}|{fmtJsNum (evalCppMulAddProbe fpOff)}|{fmtJsNum evalJsMulAddProbe}|{fmtJsNum evalCsMulAddProbe}"
    | none => "ERR|bad_fp_contract_arg"
  | _ => s!"ERR|unrecognized_cmd:{line}"

end BabelJsLive

def main (args : List String) : IO UInt32 := do
  if args.contains "--batch" then
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let mut running := true
    while running do
      let ln ← stdin.getLine
      if ln.isEmpty then
        running := false
      else
        let trimmed := ln.trim
        if !trimmed.isEmpty then
          stdout.putStrLn (BabelJsLive.evalBatchLine trimmed)
          stdout.flush
    return 0
  else
    IO.println "babel-js-live: pass --batch to run line-delimited Rust <-> Lean differential vectors"
    return 0
