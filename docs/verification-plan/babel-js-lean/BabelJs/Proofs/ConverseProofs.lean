/-
  BabelJs.Proofs.ConverseProofs — Constructive Kernel Proofs of `Converse.C01`..`C11`
  Zero `sorryAx`, zero `bv_decide`, zero `native_decide`, zero `Classical.choice`, `autoImplicit = false`.
-/
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator
import BabelJs.Theorems
import BabelJs.Converse

namespace BabelJs.Proofs

theorem c01_converse_signed_zero_add_pos_zero_discriminates :
    Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates := by
  let je : JsExpr := .arith .divSign (.lit (.finite 1)) (.lit .negZero)
  let me : MirExpr := .mirArith .divSign (.mirLit (.finite 1)) (.mirLit .negZero)
  let ceGood : CppExpr := .cppArith .divSign (.cppNum (.finite 1) false) (.cppNum .negZero true)
  let ceBad : CppExpr := .cppArith .divSign (.cppNum (.finite 1) false) (.cppNum .negZero false)
  let cseGood : CsExpr := .csArith .divSign (.csNum (.finite 1) false) (.csNum .negZero true)
  let cseBad : CsExpr := .csArith .divSign (.csNum (.finite 1) false) (.csNum .negZero false)
  exact ⟨je, me, ceGood, ceBad, cseGood, cseBad, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c02_converse_unsigned_vs_signed_shift_discriminates :
    Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates := by
  let je : JsExpr := .bit .shrUnsigned (.lit (.finite (-1))) (.lit (.finite 0))
  let me : MirExpr := .mirBit .shrUnsigned (.mirLit (.finite (-1))) (.mirLit (.finite 0))
  let ceGood : CppExpr := .cppBitIntrinsic .shrUnsigned true (.cppNum (.finite (-1)) false) (.cppNum (.finite 0) false)
  let ceSignedBad : CppExpr := .cppBitIntrinsic .shrSigned false (.cppNum (.finite (-1)) false) (.cppNum (.finite 0) false)
  let ceUbBad : CppExpr := .cppBitIntrinsic .shl false (.cppNum (.finite 1) false) (.cppNum (.finite 32) false)
  let cseGood : CsExpr := .csJsRtBit .shrUnsigned true (.csNum (.finite (-1)) false) (.csNum (.finite 0) false)
  let cseSignedBad : CsExpr := .csJsRtBit .shrSigned false (.csNum (.finite (-1)) false) (.csNum (.finite 0) false)
  exact ⟨je, me, ceGood, ceSignedBad, ceUbBad, cseGood, cseSignedBad,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c03_converse_param_swap_and_sub_order_discriminates :
    Converse.C03_ConverseParamSwapAndSubOrderDiscriminates := by
  let je : JsExpr := .callSub2 "lhs" "rhs" (.lit (.finite 10)) (.lit (.finite 3))
  let me : MirExpr := .mirCallSub2 "lhs" "rhs" (.mirLit (.finite 10)) (.mirLit (.finite 3))
  let ceGood : CppExpr := .cppCallSub2 "lhs" "rhs" (.cppNum (.finite 10) false) (.cppNum (.finite 3) false)
  let ceBad : CppExpr := .cppCallSub2 "rhs" "lhs" (.cppNum (.finite 3) false) (.cppNum (.finite 10) false)
  let cseGood : CsExpr := .csCallSub2 "lhs" "rhs" (.csNum (.finite 10) false) (.csNum (.finite 3) false)
  let cseBad : CsExpr := .csCallSub2 "rhs" "lhs" (.csNum (.finite 3) false) (.csNum (.finite 10) false)
  exact ⟨je, me, ceGood, ceBad, cseGood, cseBad, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c04_converse_shadow_comment_desync_discriminates :
    Converse.C04_ConverseShadowCommentDesyncDiscriminates := by
  let base := sampleControlBundle
  let cTampered : Cpp20Unit := { base.cppUnit with stmts := [.cppReturn (.cppNum (.finite 999) false)] }
  let csTampered : CSharp13Unit := { base.csUnit with stmts := [.csReturn (.csNum (.finite 999) false)] }
  let bTampered : ConversionBundle := {
    base with
    cppUnit := cTampered
    csUnit := csTampered
    reemittedCppLive := stripLiveFooterCpp base.cppUnit
    reemittedCsLive := stripLiveFooterCs base.csUnit
    crossTargetCppFromCs := cTampered
  }
  exact ⟨bTampered, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c05_converse_const_reassign_and_mutable_capture_discriminates :
    Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates := by
  refine ⟨?_, ?_⟩
  · let jConst : List JsStmt := [
      .varDecl "k" true false (.lit (.finite 10)),
      .assignVar "k" (.lit (.finite 99)),
      .ret (.var "k")
    ]
    let mConst : List MirStmt := lowerJsStmtsToMir [] jConst
    let cConstGood : List CppStmt := emitMirStmtsToCpp mConst
    let csConstGood : List CsStmt := emitMirStmtsToCs mConst
    let cMutBad : List CppStmt := [
      .cppLetVal (expectedTargetVar "k") false (.cppNum (.finite 10) false),
      .cppAssign (expectedTargetVar "k") (.cppNum (.finite 99) false),
      .cppReturn (.cppVar (expectedTargetVar "k"))
    ]
    let csMutBad : List CsStmt := [
      .csLetVal (expectedTargetVar "k") false (.csNum (.finite 10) false),
      .csAssign (expectedTargetVar "k") (.csNum (.finite 99) false),
      .csReturn (.csVar (expectedTargetVar "k"))
    ]
    exact ⟨jConst, mConst, cConstGood, cMutBad, csConstGood, csMutBad,
      by decide, by decide, by decide, by decide, by decide, by decide⟩
  · let jStmts : List JsStmt := [
      .varDecl "acc" false true (.lit (.finite 20)),
      .bumpCapturedTwice "acc" (.finite 5),
      .ret (.var "acc")
    ]
    let mStmts : List MirStmt := lowerJsStmtsToMir [] jStmts
    let cGood : List CppStmt := emitMirStmtsToCpp mStmts
    let csGood : List CsStmt := emitMirStmtsToCs mStmts
    let cBad : List CppStmt := [
      .cppLetSharedCell (expectedTargetVar "acc") false (.cppNum (.finite 20) false),
      .cppLambdaBumpTwice (expectedTargetVar "acc") true (.finite 5),
      .cppReturn (.cppFieldVal (expectedTargetVar "acc"))
    ]
    let csBad : List CsStmt := [
      .csLetCellObj (expectedTargetVar "acc") false (.csNum (.finite 20) false),
      .csFuncBumpTwice (expectedTargetVar "acc") true (.finite 5),
      .csReturn (.csFieldVal (expectedTargetVar "acc"))
    ]
    exact ⟨jStmts, mStmts, cGood, cBad, csGood, csBad, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c06_hostile_suite_loud_zero : Converse.C06_HostileSuiteLoudZero := by
  unfold Converse.C06_HostileSuiteLoudZero
  decide

theorem c07_all_sixteen_verifier_faults_witnessed :
    Converse.C07_AllSixteenVerifierFaultsWitnessed := by
  unfold Converse.C07_AllSixteenVerifierFaultsWitnessed
  decide

theorem c08_converse_comment_spoof_and_cross_dyck_discriminates :
    Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates := by
  unfold Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates
  decide

private theorem stepDyck_eq_pure (stk : List DelimKind) (toks : List DelimTok) :
    stepDyckStack stk toks = Descriptions.pureStepDyck stk toks := by
  induction toks generalizing stk with
  | nil => cases stk <;> rfl
  | cons tok rest ih =>
    cases tok with
    | codeAtom => simpa only [stepDyckStack, Descriptions.pureStepDyck] using ih stk
    | openD k => simpa only [stepDyckStack, Descriptions.pureStepDyck] using ih (k :: stk)
    | closeD k =>
      cases stk with
      | nil => rfl
      | cons top stkRest =>
        simp only [stepDyckStack, Descriptions.pureStepDyck]
        by_cases hk : top == k
        · simp [hk, ih stkRest]
        · simp [hk]

private theorem char_lt_trans {a b c : Char} (hab : a < b) (hbc : b < c) : a < c :=
  Nat.lt_trans hab hbc

private theorem list_char_lt_trans :
    ∀ {xs ys zs : List Char}, List.lt xs ys → List.lt ys zs → List.lt xs zs
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, _ :: _, _ :: _, hxy, hyz => by
    cases hxy with
    | rel hlt1 =>
      cases hyz with
      | rel hlt2 => exact List.Lex.rel (char_lt_trans hlt1 hlt2)
      | cons _ => exact List.Lex.rel hlt1
    | cons htail1 =>
      cases hyz with
      | rel hlt2 => exact List.Lex.rel hlt2
      | cons htail2 => exact List.Lex.cons (list_char_lt_trans htail1 htail2)

private theorem string_lt_trans {a b c : String} (hab : a < b) (hbc : b < c) : a < c :=
  list_char_lt_trans hab hbc

private theorem all_gt_of_lt_head {a b : String} (hab : a < b) :
    ∀ (rest : List String), rest.all (fun c => decide (b < c)) = true → rest.all (fun c => decide (a < c)) = true
  | [], _ => rfl
  | c :: cs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨string_lt_trans hab h.1, all_gt_of_lt_head hab cs h.2⟩

private theorem strictlySorted_eq_pure :
    ∀ (xs : List String),
      isStrictlySortedUniqueStrings xs = Descriptions.pureStrictlySortedUnique xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    unfold isStrictlySortedUniqueStrings
    rw [strictlySorted_eq_pure (b :: rest)]
    conv => rhs; unfold Descriptions.pureStrictlySortedUnique
    rw [List.all_cons]
    cases hab : decide (a < b) with
    | false => rfl
    | true =>
      cases hrest : Descriptions.pureStrictlySortedUnique (b :: rest) with
      | false =>
        cases rest.all (fun x => decide (a < x)) <;> rfl
      | true =>
        have hbAll : rest.all (fun c => decide (b < c)) = true := by
          unfold Descriptions.pureStrictlySortedUnique at hrest
          cases hbr : rest.all (fun c => decide (b < c)) with
          | true => rfl
          | false => rw [hbr] at hrest; cases hrest
        have haAll : rest.all (fun c => decide (a < c)) = true :=
          all_gt_of_lt_head (of_decide_eq_true hab) rest hbAll
        rw [haAll]
        rfl

private theorem countPoolRefs_eq_pure :
    ∀ (xs : List EncodedCstPiece),
      countMirPoolRefs xs = Descriptions.pureCountPoolRefs xs
  | [] => rfl
  | ep :: rest => by
    simp only [countMirPoolRefs, Descriptions.pureCountPoolRefs, countPoolRefs_eq_pure rest]
    cases ep.code <;> rfl

private def tblCompatClaim (tbl : List (Nat × String)) (p : Nat × String) : Bool :=
  match lookupOrigin tbl p.1 with
  | none => true
  | some ex => ex == p.2

private theorem all_and_distrib {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), xs.all (fun x => p x && q x) = (xs.all p && xs.all q)
  | [] => rfl
  | x :: xs => by
    simp only [List.all_cons, all_and_distrib p q xs]
    cases p x <;> cases q x <;> cases xs.all p <;> cases xs.all q <;> rfl

private theorem all_congr_mem {α : Type} (p q : α → Bool) :
    ∀ (xs : List α), (∀ x, p x = q x) → xs.all p = xs.all q
  | [], _ => rfl
  | x :: xs, h => by simp [List.all_cons, h x, all_congr_mem p q xs h]

private theorem claimsAux_inv :
    ∀ (xs : List (Nat × String)) (tbl : List (Nat × String)),
      verifyClaimsAux false tbl xs = (xs.all (tblCompatClaim tbl) && Descriptions.pureClaimsRelational xs)
  | [], _ => rfl
  | (iid, orig) :: rest, tbl => by
    unfold verifyClaimsAux Descriptions.pureClaimsRelational claimOriginSlot
    dsimp only [List.all_cons, tblCompatClaim]
    by_cases hRoot : (iid == fnv64OffsetBasis) = true
    · have hBne : (iid != fnv64OffsetBasis) = false := by
        unfold bne; rw [hRoot]; rfl
      rw [if_pos hRoot, hBne]
      simp
    · have hRootF : (iid == fnv64OffsetBasis) = false := Bool.eq_false_iff.mpr hRoot
      have hBneT : (iid != fnv64OffsetBasis) = true := by
        unfold bne; rw [hRootF]; rfl
      rw [if_neg hRoot, hBneT]
      cases hLook : lookupOrigin tbl iid with
      | none =>
        dsimp only
        rw [claimsAux_inv rest ((iid, orig) :: tbl)]
        have hStep : ∀ (p : Nat × String),
            tblCompatClaim ((iid, orig) :: tbl) p =
              ((iid != p.1 || orig == p.2) && tblCompatClaim tbl p) := by
          intro ⟨j, o2⟩
          have hCons : lookupOrigin ((iid, orig) :: tbl) j =
              (if iid == j then some orig else lookupOrigin tbl j) := rfl
          unfold tblCompatClaim
          dsimp only
          rw [hCons]
          by_cases hij : (iid == j) = true
          · have hijEq : iid = j := of_decide_eq_true hij
            subst hijEq
            have hBneSelf : (iid != iid) = false := by unfold bne; simp
            rw [if_pos hij, hLook, hBneSelf]
            simp
          · have hijF : (iid == j) = false := Bool.eq_false_iff.mpr hij
            have hBneJ : (iid != j) = true := by unfold bne; rw [hijF]; rfl
            rw [if_neg hij, hBneJ]
            simp
        rw [all_congr_mem _ _ rest hStep, all_and_distrib]
        cases rest.all (fun p => iid != p.1 || orig == p.2) <;>
          cases rest.all (tblCompatClaim tbl) <;>
          cases Descriptions.pureClaimsRelational rest <;> rfl
      | some ex =>
        dsimp only
        cases hEx : (ex == orig) with
        | false => rfl
        | true =>
          simp only [Bool.false_or, ↓reduceIte]
          rw [claimsAux_inv rest tbl]
          have hExEq : ex = orig := of_decide_eq_true hEx
          subst hExEq
          have hAbsorb : ∀ (ls : List (Nat × String)),
              ls.all (tblCompatClaim tbl) = true →
              ls.all (fun p => iid != p.1 || ex == p.2) = true := by
            intro ls
            induction ls with
            | nil => intro _; rfl
            | cons p ps ih =>
              intro hall
              obtain ⟨j, o2⟩ := p
              simp only [List.all_cons, Bool.and_eq_true] at hall ⊢
              refine ⟨?_, ih hall.2⟩
              by_cases hij : (iid == j) = true
              · have hijEq : iid = j := of_decide_eq_true hij
                subst hijEq
                have hCompat := hall.1
                unfold tblCompatClaim at hCompat
                dsimp only at hCompat
                rw [hLook] at hCompat
                simp [hCompat]
              · have hijF : (iid == j) = false := Bool.eq_false_iff.mpr hij
                have hBneJ : (iid != j) = true := by unfold bne; rw [hijF]; rfl
                simp [hBneJ]
          cases hAllTbl : rest.all (tblCompatClaim tbl) with
          | false => simp [hEx]
          | true =>
            have hRestPair := hAbsorb rest hAllTbl
            simp [hEx, hRestPair]

private theorem claimsAux_eq_pure (xs : List (Nat × String)) :
    verifyClaimsAux false [] xs = Descriptions.pureClaimsRelational xs := by
  rw [claimsAux_inv xs []]
  have hTrue : xs.all (tblCompatClaim []) = true := by
    induction xs with
    | nil => rfl
    | cons _ ps ih => exact ih
  simp [hTrue]

private theorem lookupBoxed_eq_pure :
    ∀ (vb : List (String × Bool)) (t : String),
      lookupVarBoxed vb t = Descriptions.pureLookupBoxed vb t
  | [], _ => rfl
  | (k, b) :: rest, t => by
    simp only [lookupVarBoxed, Descriptions.pureLookupBoxed]
    by_cases hk : k == t
    · simp [hk]
    · simp [hk, lookupBoxed_eq_pure rest t]

private theorem exprFourWay_eq_pure (vb : List (String × Bool))
    (je : JsExpr) (me : MirExpr) (ce : CppExpr) (cse : CsExpr) :
    checkExprFourWay none vb je me ce cse = Descriptions.pureExprMatchesFourWay vb je me ce cse := by
  induction je generalizing me ce cse with
  | lit jv =>
    cases me <;> cases ce <;> cases cse <;> rfl
  | var jn =>
    cases me <;> cases ce <;> cases cse <;>
      simp [checkExprFourWay, Descriptions.pureExprMatchesFourWay, lookupBoxed_eq_pure,
        expectedMirVar, expectedTargetVar, addVPrefix,
        Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
  | arith jop jl jr ihl ihr =>
    cases me <;> cases ce <;> cases cse <;>
      simp [checkExprFourWay, Descriptions.pureExprMatchesFourWay, ihl, ihr]
  | bit jop jl jr ihl ihr =>
    cases me <;> cases ce <;> cases cse <;>
      simp [checkExprFourWay, Descriptions.pureExprMatchesFourWay, ihl, ihr]
  | arrGet jelems jidx ihi =>
    cases me <;> cases ce <;> cases cse <;>
      simp [checkExprFourWay, Descriptions.pureExprMatchesFourWay, ihi]
  | callSub2 jp1 jp2 ja1 ja2 ih1 ih2 =>
    cases me <;> cases ce <;> cases cse <;>
      simp [checkExprFourWay, Descriptions.pureExprMatchesFourWay, ih1, ih2]

private theorem stmtStep_eq_pure (vb : List (String × Bool))
    (js : JsStmt) (ms : MirStmt) (cpps : CppStmt) (css : CsStmt)
    (tailE : Bool) (r1 r2 : List (String × Bool) → Bool)
    (hr : ∀ vb', r1 vb' = r2 vb') :
    checkStmtStepFourWay none vb js ms cpps css tailE r1 =
      Descriptions.pureStmtStepFourWay vb js ms cpps css tailE r2 := by
  cases js with
  | varDecl jn jConst isCap jInit =>
    cases isCap with
    | false =>
      cases ms with
      | mirLetVal mn mImm mInit =>
        cases cpps with
        | cppLetVal cn cConst cInit =>
          cases css with
          | csLetVal csn csRo csInit =>
            simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
              exprFourWay_eq_pure, hr,
              expectedMirVar, expectedTargetVar, addVPrefix,
              Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | true =>
      cases ms with
      | mirAllocCell mn mImm mInit =>
        cases cpps with
        | cppLetSharedCell cn cConst cInit =>
          cases css with
          | csLetCellObj csn csRo csInit =>
            simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
              exprFourWay_eq_pure, hr,
              expectedMirVar, expectedTargetVar, addVPrefix,
              Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
          | _ => rfl
        | _ => rfl
      | _ => rfl
  | assignVar jn jRhs =>
    cases ms with
    | mirAssignVal mn mRhs =>
      cases cpps with
      | cppAssign cn cRhs =>
        cases css with
        | csAssign csn csRhs =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
            lookupBoxed_eq_pure, exprFourWay_eq_pure, hr,
            expectedMirVar, expectedTargetVar, addVPrefix,
            Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
        | _ => rfl
      | _ => rfl
    | mirCellSet mn mRhs =>
      cases cpps with
      | cppCellWrite cn cRhs =>
        cases css with
        | csCellWrite csn csRhs =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
            lookupBoxed_eq_pure, exprFourWay_eq_pure, hr,
            expectedMirVar, expectedTargetVar, addVPrefix,
            Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | bumpCapturedTwice jn jDelta =>
    cases ms with
    | mirCloBumpTwice mn mBug mDelta =>
      cases cpps with
      | cppLambdaBumpTwice cn cBug cDelta =>
        cases css with
        | csFuncBumpTwice csn csBug csDelta =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
            lookupBoxed_eq_pure, hr,
            expectedMirVar, expectedTargetVar, addVPrefix,
            Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | countOddForContinue jn jLim jRunStep =>
    cases ms with
    | mirWhileContinueOdd mn mLim mStepRuns =>
      cases cpps with
      | cppForContinueOdd cn cLim cHasStep =>
        cases css with
        | csForContinueOdd csn csLim csHasStep =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay,
            lookupBoxed_eq_pure, hr,
            expectedMirVar, expectedTargetVar, addVPrefix,
            Descriptions.pureExpectedMirVar, Descriptions.pureExpectedTargetVar, Descriptions.pureAddVPrefix]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | printExpr je =>
    cases ms with
    | mirPrint me =>
      cases cpps with
      | cppCoutPrint ce =>
        cases css with
        | csWriteLine cse =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay, exprFourWay_eq_pure, hr]
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | ret je =>
    cases ms with
    | mirRet me =>
      cases cpps with
      | cppReturn ce =>
        cases css with
        | csReturn cse =>
          simp [checkStmtStepFourWay, Descriptions.pureStmtStepFourWay, exprFourWay_eq_pure]
        | _ => rfl
      | _ => rfl
    | _ => rfl

private theorem stmtsFourWay_eq_pure :
    ∀ (jStmts : List JsStmt) (vb : List (String × Bool)) (mStmts : List MirStmt) (cStmts : List CppStmt) (csStmts : List CsStmt),
      checkStmtsFourWay none vb jStmts mStmts cStmts csStmts =
        Descriptions.pureStmtsMatchFourWay vb jStmts mStmts cStmts csStmts
  | [], _, _, _, _ => rfl
  | _ :: _, _, [], _, _ => rfl
  | _ :: _, _, _ :: _, [], _ => rfl
  | _ :: _, _, _ :: _, _ :: _, [] => rfl
  | js :: jrest, vb, ms :: mrest, cpps :: cpprest, css :: csrest => by
    simp only [checkStmtsFourWay, Descriptions.pureStmtsMatchFourWay]
    exact stmtStep_eq_pure vb js ms cpps css
      (jrest.isEmpty && mrest.isEmpty && cpprest.isEmpty && csrest.isEmpty)
      (fun vb' => checkStmtsFourWay none vb' jrest mrest cpprest csrest)
      (fun vb' => Descriptions.pureStmtsMatchFourWay vb' jrest mrest cpprest csrest)
      (fun vb' => stmtsFourWay_eq_pure jrest vb' mrest cpprest csrest)

private theorem usesPrint_eq_pure :
    ∀ (stmts : List MirStmt),
      stmtListUsesPrint stmts = Descriptions.pureUsesPrint stmts
  | [] => rfl
  | .mirPrint _ :: _ => rfl
  | .mirLetVal _ _ _ :: rest
  | .mirAllocCell _ _ _ :: rest
  | .mirAssignVal _ _ :: rest
  | .mirCellSet _ _ :: rest
  | .mirCloBumpTwice _ _ _ :: rest
  | .mirWhileContinueOdd _ _ _ :: rest
  | .mirRet _ :: rest => usesPrint_eq_pure rest

private theorem varintFrames_eq_pure (frs : List (List UInt8)) :
    validateCompactVarintFrames none frs = Descriptions.pureVarintFramesCanonical frs := rfl

private theorem footerWithTier_eq_pure (cst : LosslessCst) (reqAx allow : List String)
    (tgt : String) (allowPb : Bool) (fOpt : Option Bjr1Footer) :
    validateFooterEnvelopeWithTier none cst reqAx allow tgt allowPb fOpt =
      Descriptions.pureFooterValid cst reqAx allow tgt allowPb fOpt := by
  cases fOpt with
  | none => rfl
  | some f =>
    have hNone : ∀ (vf : VerifierFault), ((none : Option VerifierFault) == some vf) = false := fun _ => rfl
    simp [validateFooterEnvelopeWithTier, Descriptions.pureFooterValid, hNone, Bool.and_assoc,
      varintFrames_eq_pure, strictlySorted_eq_pure, countPoolRefs_eq_pure]

private theorem footer_eq_pure (cst : LosslessCst) (reqAx allow : List String) (tgt : String) (fOpt : Option Bjr1Footer) :
    validateFooterEnvelope none cst reqAx allow tgt fOpt =
      Descriptions.pureFooterValid cst reqAx allow tgt false fOpt :=
  footerWithTier_eq_pure cst reqAx allow tgt false fOpt

private theorem lowerJsExpr_eq_pure (vb : List (String × Bool)) :
    ∀ (e : JsExpr), lowerJsExprToMir vb e = Descriptions.pureLowerJsExprToMir vb e
  | .lit _ => rfl
  | .var nm => by
    simp [lowerJsExprToMir, Descriptions.pureLowerJsExprToMir, lookupBoxed_eq_pure,
      expectedMirVar, Descriptions.pureExpectedMirVar]
  | .arith _ l r => by
    simp [lowerJsExprToMir, Descriptions.pureLowerJsExprToMir, lowerJsExpr_eq_pure vb l, lowerJsExpr_eq_pure vb r]
  | .bit _ l r => by
    simp [lowerJsExprToMir, Descriptions.pureLowerJsExprToMir, lowerJsExpr_eq_pure vb l, lowerJsExpr_eq_pure vb r]
  | .arrGet _ idx => by
    simp [lowerJsExprToMir, Descriptions.pureLowerJsExprToMir, lowerJsExpr_eq_pure vb idx]
  | .callSub2 _ _ a1 a2 => by
    simp [lowerJsExprToMir, Descriptions.pureLowerJsExprToMir, lowerJsExpr_eq_pure vb a1, lowerJsExpr_eq_pure vb a2]

private theorem lowerJsStmts_eq_pure :
    ∀ (stmts : List JsStmt) (vb : List (String × Bool)),
      lowerJsStmtsToMir vb stmts = Descriptions.pureLowerJsStmtsToMir vb stmts
  | [], _ => rfl
  | .varDecl nm isConst false init :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir,
      expectedMirVar, Descriptions.pureExpectedMirVar, lowerJsExpr_eq_pure, lowerJsStmts_eq_pure rest]
  | .varDecl nm isConst true init :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir,
      expectedMirVar, Descriptions.pureExpectedMirVar, lowerJsExpr_eq_pure, lowerJsStmts_eq_pure rest]
  | .assignVar nm rhs :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir, lookupBoxed_eq_pure,
      expectedMirVar, Descriptions.pureExpectedMirVar, lowerJsExpr_eq_pure, lowerJsStmts_eq_pure rest]
  | .bumpCapturedTwice nm delta :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir,
      expectedMirVar, Descriptions.pureExpectedMirVar, lowerJsStmts_eq_pure rest]
  | .countOddForContinue nm lim runStep :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir,
      expectedMirVar, Descriptions.pureExpectedMirVar, lowerJsStmts_eq_pure rest]
  | .printExpr e :: rest, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir, lowerJsExpr_eq_pure, lowerJsStmts_eq_pure rest]
  | .ret e :: _, vb => by
    simp [lowerJsStmtsToMir, Descriptions.pureLowerJsStmtsToMir, lowerJsExpr_eq_pure]

private theorem natDecBytesAux_eq_pure :
    ∀ (fuel n : Nat) (acc : List UInt8),
      natDecimalBytesAux fuel n acc = Descriptions.pureNatDecBytesFuel fuel n ++ acc
  | 0, n, acc => rfl
  | fuel + 1, n, acc => by
    unfold natDecimalBytesAux Descriptions.pureNatDecBytesFuel
    by_cases h10 : n < 10
    · simp [h10]
    · simp only [h10, ↓reduceIte]
      rw [natDecBytesAux_eq_pure fuel (n / 10) (UInt8.ofNat (48 + n % 10) :: acc), List.append_assoc]
      rfl

private theorem natDecBytes_eq_pure (n : Nat) :
    natDecimalBytes n = Descriptions.pureNatDecBytes n := by
  unfold natDecimalBytes Descriptions.pureNatDecBytes
  rw [natDecBytesAux_eq_pure n n [], List.append_nil]

private theorem exprNumTokens_eq_pure :
    ∀ (e : MirExpr), extractExprNumTokens e = Descriptions.pureExprNumTokens e
  | .mirLit (.finite n) => by
    simp [extractExprNumTokens, Descriptions.pureExprNumTokens, natDecBytes_eq_pure]
  | .mirLit .negZero | .mirLit .posInf | .mirLit .negInf | .mirLit .nan | .mirLit (.ieeeNonInt _) => rfl
  | .mirVar _ | .mirCellGet _ => rfl
  | .mirArith _ l r | .mirBit _ l r | .mirCallSub2 _ _ l r => by
    simp [extractExprNumTokens, Descriptions.pureExprNumTokens, exprNumTokens_eq_pure l, exprNumTokens_eq_pure r]
  | .mirArrGetChecked _ idx => by
    simp [extractExprNumTokens, Descriptions.pureExprNumTokens, exprNumTokens_eq_pure idx]

private theorem stmtsNumTokens_eq_pure :
    ∀ (stmts : List MirStmt), extractStmtsNumTokens stmts = Descriptions.pureStmtsNumTokens stmts
  | [] => rfl
  | s :: rest => by
    cases s with
    | mirLetVal _ _ init | mirAllocCell _ _ init =>
      simp [extractStmtsNumTokens, Descriptions.pureStmtsNumTokens, exprNumTokens_eq_pure, stmtsNumTokens_eq_pure rest]
    | mirAssignVal _ rhs | mirCellSet _ rhs =>
      simp [extractStmtsNumTokens, Descriptions.pureStmtsNumTokens, exprNumTokens_eq_pure, stmtsNumTokens_eq_pure rest]
    | mirCloBumpTwice _ _ d =>
      cases d <;> simp [extractStmtsNumTokens, Descriptions.pureStmtsNumTokens, natDecBytes_eq_pure, stmtsNumTokens_eq_pure rest]
    | mirWhileContinueOdd _ _ _ =>
      simp [extractStmtsNumTokens, Descriptions.pureStmtsNumTokens, natDecBytes_eq_pure, stmtsNumTokens_eq_pure rest]
    | mirPrint e | mirRet e =>
      simp [extractStmtsNumTokens, Descriptions.pureStmtsNumTokens, exprNumTokens_eq_pure, stmtsNumTokens_eq_pure rest]

private theorem stripCharPfx_eq_pure :
    ∀ (p s : List Char), stripCharPrefix p s = Descriptions.pureStripCharPfx p s
  | [], _ => rfl
  | p :: ps, [] => rfl
  | p :: ps, c :: cs => by
    simp [stripCharPrefix, Descriptions.pureStripCharPfx, stripCharPfx_eq_pure ps cs]

private theorem stripTargetSym_eq_pure (pfx sym : String) :
    stripTargetSymPrefix pfx sym = Descriptions.pureStripTargetSymPfx pfx sym := by
  unfold stripTargetSymPrefix Descriptions.pureStripTargetSymPfx
  rw [stripCharPfx_eq_pure]
  cases Descriptions.pureStripCharPfx pfx.data sym.data <;> rfl

private theorem targetOriginPools_eq_pure (liveJs : JsUnit) :
    buildTargetOriginPoolsFromLiveJs liveJs = Descriptions.pureTargetOriginPools liveJs := by
  have hFn : expectedFnSymbol = Descriptions.pureExpectedFnSym := rfl
  have hRec : expectedRecSymbol = Descriptions.pureExpectedRecSym := rfl
  have hStripFn : stripTargetSymPrefix "fn_" = Descriptions.pureStripTargetSymPfx "fn_" := by
    funext s; exact stripTargetSym_eq_pure "fn_" s
  have hStripRec : stripTargetSymPrefix "Rec_" = Descriptions.pureStripTargetSymPfx "Rec_" := by
    funext s; exact stripTargetSym_eq_pure "Rec_" s
  simp [buildTargetOriginPoolsFromLiveJs, buildPoolsFromTargetOutline, Descriptions.pureTargetOriginPools,
    lowerJsStmts_eq_pure, stmtsNumTokens_eq_pure, hFn, hRec, hStripFn, hStripRec]

private theorem lookupBytesPool_eq_pure :
    ∀ (pool : List (List UInt8)) (k : Nat), lookupBytesPool pool k = Descriptions.pureLookupBytesPool pool k
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => lookupBytesPool_eq_pure xs k

private theorem lookupKwOpcode_eq_pure :
    ∀ (tbl : List (UInt8 × List UInt8)) (op : UInt8), lookupKwOpcode tbl op = Descriptions.pureLookupKwOpcode tbl op
  | [], _ => rfl
  | (o, bs) :: rest, op => by
    simp [lookupKwOpcode, Descriptions.pureLookupKwOpcode, lookupKwOpcode_eq_pure rest op]

private theorem decodeCstPiece_eq_pure (pools : MirPools) :
    ∀ (ep : EncodedCstPiece), decodeCstPieceBjr1 pools ep = Descriptions.pureDecodeCstPiece pools ep
  | ⟨lt, code⟩ => by
    have hTbl : canonicalKwTable = Descriptions.pureCanonicalKwTable := rfl
    cases code with
    | kwOp op =>
      unfold decodeCstPieceBjr1 Descriptions.pureDecodeCstPiece
      dsimp only
      rw [hTbl, lookupKwOpcode_eq_pure]
      cases Descriptions.pureLookupKwOpcode Descriptions.pureCanonicalKwTable op <;> rfl
    | identPoolRef idx =>
      unfold decodeCstPieceBjr1 Descriptions.pureDecodeCstPiece
      dsimp only
      rw [lookupBytesPool_eq_pure]
      cases Descriptions.pureLookupBytesPool pools.idents idx <;> rfl
    | numPoolRef idx =>
      unfold decodeCstPieceBjr1 Descriptions.pureDecodeCstPiece
      dsimp only
      rw [lookupBytesPool_eq_pure]
      cases Descriptions.pureLookupBytesPool pools.nums idx <;> rfl
    | strPoolRef idx =>
      unfold decodeCstPieceBjr1 Descriptions.pureDecodeCstPiece
      dsimp only
      rw [lookupBytesPool_eq_pure]
      cases Descriptions.pureLookupBytesPool pools.strs idx <;> rfl
    | rawFramed _ => rfl

private theorem decodeCstPieces_tail_aux (pools : MirPools) :
    ∀ (eps : List EncodedCstPiece) (acc : List CstPiece),
      Descriptions.pureDecodeCstPiecesTail pools acc eps =
        match decodeCstPiecesBjr1 pools eps with
        | some ps => some (acc.reverse ++ ps)
        | none => none
  | [], acc => by
    simp [Descriptions.pureDecodeCstPiecesTail, decodeCstPiecesBjr1]
  | ep :: rest, acc => by
    unfold Descriptions.pureDecodeCstPiecesTail decodeCstPiecesBjr1
    rw [← decodeCstPiece_eq_pure]
    cases decodeCstPieceBjr1 pools ep with
    | none => rfl
    | some p =>
      dsimp only
      rw [decodeCstPieces_tail_aux pools rest (p :: acc)]
      cases decodeCstPiecesBjr1 pools rest with
      | none => rfl
      | some ps =>
        simp [List.reverse_cons, List.append_assoc]

private theorem decodeBjr1_eq_pure (pools : MirPools) (pay : Bjr1Payload) :
    decodeBjr1PayloadToBytes pools pay = Descriptions.pureDecodeBjr1PayloadToBytes pools pay := by
  unfold decodeBjr1PayloadToBytes Descriptions.pureDecodeBjr1PayloadToBytes
  rw [decodeCstPieces_tail_aux pools pay.encodedPieces []]
  cases unpackBjr1Flags pay.flags with
  | none => rfl
  | some pr =>
    obtain ⟨_, _⟩ := pr
    cases decodeCstPiecesBjr1 pools pay.encodedPieces <;> rfl

theorem c09_pure_descriptions_iff_validator_adequacy :
    Converse.C09_PureDescriptionsIffValidatorAdequacy := by
  have hNone : ∀ (vf : VerifierFault), ((none : Option VerifierFault) == some vf) = false := fun _ => rfl
  refine ⟨?_, ?_⟩
  · intro b
    have hReq : computeRequiredAxioms b.mirUnit.stmts = Descriptions.pureReqAxioms b.mirUnit.stmts := by
      simp [computeRequiredAxioms, Descriptions.pureReqAxioms, usesPrint_eq_pure]
    simp only [verifyConversionBundle, Descriptions.pureConversionBundleCorrectBool, hReq, hNone,
      Bool.false_eq_true, ↓reduceIte, Bool.and_assoc,
      validateInvisibleGate, checkInvisibleClean,
      validateDyckLifoGate, stepDyck_eq_pure,
      validateOutlineFloorGate, expectedFnSymbol, expectedRecSymbol, sanitizeSymbolStr,
      Descriptions.pureExpectedFnSym, Descriptions.pureExpectedRecSym, Descriptions.pureSanitizeStr,
      stripLiveFooterCpp, stripLiveFooterCs, Descriptions.pureStripFooterCpp, Descriptions.pureStripFooterCs,
      validateStringLiteralsGate, footer_eq_pure,
      verifyItemClaimsTable, claimsAux_eq_pure, stmtsFourWay_eq_pure]
  · intro tb
    have hReqCpp : computeRequiredAxioms (Descriptions.pureLowerJsStmtsToMir [] tb.jsFromCpp.liveJs.stmts) =
        Descriptions.pureReqAxioms (Descriptions.pureLowerJsStmtsToMir [] tb.jsFromCpp.liveJs.stmts) := by
      simp [computeRequiredAxioms, Descriptions.pureReqAxioms, usesPrint_eq_pure]
    have hReqCs : computeRequiredAxioms (Descriptions.pureLowerJsStmtsToMir [] tb.jsFromCs.liveJs.stmts) =
        Descriptions.pureReqAxioms (Descriptions.pureLowerJsStmtsToMir [] tb.jsFromCs.liveJs.stmts) := by
      simp [computeRequiredAxioms, Descriptions.pureReqAxioms, usesPrint_eq_pure]
    simp only [verifyTargetOriginPair, Descriptions.pureTargetOriginPairCorrectBool, hNone,
      checkFpContractOff, Bool.false_eq_true, ↓reduceIte, Bool.and_assoc,
      validateInvisibleGate, checkInvisibleClean,
      validateDyckLifoGate, stepDyck_eq_pure,
      validateOutlineFloorGate, Descriptions.pureOutlineValid,
      expectedFnSymbol, expectedRecSymbol, sanitizeSymbolStr,
      Descriptions.pureExpectedFnSym, Descriptions.pureExpectedRecSym, Descriptions.pureSanitizeStr,
      validateStringLiteralsGate, lowerJsStmts_eq_pure, hReqCpp, hReqCs,
      footerWithTier_eq_pure, targetOriginPools_eq_pure, decodeBjr1_eq_pure,
      stmtsFourWay_eq_pure]

theorem c10_converse_target_origin_drift_and_live_js_tamper_discriminate :
    Converse.C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate := by
  let tbClean := sampleTargetOriginPair
  let tamperedLiveJs : JsUnit := { tbClean.jsFromCpp.liveJs with stmts := [.ret (.lit (.finite 999))] }
  let tbTampered : TargetOriginPairBundle := {
    tbClean with
    jsFromCpp := { tbClean.jsFromCpp with liveJs := tamperedLiveJs }
    jsFromCs := { tbClean.jsFromCs with liveJs := tamperedLiveJs }
  }
  exact ⟨tbTampered, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem c11_converse_fp_contract_fma_fusion_discriminates :
    Converse.C11_ConverseFpContractFmaFusionDiscriminates := by
  unfold Converse.C11_ConverseFpContractFmaFusionDiscriminates
  decide

end BabelJs.Proofs
