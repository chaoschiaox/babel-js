/-
  BabelJs.Proofs.ConverseProofs — Constructive Kernel Proofs of `Converse.C01`..`C08`
  Zero `sorryAx`, zero `bv_decide`, zero `native_decide`, zero `Classical.choice`, `autoImplicit = false`.
-/
import BabelJs.Model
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

end BabelJs.Proofs
