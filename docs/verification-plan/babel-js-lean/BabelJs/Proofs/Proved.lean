/-
  BabelJs.Proofs.Proved — Compile-Time AST, Transitive-Import-DAG, Module-Ownership,
  Deep Beta/Zeta Hypothesis-Aware Non-Tautology, Distinct-Constructor Clash Detector,
  Per-Conjunct Core `Validator`+`Model` Coupling, and Constructive-Only Axiom Meta-Auditor
  (`Gates M1*..M5*`, `axioms ⊆ [propext, Quot.sound]`).
-/
import Lean
import BabelJs.Model
import BabelJs.Descriptions
import BabelJs.Validator
import BabelJs.Theorems
import BabelJs.Converse
import BabelJs.Proofs.Soundness
import BabelJs.Proofs.ConverseProofs

namespace BabelJs
open Lean

private def rebuildName (cs : List Name) : Name :=
  cs.foldl (fun acc c =>
    match c with
    | .str .anonymous s => Name.mkStr acc s
    | .num .anonymous k => Name.mkNum acc k
    | _ => acc) Name.anonymous

private def unwrapPrivateInLibrary (library : Name) : Nat → Name → Name
  | 0, nm => nm
  | fuel + 1, nm =>
    match nm.components with
    | `_private :: rest =>
      match rest.findIdx? (· == .num .anonymous 0) with
      | some zeroIdx =>
        let modNm := rebuildName (rest.take zeroIdx)
        if library.isPrefixOf modNm then
          unwrapPrivateInLibrary library fuel (rebuildName (rest.drop (zeroIdx + 1)))
        else
          nm
      | none => nm
    | _ => nm

private def returnsPropSort : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e.consumeMData with
    | .sort .zero => true
    | .forallE _ _ b _ => returnsPropSort fuel b
    | .letE _ _ v b _ => returnsPropSort fuel (b.instantiate1 v)
    | _ => false

private def isCompilerAuxConstName (env : Environment) (nm : Name) : Bool :=
  let userNm := unwrapPrivateInLibrary `BabelJs 8 nm
  if (`BabelJs.Theorems).isPrefixOf userNm || (`BabelJs.Converse).isPrefixOf userNm then
    -- Inside `BabelJs.Theorems` / `BabelJs.Converse`, ONLY genuine compiler-generated helpers
    -- (`Meta.isMatcherCore` / `_eq_` / `_sunfold` / `_cstage`) attached directly to a top-level
    -- specification definition (`parent.getPrefix ∈ {Theorems, Converse}`) and NOT closed `Prop`s qualify!
    let parent := userNm.getPrefix
    let parentIsTopSpec :=
      (parent.getPrefix == `BabelJs.Theorems || parent.getPrefix == `BabelJs.Converse) &&
      (match env.find? parent with | some (.defnInfo _) => true | _ => false)
    let notClosedProp := match env.find? nm with
      | some ci => !(returnsPropSort 16 ci.type)
      | none => false
    let lastStr := userNm.getString!
    parentIsTopSpec && notClosedProp &&
    (Meta.isMatcherCore env nm ||
     lastStr.startsWith "_eq_" ||
     lastStr.startsWith "_sunfold" ||
     lastStr.startsWith "_cstage")
  else
    Meta.isMatcherCore env nm ||
    isCasesOnRecursor env nm ||
    nm.components.any fun c =>
      let cs := c.toString
      cs.startsWith "_eq_" ||
      cs.startsWith "_sunfold" ||
      cs.startsWith "_cstage" ||
      cs.startsWith "_unsafe_rec" ||
      cs.startsWith "match_" ||
      c == `brecOn || c == `below || c == `ibelow ||
      c == `noConfusion || c == `noConfusionType || c == `recOn || c == `rec

/-- Exclude auto-derived instances, projections/injectivity helpers, and `sample*` fixtures
    so dual `Validator`+`Model` coupling requires genuine semantic & validator definitions. -/
private def isCoreCouplingConst (env : Environment) (nm : Name) : Bool :=
  if isCompilerAuxConstName env nm || isPrivateName nm then false
  else
    match nm.getString! with
    | s =>
      !(s.startsWith "inst" || s.startsWith "repr" || s.startsWith "sample" ||
        s.startsWith "decEq" || s == "sizeOf" || s.endsWith "_inj" ||
        s == "inj" || s == "injEq" || s == "ctorIdx" || s == "toCtorIdx")

private def stripTrailingCStageOrClosed (xs : List Name) : List Name :=
  let isStageComp (n : Name) : Bool :=
    match n with
    | .str .anonymous s =>
      let isDigitTail (pfx : String) : Bool :=
        s.startsWith pfx && !(s.drop pfx.length).isEmpty && (s.drop pfx.length).all Char.isDigit
      s == "_cstage1" || s == "_cstage2" || isDigitTail "_closed_" || isDigitTail "_lambda_"
    | _ => false
  (xs.reverse.dropWhile isStageComp).reverse

private def isVerifiedAtSpecialization (env : Environment) (modConstSet : Std.HashSet Name) (cname : Name) : Bool :=
  let comps := stripTrailingCStageOrClosed cname.components
  match comps.findIdx? (· == `_at), comps.getLast? with
  | some atIdx, some (.str .anonymous lastStr) =>
    if atIdx == 0 || atIdx + 2 >= comps.length then false
    else if !lastStr.startsWith "_spec_" then false
    else
      let digits := lastStr.drop 6
      if digits.isEmpty || !(digits.all Char.isDigit) then false
      else
        let baseFn := rebuildName (comps.take atIdx)
        let callerComps := (comps.drop (atIdx + 1)).dropLast
        let callerFn := rebuildName callerComps
        let modOk := match env.getModuleIdxFor? baseFn with
          | some midx =>
            let mroot := (env.header.moduleNames[midx.toNat]!).components.headD Name.anonymous
            [`Init, `Std, `Lean, `BabelJs].contains mroot
          | none => (`BabelJs).isPrefixOf baseFn
        let baseOk := match env.find? baseFn with
          | some bci => !bci.isUnsafe && modOk
          | none => false
        baseOk && !callerComps.isEmpty && modConstSet.contains callerFn
  | _, _ => false

private def isPropValuedExpr (env : Environment) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e' := e.consumeMData
    match e' with
    | .forallE _ _ b _ => isPropValuedExpr env fuel b
    | .letE _ _ v b _ => isPropValuedExpr env fuel (b.instantiate1 v)
    | _ =>
      match e'.getAppFn with
      | .const nm _ =>
        nm == ``Eq || nm == ``Ne || nm == ``And || nm == ``Or || nm == ``Not ||
        nm == ``Iff || nm == ``Exists || nm == ``True || nm == ``False ||
        nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
        nm == ``Membership.mem ||
        (match env.find? nm with
         | some ci => returnsPropSort 16 ci.type
         | none => false)
      | _ => false

private def extractNatGroundLit? : Nat → Lean.Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    let e' := e.consumeMData
    match e' with
    | .lit (.natVal n) => some n
    | _ =>
      let fn := e'.getAppFn
      let args := e'.getAppArgs
      if fn.isConstOf ``Nat.zero && args.isEmpty then some 0
      else if fn.isConstOf ``Nat.succ && args.size == 1 then
        Option.map (· + 1) (extractNatGroundLit? fuel args[0]!)
      else if fn.isConstOf ``OfNat.ofNat && args.size == 3 && args[0]!.consumeMData == mkConst ``Nat then
        extractNatGroundLit? fuel args[1]!
      else none

private def extractIntGroundLit? : Nat → Lean.Expr → Option Int
  | 0, _ => none
  | fuel + 1, e =>
    let e' := e.consumeMData
    let fn := e'.getAppFn
    let args := e'.getAppArgs
    if fn.isConstOf ``Int.ofNat && args.size == 1 then
      Option.map Int.ofNat (extractNatGroundLit? fuel args[0]!)
    else if fn.isConstOf ``Int.negSucc && args.size == 1 then
      Option.map Int.negSucc (extractNatGroundLit? fuel args[0]!)
    else if fn.isConstOf ``OfNat.ofNat && args.size == 3 && args[0]!.consumeMData == mkConst ``Int then
      Option.map Int.ofNat (extractNatGroundLit? fuel args[1]!)
    else if fn.isConstOf ``Neg.neg && args.size == 3 && args[0]!.consumeMData == mkConst ``Int then
      Option.map (- ·) (extractIntGroundLit? fuel args[2]!)
    else none

private def extractUIntGroundLit? : Nat → Lean.Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    let e' := e.consumeMData
    let fn := e'.getAppFn
    let args := e'.getAppArgs
    if (fn.isConstOf ``UInt8.ofNat || fn.isConstOf ``UInt16.ofNat || fn.isConstOf ``UInt32.ofNat ||
        fn.isConstOf ``UInt64.ofNat || fn.isConstOf ``USize.ofNat) && args.size == 1 then
      extractNatGroundLit? fuel args[0]!
    else if fn.isConstOf ``OfNat.ofNat && args.size == 3 then
      let ty := args[0]!.consumeMData
      if ty == mkConst ``UInt8 || ty == mkConst ``UInt16 || ty == mkConst ``UInt32 ||
         ty == mkConst ``UInt64 || ty == mkConst ``USize then
        extractNatGroundLit? fuel args[1]!
      else none
    else none

private def areDistinctGroundCtorTerms (env : Environment) : Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, t1, t2 =>
    let a := t1.consumeMData
    let b := t2.consumeMData
    if a == b then false
    else
      match a, b with
      | .lit (.strVal s1), .lit (.strVal s2) => s1 != s2
      | _, _ =>
        match extractNatGroundLit? 16 a, extractNatGroundLit? 16 b with
        | some n1, some n2 => n1 != n2
        | _, _ =>
        match a.getAppFn, b.getAppFn with
        | .const c1 _, .const c2 _ =>
          match env.find? c1, env.find? c2 with
          | some (.ctorInfo cv1), some (.ctorInfo _) =>
            let isPropInduct := match env.find? cv1.induct with
              | some (.inductInfo iv) => returnsPropSort 16 iv.type
              | _ => true
            if isPropInduct then false
            else if c1 != c2 then true
            else
              let args1 := a.getAppArgs
              let args2 := b.getAppArgs
              args1.size == args2.size &&
              (List.range args1.size).any fun idx =>
                areDistinctGroundCtorTerms env fuel args1[idx]! args2[idx]!
          | _, _ => false
        | _, _ => false

private def flattenAndHyps : Nat → Lean.Expr → List Lean.Expr
  | 0, e => [e.consumeMData]
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
      flattenAndHyps fuel e'.getAppArgs[0]! ++ flattenAndHyps fuel e'.getAppArgs[1]!
    else [e']

private def flattenOrDisjuncts : Nat → Lean.Expr → List Lean.Expr
  | 0, e => [e.consumeMData]
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e'.getAppFn.isConstOf ``Or && e'.getAppArgs.size == 2 then
      flattenOrDisjuncts fuel e'.getAppArgs[0]! ++ flattenOrDisjuncts fuel e'.getAppArgs[1]!
    else [e']

private def pinnedTheoremPairs : Array (Name × Name) := #[
  (`BabelJs.Theorems.T01_InvisibleAndLineTermGateSound, `BabelJs.Proofs.t01_invisible_and_line_term_gate_sound),
  (`BabelJs.Theorems.T02_LosslessCstAndBomEolExact, `BabelJs.Proofs.t02_lossless_cst_and_bom_eol_exact),
  (`BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound, `BabelJs.Proofs.t03_const_let_polarity_and_cell_capture_sound),
  (`BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound, `BabelJs.Proofs.t04_ieee754_signed_zero_and_nan_sound),
  (`BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound, `BabelJs.Proofs.t05_bitwise_to_int32_shift_mask_sound),
  (`BabelJs.Theorems.T06_OrderedExprAndBoundsTrapSound, `BabelJs.Proofs.t06_ordered_expr_and_bounds_trap_sound),
  (`BabelJs.Theorems.T07_ZEscapedIdentBijectionAndNoDoubleUnderscore, `BabelJs.Proofs.t07_zescaped_ident_bijection_and_no_double_underscore),
  (`BabelJs.Theorems.T08_StringEscapingNulAndLineSepExact, `BabelJs.Proofs.t08_string_escaping_nul_and_line_sep_exact),
  (`BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor, `BabelJs.Proofs.t09_non_vacuous_progress_and_outline_floor),
  (`BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound, `BabelJs.Proofs.t10_verifier_door_four_way_refinement_sound),
  (`BabelJs.Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip, `BabelJs.Proofs.t11_byte_identical_js_cpp_js_and_js_cs_js_roundtrip),
  (`BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent, `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent),
  (`BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused, `BabelJs.Proofs.t13_live_target_tamper_and_shadow_desync_refused),
  (`BabelJs.Theorems.T14_CompactVarintCanonicalSound, `BabelJs.Proofs.t14_compact_varint_canonical_sound),
  (`BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound, `BabelJs.Proofs.t15_claims_origin_collision_and_root_refusal_sound),
  (`BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound, `BabelJs.Proofs.t16_verdict_axioms_needs_no_more_sound),
  (`BabelJs.Theorems.T17_TargetPasteBackAuthoringSound, `BabelJs.Proofs.t17_target_paste_back_authoring_sound),
  (`BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound, `BabelJs.Proofs.t18_untrusted_advice_fallback_pipeline_sound),
  (`BabelJs.Theorems.T19_ControlCorpusNonVacuousAcceptance, `BabelJs.Proofs.t19_control_corpus_non_vacuous_acceptance),
  (`BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip, `BabelJs.Proofs.t20_many_to_one_folded_programs_distinct_bytes_roundtrip),
  (`BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates, `BabelJs.Proofs.c01_converse_signed_zero_add_pos_zero_discriminates),
  (`BabelJs.Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates, `BabelJs.Proofs.c02_converse_unsigned_vs_signed_shift_discriminates),
  (`BabelJs.Converse.C03_ConverseParamSwapAndSubOrderDiscriminates, `BabelJs.Proofs.c03_converse_param_swap_and_sub_order_discriminates),
  (`BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates, `BabelJs.Proofs.c04_converse_shadow_comment_desync_discriminates),
  (`BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates, `BabelJs.Proofs.c05_converse_const_reassign_and_mutable_capture_discriminates),
  (`BabelJs.Converse.C06_HostileSuiteLoudZero, `BabelJs.Proofs.c06_hostile_suite_loud_zero),
  (`BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed, `BabelJs.Proofs.c07_all_sixteen_verifier_faults_witnessed),
  (`BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates, `BabelJs.Proofs.c08_converse_comment_spoof_and_cross_dyck_discriminates),
  (`BabelJs.Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip, `BabelJs.Proofs.t21_symmetric_target_origin_cpp_and_cs_byte_identical_roundtrip),
  (`BabelJs.Theorems.T22_TargetOriginLiveJsTamperRefused, `BabelJs.Proofs.t22_target_origin_live_js_tamper_refused),
  (`BabelJs.Theorems.T23_TargetOriginPutGetExactBytes, `BabelJs.Proofs.t23_target_origin_put_get_exact_bytes),
  (`BabelJs.Converse.C09_PureDescriptionsIffValidatorAdequacy, `BabelJs.Proofs.c09_pure_descriptions_iff_validator_adequacy),
  (`BabelJs.Converse.C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate, `BabelJs.Proofs.c10_converse_target_origin_drift_and_live_js_tamper_discriminate),
  (`BabelJs.Converse.C11_ConverseFpContractFmaFusionDiscriminates, `BabelJs.Proofs.c11_converse_fp_contract_fma_fusion_discriminates)
]

private def pinnedImplicationQ2Q3 : Array (Name × Nat × Name × Name) := #[
  (`BabelJs.Theorems.T01_InvisibleAndLineTermGateSound, 0, `BabelJs.Proofs.q2_t01_sat, `BabelJs.Proofs.q3_t01_disc),
  (`BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound, 0, `BabelJs.Proofs.q2_t03_sat, `BabelJs.Proofs.q3_t03_disc),
  (`BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound, 0, `BabelJs.Proofs.q2_t04_sat, `BabelJs.Proofs.q3_t04_disc),
  (`BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound, 1, `BabelJs.Proofs.q2_t05_sat, `BabelJs.Proofs.q3_t05_disc),
  (`BabelJs.Theorems.T06_OrderedExprAndBoundsTrapSound, 0, `BabelJs.Proofs.q2_t06_sat, `BabelJs.Proofs.q3_t06_disc),
  (`BabelJs.Theorems.T08_StringEscapingNulAndLineSepExact, 0, `BabelJs.Proofs.q2_t08_sat, `BabelJs.Proofs.q3_t08_disc),
  (`BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor, 0, `BabelJs.Proofs.q2_t09_sat, `BabelJs.Proofs.q3_t09_disc),
  (`BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound, 0, `BabelJs.Proofs.q2_t10_sat, `BabelJs.Proofs.q3_t10_disc),
  (`BabelJs.Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip, 0, `BabelJs.Proofs.q2_t11_sat, `BabelJs.Proofs.q3_t11_disc),
  (`BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent, 0, `BabelJs.Proofs.q2_t12_sat, `BabelJs.Proofs.q3_t12_disc),
  (`BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused, 0, `BabelJs.Proofs.q2_t13_c0_sat, `BabelJs.Proofs.q3_t13_c0_disc),
  (`BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused, 1, `BabelJs.Proofs.q2_t13_c1_sat, `BabelJs.Proofs.q3_t13_c1_disc),
  (`BabelJs.Theorems.T14_CompactVarintCanonicalSound, 2, `BabelJs.Proofs.q2_t14_c1_sat, `BabelJs.Proofs.q3_t14_c1_disc),
  (`BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound, 1, `BabelJs.Proofs.q2_t15_c1_sat, `BabelJs.Proofs.q3_t15_c1_disc),
  (`BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound, 2, `BabelJs.Proofs.q2_t15_c2_sat, `BabelJs.Proofs.q3_t15_c2_disc),
  (`BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound, 0, `BabelJs.Proofs.q2_t16_sat, `BabelJs.Proofs.q3_t16_disc),
  (`BabelJs.Theorems.T17_TargetPasteBackAuthoringSound, 0, `BabelJs.Proofs.q2_t17_sat, `BabelJs.Proofs.q3_t17_disc),
  (`BabelJs.Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip, 0, `BabelJs.Proofs.q2_t21_sat, `BabelJs.Proofs.q3_t21_disc),
  (`BabelJs.Theorems.T22_TargetOriginLiveJsTamperRefused, 0, `BabelJs.Proofs.q2_t22_sat, `BabelJs.Proofs.q3_t22_disc),
  (`BabelJs.Theorems.T23_TargetOriginPutGetExactBytes, 0, `BabelJs.Proofs.q2_t23_sat, `BabelJs.Proofs.q3_t23_disc)
]

private def pinnedPremiseNecessityQ1 : Array (Name × Nat × Array Name) := #[
  (`BabelJs.Theorems.T23_TargetOriginPutGetExactBytes, 0, #[`BabelJs.Proofs.q1_t23_drop0, `BabelJs.Proofs.q1_t23_drop1])
]

private def mergeEqPairIntoClasses (classes : List (List Lean.Expr)) (u v : Lean.Expr) : List (List Lean.Expr) :=
  let (matching, others) := classes.partition (fun cls => cls.contains u || cls.contains v)
  let mergedBase := matching.foldl (fun acc cls => cls.foldl (fun a x => if a.contains x then a else x :: a) acc) []
  let withU := if mergedBase.contains u then mergedBase else u :: mergedBase
  let withUV := if withU.contains v then withU else v :: withU
  withUV :: others

private def inSameEqClass (classes : List (List Lean.Expr)) (a b : Lean.Expr) : Bool :=
  a == b || classes.any (fun cls => cls.contains a && cls.contains b)

private def extractBoolNotArg? (e : Lean.Expr) : Option Lean.Expr :=
  let e' := e.consumeMData
  if e'.getAppFn.isConstOf ``Bool.not && e'.getAppArgs.size == 1 then
    some e'.getAppArgs[0]!.consumeMData
  else none

private def collectShallowApps : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e' matches .app .. then
      e' :: (e'.getAppArgs.toList.foldl (fun acc a => collectShallowApps fuel a ++ acc) [])
    else []

private def peelSameCtors (env : Environment) : Nat → Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr)
  | 0, l, r => [(l.consumeMData, r.consumeMData)]
  | fuel + 1, lRaw, rRaw =>
    let l := lRaw.consumeMData
    let r := rRaw.consumeMData
    let base := [(l, r)]
    match l.getAppFn, r.getAppFn with
    | .const c1 _, .const c2 _ =>
      if c1 == c2 then
        match env.find? c1 with
        | some (.ctorInfo cv) =>
          let la := l.getAppArgs
          let ra := r.getAppArgs
          if la.size == ra.size && cv.numParams <= la.size then
            (List.range (la.size - cv.numParams)).foldl
              (fun acc off =>
                let idx := cv.numParams + off
                peelSameCtors env fuel la[idx]! ra[idx]! ++ acc)
              base
          else base
        | _ => base
      else base
    | _, _ => base

private def stripIdentityWrappers : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``id && args.size >= 2 then
      stripIdentityWrappers fuel (mkAppN args[1]! (args.extract 2 args.size))
    else if (fn.isConstOf ``Nat.add || fn.isConstOf ``HAdd.hAdd) && args.size >= 2 then
      let a := args[args.size - 2]!.consumeMData
      let b := args[args.size - 1]!.consumeMData
      if extractNatGroundLit? 6 a == some 0 then stripIdentityWrappers fuel b
      else if extractNatGroundLit? 6 b == some 0 then stripIdentityWrappers fuel a
      else e
    else if (fn.isConstOf ``Nat.mul || fn.isConstOf ``HMul.hMul) && args.size >= 2 then
      let a := args[args.size - 2]!.consumeMData
      let b := args[args.size - 1]!.consumeMData
      if extractNatGroundLit? 6 a == some 1 then stripIdentityWrappers fuel b
      else if extractNatGroundLit? 6 b == some 1 then stripIdentityWrappers fuel a
      else e
    else if (fn.isConstOf ``Nat.sub || fn.isConstOf ``HSub.hSub) && args.size >= 2 then
      let a := args[args.size - 2]!.consumeMData
      let b := args[args.size - 1]!.consumeMData
      if extractNatGroundLit? 6 b == some 0 then stripIdentityWrappers fuel a else e
    else if (fn.isConstOf ``List.append || fn.isConstOf ``HAppend.hAppend) && args.size >= 2 then
      let a := args[args.size - 2]!.consumeMData
      let b := args[args.size - 1]!.consumeMData
      if a.getAppFn.isConstOf ``List.nil then stripIdentityWrappers fuel b
      else if b.getAppFn.isConstOf ``List.nil then stripIdentityWrappers fuel a
      else e
    else if fn.isConstOf ``Bool.not && args.size == 1 then
      let inner := args[0]!.consumeMData
      if inner.getAppFn.isConstOf ``Bool.not && inner.getAppArgs.size == 1 then
        stripIdentityWrappers fuel inner.getAppArgs[0]!
      else e
    else if fn.isConstOf ``Bool.and && args.size == 2 then
      if args[0]!.consumeMData == mkConst ``Bool.true then stripIdentityWrappers fuel args[1]!
      else if args[1]!.consumeMData == mkConst ``Bool.true then stripIdentityWrappers fuel args[0]!
      else e
    else if fn.isConstOf ``Bool.or && args.size == 2 then
      if args[0]!.consumeMData == mkConst ``Bool.false then stripIdentityWrappers fuel args[1]!
      else if args[1]!.consumeMData == mkConst ``Bool.false then stripIdentityWrappers fuel args[0]!
      else e
    else e

private def decomposeBoolPremiseAtoms : Nat → Lean.Expr → List Lean.Expr
  | 0, h => [h.consumeMData]
  | fuel + 1, hRaw =>
    let h := hRaw.consumeMData
    let fn := h.getAppFn
    let args := h.getAppArgs
    if fn.isConstOf ``And && args.size == 2 then
      decomposeBoolPremiseAtoms fuel args[0]! ++ decomposeBoolPremiseAtoms fuel args[1]!
    else if fn.isConstOf ``Eq && args.size == 3 && args[0]!.consumeMData == mkConst ``Bool then
      let l := args[1]!.consumeMData
      let r := args[2]!.consumeMData
      let bTrue := mkConst ``Bool.true
      let bFalse := mkConst ``Bool.false
      let mkBoolEq (x bval : Lean.Expr) : Lean.Expr :=
        mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) x bval
      let stepSide (term bval : Lean.Expr) : List Lean.Expr :=
        let tfn := term.getAppFn
        let targs := term.getAppArgs
        if tfn.isConstOf ``Bool.and && targs.size == 2 then
          if bval == bTrue then
            decomposeBoolPremiseAtoms fuel (mkBoolEq targs[0]! bTrue) ++
            decomposeBoolPremiseAtoms fuel (mkBoolEq targs[1]! bTrue)
          else
            [mkApp2 (mkConst ``Or) (mkBoolEq targs[0]! bFalse) (mkBoolEq targs[1]! bFalse)]
        else if tfn.isConstOf ``Bool.or && targs.size == 2 then
          if bval == bFalse then
            decomposeBoolPremiseAtoms fuel (mkBoolEq targs[0]! bFalse) ++
            decomposeBoolPremiseAtoms fuel (mkBoolEq targs[1]! bFalse)
          else
            [mkApp2 (mkConst ``Or) (mkBoolEq targs[0]! bTrue) (mkBoolEq targs[1]! bTrue)]
        else if tfn.isConstOf ``Bool.not && targs.size == 1 then
          let flipped := if bval == bTrue then bFalse else bTrue
          decomposeBoolPremiseAtoms fuel (mkBoolEq targs[0]! flipped)
        else if tfn.isConstOf ``Bool.xor && targs.size == 2 then
          let a := targs[0]!
          let b := targs[1]!
          if bval == bTrue then
            [mkApp2 (mkConst ``Or)
              (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bFalse))
              (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bTrue))]
          else
            [mkApp2 (mkConst ``Or)
              (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bTrue))
              (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bFalse))]
        else if tfn.isConstOf ``bne && targs.size == 4 then
          let ty := targs[0]!.consumeMData
          let a := targs[2]!.consumeMData
          let b := targs[3]!.consumeMData
          if ty == mkConst ``Bool then
            if bval == bTrue then
              [mkApp2 (mkConst ``Or)
                (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bFalse))
                (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bTrue))]
            else
              [mkApp2 (mkConst ``Or)
                (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bTrue))
                (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bFalse))]
          else if ty == mkConst ``Nat then
            if bval == bTrue then
              [mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Nat) a b]
            else
              [mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) a b]
          else if bval == bTrue && a == b && ty != mkConst `BabelJs.JsNum then
            [mkConst ``False]
          else [h]
        else if tfn.isConstOf ``BEq.beq && targs.size == 4 then
          let ty := targs[0]!.consumeMData
          let a := targs[2]!.consumeMData
          let b := targs[3]!.consumeMData
          if ty == mkConst ``Bool then
            if bval == bTrue then
              [mkApp2 (mkConst ``Or)
                (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bTrue))
                (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bFalse))]
            else
              [mkApp2 (mkConst ``Or)
                (mkApp2 (mkConst ``And) (mkBoolEq a bTrue) (mkBoolEq b bFalse))
                (mkApp2 (mkConst ``And) (mkBoolEq a bFalse) (mkBoolEq b bTrue))]
          else if ty == mkConst ``Nat then
            if bval == bTrue then
              [mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) a b]
            else
              [mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Nat) a b]
          else if bval == bFalse && a == b && ty != mkConst `BabelJs.JsNum then
            [mkConst ``False]
          else [h]
        else if tfn.isConstOf ``Nat.ble && targs.size == 2 then
          if bval == bTrue then [mkApp2 (mkConst ``Nat.le) targs[0]!.consumeMData targs[1]!.consumeMData]
          else [mkApp2 (mkConst ``Nat.lt) targs[1]!.consumeMData targs[0]!.consumeMData]
        else if tfn.isConstOf ``Nat.blt && targs.size == 2 then
          if bval == bTrue then [mkApp2 (mkConst ``Nat.lt) targs[0]!.consumeMData targs[1]!.consumeMData]
          else [mkApp2 (mkConst ``Nat.le) targs[1]!.consumeMData targs[0]!.consumeMData]
        else if tfn.isConstOf ``decide && targs.size == 2 then
          if bval == bTrue then [targs[0]!.consumeMData]
          else [mkApp (mkConst ``Not) targs[0]!.consumeMData]
        else [h]
      if r == bTrue || r == bFalse then
        stepSide l r
      else if l == bTrue || l == bFalse then
        stepSide r l
      else [h]
    else [h]

private def isProperSuccChainOf : Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, base, cand =>
    let c := cand.consumeMData
    if c.getAppFn.isConstOf ``Nat.succ && c.getAppArgs.size == 1 then
      let inner := c.getAppArgs[0]!.consumeMData
      inner == base || isProperSuccChainOf fuel base inner
    else false

private def mkAndConjList : List Lean.Expr → Lean.Expr
  | [] => mkConst ``True
  | [x] => x
  | x :: xs => mkApp2 (mkConst ``And) x (mkAndConjList xs)

private def negateDisjunctHypsAux : Nat → Lean.Expr → List Lean.Expr
  | 0, dRaw => [mkApp (mkConst ``Not) dRaw.consumeMData]
  | fuel + 1, dRaw =>
    let d := dRaw.consumeMData
    if d.getAppFn.isConstOf ``And && d.getAppArgs.size == 2 then
      let n0 := mkAndConjList (negateDisjunctHypsAux fuel d.getAppArgs[0]!)
      let n1 := mkAndConjList (negateDisjunctHypsAux fuel d.getAppArgs[1]!)
      [mkApp2 (mkConst ``Or) n0 n1]
    else if d.getAppFn.isConstOf ``Not && d.getAppArgs.size == 1 then
      [d.getAppArgs[0]!.consumeMData]
    else if let .forallE _ dom body _ := d then
      if !body.hasLooseBVar 0 && body.consumeMData == mkConst ``False then
        [dom.consumeMData]
      else [mkApp (mkConst ``Not) d]
    else if d.getAppFn.isConstOf ``Ne && d.getAppArgs.size == 3 then
      let lvls := d.getAppFn.constLevels!
      [mkApp3 (mkConst ``Eq lvls) d.getAppArgs[0]! d.getAppArgs[1]! d.getAppArgs[2]!]
    else if d.getAppFn.isConstOf ``Eq && d.getAppArgs.size == 3 then
      let ty := d.getAppArgs[0]!.consumeMData
      let lhs := d.getAppArgs[1]!.consumeMData
      let rhs := d.getAppArgs[2]!.consumeMData
      let baseNeg := mkApp (mkConst ``Not) d
      if ty == mkConst ``Bool && rhs == mkConst ``Bool.true then
        [baseNeg, mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.false)]
      else if ty == mkConst ``Bool && rhs == mkConst ``Bool.false then
        [baseNeg, mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)]
      else if ty == mkConst ``Bool && lhs == mkConst ``Bool.true then
        [baseNeg, mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) rhs (mkConst ``Bool.false)]
      else if ty == mkConst ``Bool && lhs == mkConst ``Bool.false then
        [baseNeg, mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) rhs (mkConst ``Bool.true)]
      else [baseNeg]
    else [mkApp (mkConst ``Not) d]

private def negateDisjunctHyps (dRaw : Lean.Expr) : List Lean.Expr :=
  negateDisjunctHypsAux 8 dRaw

private def hypsHaveContradictionAux (env : Environment) : Nat → List Lean.Expr → Bool
  | 0, _ => false
  | orFuel + 1, rawHyps => Id.run do
    let hyps := rawHyps.foldl (fun acc h => decomposeBoolPremiseAtoms 8 h ++ acc) []
    -- Case-split on any disjunctive hypothesis `d1 ∨ d2` or non-dependent `Prop` implication `dom → body` in `hyps`!
    for idx in List.range hyps.length do
      let h := hyps[idx]!.consumeMData
      if h.getAppFn.isConstOf ``Or && h.getAppArgs.size == 2 then
        let rest := hyps.eraseIdx idx
        let b0 := flattenAndHyps 8 h.getAppArgs[0]! ++ rest
        let b1 := flattenAndHyps 8 h.getAppArgs[1]! ++ rest
        return hypsHaveContradictionAux env orFuel b0 &&
               hypsHaveContradictionAux env orFuel b1
      if let .forallE _ dom body _ := h then
        if !body.hasLooseBVar 0 && body.consumeMData != mkConst ``False &&
           isPropValuedExpr env 12 dom && isPropValuedExpr env 12 body then
          let rest := hyps.eraseIdx idx
          let b0 := negateDisjunctHyps dom ++ rest
          let b1 := flattenAndHyps 8 body ++ rest
          return hypsHaveContradictionAux env orFuel b0 &&
                 hypsHaveContradictionAux env orFuel b1

    let mut eqPairs : List (Lean.Expr × Lean.Expr) := []
    let mut diseqPairs : List (Lean.Expr × Lean.Expr) := []
    let mut ltPairs : List (Lean.Expr × Lean.Expr) := []
    let mut lePairs : List (Lean.Expr × Lean.Expr) := []
    let mut negProps : List Lean.Expr := []
    let mut appPool : List Lean.Expr := []
    let recordNegatedAtom (inner : Lean.Expr) (diseq : List (Lean.Expr × Lean.Expr))
        (ltP leP : List (Lean.Expr × Lean.Expr)) :
        List (Lean.Expr × Lean.Expr) × List (Lean.Expr × Lean.Expr) × List (Lean.Expr × Lean.Expr) :=
      let ifn := inner.getAppFn
      let iargs := inner.getAppArgs
      if ifn.isConstOf ``Eq && iargs.size == 3 then
        ((iargs[1]!.consumeMData, iargs[2]!.consumeMData) :: diseq, ltP, leP)
      else if ifn.isConstOf ``Iff && iargs.size == 2 then
        ((iargs[0]!.consumeMData, iargs[1]!.consumeMData) :: diseq, ltP, leP)
      else if (ifn.isConstOf ``LE.le || ifn.isConstOf ``Nat.le) && iargs.size >= 2 then
        (diseq, (iargs[iargs.size - 1]!.consumeMData, iargs[iargs.size - 2]!.consumeMData) :: ltP, leP)
      else if ifn.isConstOf ``GE.ge && iargs.size >= 2 then
        (diseq, (iargs[iargs.size - 2]!.consumeMData, iargs[iargs.size - 1]!.consumeMData) :: ltP, leP)
      else if (ifn.isConstOf ``LT.lt || ifn.isConstOf ``Nat.lt) && iargs.size >= 2 then
        (diseq, ltP, (iargs[iargs.size - 1]!.consumeMData, iargs[iargs.size - 2]!.consumeMData) :: leP)
      else if ifn.isConstOf ``GT.gt && iargs.size >= 2 then
        (diseq, ltP, (iargs[iargs.size - 2]!.consumeMData, iargs[iargs.size - 1]!.consumeMData) :: leP)
      else (diseq, ltP, leP)

    for hRaw in hyps do
      let h := hRaw.consumeMData
      if h == mkConst ``False then return true
      for sub in collectShallowApps 4 h do
        unless appPool.contains sub do appPool := sub :: appPool
      let fn := h.getAppFn
      let args := h.getAppArgs
      if fn.isConstOf ``Eq && args.size == 3 then
        eqPairs := (args[1]!.consumeMData, args[2]!.consumeMData) :: eqPairs
      else if fn.isConstOf ``Iff && args.size == 2 then
        eqPairs := (args[0]!.consumeMData, args[1]!.consumeMData) :: eqPairs
      else if fn.isConstOf ``Ne && args.size == 3 then
        diseqPairs := (args[1]!.consumeMData, args[2]!.consumeMData) :: diseqPairs
      else if (fn.isConstOf ``LT.lt || fn.isConstOf ``Nat.lt) && args.size >= 2 then
        ltPairs := (args[args.size - 2]!.consumeMData, args[args.size - 1]!.consumeMData) :: ltPairs
      else if fn.isConstOf ``GT.gt && args.size >= 2 then
        ltPairs := (args[args.size - 1]!.consumeMData, args[args.size - 2]!.consumeMData) :: ltPairs
      else if (fn.isConstOf ``LE.le || fn.isConstOf ``Nat.le) && args.size >= 2 then
        lePairs := (args[args.size - 2]!.consumeMData, args[args.size - 1]!.consumeMData) :: lePairs
      else if fn.isConstOf ``GE.ge && args.size >= 2 then
        lePairs := (args[args.size - 1]!.consumeMData, args[args.size - 2]!.consumeMData) :: lePairs
      else if fn.isConstOf ``Not && args.size == 1 then
        let inner := args[0]!.consumeMData
        if inner == mkConst ``True then return true
        negProps := inner :: negProps
        let (d', lt', le') := recordNegatedAtom inner diseqPairs ltPairs lePairs
        diseqPairs := d'; ltPairs := lt'; lePairs := le'
      else if let .forallE _ dom body _ := h then
        if !body.hasLooseBVar 0 && body.consumeMData == mkConst ``False then
          let d := dom.consumeMData
          if d == mkConst ``True then return true
          negProps := d :: negProps
          let (d', lt', le') := recordNegatedAtom d diseqPairs ltPairs lePairs
          diseqPairs := d'; ltPairs := lt'; lePairs := le'

    -- Inject `diseqPairs`/`negProps` shallow apps & `Bool.toNat x ≤ 1` range bounds!
    for (du, dv) in diseqPairs do
      for sub in collectShallowApps 6 du ++ collectShallowApps 6 dv do
        unless appPool.contains sub do appPool := sub :: appPool
    for np in negProps do
      for sub in collectShallowApps 6 np do
        unless appPool.contains sub do appPool := sub :: appPool
    for sub in appPool do
      if sub.getAppFn.isConstOf ``Bool.toNat && sub.getAppArgs.size == 1 then
        lePairs := (sub, mkNatLit 1) :: lePairs

    let mut classes := eqPairs.foldl (fun acc (u, v) => mergeEqPairIntoClasses acc u v) []
    for _ in List.range 6 do
      let mut extra : List (Lean.Expr × Lean.Expr) := []
      for sub in appPool do
        if sub.getAppFn.isConstOf ``Bool.toNat && sub.getAppArgs.size == 1 then
          let bx := sub.getAppArgs[0]!.consumeMData
          if inSameEqClass classes bx (mkConst ``Bool.true) && !inSameEqClass classes sub (mkNatLit 1) then
            extra := (sub, mkNatLit 1) :: extra
          else if inSameEqClass classes bx (mkConst ``Bool.false) && !inSameEqClass classes sub (mkNatLit 0) then
            extra := (sub, mkNatLit 0) :: extra
          else if inSameEqClass classes sub (mkNatLit 1) && !inSameEqClass classes bx (mkConst ``Bool.true) then
            extra := (bx, mkConst ``Bool.true) :: extra
          else if inSameEqClass classes sub (mkNatLit 0) && !inSameEqClass classes bx (mkConst ``Bool.false) then
            extra := (bx, mkConst ``Bool.false) :: extra
      for cls in classes do
        for t in cls do
          if let some innerB := extractBoolNotArg? t then
            if inSameEqClass classes t (mkConst ``Bool.true) then
              extra := (innerB, mkConst ``Bool.false) :: extra
            else if inSameEqClass classes t (mkConst ``Bool.false) then
              extra := (innerB, mkConst ``Bool.true) :: extra
        for t1 in cls do
          for t2 in cls do
            if t1 != t2 then
              for (pu, pv) in peelSameCtors env 6 t1 t2 do
                if !inSameEqClass classes pu pv then
                  extra := (pu, pv) :: extra
      for a1 in appPool do
        for a2 in appPool do
          if a1 != a2 && a1.getAppFn == a2.getAppFn && a1.getAppArgs.size == a2.getAppArgs.size then
            let args1 := a1.getAppArgs
            let args2 := a2.getAppArgs
            if (List.range args1.size).all (fun k => inSameEqClass classes args1[k]! args2[k]!) then
              if !inSameEqClass classes a1 a2 then
                extra := (a1, a2) :: extra
      if extra.isEmpty then break
      classes := extra.foldl (fun acc (u, v) => mergeEqPairIntoClasses acc u v) classes

    -- Full transitive closure over `(ltPairs, lePairs)` up to arbitrary cycle length!
    let mut ltEdges := ltPairs
    let mut leEdges := lePairs
    let edgeSteps := ltPairs.length + lePairs.length + 2
    for _ in List.range edgeSteps do
      let mut added := false
      for (a, b) in ltEdges do
        for (c, d) in ltEdges ++ leEdges do
          if inSameEqClass classes b c &&
             !ltEdges.any (fun (x, y) => inSameEqClass classes x a && inSameEqClass classes y d) then
            ltEdges := (a, d) :: ltEdges
            added := true
      for (a, b) in leEdges do
        for (c, d) in ltEdges do
          if inSameEqClass classes b c &&
             !ltEdges.any (fun (x, y) => inSameEqClass classes x a && inSameEqClass classes y d) then
            ltEdges := (a, d) :: ltEdges
            added := true
        for (c, d) in leEdges do
          if inSameEqClass classes b c &&
             !leEdges.any (fun (x, y) => inSameEqClass classes x a && inSameEqClass classes y d) then
            leEdges := (a, d) :: leEdges
            added := true
      if !added then break

    -- Antisymmetry `u ≤ v ∧ v ≤ u => u = v` & `Nat` `< 1 => = 0` (`[R9-CRIT-L-01]`)
    for (a, b) in leEdges do
      for (c, d) in leEdges do
        if inSameEqClass classes a d && inSameEqClass classes b c && !inSameEqClass classes a b then
          classes := mergeEqPairIntoClasses classes a b
    for (u, v) in ltEdges do
      if extractNatGroundLit? 8 v == some 1 && !inSameEqClass classes u (mkNatLit 0) then
        classes := mergeEqPairIntoClasses classes u (mkNatLit 0)

    if hyps.any (fun h => negProps.any (fun np => inSameEqClass classes h.consumeMData np)) then
      return true
    if diseqPairs.any (fun (u, v) => inSameEqClass classes u v) then
      return true
    if classes.any (fun cls => cls.any (fun t1 => cls.any (fun t2 =>
        areDistinctGroundCtorTerms env 256 t1 t2 || isProperSuccChainOf 8 t1.consumeMData t2.consumeMData))) then
      return true
    for (u, v) in ltEdges do
      if inSameEqClass classes u v then return true
      if extractNatGroundLit? 8 v == some 0 then return true
      if let (some n1, some n2) := (extractNatGroundLit? 8 u, extractNatGroundLit? 8 v) then
        if !(n1 < n2) then return true
    for (u, v) in leEdges do
      if extractNatGroundLit? 8 v == some 0 && u.getAppFn.isConstOf ``Nat.succ then return true
      if let (some n1, some n2) := (extractNatGroundLit? 8 u, extractNatGroundLit? 8 v) then
        if !(n1 <= n2) then return true
    let diseqTerms := diseqPairs.foldl (fun acc (u, v) => u :: v :: acc) []
    if diseqTerms.any (fun t =>
        let neTrue := diseqPairs.any (fun (u, v) =>
          (inSameEqClass classes u t && inSameEqClass classes v (mkConst ``Bool.true)) ||
          (inSameEqClass classes v t && inSameEqClass classes u (mkConst ``Bool.true)))
        let neFalse := diseqPairs.any (fun (u, v) =>
          (inSameEqClass classes u t && inSameEqClass classes v (mkConst ``Bool.false)) ||
          (inSameEqClass classes v t && inSameEqClass classes u (mkConst ``Bool.false)))
        neTrue && neFalse) then
      return true
    return false

private def hypsHaveContradiction (env : Environment) (hyps : List Lean.Expr) : Bool :=
  hypsHaveContradictionAux env 10 hyps

/-- Pre-normalization raw AST check: forbids dead `let`s, K-combinator unused `.lam` binders,
    and unreduced head-beta `(.app (.lam ...) ...)` redexes anywhere in a specification `Prop`. -/
private def hasAnyDeadBinderOrBetaRedex : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ dom val body _ =>
      !body.hasLooseBVar 0 ||
      hasAnyDeadBinderOrBetaRedex fuel dom ||
      hasAnyDeadBinderOrBetaRedex fuel val ||
      hasAnyDeadBinderOrBetaRedex fuel body
    | .lam _ dom body _ =>
      hasAnyDeadBinderOrBetaRedex fuel dom ||
      hasAnyDeadBinderOrBetaRedex fuel body
    | .forallE _ dom body _ =>
      hasAnyDeadBinderOrBetaRedex fuel dom ||
      hasAnyDeadBinderOrBetaRedex fuel body
    | .app f a =>
      (f.consumeMData matches .lam ..) ||
      hasAnyDeadBinderOrBetaRedex fuel f ||
      hasAnyDeadBinderOrBetaRedex fuel a
    | .proj _ _ s => hasAnyDeadBinderOrBetaRedex fuel s
    | .const nm _ =>
      nm == ``HAppend.mk || nm == ``Append.mk || nm == ``BEq.mk ||
      nm == ``Add.mk || nm == ``HAdd.mk || nm == ``Sub.mk || nm == ``HSub.mk ||
      nm == ``Mul.mk || nm == ``HMul.mk || nm == ``LT.mk || nm == ``LE.mk ||
      nm == ``Membership.mk || nm == ``HasSubset.mk || nm == ``HasSSubset.mk ||
      nm == ``Ord.mk || nm == ``Setoid.mk
    | _ => false

/-- Full beta + zeta + constructor-projection + `Prop`-delta normalizer run BEFORE dead-binder,
    vacuity, and `Validator`+`Model` constant-coupling checks (defeating projection/K-combinator smuggling). -/
private def normSpecExpr (env : Environment) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ val body _ =>
      normSpecExpr env fuel (body.instantiate1 (normSpecExpr env fuel val))
    | .forallE n d b bi =>
      let d' := normSpecExpr env fuel d
      let b' := normSpecExpr env fuel b
      if !b'.hasLooseBVar 0 && b'.consumeMData == mkConst ``False &&
         d'.getAppFn.isConstOf ``Exists && d'.getAppArgs.size == 2 then
        match d'.getAppArgs[1]!.consumeMData with
        | .lam xn xdom xbody xbi =>
          normSpecExpr env fuel (.forallE xn xdom (mkApp (mkConst ``Not) xbody) xbi)
        | _ => .forallE n d' b' bi
      else
        .forallE n d' b' bi
    | .lam n d b bi =>
      let d' := normSpecExpr env fuel d
      let b' := normSpecExpr env fuel b
      match b'.consumeMData with
      | .app f (.bvar 0) =>
        if !f.hasLooseBVar 0 then f.lowerLooseBVars 1 1 else .lam n d' b' bi
      | _ => .lam n d' b' bi
    | .proj typeName idx s =>
      let s' := normSpecExpr env fuel s
      match env.find? typeName, s'.getAppFn with
      | some (.inductInfo _), .const ctorNm _ =>
        match env.find? ctorNm with
        | some (.ctorInfo cv) =>
          let sArgs := s'.getAppArgs
          if cv.induct == typeName && cv.numParams + idx < sArgs.size then
            normSpecExpr env fuel sArgs[cv.numParams + idx]!
          else .proj typeName idx s'
        | _ => .proj typeName idx s'
      | _, _ => .proj typeName idx s'
    | e'@(.app ..) =>
      let fn' := normSpecExpr env fuel e'.getAppFn
      let args' := e'.getAppArgs.map (normSpecExpr env fuel)
      if fn' matches .lam .. then
        normSpecExpr env fuel (fn'.beta args')
      else if let .const nm lvls := fn' then
        if nm == ``Not && args'.size == 1 then
          let inner := args'[0]!.consumeMData
          if inner.getAppFn.isConstOf ``Exists && inner.getAppArgs.size == 2 then
            match inner.getAppArgs[1]!.consumeMData with
            | .lam xn xdom xbody xbi =>
              normSpecExpr env fuel (.forallE xn xdom (mkApp (mkConst ``Not) xbody) xbi)
            | _ => mkAppN fn' args'
          else if inner.getAppFn.isConstOf ``Eq && inner.getAppArgs.size == 3 &&
                  inner.getAppArgs[0]!.consumeMData == mkConst ``Bool then
            let il := inner.getAppArgs[1]!.consumeMData
            let ir := inner.getAppArgs[2]!.consumeMData
            if ir == mkConst ``Bool.true then
              normSpecExpr env fuel (mkApp3 inner.getAppFn inner.getAppArgs[0]! il (mkConst ``Bool.false))
            else if ir == mkConst ``Bool.false then
              normSpecExpr env fuel (mkApp3 inner.getAppFn inner.getAppArgs[0]! il (mkConst ``Bool.true))
            else mkAppN fn' args'
          else mkAppN fn' args'
        else if nm == ``Bool.not && args'.size == 1 then
          let inner := args'[0]!.consumeMData
          if inner == mkConst ``Bool.true then mkConst ``Bool.false
          else if inner == mkConst ``Bool.false then mkConst ``Bool.true
          else if inner.getAppFn.isConstOf ``Bool.not && inner.getAppArgs.size == 1 then
            normSpecExpr env fuel inner.getAppArgs[0]!
          else mkAppN fn' args'
        else if nm == ``Bool.and && args'.size == 2 then
          let a := args'[0]!.consumeMData
          let b := args'[1]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if a == bFalse || b == bFalse then bFalse
          else if a == bTrue then b
          else if b == bTrue then a
          else if a == b then a
          else mkAppN fn' args'
        else if nm == ``Bool.or && args'.size == 2 then
          let a := args'[0]!.consumeMData
          let b := args'[1]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if a == bTrue || b == bTrue then bTrue
          else if a == bFalse then b
          else if b == bFalse then a
          else if a == b then a
          else mkAppN fn' args'
        else if nm == ``BEq.beq && args'.size == 4 && args'[0]!.consumeMData == mkConst ``Bool &&
                args'[1]!.consumeMData.getAppFn.isConstOf ``instBEqOfDecidableEq &&
                args'[1]!.consumeMData.getAppArgs.size == 2 &&
                args'[1]!.consumeMData.getAppArgs[1]!.consumeMData.isConstOf ``instDecidableEqBool then
          let a := args'[2]!.consumeMData
          let b := args'[3]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if b == bTrue then a
          else if a == bTrue then b
          else if b == bFalse then normSpecExpr env fuel (mkApp (mkConst ``Bool.not) a)
          else if a == bFalse then normSpecExpr env fuel (mkApp (mkConst ``Bool.not) b)
          else if a == b then bTrue
          else mkAppN fn' args'
        else if nm == ``bne && args'.size == 4 && args'[0]!.consumeMData == mkConst ``Bool &&
                args'[1]!.consumeMData.getAppFn.isConstOf ``instBEqOfDecidableEq &&
                args'[1]!.consumeMData.getAppArgs.size == 2 &&
                args'[1]!.consumeMData.getAppArgs[1]!.consumeMData.isConstOf ``instDecidableEqBool then
          let a := args'[2]!.consumeMData
          let b := args'[3]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if b == bFalse then a
          else if a == bFalse then b
          else if b == bTrue then normSpecExpr env fuel (mkApp (mkConst ``Bool.not) a)
          else if a == bTrue then normSpecExpr env fuel (mkApp (mkConst ``Bool.not) b)
          else if a == b then bFalse
          else mkAppN fn' args'
        else if nm == ``Eq && args'.size == 3 && args'[0]!.consumeMData == mkConst ``Bool then
          let lhs := args'[1]!.consumeMData
          let rhs := args'[2]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if (lhs == bTrue || lhs == bFalse) && rhs != bTrue && rhs != bFalse then
            normSpecExpr env fuel (mkApp3 fn' args'[0]! rhs lhs)
          else if lhs.getAppFn.isConstOf ``Bool.not && lhs.getAppArgs.size == 1 && rhs == bTrue then
            normSpecExpr env fuel (mkApp3 fn' args'[0]! lhs.getAppArgs[0]! bFalse)
          else if lhs.getAppFn.isConstOf ``Bool.not && lhs.getAppArgs.size == 1 && rhs == bFalse then
            normSpecExpr env fuel (mkApp3 fn' args'[0]! lhs.getAppArgs[0]! bTrue)
          else mkAppN fn' args'
        else if nm == ``Ne && args'.size == 3 && args'[0]!.consumeMData == mkConst ``Bool then
          let lhs := args'[1]!.consumeMData
          let rhs := args'[2]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          let eqBool := mkConst ``Eq [Level.succ .zero]
          if rhs == bTrue then normSpecExpr env fuel (mkApp3 eqBool args'[0]! lhs bFalse)
          else if rhs == bFalse then normSpecExpr env fuel (mkApp3 eqBool args'[0]! lhs bTrue)
          else if lhs == bTrue then normSpecExpr env fuel (mkApp3 eqBool args'[0]! rhs bFalse)
          else if lhs == bFalse then normSpecExpr env fuel (mkApp3 eqBool args'[0]! rhs bTrue)
          else mkAppN fn' args'
        else if (nm == ``Prod.fst || nm == ``PProd.fst || nm == ``MProd.fst) && args'.size >= 3 then
          let pTy := if nm == ``Prod.fst then ``Prod else if nm == ``PProd.fst then ``PProd else ``MProd
          normSpecExpr env fuel (mkAppN (.proj pTy 0 args'[2]!) (args'.extract 3 args'.size))
        else if (nm == ``Prod.snd || nm == ``PProd.snd || nm == ``MProd.snd) && args'.size >= 3 then
          let pTy := if nm == ``Prod.snd then ``Prod else if nm == ``PProd.snd then ``PProd else ``MProd
          normSpecExpr env fuel (mkAppN (.proj pTy 1 args'[2]!) (args'.extract 3 args'.size))
        else if (nm == ``id || nm == ``inferInstance) && args'.size >= 2 then
          normSpecExpr env fuel (mkAppN args'[1]! (args'.extract 2 args'.size))
        else if nm == ``cond && args'.size >= 4 then
          let cArg := args'[1]!.consumeMData
          if cArg == mkConst ``Bool.true then
            normSpecExpr env fuel (mkAppN args'[2]! (args'.extract 4 args'.size))
          else if cArg == mkConst ``Bool.false then
            normSpecExpr env fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.getD && args'.size >= 3 then
          let optArg := args'[1]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr env fuel (mkAppN optArg.getAppArgs[1]! (args'.extract 3 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.isSome && args'.size == 2 then
          let optArg := args'[1]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            mkConst ``Bool.true
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            mkConst ``Bool.false
          else mkAppN fn' args'
        else if nm == ``Option.isNone && args'.size == 2 then
          let optArg := args'[1]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            mkConst ``Bool.false
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            mkConst ``Bool.true
          else mkAppN fn' args'
        else if nm == ``Option.map && args'.size >= 4 then
          let optArg := args'[3]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr env fuel
              (mkAppN (mkApp2 (mkConst ``Option.some [lvls[1]!]) args'[1]! (mkApp args'[2]! optArg.getAppArgs[1]!))
                (args'.extract 4 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr env fuel
              (mkAppN (mkApp (mkConst ``Option.none [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.elim && args'.size >= 5 then
          let optArg := args'[2]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr env fuel (mkAppN (mkApp args'[4]! optArg.getAppArgs[1]!) (args'.extract 5 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[3]! (args'.extract 5 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.bind && args'.size >= 4 then
          let optArg := args'[2]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr env fuel (mkAppN args'[3]! (#[optArg.getAppArgs[1]!] ++ args'.extract 4 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr env fuel
              (mkAppN (mkApp (mkConst ``Option.none [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.headD && args'.size >= 3 then
          let lst := args'[1]!.consumeMData
          if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            normSpecExpr env fuel (mkAppN lst.getAppArgs[1]! (args'.extract 3 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.take && args'.size >= 3 then
          let lst := args'[2]!.consumeMData
          if extractNatGroundLit? 8 args'[1]! == some 0 then
            normSpecExpr env fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[0]!]) args'[0]!) (args'.extract 3 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN lst (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.drop && args'.size >= 3 then
          let lst := args'[2]!.consumeMData
          if extractNatGroundLit? 8 args'[1]! == some 0 ||
             (lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1) then
            normSpecExpr env fuel (mkAppN lst (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.append && args'.size >= 3 then
          let l1 := args'[1]!.consumeMData
          let l2 := args'[2]!.consumeMData
          if l1.getAppFn.isConstOf ``List.nil && l1.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
          else if l2.getAppFn.isConstOf ``List.nil && l2.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[1]! (args'.extract 3 args'.size))
          else if l1.getAppFn.isConstOf ``List.cons && l1.getAppArgs.size == 3 then
            let hd := l1.getAppArgs[1]!
            let tl := l1.getAppArgs[2]!
            normSpecExpr env fuel
              (mkAppN
                (mkApp3 l1.getAppFn args'[0]! hd (mkApp3 fn' args'[0]! tl args'[2]!))
                (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``HAppend.hAppend && args'.size >= 6 &&
                args'[0]!.consumeMData.getAppFn.isConstOf ``List &&
                args'[0]!.consumeMData == args'[1]!.consumeMData &&
                args'[1]!.consumeMData == args'[2]!.consumeMData &&
                args'[3]!.consumeMData.getAppFn.isConstOf ``instHAppendOfAppend then
          let l1 := args'[4]!.consumeMData
          let l2 := args'[5]!.consumeMData
          if l1.getAppFn.isConstOf ``List.nil && l1.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[5]! (args'.extract 6 args'.size))
          else if l2.getAppFn.isConstOf ``List.nil && l2.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[4]! (args'.extract 6 args'.size))
          else if l1.getAppFn.isConstOf ``List.cons && l1.getAppArgs.size == 3 then
            let elemTy := l1.getAppArgs[0]!
            let hd := l1.getAppArgs[1]!
            let tl := l1.getAppArgs[2]!
            let tailApp := mkAppN fn' #[args'[0]!, args'[1]!, args'[2]!, args'[3]!, tl, args'[5]!]
            normSpecExpr env fuel
              (mkAppN (mkApp3 l1.getAppFn elemTy hd tailApp) (args'.extract 6 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.getD && args'.size >= 4 then
          let lst := args'[1]!.consumeMData
          if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr env fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            match extractNatGroundLit? 8 args'[2]! with
            | some 0 => normSpecExpr env fuel (mkAppN lst.getAppArgs[1]! (args'.extract 4 args'.size))
            | some (k + 1) =>
              normSpecExpr env fuel
                (mkAppN (mkApp4 fn' args'[0]! lst.getAppArgs[2]! (mkNatLit k) args'[3]!)
                  (args'.extract 4 args'.size))
            | none => mkAppN fn' args'
          else mkAppN fn' args'
        else if nm == ``List.map && args'.size >= 4 then
          let lst := args'[3]!.consumeMData
          if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            normSpecExpr env fuel
              (mkAppN
                (mkApp3 (mkConst ``List.cons [lvls[1]!]) args'[1]!
                  (mkApp args'[2]! lst.getAppArgs[1]!)
                  (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!))
                (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr env fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.filterMap && args'.size >= 4 then
          let lst := args'[3]!.consumeMData
          if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr env fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            let fh := normSpecExpr env fuel (mkApp args'[2]! lst.getAppArgs[1]!)
            if fh.getAppFn.isConstOf ``Option.some && fh.getAppArgs.size == 2 then
              normSpecExpr env fuel
                (mkAppN
                  (mkApp3 (mkConst ``List.cons [lvls[1]!]) args'[1]! fh.getAppArgs[1]!
                    (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!))
                  (args'.extract 4 args'.size))
            else if fh.getAppFn.isConstOf ``Option.none && fh.getAppArgs.size == 1 then
              normSpecExpr env fuel
                (mkAppN (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!)
                  (args'.extract 4 args'.size))
            else mkAppN fn' args'
          else mkAppN fn' args'
        else
          match env.find? nm with
          | some (.defnInfo dv) =>
            let instVal := dv.value.instantiateLevelParams dv.levelParams lvls
            let isProtectedRel :=
              nm == ``Ne || nm == ``Not || nm == ``Membership.mem ||
              nm == ``LE.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``GT.gt
            let isCombinator :=
              nm == ``Function.comp || nm == ``Function.const || nm == ``flip
            if isCombinator && !args'.isEmpty then
              normSpecExpr env fuel (instVal.beta args')
            else if !isProtectedRel && returnsPropSort 16 dv.type &&
                (dv.hints.isAbbrev || (`BabelJs).isPrefixOf nm) then
              normSpecExpr env fuel (instVal.beta args')
            else if !args'.isEmpty then
              let cand := (instVal.beta args').consumeMData
              match cand.getAppFn with
              | .proj pTy pIdx pStruct =>
                let pStruct' := normSpecExpr env (fuel / 2) pStruct
                match env.find? pTy, pStruct'.getAppFn with
                | some (.inductInfo _), .const ctorNm _ =>
                  match env.find? ctorNm with
                  | some (.ctorInfo cv) =>
                    let sArgs := pStruct'.getAppArgs
                    if cv.induct == pTy && cv.numParams + pIdx < sArgs.size then
                      normSpecExpr env fuel (mkAppN sArgs[cv.numParams + pIdx]! cand.getAppArgs)
                    else mkAppN fn' args'
                  | _ => mkAppN fn' args'
                | _, _ => mkAppN fn' args'
              | _ => mkAppN fn' args'
            else mkAppN fn' args'
          | _ => mkAppN fn' args'
      else mkAppN fn' args'
    | other => other

private def hasDeadLetOrUnusedObjBinder (env : Environment) (underObjForall : Bool) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ val body _ =>
      if !body.hasLooseBVar 0 then true
      else hasDeadLetOrUnusedObjBinder env underObjForall fuel val ||
           hasDeadLetOrUnusedObjBinder env underObjForall fuel body
    | .forallE _ dom body _ =>
      let dom' := dom.consumeMData
      let body' := body.consumeMData
      let isPropDom := isPropValuedExpr env 16 dom'
      if !isPropDom && !body.hasLooseBVar 0 then true
      else if isPropDom && !body.hasLooseBVar 0 && body' == mkConst ``False then
        -- Syntactic negation `dom → False` (`¬dom`): bound variable dependence lives in `dom`!
        underObjForall && !dom'.hasLooseBVars
      else
        let nowUnderObj := underObjForall || !isPropDom
        (if isPropDom then hasDeadLetOrUnusedObjBinder env underObjForall fuel dom' else false) ||
        hasDeadLetOrUnusedObjBinder env nowUnderObj fuel body
    | e' =>
      if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
        hasDeadLetOrUnusedObjBinder env underObjForall fuel e'.getAppArgs[0]! ||
        hasDeadLetOrUnusedObjBinder env underObjForall fuel e'.getAppArgs[1]!
      else
        underObjForall && !e'.hasLooseBVars

private def isOrderTautology (nm : Name) (args : Array Lean.Expr) : Bool :=
  if args.size < 2 then false
  else
    let lhs := args[args.size - 2]!.consumeMData
    let rhs := args[args.size - 1]!.consumeMData
    let isSucc (cand base : Lean.Expr) : Bool :=
      (cand.getAppFn.isConstOf ``Nat.succ && cand.getAppArgs.size == 1 && cand.getAppArgs[0]!.consumeMData == base) ||
      (cand.getAppFn.isConstOf ``HAdd.hAdd && cand.getAppArgs.size == 6 &&
       cand.getAppArgs[4]!.consumeMData == base && extractNatGroundLit? 8 cand.getAppArgs[5]! == some 1)
    let isAddContains (cand base : Lean.Expr) : Bool :=
      let cfn := cand.getAppFn
      let ca := cand.getAppArgs
      (cfn.isConstOf ``Nat.add || cfn.isConstOf ``HAdd.hAdd) && ca.size >= 2 &&
      (ca[ca.size - 2]!.consumeMData == base || ca[ca.size - 1]!.consumeMData == base)
    let checkLe (a b : Lean.Expr) : Bool :=
      a == b || extractNatGroundLit? 8 a == some 0 || extractUIntGroundLit? 8 a == some 0 ||
      (extractIntGroundLit? 8 a == some 0 && b.getAppFn.isConstOf ``Int.ofNat) ||
      (match extractIntGroundLit? 8 a, extractIntGroundLit? 8 b with | some i1, some i2 => i1 <= i2 | _, _ => false) ||
      (match extractUIntGroundLit? 8 a, extractUIntGroundLit? 8 b with | some u1, some u2 => u1 <= u2 | _, _ => false) ||
      isSucc b a || isAddContains b a ||
      (a.getAppFn.isConstOf ``Bool.toNat &&
        match extractNatGroundLit? 8 b with | some k => k >= 1 | none => false)
    let checkLt (a b : Lean.Expr) : Bool :=
      a == b || isSucc b a ||
      (extractNatGroundLit? 8 a == some 0 && b.getAppFn.isConstOf ``Nat.succ) ||
      (match extractIntGroundLit? 8 a, extractIntGroundLit? 8 b with | some i1, some i2 => i1 < i2 | _, _ => false) ||
      (match extractUIntGroundLit? 8 a, extractUIntGroundLit? 8 b with | some u1, some u2 => u1 < u2 | _, _ => false) ||
      (a.getAppFn.isConstOf ``Bool.toNat &&
        match extractNatGroundLit? 8 b with | some k => k >= 2 | none => false)
    if nm == ``LE.le || nm == ``Nat.le then checkLe lhs rhs
    else if nm == ``GE.ge then checkLe rhs lhs
    else if nm == ``LT.lt || nm == ``Nat.lt then checkLt lhs rhs
    else if nm == ``GT.gt then checkLt rhs lhs
    else false

private def isForbiddenRecOrMatchHead (env : Environment) (nm : Name) : Bool :=
  (match env.find? nm with | some (.recInfo _) => true | _ => false) ||
  (match nm with
   | .str _ last =>
     last == "casesOn" || last == "recOn" || last == "brecOn" || last == "rec" ||
     last == "ndrec" || last == "ndrecOn" || last == "noConfusion" || last.startsWith "match_"
   | _ => false)

private def hasTautologyOrVacuousDom (env : Environment) (hyps : List Lean.Expr) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    let e' := e.consumeMData
    if hyps.contains e' || hypsHaveContradiction env hyps then true
    else if let .const nm _ := e'.getAppFn then
      let args := e'.getAppArgs
      if nm == ``True then true
      else if isForbiddenRecOrMatchHead env nm then true
      else if isOrderTautology nm args then true
      else if (nm == ``LE.le || nm == ``Nat.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``Nat.lt || nm == ``GT.gt) &&
              !hyps.isEmpty && hypsHaveContradiction env (negateDisjunctHyps e' ++ hyps) then true
      else if nm == ``Not && args.size == 1 then
        let sub := args[0]!.consumeMData
        sub == mkConst ``False ||
        (sub.getAppFn.isConstOf ``Eq && sub.getAppArgs.size == 3 &&
         areDistinctGroundCtorTerms env 256 sub.getAppArgs[1]! sub.getAppArgs[2]!) ||
        hypsHaveContradiction env (flattenAndHyps 16 sub ++ hyps)
      else if nm == ``Ne && args.size == 3 then
        let nl := args[1]!.consumeMData
        let nr := args[2]!.consumeMData
        areDistinctGroundCtorTerms env 256 nl nr ||
        extractBoolNotArg? nl == some nr ||
        extractBoolNotArg? nr == some nl ||
        (!hyps.isEmpty && hypsHaveContradiction env (negateDisjunctHyps e' ++ hyps))
      else if nm == ``Eq && args.size == 3 then
        let lhs := args[1]!.consumeMData
        let rhs := args[2]!.consumeMData
        lhs == rhs ||
        ((rhs == mkConst ``Bool.true || lhs == mkConst ``Bool.true) &&
         (let bside := if rhs == mkConst ``Bool.true then lhs else rhs
          bside.getAppFn.isConstOf ``BEq.beq &&
          bside.getAppArgs.size == 4 && bside.getAppArgs[2]! == bside.getAppArgs[3]!)) ||
        (!hyps.isEmpty && hypsHaveContradiction env (negateDisjunctHyps e' ++ hyps))
      else if nm == ``Iff && args.size == 2 then
        args[0]!.consumeMData == args[1]!.consumeMData ||
        (!hyps.isEmpty && hypsHaveContradiction env (negateDisjunctHyps e' ++ hyps)) ||
        hasTautologyOrVacuousDom env hyps fuel args[0]! ||
        hasTautologyOrVacuousDom env hyps fuel args[1]!
      else if (nm == ``ite || nm == ``dite) && args.size == 5 then
        let cond := args[1]!.consumeMData
        let tBr := args[3]!.consumeMData
        let eBr := args[4]!.consumeMData
        cond == mkConst ``Bool.true || cond == mkConst ``Bool.false || tBr == eBr ||
        hasTautologyOrVacuousDom env hyps fuel tBr || hasTautologyOrVacuousDom env hyps fuel eBr
      else if nm == ``And && args.size == 2 then
        hasTautologyOrVacuousDom env hyps fuel args[0]! || hasTautologyOrVacuousDom env hyps fuel args[1]!
      else if nm == ``Or && args.size == 2 then
        let disjs := flattenOrDisjuncts 16 e'
        let negAll := disjs.foldl (fun acc d => negateDisjunctHyps d ++ acc) hyps
        hypsHaveContradiction env negAll ||
        hasTautologyOrVacuousDom env hyps fuel args[0]! ||
        hasTautologyOrVacuousDom env hyps fuel args[1]!
      else if nm == ``Exists && args.size == 2 then
        match args[1]!.consumeMData with
        | .lam _ dom lbody _ =>
          let domFn := dom.consumeMData.getAppFn
          let domVac := domFn == mkConst ``False || domFn == mkConst ``Empty || domFn == mkConst ``PEmpty
          let conjs := flattenAndHyps 16 lbody
          let onePointEq := conjs.any fun c =>
            let c' := c.consumeMData
            c'.getAppFn.isConstOf ``Eq && c'.getAppArgs.size == 3 &&
            (peelSameCtors env 8 c'.getAppArgs[1]! c'.getAppArgs[2]!).any fun (uRaw, vRaw) =>
              let u := stripIdentityWrappers 6 uRaw
              let v := stripIdentityWrappers 6 vRaw
              (u == .bvar 0 && !v.hasLooseBVar 0) || (v == .bvar 0 && !u.hasLooseBVar 0)
          let allWeakAtoms :=
            !conjs.isEmpty && conjs.all fun c =>
              let fn0 := c.consumeMData.getAppFn
              fn0.isConstOf ``Ne || fn0.isConstOf ``Not ||
              fn0.isConstOf ``LT.lt || fn0.isConstOf ``LE.le ||
              fn0.isConstOf ``GT.gt || fn0.isConstOf ``GE.ge ||
              fn0.isConstOf ``Nat.lt || fn0.isConstOf ``Nat.le
          !lbody.hasLooseBVar 0 || domVac || onePointEq || allWeakAtoms ||
          hasTautologyOrVacuousDom env (hyps.map (·.liftLooseBVars 0 1)) fuel lbody
        | _ => true
      else if (`BabelJs).isPrefixOf nm then
        match env.find? nm with
        | some (.defnInfo dv) =>
          if returnsPropSort 16 dv.type || dv.hints.isAbbrev then
            hasTautologyOrVacuousDom env hyps fuel (dv.value.beta args)
          else false
        | _ => false
      else
        let isAllowedAtomicRel :=
          nm == ``Membership.mem || nm == ``List.Mem ||
          nm == ``LE.le || nm == ``Nat.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``Nat.lt || nm == ``GT.gt
        let isTypeclassRel :=
          nm == ``Membership.mem || nm == ``LE.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``GT.gt
        let unfoldedAbbrev :=
          if isTypeclassRel then none
          else match env.find? nm with
            | some (.defnInfo dv) =>
              if dv.hints.isAbbrev then some (dv.value.beta args) else none
            | _ => none
        match unfoldedAbbrev with
        | some exp => hasTautologyOrVacuousDom env hyps fuel exp
        | none => !(isAllowedAtomicRel && e'.getUsedConstants.any (`BabelJs).isPrefixOf)
    else if let .forallE _ dom body _ := e' then
      let dom' := dom.consumeMData
      let domFn := dom'.getAppFn
      let isNonPropForbid :=
        !isPropValuedExpr env 16 dom' &&
        (domFn.isConstOf ``Subtype || domFn.isConstOf ``Fin || domFn.isConstOf ``PLift ||
         domFn.isConstOf ``ULift || domFn.isConstOf ``Sigma || domFn.isConstOf ``PSigma)
      let domVacuous :=
        isNonPropForbid ||
        domFn == mkConst ``False || domFn == mkConst ``Empty || domFn == mkConst ``PEmpty ||
        (match domFn with
         | .const dnm _ =>
           match env.find? dnm with
           | some (.defnInfo ddv) =>
             (ddv.hints.isAbbrev || returnsPropSort 16 ddv.type) &&
             (let exp := ddv.value.beta dom'.getAppArgs
              exp == mkConst ``False || exp == mkConst ``Empty || exp == mkConst ``PEmpty)
           | _ => false
         | _ => false)
      let liftedHyps := hyps.map (·.liftLooseBVars 0 1)
      let nextHyps :=
        if isPropValuedExpr env 16 dom' then
          flattenAndHyps 16 (dom'.liftLooseBVars 0 1) ++ liftedHyps
        else
          liftedHyps
      domVacuous || hypsHaveContradiction env nextHyps || hasTautologyOrVacuousDom env nextHyps fuel body
    else if let .letE _ _ val body _ := e' then
      hasTautologyOrVacuousDom env hyps fuel (body.instantiate1 val)
    else true

private def defIgnoreFVar (env : Environment) (lctx : LocalContext) (fv1 fv2 : FVarId) (e : Lean.Expr) : Bool :=
  let e2 := e.replaceFVar (mkFVar fv1) (mkFVar fv2)
  match Kernel.isDefEq env lctx e e2 with
  | .ok true => true
  | _ => false

private def findValidatorCallSubexpr? (validatorConsts : Std.HashSet Name) : Nat → Lean.Expr → Option Lean.Expr
  | 0, _ => none
  | fuel + 1, e =>
    let e' := e.consumeMData
    if let .const nm _ := e'.getAppFn then
      if validatorConsts.contains nm && !e'.getAppArgs.isEmpty then
        some e'
      else
        e'.getAppArgs.findSome? (findValidatorCallSubexpr? validatorConsts fuel)
    else
      match e' with
      | .forallE _ d b _ => (findValidatorCallSubexpr? validatorConsts fuel d).orElse fun _ => findValidatorCallSubexpr? validatorConsts fuel b
      | .lam _ d b _ => (findValidatorCallSubexpr? validatorConsts fuel d).orElse fun _ => findValidatorCallSubexpr? validatorConsts fuel b
      | .letE _ _ v b _ => (findValidatorCallSubexpr? validatorConsts fuel v).orElse fun _ => findValidatorCallSubexpr? validatorConsts fuel b
      | .proj _ _ s => findValidatorCallSubexpr? validatorConsts fuel s
      | _ => none

private def replaceExactSubexpr (target replacement : Lean.Expr) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e' == target then replacement
    else match e' with
      | .app f a => .app (replaceExactSubexpr target replacement fuel f) (replaceExactSubexpr target replacement fuel a)
      | .lam n d b bi => .lam n (replaceExactSubexpr target replacement fuel d) (replaceExactSubexpr target replacement fuel b) bi
      | .forallE n d b bi => .forallE n (replaceExactSubexpr target replacement fuel d) (replaceExactSubexpr target replacement fuel b) bi
      | .letE n t v b nd => .letE n (replaceExactSubexpr target replacement fuel t) (replaceExactSubexpr target replacement fuel v) (replaceExactSubexpr target replacement fuel b) nd
      | .proj tn i s => .proj tn i (replaceExactSubexpr target replacement fuel s)
      | other => other

private def collectMaximalCoreCalls (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, e =>
    let e' := e.consumeMData
    if let .proj tn _ s := e' then
      if (`BabelJs).isPrefixOf tn then [e'] else collectMaximalCoreCalls env coreConsts fuel s
    else if let .const nm _ := e'.getAppFn then
      let isCtor := match env.find? nm with | some (.ctorInfo _) => true | _ => false
      let isFnConst := e'.getAppArgs.isEmpty && (env.find? nm).any (fun ci => ci.type.consumeMData.isForall)
      if !isCtor && coreConsts.contains nm && (!e'.getAppArgs.isEmpty || isFnConst) then
        [e']
      else
        e'.getAppArgs.toList.foldl (fun acc a => collectMaximalCoreCalls env coreConsts fuel a ++ acc) []
    else if e'.getAppFn.isFVar && !e'.getAppArgs.isEmpty then
      [e']
    else
      match e' with
      | .app f a => collectMaximalCoreCalls env coreConsts fuel f ++ collectMaximalCoreCalls env coreConsts fuel a
      | .forallE _ d b _ => collectMaximalCoreCalls env coreConsts fuel d ++ collectMaximalCoreCalls env coreConsts fuel b
      | .lam _ d b _ => collectMaximalCoreCalls env coreConsts fuel d ++ collectMaximalCoreCalls env coreConsts fuel b
      | .letE _ _ v b _ => collectMaximalCoreCalls env coreConsts fuel v ++ collectMaximalCoreCalls env coreConsts fuel b
      | _ => []

private def collectDomainSites (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, e =>
    let e' := e.consumeMData
    if let .proj tn _ s := e' then
      let rest := collectDomainSites env coreConsts fuel s
      if (`BabelJs).isPrefixOf tn then e' :: rest else rest
    else if let .const nm _ := e'.getAppFn then
      let isCtor := match env.find? nm with | some (.ctorInfo _) => true | _ => false
      let sub := e'.getAppArgs.toList.foldl (fun acc a => collectDomainSites env coreConsts fuel a ++ acc) []
      if !isCtor && coreConsts.contains nm && !e'.getAppArgs.isEmpty then e' :: sub else sub
    else
      match e' with
      | .forallE _ d b _ => collectDomainSites env coreConsts fuel d ++ collectDomainSites env coreConsts fuel b
      | .lam _ d b _ => collectDomainSites env coreConsts fuel d ++ collectDomainSites env coreConsts fuel b
      | .letE _ _ v b _ => collectDomainSites env coreConsts fuel v ++ collectDomainSites env coreConsts fuel b
      | _ => []

private def peelCtorFieldTypes : Nat → Lean.Expr → Option (List Lean.Expr)
  | 0, _ => none
  | fuel + 1, .forallE _ dom body _ =>
    if body.hasLooseBVar 0 then none
    else (peelCtorFieldTypes fuel body).map (dom :: ·)
  | _, _ => some []

private def extractKernelListElems (env : Environment) : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, xsRaw =>
    match Kernel.whnf env {} xsRaw with
    | .ok wh =>
      let w := wh.consumeMData
      if w.getAppFn.isConstOf ``List.cons && w.getAppArgs.size == 3 then
        w.getAppArgs[1]! :: extractKernelListElems env fuel w.getAppArgs[2]!
      else []
    | .error _ => []

private def synthGroundProbes (env : Environment) : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, tyRaw =>
    let buildCtorTerm (cnm : Name) (variant : Nat) : Option Lean.Expr := do
      let .ctorInfo cv ← env.find? cnm | none
      let doms ← peelCtorFieldTypes 16 cv.type
      let fargs ← doms.mapM fun dom =>
        let ps := synthGroundProbes env fuel dom
        if variant == 1 then ps[1]?.orElse (fun _ => ps[0]?) else ps[0]?
      some (mkAppN (mkConst cnm) fargs.toArray)
    let t := tyRaw.consumeMData
    let fn := t.getAppFn
    let args := t.getAppArgs
    if t == mkConst ``Bool then
      [mkConst ``Bool.true, mkConst ``Bool.false]
    else if t == mkConst ``Nat then
      [mkNatLit 0, mkNatLit 1, mkNatLit 32, mkNatLit 256]
    else if t == mkConst ``Int then
      [mkApp (mkConst ``Int.ofNat) (mkNatLit 0),
       mkApp (mkConst ``Int.ofNat) (mkNatLit 1),
       mkApp (mkConst ``Int.negSucc) (mkNatLit 0)]
    else if t == mkConst ``UInt8 then
      [mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0),
       mkApp (mkConst ``UInt8.ofNat) (mkNatLit 95)]
    else if t == mkConst ``UInt32 then
      [mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0),
       mkApp (mkConst ``UInt32.ofNat) (mkNatLit 256)]
    else if t == mkConst ``Char then
      [mkApp (mkConst ``Char.ofNat) (mkNatLit 65),
       mkApp (mkConst ``Char.ofNat) (mkNatLit 66)]
    else if t == mkConst ``String then
      [mkStrLit "", mkStrLit "a"]
    else if t == mkConst `BabelJs.JsNum then
      [mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)),
       mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1)),
       mkConst `BabelJs.JsNum.negZero,
       mkConst `BabelJs.JsNum.nan]
    else if t == mkConst `BabelJs.ExecOutcome then
      let jnTy := mkConst `BabelJs.JsNum
      let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
      let z1 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))
      let nilTr := mkApp (mkConst ``List.nil [.zero]) jnTy
      let tr1 := mkApp3 (mkConst ``List.cons [.zero]) jnTy z1 nilTr
      let tr2 := mkApp3 (mkConst ``List.cons [.zero]) jnTy z0 tr1
      [mkApp3 (mkConst `BabelJs.ExecOutcome.mk)
         (mkConst `BabelJs.ExecStatus.exitedZero)
         (mkApp (mkConst ``Option.none [.zero]) jnTy)
         nilTr,
       mkApp3 (mkConst `BabelJs.ExecOutcome.mk)
         (mkConst `BabelJs.ExecStatus.exitedZero)
         (mkApp2 (mkConst ``Option.some [.zero]) jnTy z1)
         tr1,
       mkApp3 (mkConst `BabelJs.ExecOutcome.mk)
         (mkConst `BabelJs.ExecStatus.panicked)
         (mkApp (mkConst ``Option.none [.zero]) jnTy)
         tr2]
    else if t == mkConst `BabelJs.ConversionBundle then
      let ctrl := mkConst `BabelJs.sampleControlBundle
      match buildCtorTerm `BabelJs.ConversionBundle.mk 0 with
      | some alt => if alt == ctrl then [ctrl] else [ctrl, alt]
      | none => [ctrl]
    else if t == mkConst `BabelJs.PasteBackBundle then
      let ctrl := mkConst `BabelJs.samplePasteBackBundle
      match buildCtorTerm `BabelJs.PasteBackBundle.mk 0 with
      | some alt => if alt == ctrl then [ctrl] else [ctrl, alt]
      | none => [ctrl]
    else if t == mkConst `BabelJs.TargetOriginPairBundle then
      [mkConst `BabelJs.sampleTargetOriginPair, mkConst `BabelJs.sampleFoldedTargetOriginPair]
    else if t == mkConst `BabelJs.CoupledJsFromTarget then
      [mkProj `BabelJs.TargetOriginPairBundle 2 (mkConst `BabelJs.sampleTargetOriginPair),
       mkProj `BabelJs.TargetOriginPairBundle 3 (mkConst `BabelJs.sampleTargetOriginPair)]
    else if t == mkConst `BabelJs.Cpp20OriginUnit then
      [mkProj `BabelJs.TargetOriginPairBundle 0 (mkConst `BabelJs.sampleTargetOriginPair),
       mkProj `BabelJs.TargetOriginPairBundle 0 (mkConst `BabelJs.sampleFoldedTargetOriginPair)]
    else if t == mkConst `BabelJs.CSharp13OriginUnit then
      [mkProj `BabelJs.TargetOriginPairBundle 1 (mkConst `BabelJs.sampleTargetOriginPair),
       mkProj `BabelJs.TargetOriginPairBundle 1 (mkConst `BabelJs.sampleFoldedTargetOriginPair)]
    else if t == mkConst `BabelJs.JsUnit then
      [mkConst `BabelJs.sampleControlJs, mkConst `BabelJs.sampleFoldedJs]
    else if t == mkConst `BabelJs.HostileProbe then
      extractKernelListElems env 4 (mkConst `BabelJs.hostileProbes)
    else if fn.isConstOf ``List && args.size == 1 then
      let lvls := fn.constLevels!
      let elemTy := args[0]!
      let ps := synthGroundProbes env fuel elemTy
      match ps with
      | [] => []
      | p0 :: rest =>
        let p1 := rest.head?.getD p0
        let nilE := mkApp (mkConst ``List.nil lvls) elemTy
        let l1 := mkApp3 (mkConst ``List.cons lvls) elemTy p0 nilE
        let l2 := mkApp3 (mkConst ``List.cons lvls) elemTy p1 (mkApp3 (mkConst ``List.cons lvls) elemTy p1 nilE)
        [nilE, l1, l2]
    else if fn.isConstOf ``Option && args.size == 1 then
      let lvls := fn.constLevels!
      let elemTy := args[0]!
      match synthGroundProbes env fuel elemTy with
      | [] => []
      | p0 :: _ =>
        [mkApp (mkConst ``Option.none lvls) elemTy,
         mkApp2 (mkConst ``Option.some lvls) elemTy p0]
    else if fn.isConstOf ``Prod && args.size == 2 then
      let lvls := fn.constLevels!
      let aTy := args[0]!
      let bTy := args[1]!
      let pa := synthGroundProbes env fuel aTy
      let pb := synthGroundProbes env fuel bTy
      match pa, pb with
      | a0 :: ra, b0 :: rb =>
        let a1 := ra.head?.getD a0
        let b1 := rb.head?.getD b0
        let e0 := mkApp4 (mkConst ``Prod.mk lvls) aTy bTy a0 b0
        let e1 := mkApp4 (mkConst ``Prod.mk lvls) aTy bTy a1 b1
        if e0 == e1 then [e0] else [e0, e1]
      | _, _ => []
    else if fn.isConstOf ``Array && args.size == 1 then
      let lvls := fn.constLevels!
      let elemTy := args[0]!
      (synthGroundProbes env fuel (mkApp (mkConst ``List lvls) elemTy)).map
        (mkApp2 (mkConst ``Array.mk lvls) elemTy)
    else if fn.isConstOf ``Except && args.size == 2 then
      let lvls := fn.constLevels!
      let errTy := args[0]!
      let okTy := args[1]!
      match synthGroundProbes env fuel errTy, synthGroundProbes env fuel okTy with
      | e0 :: _, a0 :: _ =>
        [mkApp3 (mkConst ``Except.error lvls) errTy okTy e0,
         mkApp3 (mkConst ``Except.ok lvls) errTy okTy a0]
      | _, _ => []
    else if let .forallE nm dom cod bi := t then
      if !cod.hasLooseBVar 0 && (Kernel.check env {} dom).isOk then
        let cps := (synthGroundProbes env fuel cod).take 3
        cps.foldl (fun acc p =>
          let lam := mkLambda nm bi dom p
          if acc.contains lam then acc else acc ++ [lam]) []
      else []
    else if let .const nm [] := fn then
      if args.isEmpty then
        match env.find? nm with
        | some (.inductInfo iv) =>
          if iv.numParams == 0 && iv.numIndices == 0 && iv.levelParams.isEmpty then
            if iv.ctors.length >= 2 then
              (iv.ctors.take 3).filterMap (buildCtorTerm · 0)
            else if iv.ctors.length == 1 then
              let cnm := iv.ctors[0]!
              match buildCtorTerm cnm 0, buildCtorTerm cnm 1 with
              | some e0, some e1 => if e0 == e1 then [e0] else [e0, e1]
              | some e0, none => [e0]
              | _, _ => []
            else []
          else []
        | _ => []
      else []
    else []

private def groundProbesForType (env : Environment) (ty : Lean.Expr) : List Lean.Expr :=
  synthGroundProbes env 14 ty

private def evalKernelListMem (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, x, xs =>
    let wxs := match Kernel.whnf env lctx xs with | .ok w => w.consumeMData | .error _ => xs.consumeMData
    if wxs.getAppFn.isConstOf ``List.cons && wxs.getAppArgs.size == 3 then
      (match Kernel.isDefEq env lctx x wxs.getAppArgs[1]! with | .ok true => true | _ => false) ||
      evalKernelListMem env lctx fuel x wxs.getAppArgs[2]!
    else false

private def areKernelDistinctCtorTerms (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, t1, t2 =>
    let a := match Kernel.whnf env lctx t1 with | .ok w => w.consumeMData | .error _ => t1.consumeMData
    let b := match Kernel.whnf env lctx t2 with | .ok w => w.consumeMData | .error _ => t2.consumeMData
    if a == b then false
    else if (match Kernel.isDefEq env lctx a b with | .ok true => true | _ => false) then false
    else
      match a, b with
      | .lit (.strVal s1), .lit (.strVal s2) => s1 != s2
      | _, _ =>
        match extractNatGroundLit? 16 a, extractNatGroundLit? 16 b with
        | some n1, some n2 => n1 != n2
        | _, _ =>
          match a.getAppFn, b.getAppFn with
          | .const c1 _, .const c2 _ =>
            match env.find? c1, env.find? c2 with
            | some (.ctorInfo cv1), some (.ctorInfo _) =>
              let isPropInduct := match env.find? cv1.induct with
                | some (.inductInfo iv) => returnsPropSort 16 iv.type
                | _ => true
              if isPropInduct then false
              else if c1 != c2 then true
              else
                let args1 := a.getAppArgs
                let args2 := b.getAppArgs
                args1.size == args2.size && cv1.numParams <= args1.size &&
                (List.range (args1.size - cv1.numParams)).any fun off =>
                  let idx := cv1.numParams + off
                  areKernelDistinctCtorTerms env lctx fuel args1[idx]! args2[idx]!
            | _, _ => false
          | _, _ => false

private def evalKernelListNotMem (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, x, xs =>
    let wxs := match Kernel.whnf env lctx xs with | .ok w => w.consumeMData | .error _ => xs.consumeMData
    if wxs.getAppFn.isConstOf ``List.nil then true
    else if wxs.getAppFn.isConstOf ``List.cons && wxs.getAppArgs.size == 3 then
      areKernelDistinctCtorTerms env lctx 256 x wxs.getAppArgs[1]! &&
      evalKernelListNotMem env lctx fuel x wxs.getAppArgs[2]!
    else false

private def whnfEqSides (env : Environment) (lctx : LocalContext) (hRaw : Lean.Expr) : Lean.Expr :=
  let h := hRaw.consumeMData
  if h.getAppFn.isConstOf ``Eq && h.getAppArgs.size == 3 then
    let l := match Kernel.whnf env lctx h.getAppArgs[1]! with | .ok w => w.consumeMData | .error _ => h.getAppArgs[1]!
    let r := match Kernel.whnf env lctx h.getAppArgs[2]! with | .ok w => w.consumeMData | .error _ => h.getAppArgs[2]!
    mkApp3 h.getAppFn h.getAppArgs[0]! l r
  else h

private def isLeafDefTrivialAux (env : Environment) (lctx : LocalContext) :
    Nat → Bool → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, false, candRaw =>
    let cand := candRaw.consumeMData
    let cfn := cand.getAppFn
    let cargs := cand.getAppArgs
    if cfn.isConstOf ``And && cargs.size == 2 then
      isLeafDefTrivialAux env lctx fuel false cargs[0]! &&
      isLeafDefTrivialAux env lctx fuel false cargs[1]!
    else if cfn.isConstOf ``Or && cargs.size == 2 then
      isLeafDefTrivialAux env lctx fuel false cargs[0]! ||
      isLeafDefTrivialAux env lctx fuel false cargs[1]!
    else if cfn.isConstOf ``Ne && cargs.size == 3 then
      areKernelDistinctCtorTerms env lctx 256 cargs[1]! cargs[2]!
    else if (cfn.isConstOf ``LE.le || cfn.isConstOf ``Nat.le || cfn.isConstOf ``GE.ge) && cargs.size >= 2 then
      let rawL := cargs[cargs.size - 2]!
      let rawR := cargs[cargs.size - 1]!
      let (a, b) := if cfn.isConstOf ``GE.ge then (rawR, rawL) else (rawL, rawR)
      (match Kernel.isDefEq env lctx a b with | .ok true => true | _ => false) ||
      (let wa := match Kernel.whnf env lctx a with | .ok x => x.consumeMData | .error _ => a.consumeMData
       let wb := match Kernel.whnf env lctx b with | .ok x => x.consumeMData | .error _ => b.consumeMData
       (match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
        | some n1, some n2 => n1 <= n2
        | some 0, _ => true
        | _, _ => false) ||
       (match extractIntGroundLit? 8 wa, extractIntGroundLit? 8 wb with
        | some i1, some i2 => i1 <= i2
        | some i1, none => i1 <= 0 && wb.getAppFn.isConstOf ``Int.ofNat
        | _, _ => false)) ||
      (let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
       wh == mkConst ``True ||
       (wh != cand && isLeafDefTrivialAux env lctx fuel false wh) ||
       (wh.getAppFn.isConstOf ``Int.NonNeg && wh.getAppArgs.size == 1 &&
        (let argw := match Kernel.whnf env lctx wh.getAppArgs[0]! with | .ok x => x.consumeMData | .error _ => wh.getAppArgs[0]!.consumeMData
         argw.getAppFn.isConstOf ``Int.ofNat ||
         (match extractIntGroundLit? 8 argw with | some k => k >= 0 | none => false))))
    else if (cfn.isConstOf ``LT.lt || cfn.isConstOf ``Nat.lt || cfn.isConstOf ``GT.gt) && cargs.size >= 2 then
      let rawL := cargs[cargs.size - 2]!
      let rawR := cargs[cargs.size - 1]!
      let (a, b) := if cfn.isConstOf ``GT.gt then (rawR, rawL) else (rawL, rawR)
      let wa := match Kernel.whnf env lctx a with | .ok x => x.consumeMData | .error _ => a.consumeMData
      let wb := match Kernel.whnf env lctx b with | .ok x => x.consumeMData | .error _ => b.consumeMData
      (match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
       | some n1, some n2 => n1 < n2
       | _, _ => false) ||
      (match extractIntGroundLit? 8 wa, extractIntGroundLit? 8 wb with
       | some i1, some i2 => i1 < i2
       | _, _ => false) ||
      (let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
       wh != cand && isLeafDefTrivialAux env lctx fuel false wh)
    else
      let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
      if wh == mkConst ``True then true
      else if wh.getAppFn.isConstOf ``Int.NonNeg && wh.getAppArgs.size == 1 then
        let argw := match Kernel.whnf env lctx wh.getAppArgs[0]! with | .ok x => x.consumeMData | .error _ => wh.getAppArgs[0]!.consumeMData
        argw.getAppFn.isConstOf ``Int.ofNat ||
        (match extractIntGroundLit? 8 argw with | some k => k >= 0 | none => false)
      else if wh.getAppFn.isConstOf ``Eq && wh.getAppArgs.size == 3 then
        match Kernel.isDefEq env lctx wh.getAppArgs[1]! wh.getAppArgs[2]! with | .ok true => true | _ => false
      else if wh.getAppFn.isConstOf ``Iff && wh.getAppArgs.size == 2 then
        let ia := wh.getAppArgs[0]!
        let ib := wh.getAppArgs[1]!
        (match Kernel.isDefEq env lctx ia ib with | .ok true => true | _ => false) ||
        (isLeafDefTrivialAux env lctx fuel false ia && isLeafDefTrivialAux env lctx fuel false ib) ||
        (isLeafDefTrivialAux env lctx fuel true ia && isLeafDefTrivialAux env lctx fuel true ib)
      else if wh.getAppFn.isConstOf ``List.Mem && wh.getAppArgs.size == 3 then
        evalKernelListMem env lctx 32 wh.getAppArgs[1]! wh.getAppArgs[2]!
      else if wh.getAppFn.isConstOf ``Not && wh.getAppArgs.size == 1 then
        isLeafDefTrivialAux env lctx fuel true wh.getAppArgs[0]!
      else if let .forallE _ dom body _ := wh then
        if !body.hasLooseBVar 0 then
          if body.consumeMData == mkConst ``False then
            isLeafDefTrivialAux env lctx fuel true dom
          else
            let domProp := match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
              | .ok (.sort .zero) => true | _ => false
            let bodyProp := match Kernel.check env lctx body >>= Kernel.whnf env lctx with
              | .ok (.sort .zero) => true | _ => false
            domProp && bodyProp && (
              (match Kernel.isDefEq env lctx dom body with | .ok true => true | _ => false) ||
              isLeafDefTrivialAux env lctx fuel true dom ||
              isLeafDefTrivialAux env lctx fuel false body)
        else false
      else false
  | fuel + 1, true, candRaw =>
    let cand := candRaw.consumeMData
    let cfn := cand.getAppFn
    let cargs := cand.getAppArgs
    if cfn.isConstOf ``And && cargs.size == 2 then
      isLeafDefTrivialAux env lctx fuel true cargs[0]! ||
      isLeafDefTrivialAux env lctx fuel true cargs[1]! ||
      hypsHaveContradiction env ((flattenAndHyps 8 cand).map (whnfEqSides env lctx))
    else if cfn.isConstOf ``Or && cargs.size == 2 then
      isLeafDefTrivialAux env lctx fuel true cargs[0]! &&
      isLeafDefTrivialAux env lctx fuel true cargs[1]!
    else if (cfn.isConstOf ``LT.lt || cfn.isConstOf ``Nat.lt || cfn.isConstOf ``GT.gt) && cargs.size >= 2 then
      let rawL := cargs[cargs.size - 2]!
      let rawR := cargs[cargs.size - 1]!
      let (a, b) := if cfn.isConstOf ``GT.gt then (rawR, rawL) else (rawL, rawR)
      let wa := match Kernel.whnf env lctx a with | .ok x => x.consumeMData | .error _ => a.consumeMData
      let wb := match Kernel.whnf env lctx b with | .ok x => x.consumeMData | .error _ => b.consumeMData
      (match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
       | some n1, some n2 => !(n1 < n2)
       | _, some 0 => true
       | _, _ => false) ||
      (match extractIntGroundLit? 8 wa, extractIntGroundLit? 8 wb with
       | some i1, some i2 => !(i1 < i2)
       | _, _ => false) ||
      (let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
       wh != cand && isLeafDefTrivialAux env lctx fuel true wh)
    else if (cfn.isConstOf ``LE.le || cfn.isConstOf ``Nat.le || cfn.isConstOf ``GE.ge) && cargs.size >= 2 then
      let rawL := cargs[cargs.size - 2]!
      let rawR := cargs[cargs.size - 1]!
      let (a, b) := if cfn.isConstOf ``GE.ge then (rawR, rawL) else (rawL, rawR)
      let wa := match Kernel.whnf env lctx a with | .ok x => x.consumeMData | .error _ => a.consumeMData
      let wb := match Kernel.whnf env lctx b with | .ok x => x.consumeMData | .error _ => b.consumeMData
      (match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
       | some n1, some n2 => !(n1 <= n2)
       | _, _ => false) ||
      (match extractIntGroundLit? 8 wa, extractIntGroundLit? 8 wb with
       | some i1, some i2 => !(i1 <= i2)
       | _, _ => false) ||
      (let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
       wh != cand && isLeafDefTrivialAux env lctx fuel true wh)
    else
      let wh := match Kernel.whnf env lctx cand with | .ok w => w.consumeMData | .error _ => cand
      if wh == mkConst ``False then true
      else if wh.getAppFn.isConstOf ``Int.NonNeg && wh.getAppArgs.size == 1 then
        let argw := match Kernel.whnf env lctx wh.getAppArgs[0]! with | .ok x => x.consumeMData | .error _ => wh.getAppArgs[0]!.consumeMData
        match extractIntGroundLit? 8 argw with | some k => k < 0 | none => false
      else if wh.getAppFn.isConstOf ``Not && wh.getAppArgs.size == 1 then
        isLeafDefTrivialAux env lctx fuel false wh.getAppArgs[0]!
      else if let .forallE _ dom body _ := wh then
        if !body.hasLooseBVar 0 then
          if body.consumeMData == mkConst ``False then
            isLeafDefTrivialAux env lctx fuel false dom
          else
            let domProp := match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
              | .ok (.sort .zero) => true | _ => false
            let bodyProp := match Kernel.check env lctx body >>= Kernel.whnf env lctx with
              | .ok (.sort .zero) => true | _ => false
            domProp && bodyProp &&
            isLeafDefTrivialAux env lctx fuel false dom &&
            isLeafDefTrivialAux env lctx fuel true body
        else false
      else if wh.getAppFn.isConstOf ``Iff && wh.getAppArgs.size == 2 then
        let ia := wh.getAppArgs[0]!
        let ib := wh.getAppArgs[1]!
        (isLeafDefTrivialAux env lctx fuel false ia && isLeafDefTrivialAux env lctx fuel true ib) ||
        (isLeafDefTrivialAux env lctx fuel true ia && isLeafDefTrivialAux env lctx fuel false ib)
      else if wh.getAppFn.isConstOf ``List.Mem && wh.getAppArgs.size == 3 then
        evalKernelListNotMem env lctx 32 wh.getAppArgs[1]! wh.getAppArgs[2]!
      else if wh.getAppFn.isConstOf ``Eq && wh.getAppArgs.size == 3 then
        areKernelDistinctCtorTerms env lctx 256 wh.getAppArgs[1]! wh.getAppArgs[2]!
      else if (wh.getAppFn.isConstOf ``LT.lt || wh.getAppFn.isConstOf ``Nat.lt) && wh.getAppArgs.size >= 2 then
        let a := wh.getAppArgs[wh.getAppArgs.size - 2]!
        let b := wh.getAppArgs[wh.getAppArgs.size - 1]!
        let wa := match Kernel.whnf env lctx a with | .ok x => x | .error _ => a
        let wb := match Kernel.whnf env lctx b with | .ok x => x | .error _ => b
        match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
        | some n1, some n2 => !(n1 < n2)
        | _, some 0 => true
        | _, _ => false
      else if (wh.getAppFn.isConstOf ``LE.le || wh.getAppFn.isConstOf ``Nat.le) && wh.getAppArgs.size >= 2 then
        let a := wh.getAppArgs[wh.getAppArgs.size - 2]!
        let b := wh.getAppArgs[wh.getAppArgs.size - 1]!
        let wa := match Kernel.whnf env lctx a with | .ok x => x | .error _ => a
        let wb := match Kernel.whnf env lctx b with | .ok x => x | .error _ => b
        match extractNatGroundLit? 8 wa, extractNatGroundLit? 8 wb with
        | some n1, some n2 => !(n1 <= n2)
        | _, _ => false
      else false

private def isLeafDefTrivial (env : Environment) (lctx : LocalContext) (cand : Lean.Expr) : Bool :=
  isLeafDefTrivialAux env lctx 16 false cand

private def isKernelDefinitelyFalse (env : Environment) (lctx : LocalContext) (cand : Lean.Expr) : Bool :=
  isLeafDefTrivialAux env lctx 16 true cand

private def cartesianProbeAssignments : List (Lean.Expr × List Lean.Expr) → List (List (Lean.Expr × Lean.Expr))
  | [] => [[]]
  | (target, ps) :: rest =>
    let tail := cartesianProbeAssignments rest
    ps.foldl (fun acc p => tail.map (fun r => (target, p) :: r) ++ acc) []

private def applyProbeAssignment (asgn : List (Lean.Expr × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  asgn.foldl (fun cur (t, p) => replaceExactSubexpr t p 32 cur) e

private def collectAtomicBoolSubexprs (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    let fn := e.getAppFn
    let args := e.getAppArgs
    let isConnective :=
      fn.isConstOf ``Bool.and || fn.isConstOf ``Bool.or || fn.isConstOf ``Bool.not ||
      fn.isConstOf ``Bool.xor || e == mkConst ``Bool.true || e == mkConst ``Bool.false ||
      ((fn.isConstOf ``BEq.beq || fn.isConstOf ``bne) && args.size == 4 && args[0]!.consumeMData == mkConst ``Bool) ||
      (fn.isConstOf ``cond && args.size == 4 && args[0]!.consumeMData == mkConst ``Bool) ||
      ((fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size == 5 && args[0]!.consumeMData == mkConst ``Bool)
    let isSelfAtom :=
      !e.hasLooseBVars && e.hasFVar && !isConnective &&
      (match Kernel.check env lctx e >>= Kernel.whnf env lctx with
       | .ok t => t.consumeMData == mkConst ``Bool
       | _ => false)
    let argsAllSimple := args.all fun a =>
      let a' := a.consumeMData
      a'.isFVar || a'.isConst || (a'.getAppFn.isConstOf ``Option.none && a'.getAppArgs.size == 1) ||
      (a'.getAppFn.isConstOf ``List.nil && a'.getAppArgs.size == 1)
    if isSelfAtom && argsAllSimple then
      [e]
    else
      let subAtoms : List Lean.Expr :=
        if !e.hasFVar then []
        else
          match e with
          | .app .. => args.toList.foldl (fun acc a => acc ++ collectAtomicBoolSubexprs env lctx fuel a) []
          | .forallE _ d b _ => collectAtomicBoolSubexprs env lctx fuel d ++ collectAtomicBoolSubexprs env lctx fuel b
          | .lam _ d b _ => collectAtomicBoolSubexprs env lctx fuel d ++ collectAtomicBoolSubexprs env lctx fuel b
          | .letE _ _ v b _ => collectAtomicBoolSubexprs env lctx fuel v ++ collectAtomicBoolSubexprs env lctx fuel b
          | .proj _ _ s => collectAtomicBoolSubexprs env lctx fuel s
          | _ => []
      if isSelfAtom then subAtoms ++ [e] else subAtoms

private def collectBoolAtomClasses (env : Environment) (lctx : LocalContext)
    (exprs : List Lean.Expr) : List (List Lean.Expr) := Id.run do
  let mut rawUniq : List Lean.Expr := []
  for ex in exprs do
    for c in collectAtomicBoolSubexprs env lctx 24 ex do
      if !rawUniq.contains c then
        rawUniq := rawUniq ++ [c]
  let mut classes : List (List Lean.Expr) := []
  for c in rawUniq do
    let matchIdx? := (List.range classes.length).find? fun idx =>
      let rep := classes[idx]![0]!
      match Kernel.isDefEq env lctx c rep with | .ok true => true | _ => false
    match matchIdx? with
    | some idx =>
      classes := classes.set idx (classes[idx]! ++ [c])
    | none =>
      classes := classes ++ [[c]]
  return classes

private def applyBoolClassAssignment (asgn : List (List Lean.Expr × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  asgn.foldl (fun cur (aliases, p) =>
    aliases.foldl (fun c al => replaceExactSubexpr al p 32 c) cur) e

private def collectRawBoolAtoms (env : Environment) (lctx : LocalContext) (exprs : List Lean.Expr) : List Lean.Expr :=
  (collectBoolAtomClasses env lctx exprs).filterMap List.head?

private def collectBoolAtomsForTruthTable (env : Environment) (_coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (exprs : List Lean.Expr) : List (List Lean.Expr) :=
  (collectBoolAtomClasses env lctx exprs).take 8

private def cartesianBoolClassAssignments :
    List (List Lean.Expr × List Lean.Expr) → List (List (List Lean.Expr × Lean.Expr))
  | [] => [[]]
  | (cls, ps) :: rest =>
    let tail := cartesianBoolClassAssignments rest
    ps.foldl (fun acc p => tail.map (fun r => (cls, p) :: r) ++ acc) []

private def arePremisesUnsatOnBoolTruthTable (env : Environment) (coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (premHyps : List Lean.Expr) : Bool :=
  if premHyps.isEmpty then false
  else
    let boolClasses := collectBoolAtomsForTruthTable env coreConsts lctx premHyps
    let choices := boolClasses.map (fun cls => (cls, [mkConst ``Bool.true, mkConst ``Bool.false]))
    let rows := cartesianBoolClassAssignments choices
    !rows.isEmpty && rows.all fun asgn =>
      premHyps.any fun p => isKernelDefinitelyFalse env lctx (applyBoolClassAssignment asgn p)

private def premWitnessPool : Environment → Nat → Lean.Expr → List Lean.Expr
  | _, 0, _ => []
  | env, fuel + 1, tyRaw =>
    let t := tyRaw.consumeMData
    let fn := t.getAppFn
    let args := t.getAppArgs
    let rawPool : List Lean.Expr :=
      if t == mkConst ``Bool then
        [mkConst ``Bool.true, mkConst ``Bool.false]
      else if t == mkConst ``Nat then
        [mkNatLit 1, mkNatLit 0]
      else if t == mkConst ``UInt8 then
        [mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0),
         mkApp (mkConst ``UInt8.ofNat) (mkNatLit 1)]
      else if t == mkConst ``UInt32 then
        [mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0),
         mkApp (mkConst ``UInt32.ofNat) (mkNatLit 300)]
      else if t == mkConst `BabelJs.JsNum then
        [mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1)),
         mkConst `BabelJs.JsNum.negZero,
         mkConst `BabelJs.JsNum.nan]
      else if t == mkConst `BabelJs.StrScalar then
        [mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 97),
         mkConst `BabelJs.StrScalar.nulByte,
         mkApp (mkConst `BabelJs.StrScalar.ctrlByte) (mkNatLit 10),
         mkConst `BabelJs.StrScalar.unicodeLineSep2028]
      else if t == mkConst `BabelJs.CppStrConstructor then
        let scTy := mkConst `BabelJs.StrScalar
        let scA := mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 97)
        let strNulSep := mkApp3 (mkConst ``List.cons [.zero]) scTy scA
          (mkApp3 (mkConst ``List.cons [.zero]) scTy (mkConst `BabelJs.StrScalar.nulByte)
            (mkApp3 (mkConst ``List.cons [.zero]) scTy (mkConst `BabelJs.StrScalar.unicodeLineSep2028)
              (mkApp (mkConst ``List.nil [.zero]) scTy)))
        [mkApp2 (mkConst `BabelJs.CppStrConstructor.explicitLen) strNulSep (mkNatLit 3)]
      else if t == mkConst `BabelJs.CsStrToken then
        let scA := mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 97)
        let c10 := mkApp (mkConst `BabelJs.StrScalar.ctrlByte) (mkNatLit 10)
        [mkApp (mkConst `BabelJs.CsStrToken.rawChar) scA,
         mkApp (mkConst `BabelJs.CsStrToken.rawChar) c10,
         mkApp (mkConst `BabelJs.CsStrToken.hexEscaped4) (mkConst `BabelJs.StrScalar.nulByte),
         mkApp (mkConst `BabelJs.CsStrToken.hexEscaped4) (mkConst `BabelJs.StrScalar.unicodeLineSep2028)]
      else if t == mkConst `BabelJs.JsStmt then
        let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
        [mkApp (mkConst `BabelJs.JsStmt.ret) (mkApp (mkConst `BabelJs.JsExpr.lit) z0)]
      else if t == mkConst `BabelJs.MirStmt then
        let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
        [mkApp (mkConst `BabelJs.MirStmt.mirRet) (mkApp (mkConst `BabelJs.MirExpr.mirLit) z0)]
      else if t == mkConst `BabelJs.CppStmt then
        let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
        [mkApp (mkConst `BabelJs.CppStmt.cppReturn) (mkApp2 (mkConst `BabelJs.CppExpr.cppNum) z0 (mkConst ``Bool.true))]
      else if t == mkConst `BabelJs.CsStmt then
        let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
        [mkApp (mkConst `BabelJs.CsStmt.csReturn) (mkApp2 (mkConst `BabelJs.CsExpr.csNum) z0 (mkConst ``Bool.true))]
      else if t == mkConst ``String then
        [mkStrLit "main", mkStrLit "host.console.log", mkStrLit ""]
      else if t == mkConst `BabelJs.BitOp then
        [mkConst `BabelJs.BitOp.bitorZero, mkConst `BabelJs.BitOp.shrUnsigned]
      else if t == mkConst `BabelJs.ConversionBundle then
        -- Include (1) `sampleControlBundle` (`Point` + `console.log(9)`), (2) a 2nd distinct bundle with
        -- `Point` + `console.log(90)`, AND (3) print-free `canonicalAdvice sampleFoldedJs`!
        let altCtrlOpts : List Lean.Expr :=
          match env.find? `BabelJs.sampleFoldedJs, env.find? `BabelJs.sampleControlJs with
          | some (.defnInfo fdv), some (.defnInfo cdv) =>
            let fv := fdv.value.consumeMData
            let cv := cdv.value.consumeMData
            if fv.getAppFn.isConstOf `BabelJs.JsUnit.mk && fv.getAppArgs.size == 8 &&
               cv.getAppFn.isConstOf `BabelJs.JsUnit.mk && cv.getAppArgs.size == 8 then
              let pr90 := mkApp (mkConst `BabelJs.JsStmt.printExpr)
                (mkApp (mkConst `BabelJs.JsExpr.lit)
                  (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 90))))
              let stmts90 := mkApp3 (mkConst ``List.cons [.zero]) (mkConst `BabelJs.JsStmt) pr90 fv.getAppArgs[5]!
              let args8 := (fv.getAppArgs.set! 3 cv.getAppArgs[3]!).set! 5 stmts90
              [mkApp (mkConst `BabelJs.canonicalAdvice) (mkAppN (mkConst `BabelJs.JsUnit.mk) args8),
               mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleFoldedJs)]
            else [mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleFoldedJs)]
          | _, _ => [mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleFoldedJs)]
        [mkConst `BabelJs.sampleControlBundle] ++ altCtrlOpts
      else if t == mkConst `BabelJs.PasteBackBundle then
        let jsF := mkConst `BabelJs.sampleFoldedJs
        let acpp := mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkApp (mkConst `BabelJs.compileCppUnit) jsF)
        let acs := mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkApp (mkConst `BabelJs.compileCsUnit) jsF)
        let altPb := mkApp6 (mkConst `BabelJs.PasteBackBundle.mk) acpp acs jsF acpp acs jsF
        [mkConst `BabelJs.samplePasteBackBundle, altPb]
      else if t == mkConst `BabelJs.TargetOriginPairBundle then
        [mkConst `BabelJs.sampleTargetOriginPair, mkConst `BabelJs.sampleFoldedTargetOriginPair]
      else if t == mkConst `BabelJs.CoupledJsFromTarget then
        [mkProj `BabelJs.TargetOriginPairBundle 2 (mkConst `BabelJs.sampleTargetOriginPair),
         mkProj `BabelJs.TargetOriginPairBundle 3 (mkConst `BabelJs.sampleTargetOriginPair)]
      else if t == mkConst `BabelJs.Cpp20OriginUnit then
        [mkProj `BabelJs.TargetOriginPairBundle 0 (mkConst `BabelJs.sampleTargetOriginPair),
         mkProj `BabelJs.TargetOriginPairBundle 0 (mkConst `BabelJs.sampleFoldedTargetOriginPair)]
      else if t == mkConst `BabelJs.CSharp13OriginUnit then
        [mkProj `BabelJs.TargetOriginPairBundle 1 (mkConst `BabelJs.sampleTargetOriginPair),
         mkProj `BabelJs.TargetOriginPairBundle 1 (mkConst `BabelJs.sampleFoldedTargetOriginPair)]
      else if t == mkConst `BabelJs.JsUnit then
        [mkConst `BabelJs.sampleControlJs,
         mkConst `BabelJs.sampleFoldedJs,
         mkProj `BabelJs.PasteBackBundle 2 (mkConst `BabelJs.samplePasteBackBundle)]
      else if t == mkConst `BabelJs.Cpp20Unit then
        [mkApp (mkConst `BabelJs.compileCppUnit) (mkConst `BabelJs.sampleControlJs),
         mkApp (mkConst `BabelJs.compileCppUnit) (mkConst `BabelJs.sampleFoldedJs)]
      else if t == mkConst `BabelJs.CSharp13Unit then
        [mkApp (mkConst `BabelJs.compileCsUnit) (mkConst `BabelJs.sampleControlJs),
         mkApp (mkConst `BabelJs.compileCsUnit) (mkConst `BabelJs.sampleFoldedJs)]
      else if t == mkConst `BabelJs.HostileProbe then
        match Kernel.whnf env {} (mkConst `BabelJs.hostileProbes) with
        | .ok wh =>
          if wh.getAppFn.isConstOf ``List.cons && wh.getAppArgs.size == 3 then
            let h0 := wh.getAppArgs[1]!
            match Kernel.whnf env {} wh.getAppArgs[2]! with
            | .ok wh2 =>
              if wh2.getAppFn.isConstOf ``List.cons && wh2.getAppArgs.size == 3 then
                [h0, wh2.getAppArgs[1]!]
              else [h0]
            | _ => [h0]
          else []
        | _ => []
      else if t == mkConst `BabelJs.VerifierFault then
        [mkConst `BabelJs.VerifierFault.VF01DisableCppByteIdentityCheck,
         mkConst `BabelJs.VerifierFault.VF02DisableCsharpByteIdentityCheck]
      else if fn.isConstOf ``List && args.size == 1 then
        let elemTy := args[0]!.consumeMData
        if elemTy == mkConst ``UInt8 then
          [mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkConst `BabelJs.sampleControlJs),
           mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkConst `BabelJs.sampleFoldedJs),
           mkProj `BabelJs.TargetOriginPairBundle 4 (mkConst `BabelJs.sampleTargetOriginPair),
           mkProj `BabelJs.TargetOriginPairBundle 5 (mkConst `BabelJs.sampleTargetOriginPair),
           mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)]
        else if elemTy == mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String) then
          let nilE := mkApp (mkConst ``List.nil [.zero]) elemTy
          let p1 := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
            (mkNatLit 1) (mkStrLit "main")
          [nilE, mkApp3 (mkConst ``List.cons [.zero]) elemTy p1 nilE]
        else if elemTy == mkConst `BabelJs.StrScalar then
          let scTy := mkConst `BabelJs.StrScalar
          let nilSc := mkApp (mkConst ``List.nil [.zero]) scTy
          let strNulSep := mkApp3 (mkConst ``List.cons [.zero]) scTy
            (mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 97))
            (mkApp3 (mkConst ``List.cons [.zero]) scTy (mkConst `BabelJs.StrScalar.nulByte)
              (mkApp3 (mkConst ``List.cons [.zero]) scTy (mkConst `BabelJs.StrScalar.unicodeLineSep2028) nilSc))
          [nilSc, strNulSep]
        else if elemTy == mkConst `BabelJs.CsStrToken then
          let tokTy := mkConst `BabelJs.CsStrToken
          let nilTok := mkApp (mkConst ``List.nil [.zero]) tokTy
          let tokSeq := mkApp3 (mkConst ``List.cons [.zero]) tokTy
            (mkApp (mkConst `BabelJs.CsStrToken.rawChar) (mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 97)))
            (mkApp3 (mkConst ``List.cons [.zero]) tokTy
              (mkApp (mkConst `BabelJs.CsStrToken.hexEscaped4) (mkConst `BabelJs.StrScalar.nulByte))
              (mkApp3 (mkConst ``List.cons [.zero]) tokTy
                (mkApp (mkConst `BabelJs.CsStrToken.hexEscaped4) (mkConst `BabelJs.StrScalar.unicodeLineSep2028)) nilTok))
          [nilTok, tokSeq]
        else
          let lvls := fn.constLevels!
          let nilE := mkApp (mkConst ``List.nil lvls) elemTy
          let subPool := premWitnessPool env fuel elemTy
          let nonEmptyOpt := (subPool.filter fun w => !w.consumeMData.getAppFn.isConstOf ``List.nil).head?.orElse fun _ => subPool.head?
          match nonEmptyOpt with
          | some w0 => [nilE, mkApp3 (mkConst ``List.cons lvls) elemTy w0 nilE]
          | none => [nilE]
      else if fn.isConstOf ``Prod && args.size == 2 &&
              args[0]!.consumeMData == mkConst ``String &&
              args[1]!.consumeMData == mkApp (mkConst ``List [.zero]) (mkConst ``String) then
        let sTy := mkConst ``String
        let lsTy := args[1]!.consumeMData
        let nilS := mkApp (mkConst ``List.nil [.zero]) sTy
        let xy := mkApp3 (mkConst ``List.cons [.zero]) sTy (mkStrLit "x")
          (mkApp3 (mkConst ``List.cons [.zero]) sTy (mkStrLit "y") nilS)
        [mkApp4 (mkConst ``Prod.mk [.zero, .zero]) sTy lsTy (mkStrLit "Point") xy]
      else if let .forallE _ dom cod _ := t then
        if !cod.hasLooseBVar 0 && cod.getAppFn.isConstOf ``Option && cod.getAppArgs.size == 1 then
          let innerTy := cod.getAppArgs[0]!
          (premWitnessPool env fuel innerTy).take 3 |>.map fun w =>
            mkLambda `x .default dom (mkApp2 (mkConst ``Option.some cod.getAppFn.constLevels!) innerTy w)
        else
          (groundProbesForType env t).take 1
      else
        (groundProbesForType env t).take 1
    rawPool.foldl (fun acc w =>
      if !acc.contains w && (Kernel.check env {} w).isOk then acc ++ [w] else acc) []

/-- Constructive Ground-Model Premise Satisfiability & Multi-Witness Non-Pinning Gate
    (`[CRIT-L-R6-01]`, `[R8-CRIT-L-01]`, `[CRIT-L-R8-01]`, `[CRIT-L-R8-03]`):
    1. Every object binder in `lctx` must be inhabited by at least one closed kernel-checked ground term;
    2. Single-variable non-validator premises (`raw.isEmpty = true`, `List.reverse [b] = [inline]`) must admit >= 2 distinct witnesses;
    3. Non-validator premise sets must admit >= 2 distinct joint witness tuples! -/
private def hasKernelGroundPremiseWitness (env : Environment) (validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) (premHyps : List Lean.Expr) : Bool := Id.run do
  let mut nonCloneObjDecls : List LocalDecl := []
  for declOpt in lctx.decls do
    if let some d := declOpt then
      if (d.userName.toString.splitOn "_clone").length == 1 then
        let isProp := match Kernel.check env lctx d.type >>= Kernel.whnf env lctx with
          | .ok (.sort .zero) => true
          | _ => false
        if !isProp then
          if (premWitnessPool env 4 d.type).isEmpty then
            return false
          nonCloneObjDecls := nonCloneObjDecls ++ [d]
  if premHyps.isEmpty then return true
  -- Zero-exemption single-variable non-pinning (`[R9-CRIT-L-01]`, `[R9-CRIT-L-02]`):
  -- EVERY single-variable premise (`pDecls.length == 1`, even referencing `validatorConsts`) must admit >= 2 distinct witnesses!
  for p in premHyps do
    let pDecls := nonCloneObjDecls.filter (fun d => p.containsFVar d.fvarId)
    if pDecls.length == 1 then
      let d := pDecls[0]!
      let ws := premWitnessPool env 4 d.type
      let satSingle := ws.filter (fun w => isLeafDefTrivial env {} (p.replaceFVar (mkFVar d.fvarId) w))
      if satSingle.length < 2 then
        return false
  let mut premDecls : List LocalDecl := []
  for d in nonCloneObjDecls do
    if premHyps.any (·.containsFVar d.fvarId) then
      premDecls := premDecls ++ [d]
  let mut choices : List (Lean.Expr × List Lean.Expr) := []
  for d in premDecls do
    let ws := premWitnessPool env 4 d.type
    if ws.isEmpty then return false
    choices := choices ++ [(mkFVar d.fvarId, ws)]
  let combos := (cartesianProbeAssignments choices).take 1024
  let satCombos := combos.filter fun asgn =>
    premHyps.all fun p =>
      let pClosed := asgn.foldl (fun cur (fvE, w) => cur.replaceFVar fvE w) p
      isLeafDefTrivial env {} pClosed
  if satCombos.isEmpty then return false
  -- Per-binder witness diversity across `satCombos`: defeats dummy-coupled `(env == env && b == <inline>)` pinning!
  let mustVaryTypes : List Lean.Expr := [
    mkConst `BabelJs.ConversionBundle,
    mkConst `BabelJs.PasteBackBundle,
    mkConst `BabelJs.TargetOriginPairBundle,
    mkConst `BabelJs.CoupledJsFromTarget,
    mkConst `BabelJs.Cpp20OriginUnit,
    mkConst `BabelJs.CSharp13OriginUnit,
    mkConst `BabelJs.JsUnit,
    mkConst `BabelJs.Cpp20Unit,
    mkConst `BabelJs.CSharp13Unit,
    mkConst `BabelJs.JsNum,
    mkApp (mkConst ``List [.zero]) (mkConst ``UInt8),
    mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.StrScalar)),
    mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStrConstructor),
    mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken)),
    mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt),
    mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt),
    mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt),
    mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt),
    mkConst ``UInt32,
    mkConst `BabelJs.BitOp,
    mkConst `BabelJs.HostileProbe,
    mkConst `BabelJs.VerifierFault
  ]
  for d in premDecls do
    if mustVaryTypes.contains d.type.consumeMData then
      let fvE := mkFVar d.fvarId
      let mut distinctW : List Lean.Expr := []
      for asgn in satCombos do
        if let some (_, w) := asgn.find? (fun (k, _) => k == fvE) then
          if !distinctW.contains w then
            distinctW := w :: distinctW
      let reqMin := if d.type.consumeMData == mkConst `BabelJs.JsNum then 3 else 2
      if distinctW.length < reqMin then
        return false
  let anyCallsVal := premHyps.any (fun p => p.getUsedConstants.any validatorConsts.contains)
  if anyCallsVal then
    return !satCombos.isEmpty
  else
    return satCombos.length >= 2

private def collectWitnessCandsOfType (env : Environment) (lctx : LocalContext)
    (forbidFv : FVarId) (domW : Lean.Expr) : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    let here : List Lean.Expr :=
      if !e.hasLooseBVars && !e.containsFVar forbidFv then
        match Kernel.check env lctx e with
        | .ok ety =>
          match Kernel.isDefEq env lctx ety domW with
          | .ok true => [e]
          | _ => []
        | _ => []
      else []
    let sub := match e with
      | .app .. => e.getAppArgs.toList.foldl (fun acc a => collectWitnessCandsOfType env lctx forbidFv domW fuel a ++ acc) []
      | .forallE _ d b _ => collectWitnessCandsOfType env lctx forbidFv domW fuel d ++ collectWitnessCandsOfType env lctx forbidFv domW fuel b
      | .lam _ d b _ => collectWitnessCandsOfType env lctx forbidFv domW fuel d ++ collectWitnessCandsOfType env lctx forbidFv domW fuel b
      | .letE _ _ v b _ => collectWitnessCandsOfType env lctx forbidFv domW fuel v ++ collectWitnessCandsOfType env lctx forbidFv domW fuel b
      | .proj _ _ s => collectWitnessCandsOfType env lctx forbidFv domW fuel s
      | _ => []
    here ++ sub

private def collectClosedCoreLambdas (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .lam _ d b _ =>
      let sub := collectClosedCoreLambdas env coreConsts fuel d ++ collectClosedCoreLambdas env coreConsts fuel b
      if !e.hasLooseBVars && b.hasLooseBVars && !(collectMaximalCoreCalls env coreConsts 16 b).isEmpty then
        e :: sub
      else sub
    | .app f a => collectClosedCoreLambdas env coreConsts fuel f ++ collectClosedCoreLambdas env coreConsts fuel a
    | .forallE _ d b _ => collectClosedCoreLambdas env coreConsts fuel d ++ collectClosedCoreLambdas env coreConsts fuel b
    | .letE _ t v b _ =>
      collectClosedCoreLambdas env coreConsts fuel t ++
      collectClosedCoreLambdas env coreConsts fuel v ++
      collectClosedCoreLambdas env coreConsts fuel b
    | .proj _ _ s => collectClosedCoreLambdas env coreConsts fuel s
    | _ => []

private def peelAllNestedLambdas (seedBase : Nat) :
    Nat → LocalContext → Lean.Expr → LocalContext × Lean.Expr
  | 0, lctx, e => (lctx, e.consumeMData)
  | fuel + 1, lctx, eRaw =>
    match eRaw.consumeMData with
    | .lam vnm dom lbody bi =>
      let lfv : FVarId := { name := Name.mkNum `_lam_abs (seedBase * 64 + fuel) }
      let lctx' := lctx.mkLocalDecl lfv vnm dom bi
      peelAllNestedLambdas seedBase fuel lctx' (lbody.instantiate1 (mkFVar lfv))
    | .letE _ _ val body _ =>
      peelAllNestedLambdas seedBase fuel lctx (body.instantiate1 val)
    | other => (lctx, other)

private def isLeafAbsorbedByProbes (env : Environment) (coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (leaf : Lean.Expr) : Bool := Id.run do
  let mut uniqueCalls : List Lean.Expr := []
  for c in collectMaximalCoreCalls env coreConsts 20 leaf do
    if !c.hasLooseBVars && !uniqueCalls.contains c then
      uniqueCalls := c :: uniqueCalls
  for lamE in collectClosedCoreLambdas env coreConsts 20 leaf do
    if !uniqueCalls.contains lamE then
      uniqueCalls := lamE :: uniqueCalls
    -- `[R36-B-CRIT-04]` & `[R37-B-CRIT-02]`: Recursively open ALL nested `.lam`/`.letE` binders and probe inner core calls!
    let (lctxLam, openedBody) := peelAllNestedLambdas uniqueCalls.length 16 lctx lamE
    if openedBody != lamE.consumeMData then
      for ic in collectMaximalCoreCalls env coreConsts 16 openedBody do
        if !ic.hasLooseBVars then
          if let .ok icty := Kernel.check env lctxLam ic >>= Kernel.whnf env lctxLam then
            let iprobes := groundProbesForType env icty
            if iprobes.length >= 2 then
              let i0 := replaceExactSubexpr ic iprobes[0]! 24 openedBody
              let iTail := iprobes.tail!.map (fun p => replaceExactSubexpr ic p 24 openedBody)
              if iTail.all (fun ei => match Kernel.isDefEq env lctxLam i0 ei with | .ok true => true | _ => false) then
                return true
  let mut multiChoices : List (Lean.Expr × List Lean.Expr) := []
  let mut allCallPairs : List (Lean.Expr × (Lean.Expr × Lean.Expr)) := []
  for bcall in uniqueCalls do
    if let .ok bty := Kernel.check env lctx bcall >>= Kernel.whnf env lctx then
      let probes := groundProbesForType env bty
      if probes.length >= 2 then
        let insts := probes.map (fun p => replaceExactSubexpr bcall p 32 leaf)
        if insts.all (isLeafDefTrivial env lctx) then
          return true
        let e0 := insts[0]!
        if insts.tail!.all (fun ei => match Kernel.isDefEq env lctx e0 ei with | .ok true => true | _ => false) then
          return true
        if multiChoices.length < 4 then
          multiChoices := (bcall, probes.take 2) :: multiChoices
        allCallPairs := allCallPairs ++ [(bcall, (probes[0]!, probes.getLast!))]
  if multiChoices.length >= 2 then
    let combos := cartesianProbeAssignments multiChoices
    if !combos.isEmpty && combos.all (fun asgn => isLeafDefTrivial env lctx (applyProbeAssignment asgn leaf)) then
      return true
  -- Closed-world joint call/lambda + `lctx`-`FVar` sweep (`[CRIT-L-R7-02]`, `[CRIT-L-R8-02]`, `[R8-CRIT-L-01]`):
  -- covers `.lam`-bound higher-order wrappers (`List.filter (fun x => ...) [b]`), arrow-typed `FVar`s, & `>= 5`-call tautologies!
  if !allCallPairs.isEmpty then
    let afterCalls0 := allCallPairs.foldl (fun cur (t, (p0, _)) => replaceExactSubexpr t p0 32 cur) leaf
    let mut remFVarPairs : List (FVarId × (Lean.Expr × Lean.Expr)) := []
    for declOpt in lctx.decls do
      if let some d := declOpt then
        if (d.userName.toString.splitOn "_clone").length == 1 && afterCalls0.containsFVar d.fvarId then
          let fps := groundProbesForType env d.type
          if fps.length >= 2 then
            remFVarPairs := remFVarPairs ++ [(d.fvarId, (fps[0]!, fps.getLast!))]
    let totalK := allCallPairs.length + remFVarPairs.length
    if totalK >= 2 && (!remFVarPairs.isEmpty || allCallPairs.length > 4) then
      let evalBitMask (useOnes : Nat → Bool) : Lean.Expr :=
        let withCalls := (List.range allCallPairs.length).foldl
          (fun cur idx =>
            let (t, (p0, p1)) := allCallPairs[idx]!
            replaceExactSubexpr t (if useOnes idx then p1 else p0) 32 cur)
          leaf
        (List.range remFVarPairs.length).foldl
          (fun cur j =>
            let (fv, (q0, q1)) := remFVarPairs[j]!
            cur.replaceFVar (mkFVar fv) (if useOnes (allCallPairs.length + j) then q1 else q0))
          withCalls
      if totalK <= 5 then
        let numMasks := 2 ^ totalK
        if (List.range numMasks).all (fun m => isLeafDefTrivial env lctx (evalBitMask (fun bit => (m / (2 ^ bit)) % 2 == 1))) then
          return true
      else
        let allZeroOk := isLeafDefTrivial env lctx (evalBitMask (fun _ => false))
        let allOneOk := isLeafDefTrivial env lctx (evalBitMask (fun _ => true))
        let oneHotOk := (List.range totalK).all fun k =>
          isLeafDefTrivial env lctx (evalBitMask (fun bit => bit == k)) &&
          isLeafDefTrivial env lctx (evalBitMask (fun bit => bit != k))
        if allZeroOk && allOneOk && oneHotOk then
          return true
  return false

private def isBareObjFVarOrProj (objFVars : List FVarId) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, xRaw =>
    let x := stripIdentityWrappers 6 xRaw
    match x with
    | .fvar fv => objFVars.contains fv
    | .proj _ _ s => isBareObjFVarOrProj objFVars fuel s
    | _ => false

private def peelSameCtorsWhnf (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → Lean.Expr → List (Lean.Expr × Lean.Expr)
  | 0, l, r => [(l.consumeMData, r.consumeMData)]
  | fuel + 1, lRaw, rRaw =>
    let l := match Kernel.whnf env lctx lRaw with | .ok w => w.consumeMData | .error _ => lRaw.consumeMData
    let r := match Kernel.whnf env lctx rRaw with | .ok w => w.consumeMData | .error _ => rRaw.consumeMData
    let base := [(l, r)]
    -- Also cancel shared `List.append` / `HAppend.hAppend` prefix or suffix (`encode n ++ rem = [0] ++ rem` -> `(encode n, [0])`)!
    let appCancel : List (Lean.Expr × Lean.Expr) :=
      if (lRaw.consumeMData.getAppFn.isConstOf ``HAppend.hAppend || lRaw.consumeMData.getAppFn.isConstOf ``List.append) &&
         (rRaw.consumeMData.getAppFn.isConstOf ``HAppend.hAppend || rRaw.consumeMData.getAppFn.isConstOf ``List.append) &&
         lRaw.consumeMData.getAppArgs.size >= 2 && rRaw.consumeMData.getAppArgs.size >= 2 then
        let la := lRaw.consumeMData.getAppArgs
        let ra := rRaw.consumeMData.getAppArgs
        let l1 := la[la.size - 2]!
        let l2 := la[la.size - 1]!
        let r1 := ra[ra.size - 2]!
        let r2 := ra[ra.size - 1]!
        (if l2 == r2 then peelSameCtorsWhnf env lctx fuel l1 r1 else []) ++
        (if l1 == r1 then peelSameCtorsWhnf env lctx fuel l2 r2 else [])
      else []
    let ctorPeeled : List (Lean.Expr × Lean.Expr) :=
      match l.getAppFn, r.getAppFn with
      | .const c1 _, .const c2 _ =>
        if c1 == c2 then
          match env.find? c1 with
          | some (.ctorInfo cv) =>
            let la := l.getAppArgs
            let ra := r.getAppArgs
            if la.size == ra.size && cv.numParams <= la.size then
              (List.range (la.size - cv.numParams)).foldl
                (fun acc off =>
                  let idx := cv.numParams + off
                  peelSameCtorsWhnf env lctx fuel la[idx]! ra[idx]! ++ acc)
                base
            else base
          | _ => base
        else base
      | _, _ => base
    appCancel ++ ctorPeeled

private def isSemanticIdentityOfObjFVar (env : Environment) (lctx : LocalContext)
    (objFVars : List FVarId) (u : Lean.Expr) : Bool :=
  objFVars.any fun fv =>
    u.containsFVar fv &&
    match lctx.find? fv with
    | some decl =>
      let ws := (groundProbesForType env decl.type).take 2
      ws.length >= 2 && ws.all fun w =>
        match Kernel.isDefEq env lctx (u.replaceFVar (mkFVar fv) w) w with
        | .ok true => true
        | _ => false
    | none => false

private def hasPinnedObjFVarPremise (env : Environment) (lctx : LocalContext) (objFVars : List FVarId) :
    Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, pRaw =>
    let atoms := decomposeBoolPremiseAtoms 8 pRaw
    let hasAnyLctxFv (x : Lean.Expr) : Bool :=
      lctx.decls.toList.filterMap id |>.any (fun d => x.containsFVar d.fvarId)
    let checkNonBoolPair (u v : Lean.Expr) : Bool :=
      isBareObjFVarOrProj objFVars 8 u || isBareObjFVarOrProj objFVars 8 v ||
      isSemanticIdentityOfObjFVar env lctx objFVars u ||
      isSemanticIdentityOfObjFVar env lctx objFVars v ||
      ((objFVars.any u.containsFVar) && !hasAnyLctxFv v) ||
      ((objFVars.any v.containsFVar) && !hasAnyLctxFv u)
    atoms.any fun aRaw =>
      let a := aRaw.consumeMData
      let fn := a.getAppFn
      let args := a.getAppArgs
      if fn.isConstOf ``And && args.size == 2 then
        hasPinnedObjFVarPremise env lctx objFVars fuel args[0]! ||
        hasPinnedObjFVarPremise env lctx objFVars fuel args[1]!
      else if fn.isConstOf ``Or && args.size == 2 then
        hasPinnedObjFVarPremise env lctx objFVars fuel args[0]! ||
        hasPinnedObjFVarPremise env lctx objFVars fuel args[1]!
      else if fn.isConstOf ``Eq && args.size == 3 then
        let eqTy := args[0]!.consumeMData
        let lhs := args[1]!.consumeMData
        let rhs := args[2]!.consumeMData
        if eqTy == mkConst ``Bool &&
           (rhs == mkConst ``Bool.true || lhs == mkConst ``Bool.true) then
          let bside := if rhs == mkConst ``Bool.true then lhs else rhs
          if bside.getAppFn.isConstOf ``BEq.beq && bside.getAppArgs.size == 4 then
            let bty := bside.getAppArgs[0]!.consumeMData
            (peelSameCtorsWhnf env lctx 8 bside.getAppArgs[2]! bside.getAppArgs[3]!).any fun (u, v) =>
              if bty == mkConst ``Bool then
                isBareObjFVarOrProj objFVars 8 u || isBareObjFVarOrProj objFVars 8 v ||
                isSemanticIdentityOfObjFVar env lctx objFVars u ||
                isSemanticIdentityOfObjFVar env lctx objFVars v
              else
                checkNonBoolPair u v
          else if bside.getAppFn.isConstOf ``List.isEmpty && bside.getAppArgs.size == 2 then
            objFVars.any bside.getAppArgs[1]!.containsFVar
          else
            let boolObjFVars := objFVars.filter fun fv =>
              match lctx.find? fv with
              | some d => d.type.consumeMData == mkConst ``Bool
              | none => false
            !boolObjFVars.isEmpty &&
            (peelSameCtorsWhnf env lctx 8 lhs rhs).any fun (u, v) =>
              isBareObjFVarOrProj boolObjFVars 8 u || isBareObjFVarOrProj boolObjFVars 8 v ||
              isSemanticIdentityOfObjFVar env lctx boolObjFVars u ||
              isSemanticIdentityOfObjFVar env lctx boolObjFVars v
        else
          (peelSameCtorsWhnf env lctx 8 lhs rhs).any fun (u, v) =>
            checkNonBoolPair u v
      else if (fn.isConstOf ``LE.le || fn.isConstOf ``Nat.le || fn.isConstOf ``GE.ge) && args.size >= 2 then
        let rawL := args[args.size - 2]!.consumeMData
        let rawR := args[args.size - 1]!.consumeMData
        let (u, v) := if fn.isConstOf ``GE.ge then (rawR, rawL) else (rawL, rawR)
        (objFVars.any u.containsFVar) &&
        (match extractNatGroundLit? 8 v with | some k => k <= 1 | none => false)
      else if (fn.isConstOf ``LT.lt || fn.isConstOf ``Nat.lt || fn.isConstOf ``GT.gt) && args.size >= 2 then
        let rawL := args[args.size - 2]!.consumeMData
        let rawR := args[args.size - 1]!.consumeMData
        let (u, v) := if fn.isConstOf ``GT.gt then (rawR, rawL) else (rawL, rawR)
        (objFVars.any u.containsFVar) &&
        (match extractNatGroundLit? 8 v with | some k => k <= 2 | none => false)
      else false

/-- Fail-closed 4-rule premise allowlist (`[R12-CRIT-L-01]`, `[R12-CRIT-L-02]`):
    every atomic premise in a `BabelJs` specification must be:
    (1) a `BabelJs.Validator` / `claimOriginSlot` / arrow-`FVar` gate equated to `true`/`false`/`none`/`some <FVar>`,
    (2) a distinct bare-`FVar` disequality `fv1 ≠ fv2` (`originA ≠ originB`),
    (3) a `List.Mem` membership `fv ∈ ...` (`f ∈ declaredFns`, `hp ∈ hostileProbes`), or
    (4) an overlong `UInt8`-only `< 255` bound (`T14` Conjunct 2). -/
private def isKernelStructProjFn (env : Environment) (cnm : Name) : Bool :=
  (`BabelJs).isPrefixOf cnm &&
  match env.find? cnm with
  | some (.defnInfo dv) =>
    match dv.value.consumeMData with
    | .lam _ _ b _ =>
      match b.consumeMData with
      | .proj tn _ inner => (`BabelJs).isPrefixOf tn && inner.consumeMData == .bvar 0
      | _ => false
    | _ => false
  | _ => false

private def isPurePremiseArg (_env : Environment) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | _ + 1, aRaw =>
    let a := aRaw.consumeMData
    match a with
    | .fvar _ => true
    | _ =>
      match a.getAppFn with
      | .const cnm _ =>
        let aa := a.getAppArgs
        if (cnm == ``Option.none && aa.size == 1) ||
           (cnm == ``List.nil && aa.size == 1) ||
           ((cnm == `BabelJs.JsUnit.rawBytes ||
             cnm == `BabelJs.Cpp20OriginUnit.rawBytes ||
             cnm == `BabelJs.CSharp13OriginUnit.rawBytes) &&
            aa.size == 1 && aa[0]!.consumeMData.isFVar) then
          true
        else if ((cnm == `BabelJs.JsExpr.bit || cnm == `BabelJs.MirExpr.mirBit) && aa.size == 3) ||
                ((cnm == `BabelJs.CppExpr.cppBitIntrinsic || cnm == `BabelJs.CsExpr.csJsRtBit) && aa.size == 4) then
          let fvs : List FVarId := aa.toList.filterMap fun x =>
            match x.consumeMData with | .fvar id => some id | _ => none
          fvs.length == aa.size &&
          (fvs.foldl (fun acc id => if acc.contains id then acc else id :: acc) []).length == fvs.length
        else false
      | _ => false

private def isBareProjChain (env : Environment) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, xRaw =>
    let x := xRaw.consumeMData
    match x with
    | .fvar _ => true
    | .proj tn idx s =>
      (`BabelJs).isPrefixOf tn &&
      !((tn == `BabelJs.Cpp20Unit || tn == `BabelJs.CSharp13Unit) && idx == 3) &&
      isBareProjChain env fuel s
    | _ =>
      match x.getAppFn with
      | .const pnm _ =>
        isKernelStructProjFn env pnm &&
        pnm != `BabelJs.Cpp20Unit.commentSpoofedSymbols &&
        pnm != `BabelJs.CSharp13Unit.commentSpoofedSymbols &&
        x.getAppArgs.size == 1 && isBareProjChain env fuel x.getAppArgs[0]!
      | _ => false

private def isAllowedMemRhs (env : Environment) (rhsRaw : Lean.Expr) : Bool :=
  let r := rhsRaw.consumeMData
  r == mkConst `BabelJs.hostileProbes ||
  r == mkConst `BabelJs.VerifierFault.all ||
  isBareProjChain env 8 r

private def isDisallowedPremiseAtom (env : Environment) (_validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, pRaw =>
    let p := pRaw.consumeMData
    let fn := p.getAppFn
    let args := p.getAppArgs
    if fn.isConstOf ``And && args.size == 2 then
      isDisallowedPremiseAtom env _validatorConsts lctx fuel args[0]! ||
      isDisallowedPremiseAtom env _validatorConsts lctx fuel args[1]!
    else if fn.isConstOf ``Eq && args.size == 3 then
      let lhs := args[1]!.consumeMData
      let rhs := args[2]!.consumeMData
      let allowedTopGateConsts : List Name := [
        `BabelJs.validateInvisibleGate,
        `BabelJs.checkStmtsFourWay,
        `BabelJs.checkNumCorresponding,
        `BabelJs.checkExprFourWay,
        `BabelJs.validateStringLiteralsGate,
        `BabelJs.verifyConversionBundle,
        `BabelJs.reverseCppChecked,
        `BabelJs.reverseCsChecked,
        `BabelJs.claimOriginSlot,
        `BabelJs.verifyPasteBackBundle,
        `BabelJs.verifyTargetOriginPair,
        `BabelJs.reverseJsToTargetChecked,
        `BabelJs.checkFpContractOff
      ]
      let isAllowedGatePair (callE valE : Lean.Expr) : Bool :=
        let cargs := callE.getAppArgs
        let bareFvs : List FVarId := cargs.toList.filterMap fun x =>
          match x.consumeMData with | .fvar id => some id | _ => none
        let distinctBareFvs :=
          (bareFvs.foldl (fun acc id => if acc.contains id then acc else id :: acc) []).length == bareFvs.length
        let callArgsOk := distinctBareFvs && cargs.all (isPurePremiseArg env 8)
        let isAllowedConstGateRhs : Bool :=
          valE == mkConst ``Bool.true || valE == mkConst ``Bool.false ||
          valE.getAppFn.isConstOf ``Option.none ||
          (valE.getAppFn.isConstOf ``Option.some && valE.getAppArgs.size == 2 &&
           (match valE.getAppArgs[1]!.consumeMData with
            | .fvar outFv => !(cargs.any (·.containsFVar outFv))
            | _ => false))
        callArgsOk &&
        match callE.getAppFn with
        | .const cnm _ =>
          !cargs.isEmpty && allowedTopGateConsts.contains cnm && isAllowedConstGateRhs
        | .fvar fv =>
          cargs.size == 1 &&
          (match lctx.find? fv with | some d => d.type.consumeMData.isForall | none => false) &&
          (let a0 := cargs[0]!.consumeMData
           (a0.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes && a0.getAppArgs.size == 1 &&
            a0.getAppArgs[0]!.consumeMData.isFVar &&
            valE.getAppFn.isConstOf ``Option.some && valE.getAppArgs.size == 2 &&
            valE.getAppArgs[1]!.consumeMData == a0.getAppArgs[0]!.consumeMData) ||
           ((a0.getAppFn.isConstOf `BabelJs.Cpp20OriginUnit.rawBytes ||
             a0.getAppFn.isConstOf `BabelJs.CSharp13OriginUnit.rawBytes) &&
            a0.getAppArgs.size == 1 && a0.getAppArgs[0]!.consumeMData.isFVar &&
            valE.getAppFn.isConstOf ``Option.some && valE.getAppArgs.size == 2 &&
            valE.getAppArgs[1]!.consumeMData.isFVar &&
            valE.getAppArgs[1]!.consumeMData != a0.getAppArgs[0]!.consumeMData))
        | _ => false
      !(isAllowedGatePair lhs rhs || isAllowedGatePair rhs lhs)
    else if fn.isConstOf ``Ne && args.size == 3 then
      match args[1]!.consumeMData, args[2]!.consumeMData with
      | .fvar fv1, .fvar fv2 => fv1 == fv2
      | _, _ => true
    else if fn.isConstOf ``Not && args.size == 1 then
      let sub := args[0]!.consumeMData
      if sub.getAppFn.isConstOf ``Eq && sub.getAppArgs.size == 3 then
        match sub.getAppArgs[1]!.consumeMData, sub.getAppArgs[2]!.consumeMData with
        | .fvar fv1, .fvar fv2 => fv1 == fv2
        | _, _ => true
      else true
    else if (fn.isConstOf ``LT.lt || fn.isConstOf ``Nat.lt) && args.size >= 2 then
      let u := args[args.size - 2]!.consumeMData
      let v := args[args.size - 1]!.consumeMData
      let allDecls := lctx.decls.toList.filterMap id |>.filter (fun d => (d.userName.toString.splitOn "_clone").length == 1)
      let hitDecls := allDecls.filter (fun d => u.containsFVar d.fvarId)
      !(extractNatGroundLit? 8 v == some 255 && !hitDecls.isEmpty &&
        hitDecls.all (fun d => d.type.consumeMData == mkConst ``UInt8))
    else if fn.isConstOf ``Membership.mem && args.size == 5 then
      let inst := args[2]!.consumeMData
      let a1 := args[3]!.consumeMData
      let a2 := args[4]!.consumeMData
      !(inst.getAppFn.isConstOf ``List.instMembership && inst.getAppArgs.size == 1 &&
        a2.isFVar && isAllowedMemRhs env a1)
    else if fn.isConstOf ``List.Mem && args.size == 3 then
      !(args[1]!.consumeMData.isFVar && isAllowedMemRhs env args[2]!)
    else true

private def mentionsSampleFixtureConst (e : Lean.Expr) : Bool :=
  let used := e.getUsedConstants
  [`BabelJs.sampleControlJs, `BabelJs.sampleControlBundle, `BabelJs.samplePasteBackBundle,
   `BabelJs.sampleTargetOriginPair, `BabelJs.sampleFoldedTargetOriginPair,
   `BabelJs.sampleUnfoldedJs, `BabelJs.sampleFoldedJs].any used.contains

/-- Post-premise binder-liveness check: peels `.letE` and `Prop`-domain `.forallE` premises BEFORE
    testing `defIgnoreFVar`, defeating `∀ b, (P(b) → Q1) ∧ (P(b) → Q2)` premise-only drops! -/
private def isBinderLivePostPremise (env : Environment) (lctx : LocalContext)
    (fv1 fv2 : FVarId) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e' := e.consumeMData
    match e' with
    | .letE _ _ val body _ =>
      isBinderLivePostPremise env lctx fv1 fv2 fuel (body.instantiate1 val)
    | .forallE nm dom body bi =>
      let subFv : FVarId := { name := Name.mkNum `_lpfv (fuel * 4) }
      let lctx' := lctx.mkLocalDecl subFv nm dom bi
      isBinderLivePostPremise env lctx' fv1 fv2 fuel (body.instantiate1 (mkFVar subFv))
    | _ =>
      if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[0]! ||
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[1]!
      else if e'.getAppFn.isConstOf ``Or && e'.getAppArgs.size == 2 then
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[0]! &&
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[1]!
      else if e'.getAppFn.isConstOf ``Iff && e'.getAppArgs.size == 2 then
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[0]! ||
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[1]!
      else if (e'.getAppFn.isConstOf ``ite || e'.getAppFn.isConstOf ``dite) && e'.getAppArgs.size == 5 then
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[3]! &&
        isBinderLivePostPremise env lctx fv1 fv2 fuel e'.getAppArgs[4]!
      else if e'.getAppFn.isConstOf ``Exists && e'.getAppArgs.size == 2 then
        match e'.getAppArgs[1]!.consumeMData with
        | .lam vnm dom lbody bi =>
          let subFv : FVarId := { name := Name.mkNum `_lpfv (fuel * 4 + 1) }
          let lctx' := lctx.mkLocalDecl subFv vnm dom bi
          isBinderLivePostPremise env lctx' fv1 fv2 fuel (lbody.instantiate1 (mkFVar subFv))
        | _ => false
      else
        !defIgnoreFVar env lctx fv1 fv2 e'

private def peelNestedExistsBody : Nat → Lean.Expr → Lean.Expr
  | 0, ex => ex
  | k + 1, exRaw =>
    let ex := exRaw.consumeMData
    if ex.getAppFn.isConstOf ``Exists && ex.getAppArgs.size == 2 then
      match ex.getAppArgs[1]!.consumeMData with
      | .lam _ _ subBody _ =>
        let subFv : FVarId := { name := Name.mkNum `_exanchor (k + 1) }
        peelNestedExistsBody k (subBody.instantiate1 (mkFVar subFv))
      | _ => ex
    else ex

private def countPiBinders : Nat → Lean.Expr → Nat
  | 0, _ => 0
  | fuel + 1, .forallE _ _ b _ => 1 + countPiBinders fuel b
  | _, _ => 0

private def hasUnderAppliedGateInExpr (env : Environment) (validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    let fn := e.getAppFn
    let args := e.getAppArgs
    let headUnder : Bool :=
      match fn with
      | .const cnm _ =>
        (validatorConsts.contains cnm || cnm == `BabelJs.claimOriginSlot) &&
        (match env.find? cnm with
         | some ci => args.size < countPiBinders 16 ci.type.consumeMData
         | none => false)
      | .fvar fv =>
        match lctx.find? fv with
        | some d =>
          let dty := d.type.consumeMData
          dty.isForall && args.size < countPiBinders 16 dty
        | none => false
      | _ => false
    if headUnder then true
    else
      match e with
      | .app .. =>
        let isRevTarget := fn.isConstOf `BabelJs.reverseJsToTargetChecked && args.size == 3
        (List.range args.size).any fun idx =>
          if isRevTarget && idx == 1 && args[idx]!.consumeMData.isFVar then false
          else hasUnderAppliedGateInExpr env validatorConsts lctx fuel args[idx]!
      | .forallE _ d b _ =>
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel d ||
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel b
      | .lam _ d b _ =>
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel d ||
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel b
      | .letE _ t v b _ =>
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel t ||
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel v ||
        hasUnderAppliedGateInExpr env validatorConsts lctx fuel b
      | .proj _ _ s => hasUnderAppliedGateInExpr env validatorConsts lctx fuel s
      | _ => false

private def transitivelyMentionsConst (env : Environment) (_maxHops : Nat) (start goal : Name) : Bool := Id.run do
  if start == goal then return true
  let mut work : List Name := [start]
  let mut visited : Std.HashSet Name := {}
  let mut fuel : Nat := 4096
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | cur :: rest =>
      work := rest
      if cur == goal then return true
      if visited.contains cur then continue
      visited := visited.insert cur
      if let some ci := env.find? cur then
        for next in ci.getUsedConstantsAsSet do
          if next == goal then return true
          if !visited.contains next && (`BabelJs).isPrefixOf (unwrapPrivateInLibrary `BabelJs 8 next) then
            work := next :: work
  return false

private def isDerivedOrPrivateBabelConst (nm : Name) : Bool :=
  let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
  if !(`BabelJs).isPrefixOf uNm then false
  else if isPrivateName nm then true
  else
    match uNm with
    | .str _ s =>
      s.startsWith "inst" || s.startsWith "decEq" || s.startsWith "repr" ||
      s == "sizeOf" || s.endsWith "_inj" || s == "inj" || s == "injEq" ||
      s == "ctorIdx" || s == "toCtorIdx" || s == "beq" ||
      s == "noConfusion" || s == "noConfusionType"
    | .num _ _ => true
    | _ => false

private def evalEngineFamily? (nm : Name) : Option Nat :=
  if [`BabelJs.evalJsExpr, `BabelJs.evalJsStmts, `BabelJs.evalJsUnit].contains nm then
    some 0
  else if [`BabelJs.evalMirExpr, `BabelJs.evalMirStmts, `BabelJs.evalMirUnit, `BabelJs.evalMirPipeline].contains nm then
    some 1
  else if [`BabelJs.evalCppExpr, `BabelJs.evalCppStmts, `BabelJs.evalCpp20Unit, `BabelJs.evalCppPipeline].contains nm then
    some 2
  else if [`BabelJs.evalCsExpr, `BabelJs.evalCsStmts, `BabelJs.evalCSharp13Unit, `BabelJs.evalCsPipeline].contains nm then
    some 3
  else
    none

private def isValidCanonicalEvalCall? (xRaw : Lean.Expr) : Option (Nat × Bool × Lean.Expr) :=
  let x := xRaw.consumeMData
  let isVar (e : Lean.Expr) : Bool := e.consumeMData.isFVar || e.consumeMData.isBVar
  let isEmptyList (e : Lean.Expr) : Bool :=
    let ec := e.consumeMData
    ec.getAppFn.isConstOf ``List.nil && ec.getAppArgs.size == 1
  let isZeroEnv (e : Lean.Expr) : Bool :=
    let ec := e.consumeMData
    ec.getAppFn.isConstOf `BabelJs.EvalEnv.mk && ec.getAppArgs.size == 2 &&
    ec.getAppArgs.all fun a =>
      let ac := a.consumeMData
      ac.getAppFn.isConstOf `BabelJs.JsNum.finite && ac.getAppArgs.size == 1 &&
      extractIntGroundLit? 8 ac.getAppArgs[0]! == some 0
  let isValidExprSubj (fn : Name) (subjRaw : Lean.Expr) : Bool :=
    let s := subjRaw.consumeMData
    if isVar s then true
    else
      let sfn := s.getAppFn
      let sa := s.getAppArgs
      if fn == `BabelJs.evalJsExpr then
        sfn.isConstOf `BabelJs.JsExpr.bit && sa.size == 3 && sa.all isVar
      else if fn == `BabelJs.evalMirExpr then
        (sfn.isConstOf `BabelJs.MirExpr.mirLit && sa.size == 1 && isVar sa[0]!) ||
        (sfn.isConstOf `BabelJs.MirExpr.mirBit && sa.size == 3 && sa.all isVar)
      else if fn == `BabelJs.evalCppExpr then
        (sfn.isConstOf `BabelJs.CppExpr.cppNum && sa.size == 2 && sa.all isVar) ||
        (sfn.isConstOf `BabelJs.CppExpr.cppBitIntrinsic && sa.size == 4 && sa.all isVar)
      else if fn == `BabelJs.evalCsExpr then
        (sfn.isConstOf `BabelJs.CsExpr.csNum && sa.size == 2 && sa.all isVar) ||
        (sfn.isConstOf `BabelJs.CsExpr.csJsRtBit && sa.size == 4 && sa.all isVar)
      else false
  let isValidUnitSubj (fn : Name) (subjRaw : Lean.Expr) : Bool :=
    let s := subjRaw.consumeMData
    if isVar s then true
    else
      match s with
      | .proj `BabelJs.ConversionBundle idx base =>
        isVar base &&
        ((fn == `BabelJs.evalJsUnit && idx == 0) ||
         (fn == `BabelJs.evalMirUnit && idx == 1) ||
         (fn == `BabelJs.evalCpp20Unit && idx == 2) ||
         (fn == `BabelJs.evalCSharp13Unit && idx == 3))
      | .proj `BabelJs.PasteBackBundle idx base =>
        isVar base &&
        ((fn == `BabelJs.evalCpp20Unit && idx == 0) ||
         (fn == `BabelJs.evalCSharp13Unit && idx == 1) ||
         (fn == `BabelJs.evalJsUnit && idx == 2))
      | .proj `BabelJs.Cpp20OriginUnit 2 inner =>
        (match inner.consumeMData with
         | .proj `BabelJs.TargetOriginPairBundle 0 base => isVar base && fn == `BabelJs.evalCpp20Unit
         | _ => false)
      | .proj `BabelJs.CSharp13OriginUnit 2 inner =>
        (match inner.consumeMData with
         | .proj `BabelJs.TargetOriginPairBundle 1 base => isVar base && fn == `BabelJs.evalCSharp13Unit
         | _ => false)
      | .proj `BabelJs.CoupledJsFromTarget 0 inner =>
        (match inner.consumeMData with
         | .proj `BabelJs.TargetOriginPairBundle idx base =>
           isVar base && fn == `BabelJs.evalJsUnit && (idx == 2 || idx == 3)
         | _ => false)
      | _ =>
        if s.getAppArgs.size == 1 && isVar s.getAppArgs[0]! then
          match s.getAppFn with
          | .const pnm _ =>
            (fn == `BabelJs.evalJsUnit && (pnm == `BabelJs.ConversionBundle.jsUnit || pnm == `BabelJs.PasteBackBundle.decompiledJs)) ||
            (fn == `BabelJs.evalMirUnit && pnm == `BabelJs.ConversionBundle.mirUnit) ||
            (fn == `BabelJs.evalCpp20Unit && (pnm == `BabelJs.ConversionBundle.cppUnit || pnm == `BabelJs.PasteBackBundle.authoredCpp)) ||
            (fn == `BabelJs.evalCSharp13Unit && (pnm == `BabelJs.ConversionBundle.csUnit || pnm == `BabelJs.PasteBackBundle.authoredCs))
          | _ => false
        else if s.getAppArgs.size == 1 && s.getAppArgs[0]!.consumeMData.getAppArgs.size == 1 &&
                isVar s.getAppArgs[0]!.consumeMData.getAppArgs[0]! then
          match s.getAppFn, s.getAppArgs[0]!.consumeMData.getAppFn with
          | .const outerNm _, .const innerNm _ =>
            (fn == `BabelJs.evalCpp20Unit && outerNm == `BabelJs.Cpp20OriginUnit.unit && innerNm == `BabelJs.TargetOriginPairBundle.origCpp) ||
            (fn == `BabelJs.evalCSharp13Unit && outerNm == `BabelJs.CSharp13OriginUnit.unit && innerNm == `BabelJs.TargetOriginPairBundle.origCs) ||
            (fn == `BabelJs.evalJsUnit && outerNm == `BabelJs.CoupledJsFromTarget.liveJs &&
              (innerNm == `BabelJs.TargetOriginPairBundle.jsFromCpp || innerNm == `BabelJs.TargetOriginPairBundle.jsFromCs))
          | _, _ => false
        else false
  match x.getAppFn with
  | .const fn _ =>
    let args := x.getAppArgs
    match evalEngineFamily? fn with
    | none => none
    | some fam =>
      if [`BabelJs.evalMirPipeline, `BabelJs.evalCppPipeline, `BabelJs.evalCsPipeline].contains fn then
        if args.size == 2 && isVar args[0]! then
          let pipeArg := args[1]!.consumeMData
          let pa := pipeArg.getAppArgs
          if pipeArg.getAppFn.isConstOf `BabelJs.runVerifiedPipeline && pa.size == 2 &&
             isVar pa[0]! && isVar pa[1]! && pa[0]!.consumeMData != pa[1]!.consumeMData then
            some (fam, true, args[0]!.consumeMData)
          else none
        else none
      else if [`BabelJs.evalJsUnit, `BabelJs.evalMirUnit, `BabelJs.evalCpp20Unit, `BabelJs.evalCSharp13Unit].contains fn then
        if args.size == 2 && isVar args[0]! && isValidUnitSubj fn args[1]! then
          some (fam, false, args[0]!.consumeMData)
        else none
      else if [`BabelJs.evalJsStmts, `BabelJs.evalMirStmts, `BabelJs.evalCppStmts, `BabelJs.evalCsStmts].contains fn then
        if args.size == 4 && isVar args[0]! && isEmptyList args[1]! && isEmptyList args[2]! && isVar args[3]! then
          some (fam, false, args[0]!.consumeMData)
        else none
      else if [`BabelJs.evalJsExpr, `BabelJs.evalMirExpr, `BabelJs.evalCppExpr, `BabelJs.evalCsExpr].contains fn then
        let sfn := args[2]!.consumeMData.getAppFn
        let isLitSubj :=
          sfn.isConstOf `BabelJs.MirExpr.mirLit ||
          sfn.isConstOf `BabelJs.CppExpr.cppNum ||
          sfn.isConstOf `BabelJs.CsExpr.csNum
        if args.size == 3 && (isVar args[0]! || (isZeroEnv args[0]! && isLitSubj)) &&
           isEmptyList args[1]! && isValidExprSubj fn args[2]! then
          some (fam, false, args[0]!.consumeMData)
        else none
      else none
  | _ => none

/-- Classify a universal evaluator equality leaf (`[R22-A-CRIT-01]`, `[R22-CRIT-L-01]`, `[R26-A-CRIT-01]`):
    returns `some (targetFam, isNvp, isValLit, isPipe)` ONLY when `eRaw` uses canonical subject arguments
    and `ExprRes.val v` does NOT self-echo a binder inside the target literal subject! -/
private def classifyUnivEvalEqLeaf? (eRaw : Lean.Expr) : Option (Nat × Bool × Bool × Bool) :=
  let e := eRaw.consumeMData
  if !(e.getAppFn.isConstOf ``Eq && e.getAppArgs.size == 3) then none
  else
    let lhs := e.getAppArgs[1]!.consumeMData
    let rhs := e.getAppArgs[2]!.consumeMData
    let isValVarDisjointFromSubj (valSide evalSide : Lean.Expr) : Bool :=
      if valSide.getAppFn.isConstOf `BabelJs.ExprRes.val && valSide.getAppArgs.size == 1 then
        let vv := valSide.getAppArgs[0]!.consumeMData
        (vv.isFVar || vv.isBVar) &&
        !(evalSide.getAppArgs.size == 3 &&
          evalSide.getAppArgs[2]!.consumeMData.getAppArgs.any (fun a => a.consumeMData == vv))
      else false
    match isValidCanonicalEvalCall? lhs, isValidCanonicalEvalCall? rhs with
    | some (fL, pL, envL), some (fR, pR, envR) =>
      if envL != envR then none
      else if fL == 0 && fR != 0 && !pL then some (fR, false, false, pR)
      else if fR == 0 && fL != 0 && !pR then some (fL, false, false, pL)
      else none
    | some (fL, false, _), none =>
      if fL != 0 && isValVarDisjointFromSubj rhs lhs then some (fL, false, true, false) else none
    | none, some (fR, false, _) =>
      if fR != 0 && isValVarDisjointFromSubj lhs rhs then some (fR, false, true, false) else none
    | none, none =>
      if lhs.getAppFn.isConstOf `BabelJs.nonVacuousProgress && lhs.getAppArgs.size == 1 &&
         rhs.getAppFn.isConstOf `BabelJs.nonVacuousProgress && rhs.getAppArgs.size == 1 then
        match isValidCanonicalEvalCall? lhs.getAppArgs[0]!, isValidCanonicalEvalCall? rhs.getAppArgs[0]! with
        | some (fL, false, envL), some (fR, false, envR) =>
          if envL != envR then none
          else if fL == 0 && fR != 0 then some (fR, true, false, false)
          else if fR == 0 && fL != 0 then some (fL, true, false, false)
          else none
        | _, _ => none
      else none
    | _, _ => none

private def hasInvalidUnivEvalLeaf (env : Environment) (eRaw : Lean.Expr) : Bool :=
  let allEvalHeads : List Name := [
    `BabelJs.evalJsExpr, `BabelJs.evalJsStmts, `BabelJs.evalJsUnit,
    `BabelJs.evalMirExpr, `BabelJs.evalMirStmts, `BabelJs.evalMirUnit, `BabelJs.evalMirPipeline,
    `BabelJs.evalCppExpr, `BabelJs.evalCppStmts, `BabelJs.evalCpp20Unit, `BabelJs.evalCppPipeline,
    `BabelJs.evalCsExpr, `BabelJs.evalCsStmts, `BabelJs.evalCSharp13Unit, `BabelJs.evalCsPipeline
  ]
  let used := eRaw.getUsedConstants
  let hasForbiddenBranchInEval :=
    used.contains ``cond || used.contains ``ite || used.contains ``dite ||
    used.any (fun u => isCasesOnRecursor env u || Meta.isMatcherCore env u)
  let hasIndirectEvalWrapper := used.any fun u =>
    (`BabelJs).isPrefixOf (unwrapPrivateInLibrary `BabelJs 8 u) &&
    !allEvalHeads.contains u &&
    allEvalHeads.any (transitivelyMentionsConst env 20 u)
  let mentionsDirectEval := used.any allEvalHeads.contains
  let mentionsNvp := used.contains `BabelJs.nonVacuousProgress
  if hasIndirectEvalWrapper then true
  else if mentionsDirectEval || mentionsNvp then
    hasForbiddenBranchInEval || (classifyUnivEvalEqLeaf? eRaw).isNone
  else false

private def collectNormSpecAtomicLeaves : Nat → Bool → Bool → Lean.Expr → List (Bool × Bool × Lean.Expr)
  | 0, _, _, _ => []
  | fuel + 1, underU, topSpine, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .letE _ _ v b _ => collectNormSpecAtomicLeaves fuel underU topSpine (b.instantiate1 v)
    | .forallE _ d b _ =>
      let isImp := !b.hasLooseBVar 0 &&
        (d.consumeMData.getAppFn.isConstOf ``Eq || d.consumeMData.getAppFn.isConstOf ``Ne ||
         d.consumeMData.getAppFn.isConstOf ``Not || d.consumeMData.getAppFn.isConstOf ``And ||
         d.consumeMData.getAppFn.isConstOf ``Membership.mem || d.consumeMData.getAppFn.isConstOf ``LT.lt)
      collectNormSpecAtomicLeaves fuel (underU || !isImp) topSpine b
    | _ =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      if fn.isConstOf ``And && args.size == 2 then
        collectNormSpecAtomicLeaves fuel underU topSpine args[0]! ++
        collectNormSpecAtomicLeaves fuel underU topSpine args[1]!
      else if (fn.isConstOf ``Or || fn.isConstOf ``Iff) && args.size == 2 then
        collectNormSpecAtomicLeaves fuel underU false args[0]! ++
        collectNormSpecAtomicLeaves fuel underU false args[1]!
      else if (fn.isConstOf ``ite || fn.isConstOf ``dite) && args.size == 5 then
        collectNormSpecAtomicLeaves fuel underU false args[3]! ++
        collectNormSpecAtomicLeaves fuel underU false args[4]!
      else if fn.isConstOf ``Exists && args.size == 2 then
        match args[1]!.consumeMData with
        | .lam _ _ lb _ => collectNormSpecAtomicLeaves fuel underU false lb
        | _ => [(underU, false, e)]
      else
        [(underU, topSpine, e)]

private def exprHasStructProj (structNm : Name) (fieldIdx : Nat) (projFnNm : Name) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .proj sNm idx inner =>
      (sNm == structNm && idx == fieldIdx) || exprHasStructProj structNm fieldIdx projFnNm fuel inner
    | .const nm _ => nm == projFnNm
    | .app f a =>
      exprHasStructProj structNm fieldIdx projFnNm fuel f ||
      exprHasStructProj structNm fieldIdx projFnNm fuel a
    | .lam _ d b _ =>
      exprHasStructProj structNm fieldIdx projFnNm fuel d ||
      exprHasStructProj structNm fieldIdx projFnNm fuel b
    | .forallE _ d b _ =>
      exprHasStructProj structNm fieldIdx projFnNm fuel d ||
      exprHasStructProj structNm fieldIdx projFnNm fuel b
    | .letE _ t v b _ =>
      exprHasStructProj structNm fieldIdx projFnNm fuel t ||
      exprHasStructProj structNm fieldIdx projFnNm fuel v ||
      exprHasStructProj structNm fieldIdx projFnNm fuel b
    | _ => false

private def exprHasNatOrUIntLit (target : Nat) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match extractNatGroundLit? 8 e with
    | some n => n == target
    | none =>
      match extractUIntGroundLit? 8 e with
      | some n => n == target
      | none =>
        match e with
        | .app f a => exprHasNatOrUIntLit target fuel f || exprHasNatOrUIntLit target fuel a
        | .lam _ d b _ => exprHasNatOrUIntLit target fuel d || exprHasNatOrUIntLit target fuel b
        | .forallE _ d b _ => exprHasNatOrUIntLit target fuel d || exprHasNatOrUIntLit target fuel b
        | .letE _ t v b _ =>
          exprHasNatOrUIntLit target fuel t || exprHasNatOrUIntLit target fuel v || exprHasNatOrUIntLit target fuel b
        | .proj _ _ s => exprHasNatOrUIntLit target fuel s
        | _ => false

private def exprHasIntLit (target : Int) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match extractIntGroundLit? 8 e with
    | some v => v == target
    | none =>
      match e with
      | .app f a => exprHasIntLit target fuel f || exprHasIntLit target fuel a
      | .lam _ d b _ => exprHasIntLit target fuel d || exprHasIntLit target fuel b
      | .forallE _ d b _ => exprHasIntLit target fuel d || exprHasIntLit target fuel b
      | .letE _ t v b _ =>
        exprHasIntLit target fuel t || exprHasIntLit target fuel v || exprHasIntLit target fuel b
      | .proj _ _ s => exprHasIntLit target fuel s
      | _ => false

private def peelLeadingExistsBinders (baseSeed : Nat) :
    LocalContext → Nat → Lean.Expr → LocalContext × List (FVarId × Lean.Expr) × Lean.Expr
  | lctx, 0, e => (lctx, [], e.consumeMData)
  | lctx, fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    if e.getAppFn.isConstOf ``Exists && e.getAppArgs.size == 2 then
      match e.getAppArgs[1]!.consumeMData with
      | .lam vnm dom lbody bi =>
        let fv : FVarId := { name := Name.mkNum `_qex (baseSeed * 64 + fuel) }
        let lctx' := lctx.mkLocalDecl fv vnm dom bi
        let (lctxOut, rest, bodyOut) :=
          peelLeadingExistsBinders baseSeed lctx' fuel (lbody.instantiate1 (mkFVar fv))
        (lctxOut, (fv, dom.consumeMData) :: rest, bodyOut)
      | _ => (lctx, [], e)
    else (lctx, [], e)

private def peelLeadingForallBinders (env : Environment) (baseSeed : Nat) :
    LocalContext → Nat → Lean.Expr → LocalContext × List (FVarId × Lean.Expr) × List Lean.Expr × Lean.Expr
  | lctx, 0, e => (lctx, [], [], e.consumeMData)
  | lctx, fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .forallE nm dom body bi =>
      if !body.hasLooseBVar 0 && isPropValuedExpr env 12 dom then
        let premsHere := decomposeBoolPremiseAtoms 8 dom
        let (lctxOut, bnds, premsRest, bodyOut) :=
          peelLeadingForallBinders env baseSeed lctx fuel (body.lowerLooseBVars 1 1)
        (lctxOut, bnds, premsHere ++ premsRest, bodyOut)
      else
        let fv : FVarId := { name := Name.mkNum `_qfa (baseSeed * 64 + fuel) }
        let lctx' := lctx.mkLocalDecl fv nm dom bi
        let (lctxOut, bnds, premsRest, bodyOut) :=
          peelLeadingForallBinders env baseSeed lctx' fuel (body.instantiate1 (mkFVar fv))
        (lctxOut, (fv, dom.consumeMData) :: bnds, premsRest, bodyOut)
    | _ => (lctx, [], [], e)

private def buildTypeMatchedBijections :
    Nat → List (FVarId × Lean.Expr) → List (FVarId × Lean.Expr) → List (List (FVarId × Lean.Expr))
  | 0, _, _ => []
  | _, [], [] => [[]]
  | _, [], _ :: _ => []
  | _, _ :: _, [] => []
  | fuel + 1, (fv2, dom2) :: rest2, avail1 =>
    let indexed := (List.range avail1.length).filterMap fun idx =>
      let (fv1, dom1) := avail1[idx]!
      if dom1 == dom2 then some (idx, fv1) else none
    let raw := indexed.foldl (fun acc (idx, fv1) =>
      let rem1 := avail1.eraseIdx idx
      let tails := buildTypeMatchedBijections fuel rest2 rem1
      acc ++ tails.map (fun tl => (fv2, mkFVar fv1) :: tl)) []
    raw.take 256

private def substFVarMapping (m : List (FVarId × Lean.Expr)) (e : Lean.Expr) : Lean.Expr :=
  if m.isEmpty then e
  else e.replace fun sub =>
    match sub with
    | .fvar id => m.lookup id
    | _ => none

private def atomicConjAlphaSim (lctx : LocalContext) : Nat → Lean.Expr → Lean.Expr → Bool
  | 0, xRaw, yRaw => xRaw.consumeMData == yRaw.consumeMData
  | fuel + 1, xRaw, yRaw =>
    let x := xRaw.consumeMData
    let y := yRaw.consumeMData
    if x == y then true
    else if (x.getAppFn.isConstOf ``Eq && x.getAppArgs.size == 3 &&
             y.getAppFn.isConstOf ``Eq && y.getAppArgs.size == 3) ||
            (x.getAppFn.isConstOf ``Ne && x.getAppArgs.size == 3 &&
             y.getAppFn.isConstOf ``Ne && y.getAppArgs.size == 3) then
      let a1 := x.getAppArgs[1]!.consumeMData
      let b1 := x.getAppArgs[2]!.consumeMData
      let a2 := y.getAppArgs[1]!.consumeMData
      let b2 := y.getAppArgs[2]!.consumeMData
      a1 == b2 && b1 == a2
    else if x.getAppFn.isConstOf ``Exists && y.getAppFn.isConstOf ``Exists then
      let (lctx1, fvs1, body1) := peelLeadingExistsBinders (fuel * 2 + 1) lctx 8 x
      let (_, fvs2, body2) := peelLeadingExistsBinders (fuel * 2 + 2) lctx1 8 y
      if fvs1.isEmpty || fvs1.length != fvs2.length then false
      else
        let xs := flattenAndHyps 16 body1
        let bijs := buildTypeMatchedBijections 12 fvs2 fvs1
        bijs.any fun sigma =>
          let ys := (flattenAndHyps 16 (substFVarMapping sigma body2))
          xs.length == ys.length &&
          xs.all (fun xi => ys.any (atomicConjAlphaSim lctx1 fuel xi)) &&
          ys.all (fun yi => xs.any (fun xi => atomicConjAlphaSim lctx1 fuel xi yi))
    else false

private def areQuantifiedClausesAlphaPermuted (env : Environment) (lctx : LocalContext)
    (c1Raw c2Raw : Lean.Expr) : Bool :=
  let c1 := c1Raw.consumeMData
  let c2 := c2Raw.consumeMData
  if c1.getAppFn.isConstOf ``Exists && c2.getAppFn.isConstOf ``Exists then
    atomicConjAlphaSim lctx 4 c1 c2
  else if c1.isForall && c2.isForall then
    let (lctx1, fvs1, prems1, body1) := peelLeadingForallBinders env 11 lctx 12 c1
    let (_, fvs2, prems2, body2) := peelLeadingForallBinders env 13 lctx1 12 c2
    if fvs1.isEmpty || fvs1.length != fvs2.length || prems1.length != prems2.length then false
    else
      let xs := flattenAndHyps 16 body1
      let bijs := buildTypeMatchedBijections 12 fvs2 fvs1
      bijs.any fun sigma =>
        let prems2Sub := prems2.map (substFVarMapping sigma)
        let ys := flattenAndHyps 16 (substFVarMapping sigma body2)
        prems1.all (fun p1 => prems2Sub.any (atomicConjAlphaSim lctx1 3 p1)) &&
        prems2Sub.all (fun p2 => prems1.any (fun p1 => atomicConjAlphaSim lctx1 3 p1 p2)) &&
        xs.length == ys.length &&
        xs.all (fun xi => ys.any (atomicConjAlphaSim lctx1 3 xi)) &&
        ys.all (fun yi => xs.any (fun xi => atomicConjAlphaSim lctx1 3 xi yi))
  else false

private def isDefEqOrSymmEqConj (env : Environment) (lctx : LocalContext) (c1Raw c2Raw : Lean.Expr) : Bool :=
  let c1 := c1Raw.consumeMData
  let c2 := c2Raw.consumeMData
  let nonGround := c1.hasFVar || c2.hasFVar || c1.isForall || c2.isForall
  if c1 == c2 then true
  else if nonGround && (match Kernel.isDefEq env lctx c1 c2 with | .ok true => true | _ => false) then true
  else if (c1.getAppFn.isConstOf ``Eq && c1.getAppArgs.size == 3 &&
           c2.getAppFn.isConstOf ``Eq && c2.getAppArgs.size == 3) ||
          (c1.getAppFn.isConstOf ``Ne && c1.getAppArgs.size == 3 &&
           c2.getAppFn.isConstOf ``Ne && c2.getAppArgs.size == 3) then
    let a1 := c1.getAppArgs[1]!.consumeMData
    let b1 := c1.getAppArgs[2]!.consumeMData
    let a2 := c2.getAppArgs[1]!.consumeMData
    let b2 := c2.getAppArgs[2]!.consumeMData
    (a1 == b2 && b1 == a2) ||
    (nonGround &&
     (match Kernel.isDefEq env lctx a1 b2 with | .ok true => true | _ => false) &&
     (match Kernel.isDefEq env lctx b1 a2 with | .ok true => true | _ => false))
  else areQuantifiedClausesAlphaPermuted env lctx c1 c2

private def hasDuplicateConjInList (env : Environment) (lctx : LocalContext) : List Lean.Expr → Bool
  | [] => false
  | c :: rest => rest.any (isDefEqOrSymmEqConj env lctx c) || hasDuplicateConjInList env lctx rest

private def eraseBVarIdx : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | fuel + 1, eRaw =>
    match eRaw.consumeMData with
    | .bvar _ => .bvar 0
    | .app f a => .app (eraseBVarIdx fuel f) (eraseBVarIdx fuel a)
    | .lam n d b bi => .lam n (eraseBVarIdx fuel d) (eraseBVarIdx fuel b) bi
    | .forallE n d b bi => .forallE n (eraseBVarIdx fuel d) (eraseBVarIdx fuel b) bi
    | .letE n t v b nd => .letE n (eraseBVarIdx fuel t) (eraseBVarIdx fuel v) (eraseBVarIdx fuel b) nd
    | .proj s i inner => .proj s i (eraseBVarIdx fuel inner)
    | other => other

private def leafModuloSymmAndBVar (xRaw yRaw : Lean.Expr) : Bool :=
  let x := eraseBVarIdx 24 xRaw
  let y := eraseBVarIdx 24 yRaw
  if x == y then true
  else if (x.getAppFn.isConstOf ``Eq && x.getAppArgs.size == 3 &&
           y.getAppFn.isConstOf ``Eq && y.getAppArgs.size == 3) ||
          (x.getAppFn.isConstOf ``Ne && x.getAppArgs.size == 3 &&
           y.getAppFn.isConstOf ``Ne && y.getAppArgs.size == 3) then
    x.getAppArgs[1]! == y.getAppArgs[2]! && x.getAppArgs[2]! == y.getAppArgs[1]!
  else false

private def areSpecsPermutedClones (a b : Lean.Expr) : Bool :=
  if a == b then true
  else
    let la := (collectNormSpecAtomicLeaves 64 false true a).map (fun (_, _, lf) => lf)
    let lb := (collectNormSpecAtomicLeaves 64 false true b).map (fun (_, _, lf) => lf)
    !la.isEmpty && la.length == lb.length &&
    la.all (fun x => lb.any (leafModuloSymmAndBVar x)) &&
    lb.all (fun y => la.any (fun x => leafModuloSymmAndBVar x y))

private def canonSpecSExpr : Nat → Lean.Expr → String
  | 0, _ => "?"
  | fuel + 1, eRaw =>
    match eRaw.consumeMData with
    | .bvar i => s!"#{i}"
    | .const nm _ => s!"c:{nm}"
    | .lit (.natVal n) => s!"n:{n}"
    | .lit (.strVal s) => s!"s:{s}"
    | .sort u => s!"u:{u}"
    | .app f a => s!"({canonSpecSExpr fuel f} {canonSpecSExpr fuel a})"
    | .lam _ d b _ => s!"(lam {canonSpecSExpr fuel d} {canonSpecSExpr fuel b})"
    | .forallE _ d b _ => s!"(pi {canonSpecSExpr fuel d} {canonSpecSExpr fuel b})"
    | .letE _ t v b _ => s!"(let {canonSpecSExpr fuel t} {canonSpecSExpr fuel v} {canonSpecSExpr fuel b})"
    | .proj s idx inner => s!"(proj {s} {idx} {canonSpecSExpr fuel inner})"
    | _ => "other"

private def fnv1a64Bytes (bs : List UInt8) : UInt64 :=
  bs.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

private def fnv1a64SpecDigest (e : Lean.Expr) : UInt64 × Nat :=
  let s := canonSpecSExpr 256 e
  let bs := s.toUTF8.data.toList
  (fnv1a64Bytes bs, bs.length)

private def isAutoEqLemmaSuffix (s : String) : Bool :=
  s == "eq_def" || s == "congr_simp" || s == "splitter" ||
  (s.startsWith "eq_" && !(s.drop 3).isEmpty && (s.drop 3).all Char.isDigit) ||
  (s.startsWith "_eq_" && !(s.drop 4).isEmpty && (s.drop 4).all Char.isDigit)

private def isPinnedCoreDigestConst (nm : Name) : Bool :=
  let cleanNm := nm.eraseMacroScopes
  let uNm := unwrapPrivateInLibrary `BabelJs 8 cleanNm
  (`BabelJs).isPrefixOf uNm &&
  !(`BabelJs.Proofs).isPrefixOf uNm &&
  !(`BabelJs.Theorems).isPrefixOf uNm &&
  !(`BabelJs.Converse).isPrefixOf uNm &&
  (Compiler.isUnsafeRecName? nm).isNone &&
  !(cleanNm.components.any fun c =>
    match c with
    | .str .anonymous s =>
      s == "_at" || s == "_cstage1" || s == "_cstage2" || s.startsWith "_closed_" ||
      isAutoEqLemmaSuffix s
    | _ => false)

private def computeCoreConstsAggregateDigest (items : Array (Name × ConstantInfo)) : UInt64 × Nat := Id.run do
  let mut uniq : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in items do
    if isPinnedCoreDigestConst nm then
      uniq := uniq.insert nm ci
  let mut rows : Array (String × UInt64) := #[]
  for (nm, ci) in uniq do
    let valS := match ci.value? with | some v => canonSpecSExpr 384 v | none => "-"
    let recS := s!"{nm}|{canonSpecSExpr 256 ci.type}|{valS}"
    rows := rows.push (nm.toString, fnv1a64Bytes recS.toUTF8.data.toList)
  let sorted := rows.qsort (fun a b => a.1 < b.1)
  let mut acc : UInt64 := 0xcbf29ce484222325
  for (_, h) in sorted do
    acc := (acc ^^^ h) * 0x100000001b3
  return (acc, sorted.size)

private def expectedCoreConstsDigest : UInt64 × Nat :=
  (17826916093200468442, 2748)

private def expectedRawSpecDigest? (specNm : Name) : Option (UInt64 × Nat) :=
  if specNm == `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound then some (290866889580517734, 536)
  else if specNm == `BabelJs.Theorems.T02_LosslessCstAndBomEolExact then some (16117001608828109786, 724)
  else if specNm == `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound then some (4783323451813945972, 1150)
  else if specNm == `BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound then some (1644062438132739848, 1380)
  else if specNm == `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound then some (16732699092656905648, 1607)
  else if specNm == `BabelJs.Theorems.T06_OrderedExprAndBoundsTrapSound then some (4521392726734236828, 909)
  else if specNm == `BabelJs.Theorems.T07_ZEscapedIdentBijectionAndNoDoubleUnderscore then some (1308713765675249735, 428)
  else if specNm == `BabelJs.Theorems.T08_StringEscapingNulAndLineSepExact then some (8774634828232442472, 704)
  else if specNm == `BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor then some (6332368013123848500, 2248)
  else if specNm == `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound then some (1982510204778887720, 1054)
  else if specNm == `BabelJs.Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip then some (18068316336143537860, 2074)
  else if specNm == `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent then some (9299661253269629225, 964)
  else if specNm == `BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused then some (11407542877966671278, 995)
  else if specNm == `BabelJs.Theorems.T14_CompactVarintCanonicalSound then some (3896753561143390973, 2310)
  else if specNm == `BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound then some (4936038442295495955, 2861)
  else if specNm == `BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound then some (7033888139438472296, 1825)
  else if specNm == `BabelJs.Theorems.T17_TargetPasteBackAuthoringSound then some (7804015289940349625, 1192)
  else if specNm == `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound then some (18445452766745329969, 528)
  else if specNm == `BabelJs.Theorems.T19_ControlCorpusNonVacuousAcceptance then some (13260653658705909696, 1914)
  else if specNm == `BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip then some (12559075208154625237, 1046)
  else if specNm == `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates then some (16296417489113517995, 1852)
  else if specNm == `BabelJs.Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates then some (16720907028019113976, 2648)
  else if specNm == `BabelJs.Converse.C03_ConverseParamSwapAndSubOrderDiscriminates then some (2331067906161728408, 2080)
  else if specNm == `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates then some (16514968057614907985, 2039)
  else if specNm == `BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates then some (8158160353686287338, 4670)
  else if specNm == `BabelJs.Converse.C06_HostileSuiteLoudZero then some (8714782104184811377, 438)
  else if specNm == `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed then some (4595448999514705561, 801)
  else if specNm == `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates then some (16550694045754837303, 2941)
  else if specNm == `BabelJs.Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip then some (3651194145095460144, 1623)
  else if specNm == `BabelJs.Theorems.T22_TargetOriginLiveJsTamperRefused then some (10828225477672005446, 915)
  else if specNm == `BabelJs.Theorems.T23_TargetOriginPutGetExactBytes then some (4469114447146858410, 888)
  else if specNm == `BabelJs.Converse.C09_PureDescriptionsIffValidatorAdequacy then some (6997902786549658592, 395)
  else if specNm == `BabelJs.Converse.C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate then some (3528438838036409884, 2329)
  else if specNm == `BabelJs.Converse.C11_ConverseFpContractFmaFusionDiscriminates then some (7438664480133029570, 824)
  else none

private def expectedCanonSpecDigest? (specNm : Name) : Option (UInt64 × Nat) :=
  if specNm == `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound then some (290866889580517734, 536)
  else if specNm == `BabelJs.Theorems.T02_LosslessCstAndBomEolExact then some (16117001608828109786, 724)
  else if specNm == `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound then some (4783323451813945972, 1150)
  else if specNm == `BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound then some (1644062438132739848, 1380)
  else if specNm == `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound then some (16732699092656905648, 1607)
  else if specNm == `BabelJs.Theorems.T06_OrderedExprAndBoundsTrapSound then some (4521392726734236828, 909)
  else if specNm == `BabelJs.Theorems.T07_ZEscapedIdentBijectionAndNoDoubleUnderscore then some (1308713765675249735, 428)
  else if specNm == `BabelJs.Theorems.T08_StringEscapingNulAndLineSepExact then some (8774634828232442472, 704)
  else if specNm == `BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor then some (6076784708595443926, 2128)
  else if specNm == `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound then some (10408448342401296354, 1409)
  else if specNm == `BabelJs.Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip then some (17208078466579134829, 1560)
  else if specNm == `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent then some (9299661253269629225, 964)
  else if specNm == `BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused then some (11407542877966671278, 995)
  else if specNm == `BabelJs.Theorems.T14_CompactVarintCanonicalSound then some (3896753561143390973, 2310)
  else if specNm == `BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound then some (4936038442295495955, 2861)
  else if specNm == `BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound then some (7033888139438472296, 1825)
  else if specNm == `BabelJs.Theorems.T17_TargetPasteBackAuthoringSound then some (7804015289940349625, 1192)
  else if specNm == `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound then some (18445452766745329969, 528)
  else if specNm == `BabelJs.Theorems.T19_ControlCorpusNonVacuousAcceptance then some (13260653658705909696, 1914)
  else if specNm == `BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip then some (12559075208154625237, 1046)
  else if specNm == `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates then some (16296417489113517995, 1852)
  else if specNm == `BabelJs.Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates then some (16720907028019113976, 2648)
  else if specNm == `BabelJs.Converse.C03_ConverseParamSwapAndSubOrderDiscriminates then some (2331067906161728408, 2080)
  else if specNm == `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates then some (16514968057614907985, 2039)
  else if specNm == `BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates then some (8158160353686287338, 4670)
  else if specNm == `BabelJs.Converse.C06_HostileSuiteLoudZero then some (8714782104184811377, 438)
  else if specNm == `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed then some (4595448999514705561, 801)
  else if specNm == `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates then some (7844881023674417541, 3694)
  else if specNm == `BabelJs.Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip then some (3651194145095460144, 1623)
  else if specNm == `BabelJs.Theorems.T22_TargetOriginLiveJsTamperRefused then some (10828225477672005446, 915)
  else if specNm == `BabelJs.Theorems.T23_TargetOriginPutGetExactBytes then some (4469114447146858410, 888)
  else if specNm == `BabelJs.Converse.C09_PureDescriptionsIffValidatorAdequacy then some (6997902786549658592, 395)
  else if specNm == `BabelJs.Converse.C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate then some (3528438838036409884, 2329)
  else if specNm == `BabelJs.Converse.C11_ConverseFpContractFmaFusionDiscriminates then some (7438664480133029570, 824)
  else none

private def isAllowedMemElem (allowBVar : Bool) (eRaw : Lean.Expr) : Bool :=
  let isVarLeaf (xRaw : Lean.Expr) : Bool :=
    let x := xRaw.consumeMData
    x.isFVar || (allowBVar && x.isBVar)
  let extractProdProjVar? (idx : Nat) (xRaw : Lean.Expr) : Option Lean.Expr :=
    let x := xRaw.consumeMData
    match x with
    | .proj ``Prod i s =>
      let sc := s.consumeMData
      if i == idx && isVarLeaf sc then some sc else none
    | _ =>
      let fn := x.getAppFn
      let args := x.getAppArgs
      if idx == 0 && fn.isConstOf ``Prod.fst && args.size == 3 && isVarLeaf args[2]! then
        some args[2]!.consumeMData
      else if idx == 1 && fn.isConstOf ``Prod.snd && args.size == 3 && isVarLeaf args[2]! then
        some args[2]!.consumeMData
      else none
  let e := eRaw.consumeMData
  if isVarLeaf e then true
  else
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf `BabelJs.expectedFnSymbol && args.size == 1 then
      isVarLeaf args[0]!
    else if fn.isConstOf ``Prod.mk && args.size == 4 then
      let p0 := args[2]!.consumeMData
      let p1 := args[3]!.consumeMData
      p0.getAppFn.isConstOf `BabelJs.expectedRecSymbol &&
      p0.getAppArgs.size == 1 &&
      (match extractProdProjVar? 0 p0.getAppArgs[0]!, extractProdProjVar? 1 p1 with
       | some v0, some v1 => v0 == v1
       | _, _ => false)
    else false

private def violatesPinnedSemanticCoverage (specNm : Name) (normVal : Lean.Expr) : Bool :=
  let used := normVal.getUsedConstants
  if used.contains ``cond || used.contains ``Bool.rec ||
     used.contains ``Bool.casesOn || used.contains ``Bool.recOn ||
     used.contains ``List.take || used.contains ``List.drop then
    true
  else if (match expectedCanonSpecDigest? specNm with | some exp => fnv1a64SpecDigest normVal != exp | none => true) then
    true
  else
    let leaves := collectNormSpecAtomicLeaves 64 false true normVal
    let allLeafExprs := leaves.map (fun (_, _, lf) => lf)
    let topSpineLeaves := leaves.filter (fun (_, ts, _) => ts)
    let spineExprs := topSpineLeaves.map (fun (_, _, lf) => lf)
    let topConjCount := topSpineLeaves.length
    let anyNvpInUniv := leaves.any fun (u, _, lf) =>
      u && lf.getUsedConstants.contains `BabelJs.nonVacuousProgress
    let anyNonSpineNvpInUniv := leaves.any fun (u, ts, lf) =>
      u && !ts && lf.getUsedConstants.contains `BabelJs.nonVacuousProgress
    if anyNonSpineNvpInUniv ||
       (anyNvpInUniv && specNm != `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound) then
      true
    else
      let univSpineClass := topSpineLeaves.filterMap fun (u, _, lf) =>
        if u then classifyUnivEvalEqLeaf? lf else none
      let allUnivClass := leaves.filterMap fun (u, _, lf) =>
        if u then classifyUnivEvalEqLeaf? lf else none
      let anyPipe := allUnivClass.any fun (_, _, _, isPipe) => isPipe
      if anyPipe && specNm != `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound then
        true
      else
        let hasBareNonPipe (fam : Nat) : Bool :=
          univSpineClass.any fun (f, isNvp, isVal, isPipe) => f == fam && !isNvp && !isVal && !isPipe
        let hasPipeFam (fam : Nat) : Bool :=
          univSpineClass.any fun (f, isNvp, isVal, isPipe) => f == fam && !isNvp && !isVal && isPipe
        let hasNvpFam (fam : Nat) : Bool :=
          univSpineClass.any fun (f, isNvp, isVal, isPipe) => f == fam && isNvp && !isVal && !isPipe
        let hasValFam (fam : Nat) : Bool :=
          univSpineClass.any fun (f, isNvp, isVal, isPipe) => f == fam && !isNvp && isVal && !isPipe
        let hasAllConsts (req : List Name) : Bool := req.all used.contains
        let hasNoDiseqConsts (x : Lean.Expr) : Bool :=
          let u := x.getUsedConstants
          !u.contains ``Ne && !u.contains ``Not
        let isEqSides (p1 p2 : Lean.Expr → Bool) (lfRaw : Lean.Expr) : Bool :=
          let lf := lfRaw.consumeMData
          if lf.getAppFn.isConstOf ``Eq && lf.getAppArgs.size == 3 then
            let l := lf.getAppArgs[1]!.consumeMData
            let r := lf.getAppArgs[2]!.consumeMData
            (p1 l && p2 r) || (p1 r && p2 l)
          else false
        let isNeSides (p1 p2 : Lean.Expr → Bool) (lfRaw : Lean.Expr) : Bool :=
          let lf := lfRaw.consumeMData
          if lf.getAppFn.isConstOf ``Ne && lf.getAppArgs.size == 3 then
            let l := lf.getAppArgs[1]!.consumeMData
            let r := lf.getAppArgs[2]!.consumeMData
            (p1 l && p2 r) || (p1 r && p2 l)
          else if lf.getAppFn.isConstOf ``Not && lf.getAppArgs.size == 1 then
            isEqSides p1 p2 lf.getAppArgs[0]!
          else false
        if specNm == `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound then
          !(hasNoDiseqConsts normVal && topConjCount == 3 &&
            used.contains `BabelJs.validateInvisibleGate &&
            spineExprs.all (isEqSides (·.isBVar) (fun r => r.getAppFn.isConstOf ``List.nil)))
        else if specNm == `BabelJs.Theorems.T02_LosslessCstAndBomEolExact then
          !(hasNoDiseqConsts normVal && topConjCount == 2 &&
            spineExprs.any (isEqSides
              (fun l =>
                l.getAppFn.isConstOf `BabelJs.decodeBjr1PayloadToBytes && l.getAppArgs.size == 2 &&
                l.getAppArgs[0]!.consumeMData.isBVar &&
                (let enc := l.getAppArgs[1]!.consumeMData
                 enc.getAppFn.isConstOf `BabelJs.encodeBjr1Payload && enc.getAppArgs.size == 3 &&
                 enc.getAppArgs[0]!.consumeMData.isBVar &&
                 enc.getAppArgs[1]!.consumeMData == l.getAppArgs[0]!.consumeMData &&
                 enc.getAppArgs[2]!.consumeMData.isBVar &&
                 enc.getAppArgs[0]!.consumeMData != enc.getAppArgs[1]!.consumeMData &&
                 enc.getAppArgs[0]!.consumeMData != enc.getAppArgs[2]!.consumeMData &&
                 enc.getAppArgs[1]!.consumeMData != enc.getAppArgs[2]!.consumeMData))
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.size == 2 &&
                (let ren := r.getAppArgs[1]!.consumeMData
                 ren.getAppFn.isConstOf `BabelJs.renderLosslessCst && ren.getAppArgs.size == 1 &&
                 ren.getAppArgs[0]!.consumeMData.isBVar))) &&
            spineExprs.any (isEqSides
              (fun l => exprHasStructProj `BabelJs.Bjr1Payload 1 `BabelJs.Bjr1Payload.declaredAxioms 16 l &&
                l.getUsedConstants.contains `BabelJs.encodeBjr1Payload)
              (· == mkConst ``Bool.true)))
        else if specNm == `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound then
          !(hasNoDiseqConsts normVal && topConjCount == 3 &&
            hasBareNonPipe 1 && hasBareNonPipe 2 && hasBareNonPipe 3 &&
            hasAllConsts [`BabelJs.checkStmtsFourWay, `BabelJs.evalJsStmts, `BabelJs.evalMirStmts, `BabelJs.evalCppStmts, `BabelJs.evalCsStmts])
        else if specNm == `BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound then
          !(hasNoDiseqConsts normVal && topConjCount == 4 &&
            hasValFam 1 && hasValFam 2 && hasValFam 3 &&
            used.contains `BabelJs.checkNumCorresponding &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.jsNumAdd && l.getUsedConstants.contains `BabelJs.JsNum.negZero)
              (·.isBVar)))
        else if specNm == `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound then
          !(hasNoDiseqConsts normVal && topConjCount == 4 &&
            hasBareNonPipe 1 && hasBareNonPipe 2 && hasBareNonPipe 3 &&
            spineExprs.any (fun lf =>
              let lfc := lf.consumeMData
              lfc.getAppFn.isConstOf ``LT.lt && lfc.getAppArgs.size == 4 &&
              lfc.getAppArgs[2]!.consumeMData.getAppFn.isConstOf `BabelJs.jsShiftCount31 &&
              extractNatGroundLit? 8 lfc.getAppArgs[3]! == some 32) &&
            hasAllConsts [`BabelJs.checkExprFourWay, `BabelJs.JsExpr.bit, `BabelJs.MirExpr.mirBit, `BabelJs.CppExpr.cppBitIntrinsic, `BabelJs.CsExpr.csJsRtBit])
        else if specNm == `BabelJs.Theorems.T06_OrderedExprAndBoundsTrapSound then
          !(hasNoDiseqConsts normVal && topConjCount == 3 &&
            hasBareNonPipe 1 && hasBareNonPipe 2 && hasBareNonPipe 3 &&
            hasAllConsts [`BabelJs.checkExprFourWay, `BabelJs.evalJsExpr, `BabelJs.evalMirExpr, `BabelJs.evalCppExpr, `BabelJs.evalCsExpr] &&
            !used.contains `BabelJs.jsShiftCount31 && !used.contains `BabelJs.JsExpr.bit)
        else if specNm == `BabelJs.Theorems.T07_ZEscapedIdentBijectionAndNoDoubleUnderscore then
          !(hasNoDiseqConsts normVal && topConjCount == 3 &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.validateIdentSanitizedZ && l.getAppArgs.size == 1 && l.getAppArgs[0]!.consumeMData.isBVar)
              (· == mkConst ``Bool.true)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.unsanitizeIdentZ && l.getAppArgs.size == 1 &&
                (let san := l.getAppArgs[0]!.consumeMData
                 san.getAppFn.isConstOf `BabelJs.sanitizeIdentZ && san.getAppArgs.size == 1 && san.getAppArgs[0]!.consumeMData.isBVar))
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.any (·.consumeMData.isBVar))) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.containsDoubleUnderscore &&
                l.getUsedConstants.contains `BabelJs.sanitizeIdentZ && exprHasNatOrUIntLit 95 16 l)
              (· == mkConst ``Bool.false)))
        else if specNm == `BabelJs.Theorems.T08_StringEscapingNulAndLineSepExact then
          !(hasNoDiseqConsts normVal && topConjCount == 2 &&
            used.contains `BabelJs.validateStringLiteralsGate &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf ``List.map && l.getAppArgs.size == 4 &&
                l.getAppArgs[3]!.consumeMData.isBVar && l.getUsedConstants.contains `BabelJs.evalCppStrConstructor)
              (·.isBVar)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf ``List.map && l.getAppArgs.size == 4 &&
                l.getAppArgs[3]!.consumeMData.isBVar && l.getUsedConstants.contains `BabelJs.roslynDecodeCsStr)
              (fun r => r.getAppFn.isConstOf ``List.map && r.getAppArgs.size == 4 &&
                r.getAppArgs[3]!.consumeMData.isBVar && r.getUsedConstants.contains ``Option.some)))
        else if specNm == `BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor then
          !(topConjCount == 7 && leaves.length == 7 &&
            hasAllConsts [`BabelJs.verifyConversionBundle, `BabelJs.expectedFnSymbol, `BabelJs.expectedRecSymbol] &&
            spineExprs.any (isNeSides
              (exprHasStructProj `BabelJs.JsUnit 2 `BabelJs.JsUnit.declaredFns 16)
              (fun r => r.getAppFn.isConstOf ``List.nil)) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf &&
              isEqSides (exprHasStructProj `BabelJs.Cpp20Unit 0 `BabelJs.Cpp20Unit.hasEntryMain 16) (· == mkConst ``Bool.true) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf &&
              isEqSides (exprHasStructProj `BabelJs.CSharp13Unit 0 `BabelJs.CSharp13Unit.hasEntryMain 16) (· == mkConst ``Bool.true) lf) &&
            (spineExprs.filter (fun lf =>
              let lfc := lf.consumeMData
              hasNoDiseqConsts lf && lfc.getAppFn.isConstOf ``Membership.mem &&
              lfc.getAppArgs.size == 5 &&
              lfc.getAppArgs[2]!.consumeMData.getAppFn.isConstOf ``List.instMembership &&
              lfc.getAppArgs[2]!.consumeMData.getAppArgs.size == 1 &&
              (let c := lfc.getAppArgs[3]!.consumeMData
               let elem := lfc.getAppArgs[4]!.consumeMData
               isAllowedMemElem true elem &&
               !exprHasStructProj `BabelJs.Cpp20Unit 3 `BabelJs.Cpp20Unit.commentSpoofedSymbols 16 c &&
               !exprHasStructProj `BabelJs.CSharp13Unit 3 `BabelJs.CSharp13Unit.commentSpoofedSymbols 16 c &&
               !c.getUsedConstants.contains ``List.reverseAux &&
               !c.getUsedConstants.contains ``List.append &&
               !elem.getUsedConstants.contains ``List.cons &&
               !elem.getUsedConstants.contains ``List.append &&
               !exprHasStructProj `BabelJs.ConversionBundle 2 `BabelJs.ConversionBundle.cppUnit 16 elem &&
               !exprHasStructProj `BabelJs.ConversionBundle 3 `BabelJs.ConversionBundle.csUnit 16 elem &&
               !exprHasStructProj `BabelJs.ConversionBundle 6 `BabelJs.ConversionBundle.reemittedCppLive 16 elem &&
               !exprHasStructProj `BabelJs.ConversionBundle 7 `BabelJs.ConversionBundle.reemittedCsLive 16 elem &&
               !exprHasStructProj `BabelJs.ConversionBundle 8 `BabelJs.ConversionBundle.crossTargetCppFromCs 16 elem))).length == 4 &&
            !exprHasStructProj `BabelJs.ConversionBundle 6 `BabelJs.ConversionBundle.reemittedCppLive 32 normVal &&
            !exprHasStructProj `BabelJs.ConversionBundle 7 `BabelJs.ConversionBundle.reemittedCsLive 32 normVal &&
            !exprHasStructProj `BabelJs.ConversionBundle 8 `BabelJs.ConversionBundle.crossTargetCppFromCs 32 normVal &&
            !exprHasStructProj `BabelJs.Cpp20Unit 3 `BabelJs.Cpp20Unit.commentSpoofedSymbols 32 normVal &&
            !exprHasStructProj `BabelJs.CSharp13Unit 3 `BabelJs.CSharp13Unit.commentSpoofedSymbols 32 normVal &&
            exprHasStructProj `BabelJs.JsUnit 3 `BabelJs.JsUnit.declaredRecs 32 normVal &&
            exprHasStructProj `BabelJs.Cpp20Unit 1 `BabelJs.Cpp20Unit.liveFnSymbols 32 normVal &&
            exprHasStructProj `BabelJs.CSharp13Unit 1 `BabelJs.CSharp13Unit.liveFnSymbols 32 normVal &&
            exprHasStructProj `BabelJs.Cpp20Unit 2 `BabelJs.Cpp20Unit.liveRecStructs 32 normVal &&
            exprHasStructProj `BabelJs.CSharp13Unit 2 `BabelJs.CSharp13Unit.liveRecClasses 32 normVal)
        else if specNm == `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound then
          !(hasNoDiseqConsts normVal && topConjCount == 6 &&
            hasBareNonPipe 1 && hasBareNonPipe 2 && hasBareNonPipe 3 &&
            hasNvpFam 1 && hasNvpFam 2 && hasNvpFam 3 && hasAllConsts [`BabelJs.verifyConversionBundle])
        else if specNm == `BabelJs.Theorems.T11_ByteIdenticalJsCppJsAndJsCsJsRoundtrip then
          !(hasNoDiseqConsts normVal && topConjCount == 4 &&
            used.contains `BabelJs.compileJsToTargets &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.decompileCppStmtsToMir) (fun r => r.getAppFn.isConstOf ``Option.some)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.decompileCsStmtsToMir) (fun r => r.getAppFn.isConstOf ``Option.some)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.reverseCppChecked) (fun r => r.getAppFn.isConstOf ``Option.some && r.getUsedConstants.contains `BabelJs.JsUnit.rawBytes)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.reverseCsChecked) (fun r => r.getAppFn.isConstOf ``Option.some && r.getUsedConstants.contains `BabelJs.JsUnit.rawBytes)))
        else if specNm == `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent then
          !(hasNoDiseqConsts normVal && topConjCount == 5 &&
            used.contains `BabelJs.verifyConversionBundle &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.ConversionBundle 4 `BabelJs.ConversionBundle.recoveredJsFromCpp 16) (fun r => r.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes)) &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.ConversionBundle 5 `BabelJs.ConversionBundle.recoveredJsFromCs 16) (fun r => r.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp && exprHasStructProj `BabelJs.ConversionBundle 2 `BabelJs.ConversionBundle.cppUnit 16 l)
              (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp && exprHasStructProj `BabelJs.ConversionBundle 6 `BabelJs.ConversionBundle.reemittedCppLive 16 r)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCs && exprHasStructProj `BabelJs.ConversionBundle 3 `BabelJs.ConversionBundle.csUnit 16 l)
              (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCs && exprHasStructProj `BabelJs.ConversionBundle 7 `BabelJs.ConversionBundle.reemittedCsLive 16 r)) &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.ConversionBundle 8 `BabelJs.ConversionBundle.crossTargetCppFromCs 16)
              (exprHasStructProj `BabelJs.ConversionBundle 2 `BabelJs.ConversionBundle.cppUnit 16)))
        else if specNm == `BabelJs.Theorems.T13_LiveTargetTamperAndShadowDesyncRefused then
          let topClauses := flattenAndHyps 8 normVal
          !(hasNoDiseqConsts normVal && topClauses.length == 2 &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && cu.contains `BabelJs.reverseCppChecked && !cu.contains `BabelJs.reverseCsChecked &&
              cu.contains ``Exists && cu.contains `BabelJs.stripLiveFooterCpp && lfs.length == 2 &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp) (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp))) &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && cu.contains `BabelJs.reverseCsChecked && !cu.contains `BabelJs.reverseCppChecked &&
              cu.contains ``Exists && cu.contains `BabelJs.stripLiveFooterCs && lfs.length == 2 &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCs) (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCs))))
        else if specNm == `BabelJs.Theorems.T14_CompactVarintCanonicalSound then
          let topClauses := flattenAndHyps 8 normVal
          let hasBareEncodeBVar : Nat → Lean.Expr → Bool :=
            let rec go : Nat → Lean.Expr → Bool
              | 0, _ => false
              | k + 1, xRaw =>
                let x := xRaw.consumeMData
                if x.getAppFn.isConstOf `BabelJs.encodeCompactU32 && x.getAppArgs.size == 1 then
                  x.getAppArgs[0]!.consumeMData.isBVar
                else
                  match x with
                  | .app f a => go k f || go k a
                  | .lam _ d b _ => go k d || go k b
                  | .forallE _ d b _ => go k d || go k b
                  | _ => false
            go
          !(hasNoDiseqConsts normVal && topClauses.length == 2 &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && !cu.contains ``LT.lt && lfs.length == 2 &&
              lfs.any (isEqSides
                (fun l => l.getAppFn.isConstOf `BabelJs.validateCompactVarintFrames && hasBareEncodeBVar 12 l)
                (· == mkConst ``Bool.true)) &&
              lfs.any (isEqSides
                (fun l => l.getAppFn.isConstOf `BabelJs.decodeCompactU32 && hasBareEncodeBVar 12 l)
                (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.size == 2 &&
                  (let pr := r.getAppArgs[1]!.consumeMData
                   pr.getAppFn.isConstOf ``Prod.mk && pr.getAppArgs.size == 4 &&
                   pr.getAppArgs[2]!.consumeMData.isBVar && pr.getAppArgs[3]!.consumeMData.isBVar &&
                   pr.getAppArgs[2]!.consumeMData != pr.getAppArgs[3]!.consumeMData)))) &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && cu.contains ``LT.lt && cu.contains ``UInt8.toNat && exprHasNatOrUIntLit 255 24 cl && lfs.length == 2 &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.validateCompactVarintFrames) (· == mkConst ``Bool.false)) &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.decodeCompactU32) (fun r => r.getAppFn.isConstOf ``Option.none))))
        else if specNm == `BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound then
          let topClauses := flattenAndHyps 8 normVal
          !(topClauses.length == 3 &&
            topClauses.any (fun cl =>
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && hasNoDiseqConsts cl && lfs.length == 1 &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.verifyItemClaimsTable && l.getUsedConstants.contains `BabelJs.fnv64OffsetBasis) (· == mkConst ``Bool.false))) &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && cu.contains `BabelJs.lookupOrigin && cu.contains `BabelJs.claimOriginSlot &&
              lfs.length == 3 &&
              lfs.any (isNeSides (·.isBVar) (· == mkConst `BabelJs.fnv64OffsetBasis)) &&
              lfs.any (fun lf => hasNoDiseqConsts lf && isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.claimOriginSlot) (fun r => r.getAppFn.isConstOf ``Option.some) lf) &&
              lfs.any (fun lf =>
                hasNoDiseqConsts lf &&
                isEqSides
                  (fun l => l.getAppFn.isConstOf `BabelJs.lookupOrigin && l.getAppArgs.size == 2 &&
                    l.getAppArgs[0]!.consumeMData.isBVar && l.getAppArgs[1]!.consumeMData == .bvar 0 &&
                    l.getAppArgs[0]!.consumeMData != .bvar 0)
                  (fun r =>
                    (r.getAppFn.isConstOf ``ite || r.getAppFn.isConstOf ``dite) && r.getAppArgs.size == 5 &&
                    r.getUsedConstants.contains ``BEq.beq &&
                    r.getUsedConstants.contains ``Option.isNone &&
                    r.getAppArgs[3]!.consumeMData.getAppFn.isConstOf ``Option.some &&
                    (let el := r.getAppArgs[4]!.consumeMData
                     el.getAppFn.isConstOf `BabelJs.lookupOrigin && el.getAppArgs.size == 2 &&
                     el.getAppArgs[0]!.consumeMData.isBVar && el.getAppArgs[1]!.consumeMData == .bvar 0 &&
                     el.getAppArgs[0]!.consumeMData != .bvar 0)) lf)) &&
            topClauses.any (fun cl =>
              let cu := cl.getUsedConstants
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.isForall && cu.contains ``Ne && !cu.contains `BabelJs.lookupOrigin &&
              lfs.length == 2 && lfs.all hasNoDiseqConsts &&
              lfs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.verifyItemClaimsTable) (· == mkConst ``Bool.false)) &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.claimOriginSlot) (fun r => r.getAppFn.isConstOf ``Option.none))))
        else if specNm == `BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound then
          let exLfs := leaves.filterMap (fun (_, ts, lf) => if !ts then some lf else none)
          let dedupExprs (xs : List Lean.Expr) : List Lean.Expr :=
            xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
          let sealLfs := dedupExprs (exLfs.filter (isEqSides (exprHasStructProj `BabelJs.Bjr1Footer 2 `BabelJs.Bjr1Footer.sealValid 16) (· == mkConst ``Bool.true)))
          let axLfs := dedupExprs (exLfs.filter (isEqSides (exprHasStructProj `BabelJs.Bjr1Payload 1 `BabelJs.Bjr1Payload.declaredAxioms 16) (exprHasStructProj `BabelJs.MirUnit 4 `BabelJs.MirUnit.requiredAxioms 16)))
          !(hasNoDiseqConsts normVal && topConjCount == 3 && exLfs.length == 6 &&
            used.contains `BabelJs.verifyConversionBundle &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.MirUnit 4 `BabelJs.MirUnit.requiredAxioms 16) (fun r => r.getAppFn.isConstOf `BabelJs.computeRequiredAxioms)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.isStrictlySortedUniqueStrings) (· == mkConst ``Bool.true)) &&
            spineExprs.any (fun lf => lf.consumeMData.getAppFn.isConstOf ``Membership.mem && exprHasStructProj `BabelJs.ConversionBundle 9 `BabelJs.ConversionBundle.allowlistedAxioms 16 lf) &&
            exLfs.any (isEqSides
              (fun l => exprHasStructProj `BabelJs.Cpp20Unit 8 `BabelJs.Cpp20Unit.footerOpt 16 l &&
                exprHasStructProj `BabelJs.ConversionBundle 2 `BabelJs.ConversionBundle.cppUnit 16 l)
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.size == 2 && r.getAppArgs[1]!.consumeMData.isBVar)) &&
            exLfs.any (isEqSides
              (fun l => exprHasStructProj `BabelJs.CSharp13Unit 8 `BabelJs.CSharp13Unit.footerOpt 16 l &&
                exprHasStructProj `BabelJs.ConversionBundle 3 `BabelJs.ConversionBundle.csUnit 16 l)
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.size == 2 && r.getAppArgs[1]!.consumeMData.isBVar)) &&
            sealLfs.length == 2 && axLfs.length == 2)
        else if specNm == `BabelJs.Theorems.T17_TargetPasteBackAuthoringSound then
          !(hasNoDiseqConsts normVal && topConjCount == 6 &&
            hasBareNonPipe 2 && hasBareNonPipe 3 && used.contains `BabelJs.verifyPasteBackBundle &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.PasteBackBundle 3 `BabelJs.PasteBackBundle.reemittedCpp 16) (exprHasStructProj `BabelJs.PasteBackBundle 0 `BabelJs.PasteBackBundle.authoredCpp 16)) &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.PasteBackBundle 4 `BabelJs.PasteBackBundle.reemittedCs 16) (exprHasStructProj `BabelJs.PasteBackBundle 1 `BabelJs.PasteBackBundle.authoredCs 16)) &&
            spineExprs.any (isEqSides (exprHasStructProj `BabelJs.PasteBackBundle 5 `BabelJs.PasteBackBundle.recompiledJs 16) (exprHasStructProj `BabelJs.PasteBackBundle 2 `BabelJs.PasteBackBundle.decompiledJs 16)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.decompileCppStmtsToMir) (fun r => r.getAppFn.isConstOf `BabelJs.decompileCsStmtsToMir)))
        else if specNm == `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound then
          !(hasNoDiseqConsts normVal && topConjCount == 3 && hasPipeFam 1 && hasPipeFam 2 && hasPipeFam 3)
        else if specNm == `BabelJs.Theorems.T19_ControlCorpusNonVacuousAcceptance then
          !(hasNoDiseqConsts normVal && topConjCount == 5 &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.runVerifiedPipeline && l.getUsedConstants.contains `BabelJs.canonicalAdvice && l.getUsedConstants.contains `BabelJs.sampleControlJs)
              (fun r => r.getAppFn.isConstOf `BabelJs.PipelineResult.acceptedBundle && r.getUsedConstants.contains `BabelJs.sampleControlBundle)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.verifyPasteBackBundle && l.getUsedConstants.contains `BabelJs.samplePasteBackBundle) (· == mkConst ``Bool.true)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.nonVacuousProgress) (· == mkConst ``Bool.true)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCpp20Unit) (fun r => exprHasIntLit 37 16 r && exprHasIntLit 9 16 r)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCSharp13Unit) (fun r => exprHasIntLit 37 16 r && exprHasIntLit 9 16 r)))
        else if specNm == `BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip then
          !(topConjCount == 5 && (spineExprs.filter hasNoDiseqConsts).length == 4 &&
            spineExprs.any (isNeSides
              (fun l => l.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes && l.getUsedConstants.contains `BabelJs.sampleUnfoldedJs)
              (fun r => r.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes && r.getUsedConstants.contains `BabelJs.sampleFoldedJs)) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp && l.getUsedConstants.contains `BabelJs.sampleUnfoldedJs && !l.getUsedConstants.contains `BabelJs.sampleFoldedJs)
              (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCpp && r.getUsedConstants.contains `BabelJs.sampleFoldedJs && !r.getUsedConstants.contains `BabelJs.sampleUnfoldedJs) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.stripLiveFooterCs && l.getUsedConstants.contains `BabelJs.sampleUnfoldedJs && !l.getUsedConstants.contains `BabelJs.sampleFoldedJs)
              (fun r => r.getAppFn.isConstOf `BabelJs.stripLiveFooterCs && r.getUsedConstants.contains `BabelJs.sampleFoldedJs && !r.getUsedConstants.contains `BabelJs.sampleUnfoldedJs) lf) &&
            !used.contains ``ite && !used.contains ``dite &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.verifyConversionBundle && l.getUsedConstants.contains `BabelJs.sampleUnfoldedJs &&
                (match l.getAppArgs[0]? with | some a => a.getAppFn.isConstOf ``Option.none | none => false))
              (· == mkConst ``Bool.true) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.verifyConversionBundle && l.getUsedConstants.contains `BabelJs.sampleFoldedJs &&
                (match l.getAppArgs[0]? with | some a => a.getAppFn.isConstOf ``Option.none | none => false))
              (· == mkConst ``Bool.true) lf))
        else if specNm == `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates then
          !(hasNoDiseqConsts normVal && normVal.consumeMData.getAppFn.isConstOf ``Exists && leaves.length == 6 &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.true))).length == 1 &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.false))).length == 2 &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalJsExpr) (fun r => r.getUsedConstants.contains `BabelJs.JsNum.negInf)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppExpr) (fun r => r.getUsedConstants.contains `BabelJs.JsNum.posInf)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCsExpr) (fun r => r.getUsedConstants.contains `BabelJs.JsNum.posInf)))
        else if specNm == `BabelJs.Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates then
          !(hasNoDiseqConsts normVal && normVal.consumeMData.getAppFn.isConstOf ``Exists && leaves.length == 8 &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.true))).length == 1 &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.false))).length == 3 &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalJsExpr) (exprHasIntLit 4294967295 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppExpr) (exprHasIntLit (-1) 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCsExpr) (exprHasIntLit (-1) 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppExpr) (· == mkConst `BabelJs.ExprRes.crashedUb)))
        else if specNm == `BabelJs.Converse.C03_ConverseParamSwapAndSubOrderDiscriminates then
          !(hasNoDiseqConsts normVal && normVal.consumeMData.getAppFn.isConstOf ``Exists && leaves.length == 6 &&
            !used.contains `BabelJs.JsNum.negInf && !used.contains `BabelJs.ExprRes.crashedUb &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.true))).length == 1 &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkExprFourWay) (· == mkConst ``Bool.false))).length == 2 &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalJsExpr) (exprHasIntLit 7 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppExpr) (exprHasIntLit (-7) 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCsExpr) (exprHasIntLit (-7) 16)))
        else if specNm == `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates then
          !(hasNoDiseqConsts normVal && normVal.consumeMData.getAppFn.isConstOf ``Exists && leaves.length == 6 &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.verifyConversionBundle) (· == mkConst ``Bool.false)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.reverseCppChecked) (fun r => r.getAppFn.isConstOf ``Option.none)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.reverseCsChecked) (fun r => r.getAppFn.isConstOf ``Option.none)) &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalJsUnit) (exprHasIntLit 37 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCpp20Unit) (exprHasIntLit 999 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCSharp13Unit) (exprHasIntLit 999 16)))
        else if specNm == `BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates then
          let topClauses := flattenAndHyps 8 normVal
          !(hasNoDiseqConsts normVal && topClauses.length == 2 &&
            topClauses.any (fun cl =>
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.getAppFn.isConstOf ``Exists && lfs.length == 6 &&
              (lfs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkStmtsFourWay) (· == mkConst ``Bool.true))).length == 1 &&
              (lfs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkStmtsFourWay) (· == mkConst ``Bool.false))).length == 2 &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalJsStmts) (· == mkConst `BabelJs.ExecStatus.crashed)) &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCppStmts) (exprHasIntLit 99 16)) &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCsStmts) (exprHasIntLit 99 16))) &&
            topClauses.any (fun cl =>
              let lfs := (collectNormSpecAtomicLeaves 32 false true cl).map (fun (_, _, x) => x)
              cl.getAppFn.isConstOf ``Exists && lfs.length == 6 &&
              (lfs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkStmtsFourWay) (· == mkConst ``Bool.true))).length == 1 &&
              (lfs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkStmtsFourWay) (· == mkConst ``Bool.false))).length == 2 &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalJsStmts) (exprHasIntLit 30 16)) &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCppStmts) (exprHasIntLit 25 16)) &&
              lfs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCsStmts) (exprHasIntLit 25 16))))
        else if specNm == `BabelJs.Converse.C06_HostileSuiteLoudZero then
          !(hasNoDiseqConsts normVal && !used.contains ``Exists && !used.contains `BabelJs.VerifierFault.all &&
            topConjCount == 2 && leaves.length == 2 &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf ``List.length && l.getUsedConstants.contains `BabelJs.hostileProbes)
              (fun r => extractNatGroundLit? 8 r == some 35)) &&
            leaves.any (fun (u, ts, lf) => u && ts && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.evalHostileProbe && l.getUsedConstants.contains ``Option.none)
              (· == mkConst ``Bool.false) lf))
        else if specNm == `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed then
          !(hasNoDiseqConsts normVal && leaves.length == 4 &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf ``List.length && l.getUsedConstants.contains `BabelJs.VerifierFault.all)
              (fun r => extractNatGroundLit? 8 r == some 16)) &&
            leaves.any (fun (u, _, lf) => u && lf.consumeMData.getAppFn.isConstOf ``Membership.mem && lf.getUsedConstants.contains `BabelJs.hostileProbes) &&
            leaves.any (fun (u, _, lf) => u && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.evalHostileProbe && l.getUsedConstants.contains ``Option.none)
              (· == mkConst ``Bool.false) lf) &&
            leaves.any (fun (u, _, lf) => u && isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.evalHostileProbe && l.getUsedConstants.contains ``Option.some)
              (· == mkConst ``Bool.true) lf))
        else if specNm == `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates then
          !(hasNoDiseqConsts normVal && !used.contains `BabelJs.VerifierFault.all && leaves.length == 7 &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.validateDyckLifoGate) (· == mkConst ``Bool.false)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalJsExpr) (· == mkConst `BabelJs.ExprRes.panickedTrap)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppExpr) (· == mkConst `BabelJs.ExprRes.panickedTrap)) &&
            spineExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCsExpr) (· == mkConst `BabelJs.ExprRes.panickedTrap)) &&
            allLeafExprs.any (fun lf => lf.consumeMData.getAppFn.isConstOf ``Membership.mem && lf.getUsedConstants.contains `BabelJs.hostileProbes) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalHostileProbe && l.getUsedConstants.contains ``Option.none) (· == mkConst ``Bool.false)) &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalHostileProbe && l.getUsedConstants.contains `BabelJs.VerifierFault.VF05DisableLiveOutlineAndCoverageFloor) (· == mkConst ``Bool.true)))
        else if specNm == `BabelJs.Theorems.T21_SymmetricTargetOriginCppAndCsByteIdenticalRoundtrip then
          !(hasNoDiseqConsts normVal && topConjCount == 7 &&
            hasBareNonPipe 2 && hasBareNonPipe 3 &&
            used.contains `BabelJs.verifyTargetOriginPair &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.TargetOriginPairBundle 4 `BabelJs.TargetOriginPairBundle.recoveredCppBytes 16)
              (fun r => r.getAppFn.isConstOf `BabelJs.Cpp20OriginUnit.rawBytes)) &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.TargetOriginPairBundle 5 `BabelJs.TargetOriginPairBundle.recoveredCsBytes 16)
              (fun r => r.getAppFn.isConstOf `BabelJs.CSharp13OriginUnit.rawBytes)) &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.CoupledJsFromTarget 0 `BabelJs.CoupledJsFromTarget.liveJs 16)
              (exprHasStructProj `BabelJs.TargetOriginPairBundle 6 `BabelJs.TargetOriginPairBundle.reemittedJsFromCppLive 16)) &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.CoupledJsFromTarget 0 `BabelJs.CoupledJsFromTarget.liveJs 16)
              (exprHasStructProj `BabelJs.TargetOriginPairBundle 7 `BabelJs.TargetOriginPairBundle.reemittedJsFromCsLive 16)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.evalCppMulAddProbe)
              (· == mkConst `BabelJs.evalJsMulAddProbe)))
        else if specNm == `BabelJs.Theorems.T22_TargetOriginLiveJsTamperRefused then
          !(hasNoDiseqConsts normVal && topConjCount == 3 &&
            hasAllConsts [`BabelJs.reverseJsToTargetChecked, `BabelJs.decodeBjr1PayloadToBytes, `BabelJs.buildTargetOriginPoolsFromLiveJs] &&
            spineExprs.any (isEqSides
              (exprHasStructProj `BabelJs.Bjr1Footer 0 `BabelJs.Bjr1Footer.targetLang 16)
              (fun r => (r.getAppFn.isConstOf ``ite || r.getAppFn.isConstOf ``dite))) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.decodeBjr1PayloadToBytes && l.getUsedConstants.contains `BabelJs.buildTargetOriginPoolsFromLiveJs)
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getAppArgs.any (·.consumeMData.isBVar))) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isBVar)
              (fun r => r.getAppFn.isConstOf ``Option.some && exprHasStructProj `BabelJs.CoupledJsFromTarget 0 `BabelJs.CoupledJsFromTarget.liveJs 16 r)))
        else if specNm == `BabelJs.Theorems.T23_TargetOriginPutGetExactBytes then
          !(hasNoDiseqConsts normVal && topConjCount == 2 &&
            hasAllConsts [`BabelJs.reverseJsToTargetChecked, `BabelJs.convertCppOriginToJs, `BabelJs.convertCsOriginToJs] &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.reverseJsToTargetChecked && l.getUsedConstants.contains `BabelJs.convertCppOriginToJs)
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getUsedConstants.contains `BabelJs.Cpp20OriginUnit.rawBytes)) &&
            spineExprs.any (isEqSides
              (fun l => l.getAppFn.isConstOf `BabelJs.reverseJsToTargetChecked && l.getUsedConstants.contains `BabelJs.convertCsOriginToJs)
              (fun r => r.getAppFn.isConstOf ``Option.some && r.getUsedConstants.contains `BabelJs.CSharp13OriginUnit.rawBytes)))
        else if specNm == `BabelJs.Converse.C09_PureDescriptionsIffValidatorAdequacy then
          let topClauses := flattenAndHyps 8 normVal
          !(hasNoDiseqConsts normVal && topClauses.length == 2 &&
            topClauses.any (fun cl =>
              cl.isForall && cl.getUsedConstants.contains `BabelJs.verifyConversionBundle &&
              cl.getUsedConstants.contains `BabelJs.Descriptions.pureConversionBundleCorrectBool) &&
            topClauses.any (fun cl =>
              cl.isForall && cl.getUsedConstants.contains `BabelJs.verifyTargetOriginPair &&
              cl.getUsedConstants.contains `BabelJs.Descriptions.pureTargetOriginPairCorrectBool))
        else if specNm == `BabelJs.Converse.C10_ConverseTargetOriginDriftAndLiveJsTamperDiscriminate then
          !(hasNoDiseqConsts normVal && normVal.consumeMData.getAppFn.isConstOf ``Exists && leaves.length == 6 &&
            allLeafExprs.any (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.verifyTargetOriginPair) (· == mkConst ``Bool.false)) &&
            (allLeafExprs.filter (isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.reverseJsToTargetChecked) (fun r => r.getAppFn.isConstOf ``Option.none))).length == 2 &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalJsUnit) (exprHasIntLit 999 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCpp20Unit) (exprHasIntLit 42 16)) &&
            allLeafExprs.any (isEqSides (fun l => l.getUsedConstants.contains `BabelJs.evalCSharp13Unit) (exprHasIntLit 42 16)))
        else if specNm == `BabelJs.Converse.C11_ConverseFpContractFmaFusionDiscriminates then
          !(topConjCount == 6 && (spineExprs.filter hasNoDiseqConsts).length == 5 &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkFpContractOff) (· == mkConst ``Bool.true) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.checkFpContractOff) (· == mkConst ``Bool.false) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides (· == mkConst `BabelJs.evalJsMulAddProbe) (exprHasIntLit 0 16) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides (· == mkConst `BabelJs.evalCsMulAddProbe) (exprHasIntLit 0 16) lf) &&
            spineExprs.any (fun lf => hasNoDiseqConsts lf && isEqSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppMulAddProbe && l.getUsedConstants.contains ``Bool.true) (exprHasIntLit 0 16) lf) &&
            spineExprs.any (isNeSides (fun l => l.getAppFn.isConstOf `BabelJs.evalCppMulAddProbe && l.getUsedConstants.contains ``Bool.false) (exprHasIntLit 0 16)))
        else
          true

private def hasPartialExecOutcomeProj : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .proj `BabelJs.ExecOutcome _ _ => true
    | .proj _ _ s => hasPartialExecOutcomeProj fuel s
    | .const nm _ =>
      nm == `BabelJs.ExecOutcome.status ||
      nm == `BabelJs.ExecOutcome.returnVal ||
      nm == `BabelJs.ExecOutcome.trace
    | .app f a => hasPartialExecOutcomeProj fuel f || hasPartialExecOutcomeProj fuel a
    | .lam _ d b _ => hasPartialExecOutcomeProj fuel d || hasPartialExecOutcomeProj fuel b
    | .forallE _ d b _ => hasPartialExecOutcomeProj fuel d || hasPartialExecOutcomeProj fuel b
    | .letE _ t v b _ =>
      hasPartialExecOutcomeProj fuel t || hasPartialExecOutcomeProj fuel v || hasPartialExecOutcomeProj fuel b
    | _ => false

private def isSameHeadCongrEcho (env : Environment) (lctx : LocalContext) (eRaw : Lean.Expr) : Bool :=
  let e := eRaw.consumeMData
  let sidesOpt : Option (Lean.Expr × Lean.Expr) :=
    if (e.getAppFn.isConstOf ``Eq || e.getAppFn.isConstOf ``Ne) && e.getAppArgs.size == 3 then
      some (e.getAppArgs[1]!.consumeMData, e.getAppArgs[2]!.consumeMData)
    else if e.getAppFn.isConstOf ``Not && e.getAppArgs.size == 1 then
      let inner := e.getAppArgs[0]!.consumeMData
      if inner.getAppFn.isConstOf ``Eq && inner.getAppArgs.size == 3 then
        some (inner.getAppArgs[1]!.consumeMData, inner.getAppArgs[2]!.consumeMData)
      else none
    else none
  match sidesOpt with
  | none => false
  | some (lhs, rhs) =>
    match lhs, rhs with
    | .proj sL iL _, .proj sR iR _ => sL == sR && iL == iR
    | _, _ =>
      match lhs.getAppFn, rhs.getAppFn with
      | .const fnL _, .const fnR _ =>
        let argsL := lhs.getAppArgs
        let argsR := rhs.getAppArgs
        if fnL != fnR || argsL.isEmpty || argsL.size != argsR.size then false
        else if fnL == `BabelJs.stripLiveFooterCpp || fnL == `BabelJs.stripLiveFooterCs then
          let checkCrossCppPair (x y : Lean.Expr) : Bool :=
            match x.consumeMData, y.consumeMData with
            | .proj `BabelJs.ConversionBundle iX sX, .proj `BabelJs.ConversionBundle iY sY =>
              sX.consumeMData == sY.consumeMData && ((iX == 8 && iY == 2) || (iX == 2 && iY == 8))
            | _, _ => false
          argsL.size == 1 && checkCrossCppPair argsL[0]! argsR[0]!
        else if fnL == `BabelJs.nonVacuousProgress && argsL.size == 1 then
          argsL[0]!.consumeMData.getAppFn == argsR[0]!.consumeMData.getAppFn
        else if fnL == ``List.map && argsL.size == 4 then
          match Kernel.isDefEq env lctx argsL[2]! argsR[2]! with
          | .ok true => true
          | _ => false
        else true
      | _, _ => false

private def hasDisallowedLambdaInLeaf (env : Environment) (lctx : LocalContext) (underUnivObj : Bool) :
    Nat → Bool → Bool → Lean.Expr → Nat → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, allowCb, inRevCb, eRaw, specMatchKind =>
    let e := eRaw.consumeMData
    let gateHeads : List Name := [
      `BabelJs.validateInvisibleGate,
      `BabelJs.checkInvisibleClean,
      `BabelJs.stepDyckStack,
      `BabelJs.validateDyckLifoGate,
      `BabelJs.validateOutlineFloorGate,
      `BabelJs.validateFooterEnvelope,
      `BabelJs.validateCompactVarintFrames,
      `BabelJs.verifyClaimsAux,
      `BabelJs.verifyItemClaimsTable,
      `BabelJs.checkStmtStepFourWay,
      `BabelJs.checkStmtsFourWay,
      `BabelJs.checkNumCorresponding,
      `BabelJs.checkExprFourWay,
      `BabelJs.validateStringLiteralsGate,
      `BabelJs.verifyConversionBundle,
      `BabelJs.reverseCppChecked,
      `BabelJs.reverseCsChecked,
      `BabelJs.claimOriginSlot,
      `BabelJs.verifyPasteBackBundle,
      `BabelJs.verifyTargetOriginPair,
      `BabelJs.reverseJsToTargetChecked,
      `BabelJs.checkFpContractOff
    ]
    match e with
    | .lam nm dom body bi =>
      let lfv1 : FVarId := { name := Name.mkNum `_cbkfv (fuel * 4) }
      let lfv2 : FVarId := { name := Name.mkNum `_cbkfv (fuel * 4 + 1) }
      let lctx1 := lctx.mkLocalDecl lfv1 nm dom bi
      let lctx2 := lctx1.mkLocalDecl lfv2 (Name.mkSimple s!"{nm}_cbclone") dom bi
      let b1 := body.instantiate1 (mkFVar lfv1)
      let b2 := body.instantiate1 (mkFVar lfv2)
      let deadCbBinder := match Kernel.isDefEq env lctx2 b1 b2 with
        | .ok true => true
        | _ => false
      if specMatchKind == 1 then
        let isTypeMotive := match Kernel.check env lctx1 b1 >>= Kernel.whnf env lctx1 with
          | .ok (.sort _) => true
          | _ => false
        !isTypeMotive ||
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb dom 0 ||
        hasDisallowedLambdaInLeaf env lctx1 underUnivObj fuel false inRevCb b1 0
      else if specMatchKind == 2 then
        (dom.consumeMData != mkConst ``Unit && deadCbBinder) ||
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb dom 0 ||
        hasDisallowedLambdaInLeaf env lctx1 underUnivObj fuel false inRevCb b1 0
      else if !allowCb then true
      else
        let used := body.getUsedConstants
        let mentionsGate := used.any fun u => gateHeads.any (transitivelyMentionsConst env 16 u)
        -- Under universal quantifiers (`T11`), only function-typed outer `FVar`s (`parseJsBytes`) may enter `reemit`!
        let smugglesObjFVar := underUnivObj &&
          (lctx.decls.toList.filterMap id |>.any fun d =>
            (d.fvarId.name.toString.splitOn "_cb").length == 1 &&
            !d.type.consumeMData.isForall &&
            e.containsFVar d.fvarId)
        mentionsGate || (underUnivObj && deadCbBinder) || smugglesObjFVar ||
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb dom 0 ||
        hasDisallowedLambdaInLeaf env lctx1 underUnivObj fuel false inRevCb b1 0
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let isRevChecked :=
        fn.isConstOf `BabelJs.reverseCppChecked || fn.isConstOf `BabelJs.reverseCsChecked
      let isRevTargetChecked :=
        fn.isConstOf `BabelJs.reverseJsToTargetChecked
      let isOptMap := inRevCb && fn.isConstOf ``Option.map && args.size >= 4
      let isOwnSpecMatcher := match fn with
        | .const mnm _ =>
          let uM := unwrapPrivateInLibrary `BabelJs 8 mnm.eraseMacroScopes
          ((`BabelJs.Theorems).isPrefixOf uM || (`BabelJs.Converse).isPrefixOf uM) &&
          (match uM with | .str _ last => last.startsWith "match_" | _ => false)
        | _ => false
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb fn 0 ||
      (List.range args.size).any fun idx =>
        let subAllow := (isRevChecked && idx == 0) || (isRevTargetChecked && idx == 1) || (isOptMap && idx == 2)
        let subInRev := inRevCb || (isRevChecked && idx == 0)
        let subMatchKind := if isOwnSpecMatcher then (if idx == 0 then 1 else if idx >= 2 then 2 else 0) else 0
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel subAllow subInRev args[idx]! subMatchKind
    | .forallE nm d b bi =>
      let bfv : FVarId := { name := Name.mkNum `_cbpfv (fuel * 4 + 2) }
      let lctx' := lctx.mkLocalDecl bfv nm d bi
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb d 0 ||
      hasDisallowedLambdaInLeaf env lctx' underUnivObj fuel false inRevCb (b.instantiate1 (mkFVar bfv)) 0
    | .letE nm t v b _ =>
      let bfv : FVarId := { name := Name.mkNum `_cblfv (fuel * 4 + 3) }
      let lctx' := lctx.mkLocalDecl bfv nm t .default
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb t 0 ||
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb v 0 ||
      hasDisallowedLambdaInLeaf env lctx' underUnivObj fuel false inRevCb (b.instantiate1 (mkFVar bfv)) 0
    | .proj _ _ s => hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb s 0
    | _ => false

private def hasForbiddenConstUnderGatePrem (env : Environment) (validatorConsts : Std.HashSet Name)
    (premHyps : List Lean.Expr) (leaf : Lean.Expr) : Bool :=
  let gateHeads : List Name := [
    `BabelJs.validateInvisibleGate,
    `BabelJs.checkInvisibleClean,
    `BabelJs.stepDyckStack,
    `BabelJs.validateDyckLifoGate,
    `BabelJs.validateOutlineFloorGate,
    `BabelJs.validateFooterEnvelope,
    `BabelJs.validateCompactVarintFrames,
    `BabelJs.verifyClaimsAux,
    `BabelJs.verifyItemClaimsTable,
    `BabelJs.checkStmtStepFourWay,
    `BabelJs.checkStmtsFourWay,
    `BabelJs.checkNumCorresponding,
    `BabelJs.checkExprFourWay,
    `BabelJs.validateStringLiteralsGate,
    `BabelJs.verifyConversionBundle,
    `BabelJs.reverseCppChecked,
    `BabelJs.reverseCsChecked,
    `BabelJs.claimOriginSlot,
    `BabelJs.verifyPasteBackBundle,
    `BabelJs.verifyTargetOriginPair,
    `BabelJs.reverseJsToTargetChecked,
    `BabelJs.checkFpContractOff
  ]
  let constPremGates : List Name := premHyps.filterMap fun pRaw =>
    let p := pRaw.consumeMData
    if p.getAppFn.isConstOf ``Eq && p.getAppArgs.size == 3 then
      let checkSide (s : Lean.Expr) : Option Name :=
        match s.consumeMData.getAppFn with
        | .const gnm _ => if gateHeads.contains gnm then some gnm else none
        | _ => none
      (checkSide p.getAppArgs[1]!).orElse fun _ => checkSide p.getAppArgs[2]!
    else none
  let used := leaf.getUsedConstants
  if used.any isDerivedOrPrivateBabelConst then true
  else if constPremGates.isEmpty then false
  else
    let allowedValForGate (gnm : Name) : List Name :=
      if gnm == `BabelJs.verifyConversionBundle then
        [`BabelJs.expectedFnSymbol, `BabelJs.expectedRecSymbol,
         `BabelJs.stripLiveFooterCpp, `BabelJs.stripLiveFooterCs,
         `BabelJs.computeRequiredAxioms, `BabelJs.isStrictlySortedUniqueStrings]
      else if gnm == `BabelJs.reverseCppChecked || gnm == `BabelJs.reverseCsChecked then
        [`BabelJs.stripLiveFooterCpp, `BabelJs.stripLiveFooterCs]
      else if gnm == `BabelJs.verifyPasteBackBundle then
        [`BabelJs.decompileCppStmtsToMir, `BabelJs.decompileCsStmtsToMir]
      else if gnm == `BabelJs.reverseJsToTargetChecked then
        [`BabelJs.decodeBjr1PayloadToBytes, `BabelJs.buildTargetOriginPoolsFromLiveJs]
      else if gnm == `BabelJs.claimOriginSlot then
        [`BabelJs.claimOriginSlot]
      else []
    constPremGates.any fun gnm =>
      let allowedVal := allowedValForGate gnm
      used.any fun u =>
        let isValMod := validatorConsts.contains u ||
          (match env.getModuleIdxFor? u with
           | some midx => env.header.moduleNames[midx.toNat]? == some `BabelJs.Validator
           | none => false)
        (isValMod && !allowedVal.contains u) ||
        mentionsSampleFixtureConst (mkConst u) ||
        (if gnm == `BabelJs.claimOriginSlot && u == `BabelJs.claimOriginSlot then false
         else (`BabelJs).isPrefixOf (unwrapPrivateInLibrary `BabelJs 8 u) &&
              gateHeads.any (transitivelyMentionsConst env 20 u))

private def peelConverseProjWithKind (xRaw : Lean.Expr) : Option Nat × Lean.Expr :=
  let x := xRaw.consumeMData
  match x with
  | .proj `BabelJs.ExecOutcome idx s => (some idx, s.consumeMData)
  | _ =>
    if x.getAppFn.isConstOf `BabelJs.ExecOutcome.status && x.getAppArgs.size == 1 then
      (some 0, x.getAppArgs[0]!.consumeMData)
    else if x.getAppFn.isConstOf `BabelJs.ExecOutcome.returnVal && x.getAppArgs.size == 1 then
      (some 1, x.getAppArgs[0]!.consumeMData)
    else if x.getAppFn.isConstOf `BabelJs.ExecOutcome.trace && x.getAppArgs.size == 1 then
      (some 2, x.getAppArgs[0]!.consumeMData)
    else
      (none, x)

private def replaceTermDefEq (env : Environment) (lctx : LocalContext)
    (target targetTy replacement : Lean.Expr) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, e =>
    let e' := e.consumeMData
    if !e'.hasFVar then e
    else if e' == replacement then e
    else if e' == target then replacement
    else if !e'.hasLooseBVars && (e'.isApp || e'.isProj) &&
            (e'.getAppFn == target.getAppFn ||
             (match target.getAppFn with
              | .fvar gfv => e'.containsFVar gfv
              | .const gnm _ =>
                (match env.find? gnm with
                 | some (.defnInfo dv) =>
                   dv.value.approxDepth.toNat < 12 ||
                   (e'.getUsedConstants.any fun u => transitivelyMentionsConst env 20 u gnm)
                 | _ => true)
              | _ => true)) &&
            (match Kernel.check env lctx e' with
             | .ok ety =>
               (match Kernel.isDefEq env lctx ety targetTy with | .ok true => true | _ => false) &&
               (match Kernel.isDefEq env lctx e' target with | .ok true => true | _ => false)
             | .error _ => false) then
      replacement
    else match e' with
      | .app f a => .app (replaceTermDefEq env lctx target targetTy replacement fuel f) (replaceTermDefEq env lctx target targetTy replacement fuel a)
      | .lam n d b bi =>
        let d' := replaceTermDefEq env lctx target targetTy replacement fuel d
        let bfv : FVarId := { name := Name.mkNum `_rtlam (fuel * 4 + 1) }
        let lctx' := lctx.mkLocalDecl bfv n d' bi
        let bInst := replaceTermDefEq env lctx' target targetTy replacement fuel (b.instantiate1 (mkFVar bfv))
        .lam n d' (bInst.abstract #[mkFVar bfv]) bi
      | .forallE n d b bi =>
        let d' := replaceTermDefEq env lctx target targetTy replacement fuel d
        let bfv : FVarId := { name := Name.mkNum `_rtpi (fuel * 4 + 2) }
        let lctx' := lctx.mkLocalDecl bfv n d' bi
        let bInst := replaceTermDefEq env lctx' target targetTy replacement fuel (b.instantiate1 (mkFVar bfv))
        .forallE n d' (bInst.abstract #[mkFVar bfv]) bi
      | .letE n t v b nd =>
        let t' := replaceTermDefEq env lctx target targetTy replacement fuel t
        let v' := replaceTermDefEq env lctx target targetTy replacement fuel v
        let bfv : FVarId := { name := Name.mkNum `_rtlet (fuel * 4 + 3) }
        let lctx' := lctx.mkLocalDecl bfv n t' .default
        let bInst := replaceTermDefEq env lctx' target targetTy replacement fuel (b.instantiate1 (mkFVar bfv))
        .letE n t' v' (bInst.abstract #[mkFVar bfv]) nd
      | .proj tn i s => .proj tn i (replaceTermDefEq env lctx target targetTy replacement fuel s)
      | other => other

private def reduceOptionIota : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .app .. =>
      let fn' := reduceOptionIota fuel e.getAppFn
      let args' := e.getAppArgs.map (reduceOptionIota fuel)
      if fn' matches .lam .. then
        reduceOptionIota fuel (fn'.beta args')
      else if fn'.isConstOf ``cond && args'.size >= 4 then
        let cArg := args'[1]!.consumeMData
        if cArg == mkConst ``Bool.true then
          reduceOptionIota fuel (mkAppN args'[2]! (args'.extract 4 args'.size))
        else if cArg == mkConst ``Bool.false then
          reduceOptionIota fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``Bool.not && args'.size == 1 then
        if args'[0]!.consumeMData == mkConst ``Bool.true then mkConst ``Bool.false
        else if args'[0]!.consumeMData == mkConst ``Bool.false then mkConst ``Bool.true
        else mkAppN fn' args'
      else if fn'.isConstOf ``Bool.and && args'.size == 2 then
        if args'[0]!.consumeMData == mkConst ``Bool.false || args'[1]!.consumeMData == mkConst ``Bool.false then
          mkConst ``Bool.false
        else if args'[0]!.consumeMData == mkConst ``Bool.true then args'[1]!
        else if args'[1]!.consumeMData == mkConst ``Bool.true then args'[0]!
        else mkAppN fn' args'
      else if fn'.isConstOf ``Bool.or && args'.size == 2 then
        if args'[0]!.consumeMData == mkConst ``Bool.true || args'[1]!.consumeMData == mkConst ``Bool.true then
          mkConst ``Bool.true
        else if args'[0]!.consumeMData == mkConst ``Bool.false then args'[1]!
        else if args'[1]!.consumeMData == mkConst ``Bool.false then args'[0]!
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.getD && args'.size >= 3 then
        let optArg := args'[1]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          reduceOptionIota fuel (mkAppN optArg.getAppArgs[1]! (args'.extract 3 args'.size))
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          reduceOptionIota fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.isSome && args'.size == 2 then
        let optArg := args'[1]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          mkConst ``Bool.true
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          mkConst ``Bool.false
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.isNone && args'.size == 2 then
        let optArg := args'[1]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          mkConst ``Bool.false
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          mkConst ``Bool.true
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.map && args'.size >= 4 then
        let optArg := args'[3]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          reduceOptionIota fuel
            (mkAppN (mkApp2 (mkConst ``Option.some [fn'.constLevels![1]!]) args'[1]! (mkApp args'[2]! optArg.getAppArgs[1]!))
              (args'.extract 4 args'.size))
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          reduceOptionIota fuel
            (mkAppN (mkApp (mkConst ``Option.none [fn'.constLevels![1]!]) args'[1]!) (args'.extract 4 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.elim && args'.size >= 5 then
        let optArg := args'[2]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          reduceOptionIota fuel (mkAppN (mkApp args'[4]! optArg.getAppArgs[1]!) (args'.extract 5 args'.size))
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          reduceOptionIota fuel (mkAppN args'[3]! (args'.extract 5 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``Option.bind && args'.size >= 4 then
        let optArg := args'[2]!.consumeMData
        if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
          reduceOptionIota fuel (mkAppN args'[3]! (#[optArg.getAppArgs[1]!] ++ args'.extract 4 args'.size))
        else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
          reduceOptionIota fuel
            (mkAppN (mkApp (mkConst ``Option.none [fn'.constLevels![1]!]) args'[1]!) (args'.extract 4 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``List.headD && args'.size >= 3 then
        let lst := args'[1]!.consumeMData
        if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
          reduceOptionIota fuel (mkAppN lst.getAppArgs[1]! (args'.extract 3 args'.size))
        else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
          reduceOptionIota fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
        else mkAppN fn' args'
      else if fn'.isConstOf ``List.getD && args'.size >= 4 then
        let lst := args'[1]!.consumeMData
        if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
          reduceOptionIota fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
        else if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
          match extractNatGroundLit? 8 args'[2]! with
          | some 0 => reduceOptionIota fuel (mkAppN lst.getAppArgs[1]! (args'.extract 4 args'.size))
          | some (k + 1) =>
            reduceOptionIota fuel
              (mkAppN (mkApp4 fn' args'[0]! lst.getAppArgs[2]! (mkNatLit k) args'[3]!)
                (args'.extract 4 args'.size))
          | none => mkAppN fn' args'
        else mkAppN fn' args'
      else mkAppN fn' args'
    | .lam n d b bi => .lam n (reduceOptionIota fuel d) (reduceOptionIota fuel b) bi
    | .forallE n d b bi => .forallE n (reduceOptionIota fuel d) (reduceOptionIota fuel b) bi
    | .letE n t v b nd => .letE n (reduceOptionIota fuel t) (reduceOptionIota fuel v) (reduceOptionIota fuel b) nd
    | .proj tn i s => .proj tn i (reduceOptionIota fuel s)
    | other => other

private def substEqPremisesAndReduce (env : Environment) (lctx : LocalContext)
    (premHyps : List Lean.Expr) (e : Lean.Expr) : Lean.Expr :=
  if lctx.isEmpty || premHyps.isEmpty then e
  else
    let allowedSubstHeads : List Name := [
      `BabelJs.validateInvisibleGate,
      `BabelJs.checkStmtsFourWay,
      `BabelJs.checkNumCorresponding,
      `BabelJs.checkExprFourWay,
      `BabelJs.validateStringLiteralsGate,
      `BabelJs.verifyConversionBundle,
      `BabelJs.reverseCppChecked,
      `BabelJs.reverseCsChecked,
      `BabelJs.claimOriginSlot,
      `BabelJs.verifyPasteBackBundle,
      `BabelJs.verifyTargetOriginPair,
      `BabelJs.reverseJsToTargetChecked,
      `BabelJs.checkFpContractOff
    ]
    let isAllowedSubstLhs (x : Lean.Expr) : Bool :=
      match x.getAppFn with
      | .fvar _ => !x.getAppArgs.isEmpty
      | .const nm _ => allowedSubstHeads.contains nm
      | _ => false
    let sub := premHyps.foldl (fun cur pRaw =>
      let p := pRaw.consumeMData
      if p.getAppFn.isConstOf ``Eq && p.getAppArgs.size == 3 then
        let eqTy := p.getAppArgs[0]!.consumeMData
        let pl := p.getAppArgs[1]!.consumeMData
        let pr := p.getAppArgs[2]!.consumeMData
        if isAllowedSubstLhs pl && pl.hasFVar && !pl.hasLooseBVars && replaceExactSubexpr pl (mkConst ``Unit.unit) 16 pr == pr then
          replaceTermDefEq env lctx pl eqTy pr 32 cur
        else if isAllowedSubstLhs pr && pr.hasFVar && !pr.hasLooseBVars && replaceExactSubexpr pr (mkConst ``Unit.unit) 16 pl == pl then
          replaceTermDefEq env lctx pr eqTy pl 32 cur
        else cur
      else cur) e
    if sub == e then e else reduceOptionIota 24 sub

private def auditSemanticKernelNonVacuityAux (env : Environment)
    (validatorConsts coreConsts : Std.HashSet Name) :
    Bool → Bool → LocalContext → List (FVarId × FVarId) → List Lean.Expr → Nat → Lean.Expr → Bool
  | _, _, _, _, _, 0, _ => true
  | didSubst, underUnivObj, lctx, objPairs, premHyps, fuel + 1, e =>
    let e' := e.consumeMData
    match e' with
    | .letE _ _ val body _ =>
      auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx objPairs premHyps fuel (body.instantiate1 val)
    | .forallE nm dom body bi =>
      let isProp := match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
        | .ok (.sort .zero) => true
        | _ => false
      let depOrUnprobedObj := !isProp && (
        (lctx.decls.toList.filterMap id |>.any (fun d => dom.containsFVar d.fvarId)) ||
        (groundProbesForType env dom).length < 2)
      let closedPremise := isProp && !(lctx.decls.toList.filterMap id |>.any (fun d => dom.containsFVar d.fvarId))
      let objFVars := objPairs.map Prod.fst
      let pinnedPremise := isProp && (
        (underUnivObj && mentionsSampleFixtureConst dom) ||
        isDisallowedPremiseAtom env validatorConsts lctx 12 dom ||
        hasPinnedObjFVarPremise env lctx objFVars 8 dom)
      let fv1 : FVarId := { name := Name.mkNum `_kfv (fuel * 4) }
      let fv2 : FVarId := { name := Name.mkNum `_kfv (fuel * 4 + 1) }
      let lctx1 := lctx.mkLocalDecl fv1 nm dom bi
      let lctx2 := if isProp then lctx1 else lctx1.mkLocalDecl fv2 (Name.mkSimple s!"{nm}_clone") dom bi
      let nextPairs := if isProp then objPairs else (fv1, fv2) :: objPairs
      let nextUniv := underUnivObj || !isProp
      let nextPrems := if isProp then decomposeBoolPremiseAtoms 12 dom ++ premHyps else premHyps
      depOrUnprobedObj || closedPremise || pinnedPremise ||
      arePremisesUnsatOnBoolTruthTable env coreConsts lctx2 nextPrems ||
      auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false nextUniv lctx2 nextPairs nextPrems fuel (body.instantiate1 (mkFVar fv1))
    | _ =>
      if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
        let conjs := flattenAndHyps 32 e'
        let dupConj := hasDuplicateConjInList env lctx conjs
        let missingBinder := objPairs.any fun (fv1, fv2) =>
          !(conjs.any (isBinderLivePostPremise env lctx fv1 fv2 32))
        let premiseOnlyDrop := conjs.any fun c =>
          objPairs.any fun (fv1, fv2) =>
            !defIgnoreFVar env lctx fv1 fv2 c && !isBinderLivePostPremise env lctx fv1 fv2 32 c
        dupConj || missingBinder || premiseOnlyDrop || conjs.any (fun c =>
          let liveForC := objPairs.filter (fun (fv1, fv2) => isBinderLivePostPremise env lctx fv1 fv2 32 c)
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx liveForC premHyps fuel c)
      else
        let eSub := if didSubst then e' else substEqPremisesAndReduce env lctx premHyps e'
        if !didSubst && eSub != e' &&
           auditSemanticKernelNonVacuityAux env validatorConsts coreConsts true underUnivObj lctx objPairs premHyps fuel eSub then
          true
        else if e'.getAppFn.isConstOf ``Or && e'.getAppArgs.size == 2 then
          let a := e'.getAppArgs[0]!
          let b := e'.getAppArgs[1]!
          let disjs := flattenOrDisjuncts 16 e'
          let rawBoolClasses := collectBoolAtomClasses env lctx [e']
          let tooManyBoolAtoms := rawBoolClasses.length > 8
          let boolClasses := rawBoolClasses.take 8
          let rows := cartesianBoolClassAssignments (boolClasses.map (fun cls => (cls, [mkConst ``Bool.true, mkConst ``Bool.false])))
          let boolOrTaut := !boolClasses.isEmpty && !rows.isEmpty && rows.all fun asgn =>
            disjs.any fun d => isLeafDefTrivial env lctx (applyBoolClassAssignment asgn d)
          let nonBoolOrAbsorbed := isLeafAbsorbedByProbes env coreConsts lctx e'
          let deadInDisj := objPairs.any fun (fv1, fv2) =>
            !(isBinderLivePostPremise env lctx fv1 fv2 32 a && isBinderLivePostPremise env lctx fv1 fv2 32 b)
          tooManyBoolAtoms || boolOrTaut || nonBoolOrAbsorbed || deadInDisj ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx objPairs premHyps fuel a ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx objPairs premHyps fuel b
        else if e'.getAppFn.isConstOf ``Iff && e'.getAppArgs.size == 2 then
          let a := e'.getAppArgs[0]!
          let b := e'.getAppArgs[1]!
          let iffDefEq := match Kernel.isDefEq env lctx a b with | .ok true => true | _ => false
          let rawBoolClasses := collectBoolAtomClasses env lctx [e']
          let tooManyBoolAtoms := rawBoolClasses.length > 8
          let boolClasses := rawBoolClasses.take 8
          let rows := cartesianBoolClassAssignments (boolClasses.map (fun cls => (cls, [mkConst ``Bool.true, mkConst ``Bool.false])))
          let boolIffTaut := !boolClasses.isEmpty && !rows.isEmpty && rows.all fun asgn =>
            let ia := applyBoolClassAssignment asgn a
            let ib := applyBoolClassAssignment asgn b
            (isLeafDefTrivial env lctx ia && isLeafDefTrivial env lctx ib) ||
            (isKernelDefinitelyFalse env lctx ia && isKernelDefinitelyFalse env lctx ib)
          let iffAbsorbed := isLeafAbsorbedByProbes env coreConsts lctx e'
          let missingBinder := objPairs.any fun (fv1, fv2) =>
            !(isBinderLivePostPremise env lctx fv1 fv2 32 a || isBinderLivePostPremise env lctx fv1 fv2 32 b)
          let premiseOnlyDrop := [a, b].any fun s =>
            objPairs.any fun (fv1, fv2) =>
              !defIgnoreFVar env lctx fv1 fv2 s && !isBinderLivePostPremise env lctx fv1 fv2 32 s
          let liveA := objPairs.filter (fun (fv1, fv2) => isBinderLivePostPremise env lctx fv1 fv2 32 a)
          let liveB := objPairs.filter (fun (fv1, fv2) => isBinderLivePostPremise env lctx fv1 fv2 32 b)
          iffDefEq || tooManyBoolAtoms || boolIffTaut || iffAbsorbed || missingBinder || premiseOnlyDrop ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx liveA premHyps fuel a ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts didSubst underUnivObj lctx liveB premHyps fuel b
        else if (e'.getAppFn.isConstOf ``ite || e'.getAppFn.isConstOf ``dite) && e'.getAppArgs.size == 5 then
          let cond := e'.getAppArgs[1]!
          let tBr := e'.getAppArgs[3]!
          let eBr := e'.getAppArgs[4]!
          let deadInIte := objPairs.any fun (fv1, fv2) =>
            !(isBinderLivePostPremise env lctx fv1 fv2 32 tBr && isBinderLivePostPremise env lctx fv1 fv2 32 eBr)
          deadInIte ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false underUnivObj lctx objPairs (cond :: premHyps) fuel tBr ||
          auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false underUnivObj lctx objPairs (mkApp (mkConst ``Not) cond :: premHyps) fuel eBr
        else if e'.getAppFn.isConstOf ``Exists && e'.getAppArgs.size == 2 then
          match e'.getAppArgs[1]!.consumeMData with
          | .lam vnm dom lbody bi =>
            let fv1 : FVarId := { name := Name.mkNum `_kfv (fuel * 4 + 2) }
            let fv2 : FVarId := { name := Name.mkNum `_kfv (fuel * 4 + 3) }
            let lctx1 := (lctx.mkLocalDecl fv1 vnm dom bi).mkLocalDecl fv2 (Name.mkSimple s!"{vnm}_clone") dom bi
            let lbodyInst := lbody.instantiate1 (mkFVar fv1)
            let domSites := collectDomainSites env coreConsts 24 lbodyInst
            let witnessOnlyInInitWrapper := !(domSites.any (fun site => !defIgnoreFVar env lctx1 fv1 fv2 site))
            let domW := (match Kernel.whnf env lctx dom with | .ok w => w | .error _ => dom).consumeMData
            let unanchoredUnivExists : Bool :=
              let peeledBody := peelNestedExistsBody 8 lbodyInst
              let exConjs := flattenAndHyps 16 peeledBody
              if !underUnivObj then
                -- Closed-world Converse existential gate (`[R16-CRIT-L-02]`, `[R17-CRIT-L-02]`, `[R17-CRIT-L-03]`):
                -- Forbids scalar/JsNum Skolem witnesses, enforces negative validator rejection + positive fault flip on `C08`,
                -- and enforces negative validator rejection + concrete JS-vs-target operational divergence on `C01..C05`!
                let forbiddenTopDom : Bool :=
                  [mkConst ``Bool, mkConst ``Nat, mkConst ``Int, mkConst ``UInt8,
                   mkConst ``UInt32, mkConst ``String, mkConst `BabelJs.JsNum].contains domW
                let hasAnyExLctxFv (x : Lean.Expr) : Bool :=
                  (lctx1.decls.toList.filterMap id |>.any (fun d => x.containsFVar d.fvarId)) ||
                  (List.range 8).any (fun k => x.containsFVar ({ name := Name.mkNum `_exanchor (k + 1) } : FVarId))
                let allowedConverseValHeads : List Name := [
                  `BabelJs.checkExprFourWay,
                  `BabelJs.checkStmtsFourWay,
                  `BabelJs.verifyConversionBundle,
                  `BabelJs.reverseCppChecked,
                  `BabelJs.reverseCsChecked,
                  `BabelJs.verifyTargetOriginPair,
                  `BabelJs.reverseJsToTargetChecked,
                  `BabelJs.evalHostileProbe
                ]
                let allowedConverseJsHeads : List Name := [
                  `BabelJs.evalJsExpr,
                  `BabelJs.evalJsStmts,
                  `BabelJs.evalJsUnit
                ]
                let allowedConverseTargetHeads : List Name := [
                  `BabelJs.evalCppExpr,
                  `BabelJs.evalCsExpr,
                  `BabelJs.evalCppStmts,
                  `BabelJs.evalCsStmts,
                  `BabelJs.evalCpp20Unit,
                  `BabelJs.evalCSharp13Unit
                ]
                let allowedConverseHeads :=
                  allowedConverseValHeads ++ allowedConverseJsHeads ++ allowedConverseTargetHeads
                let isConverseValSideOk (vSide : Lean.Expr) : Bool :=
                  let v := vSide.consumeMData
                  !hasAnyExLctxFv v && (collectMaximalCoreCalls env coreConsts 16 v).isEmpty
                let extractConverseCallPair? (cjRaw : Lean.Expr) :
                    Option (Name × Option Nat × Array Lean.Expr × Lean.Expr) :=
                  let cj := cjRaw.consumeMData
                  if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                    let trySides (cSide vSide : Lean.Expr) :
                        Option (Name × Option Nat × Array Lean.Expr × Lean.Expr) :=
                      if !isConverseValSideOk vSide then none
                      else
                        let (projKind, core) := peelConverseProjWithKind cSide
                        match core.getAppFn with
                        | .const cnm _ =>
                          let cargs := core.getAppArgs
                          let revCbOk :=
                            if cnm == `BabelJs.reverseCppChecked || cnm == `BabelJs.reverseCsChecked then
                              cargs.size == 2 &&
                              match cargs[0]!.consumeMData with
                              | .lam _ _ cb _ => cb.consumeMData.getAppFn.isConstOf ``Option.some
                              | _ => false
                            else if cnm == `BabelJs.reverseJsToTargetChecked then
                              cargs.size == 3 &&
                              (cargs[0]!.consumeMData == mkConst ``Bool.false ||
                               cargs[0]!.consumeMData == mkConst ``Bool.true) &&
                              match cargs[1]!.consumeMData with
                              | .lam _ _ cb _ => cb.consumeMData.getAppFn.isConstOf ``Option.some
                              | _ => false
                            else true
                          let evalShapeOk :=
                            if [`BabelJs.evalJsExpr, `BabelJs.evalCppExpr, `BabelJs.evalCsExpr].contains cnm then
                              cargs.size == 3 && !hasAnyExLctxFv cargs[0]! &&
                              cargs[1]!.consumeMData.getAppFn.isConstOf ``List.nil &&
                              hasAnyExLctxFv cargs[2]!
                            else if [`BabelJs.evalJsStmts, `BabelJs.evalCppStmts, `BabelJs.evalCsStmts].contains cnm then
                              cargs.size == 4 && !hasAnyExLctxFv cargs[0]! &&
                              cargs[1]!.consumeMData.getAppFn.isConstOf ``List.nil &&
                              cargs[2]!.consumeMData.getAppFn.isConstOf ``List.nil &&
                              hasAnyExLctxFv cargs[3]!
                            else if [`BabelJs.evalJsUnit, `BabelJs.evalCpp20Unit, `BabelJs.evalCSharp13Unit].contains cnm then
                              cargs.size == 2 && !hasAnyExLctxFv cargs[0]! &&
                              hasAnyExLctxFv cargs[1]!
                            else true
                          if !cargs.isEmpty && revCbOk && evalShapeOk &&
                             allowedConverseHeads.contains cnm &&
                             cargs.all (fun arg =>
                               if hasAnyExLctxFv arg then isBareProjChain env 8 arg else true) then
                            some (cnm, projKind, cargs, vSide.consumeMData)
                          else none
                        | _ => none
                    (trySides cj.getAppArgs[1]! cj.getAppArgs[2]!).orElse fun _ =>
                      trySides cj.getAppArgs[2]! cj.getAppArgs[1]!
                  else none
                let isMemHostile (cjRaw : Lean.Expr) : Bool :=
                  let cj := cjRaw.consumeMData
                  let cfn := cj.getAppFn
                  let cargs := cj.getAppArgs
                  if cfn.isConstOf ``List.Mem && cargs.size == 3 then
                    cargs[1]!.consumeMData == mkFVar fv1 && cargs[2]!.consumeMData == mkConst `BabelJs.hostileProbes
                  else if cfn.isConstOf ``Membership.mem && cargs.size == 5 &&
                          cargs[2]!.consumeMData.getAppFn.isConstOf ``List.instMembership &&
                          cargs[2]!.consumeMData.getAppArgs.size == 1 then
                    cargs[4]!.consumeMData == mkFVar fv1 && cargs[3]!.consumeMData == mkConst `BabelJs.hostileProbes
                  else false
                let allSyntacticallyOk := exConjs.all fun cj =>
                  isMemHostile cj || (extractConverseCallPair? cj).isSome
                let parsedPairs := exConjs.filterMap extractConverseCallPair?
                let hasMemHostile := exConjs.any isMemHostile
                let semanticDiscrimOk : Bool :=
                  if hasMemHostile then
                    let singleHpBinder :=
                      domW == mkConst `BabelJs.HostileProbe &&
                      !(lbodyInst.consumeMData.getAppFn.isConstOf ``Exists)
                    let hasCleanFalse := parsedPairs.any fun (cnm, projKind, cargs, valE) =>
                      cnm == `BabelJs.evalHostileProbe && projKind == none && cargs.size == 2 &&
                      cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.none &&
                      cargs[1]!.consumeMData == mkFVar fv1 &&
                      valE == mkConst ``Bool.false
                    let hasFaultTrue := parsedPairs.any fun (cnm, projKind, cargs, valE) =>
                      cnm == `BabelJs.evalHostileProbe && projKind == none && cargs.size == 2 &&
                      cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.some &&
                      cargs[0]!.consumeMData.getAppArgs.size == 2 &&
                      (match cargs[0]!.consumeMData.getAppArgs[1]!.consumeMData.getAppFn with
                       | .const fnm _ =>
                         match env.find? fnm with
                         | some (.ctorInfo cv) => cv.induct == `BabelJs.VerifierFault
                         | _ => false
                       | _ => false) &&
                      cargs[1]!.consumeMData == mkFVar fv1 &&
                      valE == mkConst ``Bool.true
                    singleHpBinder && hasCleanFalse && hasFaultTrue
                  else
                    let primaryBoolGates : List Name := [
                      `BabelJs.checkExprFourWay,
                      `BabelJs.checkStmtsFourWay,
                      `BabelJs.verifyConversionBundle,
                      `BabelJs.verifyTargetOriginPair
                    ]
                    let cppTargetHeads : List Name := [
                      `BabelJs.evalCppExpr,
                      `BabelJs.evalCppStmts,
                      `BabelJs.evalCpp20Unit
                    ]
                    let csTargetHeads : List Name := [
                      `BabelJs.evalCsExpr,
                      `BabelJs.evalCsStmts,
                      `BabelJs.evalCSharp13Unit
                    ]
                    let rec rootProjFVar? : Nat → Lean.Expr → Option FVarId
                      | 0, _ => none
                      | k + 1, xRaw =>
                        let x := xRaw.consumeMData
                        match x with
                        | .fvar fid => some fid
                        | .proj _ _ s => rootProjFVar? k s
                        | _ =>
                          if x.getAppArgs.size == 1 then rootProjFVar? k x.getAppArgs[0]! else none
                    let negGateArgSets : List (Array Lean.Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if primaryBoolGates.contains cnm && projKind == none &&
                         !cargs.isEmpty && cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.none &&
                         cargs.any hasAnyExLctxFv && valE == mkConst ``Bool.false then
                        some cargs
                      else none
                    let hasNegValReject := !negGateArgSets.isEmpty
                    let jsEntries := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if allowedConverseJsHeads.contains cnm && cargs.any hasAnyExLctxFv then
                        some (projKind, cargs[0]!, cargs[cargs.size - 1]!, valE)
                      else none
                    let targetEntries := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if allowedConverseTargetHeads.contains cnm && cargs.any hasAnyExLctxFv then
                        some (cnm, projKind, cargs[0]!, cargs[cargs.size - 1]!, valE)
                      else none
                    let pairDiverges (jKind : Option Nat) (jEnv : Lean.Expr) (jv : Lean.Expr)
                        (tKind : Option Nat) (tEnv : Lean.Expr) (tv : Lean.Expr) : Bool :=
                      (match Kernel.isDefEq env {} jEnv tEnv with | .ok true => true | _ => false) &&
                      (if jKind == tKind then
                        match Kernel.check env {} jv, Kernel.check env {} tv with
                        | .ok jty, .ok tty =>
                          (match Kernel.isDefEq env {} jty tty with | .ok true => true | _ => false) &&
                          !(match Kernel.isDefEq env {} jv tv with | .ok true => true | _ => false)
                        | _, _ => false
                      else
                        jKind == some 0 &&
                        (jv == mkConst `BabelJs.ExecStatus.crashed ||
                         jv == mkConst `BabelJs.ExecStatus.panicked) &&
                        tKind == some 1 &&
                        tv.getAppFn.isConstOf ``Option.some)
                    let allTargetsDiverge := !jsEntries.isEmpty && !targetEntries.isEmpty &&
                      targetEntries.all fun (_, tKind, tEnv, _, tv) =>
                        jsEntries.any fun (jKind, jEnv, _, jv) =>
                          pairDiverges jKind jEnv jv tKind tEnv tv
                    let hasLinkedTargetIn (heads : List Name) : Bool :=
                      targetEntries.any fun (cnm, tKind, tEnv, tAst, tv) =>
                        heads.contains cnm &&
                        match rootProjFVar? 8 tAst with
                        | none => false
                        | some tFv =>
                          jsEntries.any fun (jKind, jEnv, jAst, jv) =>
                            pairDiverges jKind jEnv jv tKind tEnv tv &&
                            match rootProjFVar? 8 jAst with
                            | none => false
                            | some jFv =>
                              negGateArgSets.any fun gArgs =>
                                gArgs.any (·.containsFVar jFv) && gArgs.any (·.containsFVar tFv)
                    let fourWayGates : List Name := [
                      `BabelJs.checkExprFourWay,
                      `BabelJs.checkStmtsFourWay
                    ]
                    let posFourWaySets : List (Name × Array Lean.Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if fourWayGates.contains cnm && projKind == none && cargs.size == 6 &&
                         cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.none &&
                         cargs.any hasAnyExLctxFv && valE == mkConst ``Bool.true then
                        some (cnm, cargs)
                      else none
                    let negFourWaySets : List (Name × Array Lean.Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if fourWayGates.contains cnm && projKind == none && cargs.size == 6 &&
                         cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.none &&
                         cargs.any hasAnyExLctxFv && valE == mkConst ``Bool.false then
                        some (cnm, cargs)
                      else none
                    let usesFourWayGate := parsedPairs.any fun (cnm, _, _, _) => fourWayGates.contains cnm
                    let fourWayOneHotOk : Bool :=
                      if !usesFourWayGate then true
                      else
                        posFourWaySets.any fun (gnm, pArgs) =>
                          let jGood := pArgs[2]!.consumeMData
                          let mGood := pArgs[3]!.consumeMData
                          let cGood := pArgs[4]!.consumeMData
                          let csGood := pArgs[5]!.consumeMData
                          jGood.isFVar && mGood.isFVar && cGood.isFVar && csGood.isFVar &&
                          negFourWaySets.any (fun (nNm, nArgs) =>
                            nNm == gnm &&
                            nArgs[2]!.consumeMData == jGood &&
                            nArgs[3]!.consumeMData == mGood &&
                            nArgs[5]!.consumeMData == csGood &&
                            nArgs[4]!.consumeMData != cGood &&
                            targetEntries.any fun (tNm, tKind, tEnv, tAst, tv) =>
                              cppTargetHeads.contains tNm && tAst.consumeMData == nArgs[4]!.consumeMData &&
                              jsEntries.any fun (jKind, jEnv, jAst, jv) =>
                                jAst.consumeMData == jGood && pairDiverges jKind jEnv jv tKind tEnv tv) &&
                          negFourWaySets.any (fun (nNm, nArgs) =>
                            nNm == gnm &&
                            nArgs[2]!.consumeMData == jGood &&
                            nArgs[3]!.consumeMData == mGood &&
                            nArgs[4]!.consumeMData == cGood &&
                            nArgs[5]!.consumeMData != csGood &&
                            targetEntries.any fun (tNm, tKind, tEnv, tAst, tv) =>
                              csTargetHeads.contains tNm && tAst.consumeMData == nArgs[5]!.consumeMData &&
                              jsEntries.any fun (jKind, jEnv, jAst, jv) =>
                                jAst.consumeMData == jGood && pairDiverges jKind jEnv jv tKind tEnv tv) &&
                          targetEntries.all fun (tNm, _, _, tAst, _) =>
                            if cppTargetHeads.contains tNm then
                              negFourWaySets.any fun (nNm, nArgs) =>
                                nNm == gnm && nArgs[2]!.consumeMData == jGood &&
                                nArgs[3]!.consumeMData == mGood && nArgs[5]!.consumeMData == csGood &&
                                nArgs[4]!.consumeMData == tAst.consumeMData
                            else if csTargetHeads.contains tNm then
                              negFourWaySets.any fun (nNm, nArgs) =>
                                nNm == gnm && nArgs[2]!.consumeMData == jGood &&
                                nArgs[3]!.consumeMData == mGood && nArgs[4]!.consumeMData == cGood &&
                                nArgs[5]!.consumeMData == tAst.consumeMData
                            else true
                    hasNegValReject && allTargetsDiverge &&
                    hasLinkedTargetIn cppTargetHeads && hasLinkedTargetIn csTargetHeads &&
                    fourWayOneHotOk
                forbiddenTopDom || exConjs.length < 3 || !allSyntacticallyOk || !semanticDiscrimOk
              else
                let isAnchorLhsOk (side : Lean.Expr) : Bool :=
                  let s := side.consumeMData
                  !s.containsFVar fv1 && (
                    isBareProjChain env 8 s ||
                    (match s.getAppFn with
                     | .fvar gfv =>
                       !s.getAppArgs.isEmpty &&
                       (match lctx.find? gfv with | some d => d.type.consumeMData.isForall | none => false)
                     | _ => false))
                let isSomeFv1 (side : Lean.Expr) : Bool :=
                  let s := side.consumeMData
                  s.getAppFn.isConstOf ``Option.some && s.getAppArgs.size == 2 &&
                  s.getAppArgs[1]!.consumeMData == mkFVar fv1
                let hasNegCleanBaseline : Bool := exConjs.any fun cjRaw =>
                  let cj := cjRaw.consumeMData
                  if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                    let checkBase (callS boolS : Lean.Expr) : Bool :=
                      let cs := callS.consumeMData
                      let bs := boolS.consumeMData
                      bs == mkConst ``Bool.false &&
                      cs.getAppFn.isConstOf `BabelJs.evalHostileProbe && cs.getAppArgs.size == 2 &&
                      cs.getAppArgs[1]!.consumeMData == mkFVar fv1 &&
                      cs.getAppArgs[0]!.consumeMData.getAppFn.isConstOf ``Option.none
                    checkBase cj.getAppArgs[1]! cj.getAppArgs[2]! || checkBase cj.getAppArgs[2]! cj.getAppArgs[1]!
                  else false
                let hasPosFaultFlip : Bool := exConjs.any fun cjRaw =>
                  let cj := cjRaw.consumeMData
                  if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                    let checkFlip (callS boolS : Lean.Expr) : Bool :=
                      let cs := callS.consumeMData
                      let bs := boolS.consumeMData
                      bs == mkConst ``Bool.true &&
                      cs.getAppFn.isConstOf `BabelJs.evalHostileProbe && cs.getAppArgs.size == 2 &&
                      cs.getAppArgs[1]!.consumeMData == mkFVar fv1 &&
                      cs.getAppArgs[0]!.consumeMData.getAppFn.isConstOf ``Option.some &&
                      cs.getAppArgs[0]!.consumeMData.getAppArgs.size == 2 &&
                      (objPairs.any fun (ufv, _) => cs.getAppArgs[0]!.consumeMData.getAppArgs[1]!.consumeMData == mkFVar ufv)
                    checkFlip cj.getAppArgs[1]! cj.getAppArgs[2]! || checkFlip cj.getAppArgs[2]! cj.getAppArgs[1]!
                  else false
                let anchorMatches := exConjs.filterMap fun cjRaw =>
                  let cj := cjRaw.consumeMData
                  let cfn := cj.getAppFn
                  let cargs := cj.getAppArgs
                  if cfn.isConstOf ``Eq && cargs.size == 3 then
                    if isAnchorLhsOk cargs[1]! && isSomeFv1 cargs[2]! then
                      some cargs[1]!.consumeMData
                    else if isAnchorLhsOk cargs[2]! && isSomeFv1 cargs[1]! then
                      some cargs[2]!.consumeMData
                    else none
                  else none
                let hasUniqueOptionAnchor := anchorMatches.any fun anch =>
                  !(exConjs.any fun cjRaw =>
                    let cj := cjRaw.consumeMData
                    if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                      let l := cj.getAppArgs[1]!.consumeMData
                      let r := cj.getAppArgs[2]!.consumeMData
                      (l == anch && !isSomeFv1 r) || (r == anch && !isSomeFv1 l)
                    else false)
                let hasMemProbeAnchor := exConjs.any fun cjRaw =>
                  let cj := cjRaw.consumeMData
                  let cfn := cj.getAppFn
                  let cargs := cj.getAppArgs
                  if cfn.isConstOf ``List.Mem && cargs.size == 3 then
                    cargs[1]!.consumeMData == mkFVar fv1 &&
                    cargs[2]!.consumeMData == mkConst `BabelJs.hostileProbes &&
                    hasNegCleanBaseline && hasPosFaultFlip
                  else if cfn.isConstOf ``Membership.mem && cargs.size == 5 &&
                          cargs[2]!.consumeMData.getAppFn.isConstOf ``List.instMembership &&
                          cargs[2]!.consumeMData.getAppArgs.size == 1 then
                    cargs[4]!.consumeMData == mkFVar fv1 &&
                    cargs[3]!.consumeMData == mkConst `BabelJs.hostileProbes &&
                    hasNegCleanBaseline && hasPosFaultFlip
                  else false
                let hasAnchor := hasUniqueOptionAnchor || hasMemProbeAnchor
                exConjs.length < 2 || !hasAnchor
            let symmetricExBinderCollapse : Bool :=
              let (lctxEx, exFvs, exInner) := peelLeadingExistsBinders (fuel * 4 + 9) lctx 8 e'
              if exFvs.length < 2 then false
              else
                let exCs := flattenAndHyps 16 exInner
                (List.range exFvs.length).any fun i =>
                  (List.range exFvs.length).any fun j =>
                    i < j && exFvs[i]!.2 == exFvs[j]!.2 &&
                    (let fvi := exFvs[i]!.1
                     let fvj := exFvs[j]!.1
                     let swapped := substFVarMapping [(fvi, mkFVar fvj), (fvj, mkFVar fvi)] exInner
                     let swCs := flattenAndHyps 16 swapped
                     exCs.length == swCs.length &&
                     exCs.all (fun x => swCs.any (atomicConjAlphaSim lctxEx 3 x)) &&
                     swCs.all (fun y => exCs.any (fun x => atomicConjAlphaSim lctxEx 3 x y)))
            let lctxCands := lctx.decls.toList.filterMap fun dOpt => do
              let d ← dOpt
              if (d.userName.toString.splitOn "_clone").length > 1 then none
              else match Kernel.isDefEq env lctx d.type domW with
                | .ok true => some (mkFVar d.fvarId)
                | _ => none
            let subCands := collectWitnessCandsOfType env lctx1 fv1 domW 20 lbodyInst
            let uniqCands := (lctxCands ++ subCands).foldl (fun acc c => if acc.contains c then acc else acc ++ [c]) []
            let domProbes := groundProbesForType env domW
            let extraDomProbes := if underUnivObj then domProbes else []
            let allExistCands := (uniqCands.take 12 ++ extraDomProbes).foldl
              (fun acc c => if acc.contains c then acc else acc ++ [c]) []
            let reflOrIdentityExists := allExistCands.any fun cand =>
              let candBody := lbody.instantiate1 cand
              isLeafDefTrivial env lctx candBody ||
              (if underUnivObj then isLeafAbsorbedByProbes env coreConsts lctx candBody else false) ||
              (domProbes.length >= 2 && !domProbes.contains cand &&
               domProbes.all (fun p => isLeafDefTrivial env lctx (replaceExactSubexpr cand p 32 candBody)))
            witnessOnlyInInitWrapper || unanchoredUnivExists || symmetricExBinderCollapse || reflOrIdentityExists ||
            auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false underUnivObj lctx1 ((fv1, fv2) :: objPairs) premHyps fuel lbodyInst
          | _ => true
        else
          let disallowedLeafHead : Bool :=
            match e'.getAppFn with
            | .const lnm _ =>
              ![``Eq, ``Ne, ``LT.lt, ``Nat.lt, ``LE.le, ``Nat.le, ``GT.gt, ``GE.ge, ``List.Mem, ``Membership.mem].contains lnm
            | _ => true
          let orderTaut : Bool :=
            match e'.getAppFn with
            | .const lnm _ => isOrderTautology lnm e'.getAppArgs
            | _ => false
          let sampleInUniv := underUnivObj && (
            mentionsSampleFixtureConst e' ||
            hasPartialExecOutcomeProj 24 e' ||
            hasInvalidUnivEvalLeaf env e' ||
            isSameHeadCongrEcho env lctx e')
          let compoundMemRhs :=
            if e'.getAppFn.isConstOf ``Membership.mem then
              e'.getAppArgs.size != 5 ||
              !e'.getAppArgs[2]!.consumeMData.getAppFn.isConstOf ``List.instMembership ||
              e'.getAppArgs[2]!.consumeMData.getAppArgs.size != 1 ||
              !isAllowedMemRhs env e'.getAppArgs[3]! ||
              !isAllowedMemElem false e'.getAppArgs[4]!
            else if e'.getAppFn.isConstOf ``List.Mem then
              e'.getAppArgs.size != 3 ||
              !isAllowedMemRhs env e'.getAppArgs[2]! ||
              !isAllowedMemElem false e'.getAppArgs[1]!
            else false
          let forbiddenSliceOp :=
            e'.getUsedConstants.contains ``List.take || e'.getUsedConstants.contains ``List.drop
          let underAppliedGate :=
            compoundMemRhs || forbiddenSliceOp ||
            (!premHyps.isEmpty && hasUnderAppliedGateInExpr env validatorConsts lctx 24 e') ||
            hasDisallowedLambdaInLeaf env lctx underUnivObj 24 false false e' 0 ||
            hasForbiddenConstUnderGatePrem env validatorConsts premHyps e' ||
            e'.getUsedConstants.any isDerivedOrPrivateBabelConst
          let deadObj := objPairs.any fun (fv1, fv2) => defIgnoreFVar env lctx fv1 fv2 e'
          let hasQuant := !lctx.isEmpty
          let defTriv := if hasQuant then isLeafDefTrivial env lctx e' else (match Kernel.whnf env lctx e' with | .ok w => w == mkConst ``True | _ => false)
          let absorbed := hasQuant && isLeafAbsorbedByProbes env coreConsts lctx e'
          let leafRawAtoms := if hasQuant then collectRawBoolAtoms env lctx (e' :: premHyps) else []
          let premUnsat :=
            leafRawAtoms.length > 8 ||
            arePremisesUnsatOnBoolTruthTable env coreConsts lctx premHyps ||
            (hasQuant && arePremisesUnsatOnBoolTruthTable env coreConsts lctx (mkApp (mkConst ``Not) e' :: premHyps)) ||
            !hasKernelGroundPremiseWitness env validatorConsts lctx premHyps
          let groundValIgnored :=
            if !hasQuant then
              match findValidatorCallSubexpr? validatorConsts 24 e' with
              | none => false
              | some vcall =>
                match Kernel.check env lctx vcall with
                | .ok vty =>
                  let gfv1 : FVarId := { name := Name.mkNum `_gfv 1 }
                  let gfv2 : FVarId := { name := Name.mkNum `_gfv 2 }
                  let glctx := (lctx.mkLocalDecl gfv1 `g1 vty .default).mkLocalDecl gfv2 `g2 vty .default
                  let s1 := replaceExactSubexpr vcall (mkFVar gfv1) 32 e'
                  let s2 := replaceExactSubexpr vcall (mkFVar gfv2) 32 e'
                  let symIgnored := match Kernel.isDefEq env glctx s1 s2 with | .ok true => true | _ => false
                  let ps := groundProbesForType env vty
                  let concreteIgnored :=
                    if ps.length >= 2 then
                      let c1 := replaceExactSubexpr vcall ps[0]! 32 e'
                      let c2 := replaceExactSubexpr vcall ps[1]! 32 e'
                      match Kernel.isDefEq env lctx c1 c2 with | .ok true => true | _ => false
                    else false
                  symIgnored || concreteIgnored
                | .error _ => true
            else false
          disallowedLeafHead || orderTaut || sampleInUniv || underAppliedGate || deadObj || defTriv || absorbed || premUnsat || groundValIgnored

private def stripUnusedLambdas : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | fuel + 1, eRaw =>
    match eRaw.consumeMData with
    | .lam _ _ b _ =>
      if !b.hasLooseBVar 0 then stripUnusedLambdas fuel (b.lowerLooseBVars 1 1)
      else eRaw.consumeMData
    | other => other

private def unfoldTopBabelTheorem (env : Environment) (lctx : LocalContext) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, eRaw =>
    let w0 := match Kernel.whnf env lctx eRaw with | .ok w => w.consumeMData | .error _ => eRaw.consumeMData
    match w0 with
    | .proj tyNm idx s =>
      let sU := unfoldTopBabelTheorem env lctx fuel s
      if sU != s then unfoldTopBabelTheorem env lctx fuel (.proj tyNm idx sU) else w0
    | _ =>
      match w0.getAppFn.consumeMData with
      | .proj tyNm idx s =>
        let pU := unfoldTopBabelTheorem env lctx fuel (.proj tyNm idx s)
        if !(pU.consumeMData matches .proj ..) then
          unfoldTopBabelTheorem env lctx fuel (pU.beta w0.getAppArgs)
        else w0
      | .const fn lvls =>
        match env.find? fn with
        | some (.thmInfo tv) =>
          unfoldTopBabelTheorem env lctx fuel ((tv.value.instantiateLevelParams tv.levelParams lvls).beta w0.getAppArgs)
        | some (.defnInfo dv) =>
          if (`BabelJs).isPrefixOf (unwrapPrivateInLibrary `BabelJs 8 fn) then
            unfoldTopBabelTheorem env lctx fuel ((dv.value.instantiateLevelParams dv.levelParams lvls).beta w0.getAppArgs)
          else w0
        | some (.recInfo rv) =>
          let args := w0.getAppArgs
          let majIdx := rv.getMajorIdx
          if majIdx < args.size then
            let majU := unfoldTopBabelTheorem env lctx fuel args[majIdx]!
            let majIsCtor :=
              match majU.getAppFn with
              | .const cnm _ => match env.find? cnm with | some (.ctorInfo _) => true | _ => false
              | _ => false
            if majIsCtor && majU != args[majIdx]! then
              unfoldTopBabelTheorem env lctx fuel (mkAppN w0.getAppFn (args.set! majIdx majU))
            else w0
          else w0
        | some (.quotInfo qv) =>
          let args := w0.getAppArgs
          let qMajIdx := match qv.kind with | .lift => 5 | .ind => 4 | _ => 999
          if qMajIdx < args.size then
            let majU := unfoldTopBabelTheorem env lctx fuel args[qMajIdx]!
            let majIsQuotMk :=
              match majU.getAppFn with
              | .const cnm _ => match env.find? cnm with | some (.quotInfo cq) => (cq.kind matches .ctor) | _ => false
              | _ => false
            if majIsQuotMk && majU != args[qMajIdx]! then
              unfoldTopBabelTheorem env lctx fuel (mkAppN w0.getAppFn (args.set! qMajIdx majU))
            else w0
          else w0
        | _ => w0
      | _ => w0

private def getMinorPremiseArity (rv : RecursorVal) (rr : RecursorRule) : Nat :=
  let rec peelRhsLams : Nat → Lean.Expr → Lean.Expr
    | 0, e => e
    | k + 1, .lam _ _ b _ => peelRhsLams k b
    | _, e => e
  (peelRhsLams (rv.numParams + rv.numMotives + rv.numMinors + rr.nfields) rr.rhs).getAppArgs.size

private def applyMinorFieldFVars (env : Environment) (seedBase : Nat) :
    Nat → LocalContext → List FVarId → Lean.Expr → LocalContext × List FVarId × Lean.Expr
  | 0, lc, ifvs, e => (lc, ifvs, e.consumeMData)
  | k + 1, lc, ifvs, eRaw =>
    let fv : FVarId := { name := Name.mkNum `_stklam (seedBase + k + 1) }
    let normDom (d : Lean.Expr) : Lean.Expr :=
      match d.consumeMData with
      | .letE .. | .proj .. =>
        (match Kernel.whnf env lc d with | .ok w => w.consumeMData | _ => d)
      | .app .. =>
        if (d.consumeMData.getAppFn.consumeMData matches .lam .. | .letE .. | .proj ..) then
          (match Kernel.whnf env lc d with | .ok w => w.consumeMData | _ => d)
        else d
      | _ => d
    match eRaw.consumeMData with
    | .lam nm dom body bi =>
      let lc' := lc.mkLocalDecl fv nm (normDom dom) bi
      applyMinorFieldFVars env seedBase k lc' (fv :: ifvs) (body.instantiate1 (mkFVar fv))
    | _ =>
      let eW := (unfoldTopBabelTheorem env lc 4 eRaw).consumeMData
      match eW with
      | .lam nm dom body bi =>
        let lc' := lc.mkLocalDecl fv nm (normDom dom) bi
        applyMinorFieldFVars env seedBase k lc' (fv :: ifvs) (body.instantiate1 (mkFVar fv))
      | other =>
        let lc' := lc.mkLocalDecl fv `_stkarg (mkConst ``Unit) .default
        applyMinorFieldFVars env seedBase k lc' (fv :: ifvs) (mkApp other (mkFVar fv))

private def isDataOnlyBabelConst (nm : Name) : Bool :=
  let u := unwrapPrivateInLibrary `BabelJs 8 nm
  (`BabelJs).isPrefixOf u && !(`BabelJs.Proofs).isPrefixOf u

private def hasNoConfusionContinuation (env : Environment) (fnm : Name) (numArgs : Nat) : Bool :=
  match fnm with
  | .str indNm "noConfusion" =>
    match env.find? indNm with
    | some (.inductInfo iv) => numArgs > iv.numParams + iv.numIndices + 4
    | _ => numArgs > 4
  | _ => false

private def peelLinearProjChain : Nat → Lean.Expr → List (Name × Nat) × Lean.Expr
  | 0, e => ([], e.consumeMData)
  | k + 1, eRaw =>
    match eRaw.consumeMData with
    | .proj tyNm idx inner =>
      let (rest, base) := peelLinearProjChain k inner
      ((tyNm, idx) :: rest, base)
    | .letE _ _ val body _ =>
      peelLinearProjChain k (body.instantiate1 val)
    | other => ([], other)

private def headStepNonDataConst (env : Environment) (eRaw : Lean.Expr) : Lean.Expr :=
  let e := eRaw.consumeMData
  match e with
  | .letE _ _ val body _ => body.instantiate1 val
  | .app .. =>
    let fn := e.getAppFn.consumeMData
    let args := e.getAppArgs
    match fn with
    | .lam .. => fn.beta args
    | .letE _ _ val body _ => (body.instantiate1 val).beta args
    | .const fnm lvls =>
      if isDataOnlyBabelConst fnm ||
         (fnm.toString.endsWith ".noConfusion" && !hasNoConfusionContinuation env fnm args.size) then e
      else
        match env.find? fnm with
        | some (.thmInfo tv) =>
          if lvls.length == tv.levelParams.length then
            (tv.value.instantiateLevelParams tv.levelParams lvls).beta args
          else e
        | some (.defnInfo dv) =>
          if lvls.length == dv.levelParams.length then
            (dv.value.instantiateLevelParams dv.levelParams lvls).beta args
          else e
        | _ => e
    | _ => e
  | _ => e

private def stepNonDataLoop (env : Environment) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | k + 1, eRaw =>
    let e0 := eRaw.consumeMData
    let e1 := (headStepNonDataConst env e0).consumeMData
    if e1 == e0 then e0 else stepNonDataLoop env k e1

private def isSpecDefReflOrTrueInLctx (env : Environment) (lctx : LocalContext)
    (forbidFvs : List FVarId) (subSpec : Lean.Expr) : Bool :=
  let sw := (match Kernel.whnf env lctx subSpec with | .ok w => w | _ => subSpec).consumeMData
  sw == mkConst ``True ||
  (sw.getAppFn.isConstOf ``Eq && sw.getAppArgs.size == 3 &&
   (let candRefl := mkApp2 (mkConst ``Eq.refl sw.getAppFn.constLevels!) sw.getAppArgs[0]! sw.getAppArgs[1]!
    !candRefl.hasLooseBVars &&
    forbidFvs.all (fun vfv => !candRefl.containsFVar vfv) &&
    (match Kernel.check env lctx candRefl with
     | .ok cTy => (match Kernel.isDefEq env lctx cTy subSpec with | .ok true => true | _ => false)
     | _ => false)))

private def isPosNatBoundExpr (env : Environment) (lctx : LocalContext) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, kRaw =>
    let k0 := kRaw.consumeMData
    let kw := (match Kernel.whnf env lctx k0 with | .ok w => w | _ => k0).consumeMData
    kw.getAppFn.isConstOf ``Nat.succ ||
    (match extractNatGroundLit? 16 kw with | some n => n > 0 | none => false) ||
    (let fn := kw.getAppFn.consumeMData
     let args := kw.getAppArgs
     (fn.isConstOf ``Nat.pow && args.size == 2 && isPosNatBoundExpr env lctx fuel args[0]!) ||
     (fn.isConstOf ``Nat.add && args.size == 2 &&
       (isPosNatBoundExpr env lctx fuel args[0]! || isPosNatBoundExpr env lctx fuel args[1]!)))

private def isKnownInhabitedDataDom (env : Environment) (lctx : LocalContext) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, domRaw =>
    let checkCore (d : Lean.Expr) : Bool :=
      let fn := d.getAppFn.consumeMData
      let args := d.getAppArgs
      [mkConst ``Bool, mkConst ``Nat, mkConst ``Int, mkConst ``UInt8, mkConst ``UInt16,
       mkConst ``UInt32, mkConst ``UInt64, mkConst ``USize, mkConst ``Float,
       mkConst ``Char, mkConst ``String, mkConst ``Substring, mkConst ``ByteArray,
       mkConst ``Unit].contains d ||
      fn.isConstOf ``PUnit ||
      fn.isConstOf ``List || fn.isConstOf ``Option || fn.isConstOf ``Array ||
      fn.isConstOf ``BitVec ||
      (fn.isConstOf ``Fin && args.size == 1 && isPosNatBoundExpr env lctx fuel args[0]!) ||
      ((fn.isConstOf ``Prod || fn.isConstOf ``PProd || fn.isConstOf ``MProd) && args.size == 2 &&
        isKnownInhabitedDataDom env lctx fuel args[0]! && isKnownInhabitedDataDom env lctx fuel args[1]!) ||
      ((fn.isConstOf ``Sum || fn.isConstOf ``PSum || fn.isConstOf ``Except) && args.size == 2 &&
        (isKnownInhabitedDataDom env lctx fuel args[0]! || isKnownInhabitedDataDom env lctx fuel args[1]!)) ||
      ((fn.isConstOf ``ULift || fn.isConstOf ``PLift) && args.size == 1 &&
        isKnownInhabitedDataDom env lctx fuel args[0]!) ||
      (match d with
       | .forallE _ _ body _ => !body.hasLooseBVar 0 && isKnownInhabitedDataDom env lctx fuel body
       | _ => false) ||
      (match fn with
       | .const nm _ =>
         let u := unwrapPrivateInLibrary `BabelJs 8 nm
         (`BabelJs).isPrefixOf u && !(`BabelJs.Proofs).isPrefixOf u &&
         (match env.find? nm with
          | some (.inductInfo iv) =>
            !returnsPropSort 16 iv.type && !iv.ctors.isEmpty &&
            (args.extract 0 (Nat.min iv.numParams args.size)).all (isKnownInhabitedDataDom env lctx fuel)
          | _ => false)
       | _ => false)
    let d0 := domRaw.consumeMData
    let isObviouslyPropSort : Bool :=
      match Kernel.check env lctx d0 with
      | .ok s => returnsPropSort 16 s
      | _ => false
    if isObviouslyPropSort then false
    else if checkCore d0 then true
    else
      let dw := (match Kernel.whnf env lctx d0 with | .ok w => w | _ => d0).consumeMData
      dw != d0 && checkCore dw

private def openDecompMinorFields (env : Environment) (seedBase : Nat) :
    Nat → LocalContext → LocalContext → List FVarId → Lean.Expr →
    LocalContext × LocalContext × List FVarId × Lean.Expr
  | 0, outLc, curLc, pfvs, e => (outLc, curLc, pfvs, e.consumeMData)
  | k + 1, outLc, curLc, pfvs, eRaw =>
    let fv : FVarId := { name := Name.mkNum `_dcplam (seedBase + k + 1) }
    let eStep := match eRaw.consumeMData with
      | .lam .. => eRaw.consumeMData
      | _ => (unfoldTopBabelTheorem env curLc 4 eRaw).consumeMData
    match eStep with
    | .lam nm dom body bi =>
      let domUse :=
        if (Kernel.check env outLc dom).isOk then dom
        else (match Kernel.whnf env curLc dom with | .ok w => w.consumeMData | _ => dom)
      let curLc' := curLc.mkLocalDecl fv nm domUse bi
      if (Kernel.check env outLc domUse).isOk && isKnownInhabitedDataDom env outLc 8 domUse then
        let outLc' := outLc.mkLocalDecl fv nm domUse bi
        openDecompMinorFields env seedBase k outLc' curLc' pfvs (body.instantiate1 (mkFVar fv))
      else
        openDecompMinorFields env seedBase k outLc curLc' (fv :: pfvs) (body.instantiate1 (mkFVar fv))
    | other =>
      let curLc' := curLc.mkLocalDecl fv `_dcparg (mkConst ``Unit) .default
      openDecompMinorFields env seedBase k outLc curLc' (fv :: pfvs) (mkApp other (mkFVar fv))

private def isCleanGoalProofInOuter (env : Environment) (outerLctx : LocalContext)
    (outerValPremFvs innerLamFvs : List FVarId) (goalTy candRaw : Lean.Expr) : Bool :=
  let cand := stripUnusedLambdas 8 candRaw
  !cand.hasLooseBVars &&
  innerLamFvs.all (fun ifv => !cand.containsFVar ifv) &&
  outerValPremFvs.all (fun vfv => !cand.containsFVar vfv) &&
  (match Kernel.check env outerLctx cand with
   | .ok cTy => (match Kernel.isDefEq env outerLctx cTy goalTy with | .ok true => true | _ => false)
   | _ => false)

private def extractStuckRecLeaves (env : Environment) (outerLctx : LocalContext)
    (outerValPremFvs : List FVarId) (goalTy : Lean.Expr) :
    Nat → LocalContext → List FVarId → Lean.Expr → List (Lean.Expr × LocalContext × List FVarId)
  | 0, _, _, _ => []
  | fuel + 1, curLctx, innerLamFvs, eRaw =>
    let emitOrSplit (lc' : LocalContext) (ifvs' : List FVarId) (node : Lean.Expr) :
        List (Lean.Expr × LocalContext × List FVarId) :=
      if isCleanGoalProofInOuter env outerLctx outerValPremFvs ifvs' goalTy node then
        [(node, lc', ifvs')]
      else
        let sub := extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel lc' ifvs' node
        if sub.isEmpty then [(node, lc', ifvs')] else sub
    let e0 := eRaw.consumeMData
    let e := match e0 with
      | .proj .. => (unfoldTopBabelTheorem env curLctx 8 e0).consumeMData
      | _ => stepNonDataLoop env 4 e0
    let fallbackStepped : List (Lean.Expr × LocalContext × List FVarId) :=
      if e != e0 then [(e, curLctx, innerLamFvs)] else []
    if e != e0 && (e0 matches .proj ..) then
      let sub := extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs e
      if sub.isEmpty then [(e, curLctx, innerLamFvs)] else sub
    else
      match e with
      | .letE _ _ val body _ =>
        extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs (body.instantiate1 val)
      | .proj .. =>
        let (projs, baseInner) := peelLinearProjChain 64 e
        let sLeaves := extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs baseInner
        sLeaves.foldr (fun (lf, lc', ifvs') acc =>
          let projE := projs.foldr
            (fun (tyNm, idx) cur =>
              (match Kernel.whnf env lc' (.proj tyNm idx cur) with | .ok w => w | _ => .proj tyNm idx cur).consumeMData)
            lf
          emitOrSplit lc' ifvs' projE ++ acc) []
      | .app .. =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        match fn with
        | .proj .. =>
          let (projs, baseInner) := peelLinearProjChain 64 fn
          let fLeaves := extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs baseInner
          fLeaves.foldr (fun (baseLf, lc', ifvs') acc =>
            let fnLf := projs.foldr
              (fun (tyNm, idx) cur =>
                (match Kernel.whnf env lc' (.proj tyNm idx cur) with | .ok w => w | _ => .proj tyNm idx cur).consumeMData)
              baseLf
            let rawApp := fnLf.beta args
            let appE := match rawApp.consumeMData with
              | .proj .. => (match Kernel.whnf env lc' rawApp with | .ok w => w | _ => rawApp).consumeMData
              | _ => rawApp.consumeMData
            emitOrSplit lc' ifvs' appE ++ acc) []
        | .const rnm lvls =>
          match env.find? rnm with
          | some (.recInfo rv) =>
            let majIdx := rv.getMajorIdx
            let minStart := rv.getFirstMinorIdx
            let minEnd := Nat.min majIdx args.size
            let extraArgs :=
              if args.size > majIdx + 1 then args.extract (majIdx + 1) args.size else #[]
            let majAlreadyCtor :=
              if majIdx < args.size then
                match args[majIdx]!.consumeMData.getAppFn with
                | .const cnm _ =>
                  match env.find? cnm with
                  | some (.ctorInfo cv) => cv.induct == rv.getMajorInduct
                  | _ => false
                | _ => false
              else false
            if majAlreadyCtor then
              let red := (match Kernel.whnf env curLctx e with | .ok w => w | _ => e).consumeMData
              if !(red.getAppFn.isConstOf rnm) then emitOrSplit curLctx innerLamFvs red else []
            else
              let commutedLeaves :=
                if majIdx < args.size && rv.rules.any (fun rr => getMinorPremiseArity rv rr > 0) then
                  (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs args[majIdx]!).foldr
                    (fun (mlf, lcM, ifvsM) acc =>
                      let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                      let isMatchingCtor := match mlfStepped.getAppFn with
                        | .const cnm _ =>
                          match env.find? cnm with
                          | some (.ctorInfo cv) => cv.induct == rv.getMajorInduct
                          | _ => false
                        | _ => false
                      if isMatchingCtor then
                        let argsWithMaj := args.set! majIdx mlfStepped
                        let commRaw := mkAppN (mkConst rnm lvls) argsWithMaj
                        let commW := (match Kernel.whnf env lcM commRaw with | .ok w => w | _ => commRaw).consumeMData
                        if !(commW.getAppFn.isConstOf rnm) then
                          emitOrSplit lcM ifvsM commW ++ acc
                        else acc
                      else acc) []
                else []
              let rec collectMinors : Nat → Nat → List (Lean.Expr × LocalContext × List FVarId)
                | 0, _ => []
                | rem + 1, off =>
                  let idx := minStart + off
                  let mArity := match rv.rules[off]? with
                    | some rr => getMinorPremiseArity rv rr
                    | none => 0
                  let seed := innerLamFvs.length * 65536 + fuel * 512 + off * 32
                  let (lc1, ifvs1, openedMin) :=
                    applyMinorFieldFVars env seed mArity curLctx innerLamFvs args[idx]!
                  let appliedMin := if extraArgs.isEmpty then openedMin else openedMin.beta extraArgs
                  let steppedMin := stepNonDataLoop env 4 appliedMin
                  let redMin := match steppedMin.getAppFn with
                    | .const rnm2 _ =>
                      match env.find? rnm2 with
                      | some (.recInfo rv2) =>
                        let sArgs := steppedMin.getAppArgs
                        let mIdx2 := rv2.getMajorIdx
                        let isCtor2 :=
                          if mIdx2 < sArgs.size then
                            match sArgs[mIdx2]!.consumeMData.getAppFn with
                            | .const cnm2 _ =>
                              match env.find? cnm2 with
                              | some (.ctorInfo cv2) => cv2.induct == rv2.getMajorInduct
                              | _ => false
                            | _ => false
                          else false
                        if isCtor2 then
                          (match Kernel.whnf env lc1 steppedMin with | .ok w => w | _ => steppedMin).consumeMData
                        else steppedMin
                      | _ => steppedMin
                    | _ => steppedMin
                  let minCore := stripUnusedLambdas 8 redMin
                  let here :=
                    if !minCore.hasLooseBVars then emitOrSplit lc1 ifvs1 minCore else []
                  here ++ collectMinors rem (off + 1)
              commutedLeaves ++ collectMinors (minEnd - minStart) 0
          | some (.quotInfo qv) =>
            let qMajIdx := match qv.kind with | .lift => 5 | .ind => 4 | _ => 999
            let extraArgs :=
              if args.size > qMajIdx + 1 then args.extract (qMajIdx + 1) args.size else #[]
            let qCommLeaves :=
              if qMajIdx < args.size then
                (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy fuel curLctx innerLamFvs args[qMajIdx]!).foldr
                  (fun (mlf, lcM, ifvsM) acc =>
                    let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                    let isQuotMk := match mlfStepped.getAppFn with
                      | .const cnm _ =>
                        match env.find? cnm with
                        | some (.quotInfo cq) => (cq.kind matches .ctor)
                        | _ => false
                      | _ => false
                    if isQuotMk then
                      let argsWithMaj := args.set! qMajIdx mlfStepped
                      let commRaw := mkAppN (mkConst rnm lvls) argsWithMaj
                      let commW := (match Kernel.whnf env lcM commRaw with | .ok w => w | _ => commRaw).consumeMData
                      if !(commW.getAppFn.isConstOf rnm) then
                        emitOrSplit lcM ifvsM commW ++ acc
                      else acc
                    else acc) []
              else []
            let qMinorLeaves :=
              if (qv.kind matches .lift || qv.kind matches .ind) && 3 < args.size then
                let seed := innerLamFvs.length * 65536 + fuel * 512 + 288
                let (lc1, ifvs1, openedMin) :=
                  applyMinorFieldFVars env seed 1 curLctx innerLamFvs args[3]!
                let appliedMin := if extraArgs.isEmpty then openedMin else openedMin.beta extraArgs
                let minCore := stripUnusedLambdas 8 appliedMin
                if !minCore.hasLooseBVars then emitOrSplit lc1 ifvs1 minCore else []
              else []
            qCommLeaves ++ qMinorLeaves
          | _ => fallbackStepped
        | _ => fallbackStepped
      | _ => fallbackStepped

private def deepReduceProofForPremiseCheck (env : Environment) (lctx : LocalContext)
    (outerValPremFvs : List FVarId) :
    Nat → Lean.Expr → Lean.Expr
  | 0, e => e
  | fuel + 1, eRaw =>
    let w := unfoldTopBabelTheorem env lctx 16 eRaw
    match w.consumeMData with
    | .lam nm dom body bi =>
      let fv : FVarId := { name := Name.mkNum `_drlam (fuel * 4 + 1) }
      let lctx' := lctx.mkLocalDecl fv nm dom bi
      let bRed := deepReduceProofForPremiseCheck env lctx' outerValPremFvs fuel (body.instantiate1 (mkFVar fv))
      mkLambda nm bi dom (bRed.abstract #[mkFVar fv])
    | .letE _ _ val body _ =>
      deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel (body.instantiate1 val)
    | .proj tyNm idx s =>
      let sRed := deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel s
      unfoldTopBabelTheorem env lctx 8 (.proj tyNm idx sRed)
    | .app .. =>
      let fn := w.getAppFn
      let args := w.getAppArgs
      if fn.isConstOf ``And.intro && args.size == 4 then
        mkApp4 fn args[0]! args[1]!
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[2]!)
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[3]!)
      else if fn.isConstOf ``Exists.intro && args.size == 4 then
        mkApp4 fn args[0]! args[1]! args[2]!
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[3]!)
      else if (fn.isConstOf ``Or.inl || fn.isConstOf ``Or.inr) && args.size == 3 then
        mkApp3 fn args[0]! args[1]!
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[2]!)
      else if fn.isConstOf ``PProd.mk && args.size == 4 then
        mkApp4 fn args[0]! args[1]!
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[2]!)
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[3]!)
      else if fn.isConstOf ``Iff.intro && args.size == 4 then
        mkApp4 fn args[0]! args[1]!
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[2]!)
          (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[3]!)
      else
        match fn.consumeMData with
        | .proj tyNm idx s =>
          let sRed := deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel s
          let pRed := unfoldTopBabelTheorem env lctx 8 (.proj tyNm idx sRed)
          let argsRed := args.map (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel)
          if !(pRed.consumeMData matches .proj ..) then
            deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel (pRed.beta argsRed)
          else
            mkAppN pRed argsRed
        | .const rnm _ =>
          match env.find? rnm with
          | some (.recInfo rv) =>
            let majIdx := rv.getMajorIdx
            if args.size > majIdx + 1 then
              let coreRec := mkAppN fn (args.extract 0 (majIdx + 1))
              let extraArgs := (args.extract (majIdx + 1) args.size).map
                (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel)
              let coreRed := deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel coreRec
              let applied := coreRed.beta extraArgs
              if applied.getAppFn.isConstOf rnm then applied
              else deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel applied
            else
              let minStart := rv.numParams + 1
              let minEnd := Nat.min majIdx args.size
              let argsMin := (List.range (minEnd - minStart)).foldl
                (fun acc off =>
                  let idx := minStart + off
                  acc.set! idx (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel acc[idx]!))
                args
              let args' :=
                if majIdx < argsMin.size then
                  argsMin.set! majIdx (unfoldTopBabelTheorem env lctx 8 argsMin[majIdx]!)
                else argsMin
              let w1 := unfoldTopBabelTheorem env lctx 8 (mkAppN fn args')
              if !(w1.getAppFn.isConstOf rnm) then
                deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel w1
              else
                let rargs := w1.getAppArgs
                let collapsed? : Option Lean.Expr :=
                  if minStart < minEnd && minEnd <= rargs.size then
                    match Kernel.check env lctx w1 with
                    | .ok wTy =>
                      let checkMinor (requirePremFree : Bool) (off : Nat) : Option Lean.Expr :=
                        let cand := stripUnusedLambdas 8 rargs[minStart + off]!
                        if !cand.hasLooseBVars &&
                           (!requirePremFree || outerValPremFvs.all (fun vfv => !cand.containsFVar vfv)) then
                          match Kernel.check env lctx cand with
                          | .ok candTy =>
                            match Kernel.isDefEq env lctx candTy wTy with
                            | .ok true => some cand
                            | _ => none
                          | _ => none
                        else none
                      ((List.range (minEnd - minStart)).findSome? (checkMinor true)).orElse fun _ =>
                        (List.range (minEnd - minStart)).findSome? (checkMinor false)
                    | _ => none
                  else none
                match collapsed? with
                | some c => c
                | none => w1
          | some (.quotInfo qv) =>
            let qMajIdx := match qv.kind with | .lift => 5 | .ind => 4 | _ => 999
            if args.size > qMajIdx + 1 then
              let coreQ := mkAppN fn (args.extract 0 (qMajIdx + 1))
              let extraArgs := (args.extract (qMajIdx + 1) args.size).map
                (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel)
              let coreRed := deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel coreQ
              let applied := coreRed.beta extraArgs
              if applied.getAppFn.isConstOf rnm then applied
              else deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel applied
            else if (qv.kind matches .lift || qv.kind matches .ind) && 3 < args.size then
              let argsMin := args.set! 3 (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel args[3]!)
              let args' :=
                if qMajIdx < argsMin.size then
                  argsMin.set! qMajIdx (unfoldTopBabelTheorem env lctx 8 (deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel argsMin[qMajIdx]!))
                else argsMin
              let w1 := unfoldTopBabelTheorem env lctx 8 (mkAppN fn args')
              if !(w1.getAppFn.isConstOf rnm) then
                deepReduceProofForPremiseCheck env lctx outerValPremFvs fuel w1
              else w1
            else w
          | _ => w
        | _ => w
    | other => other

private def synthSmallInhabitants (env : Environment) : Nat → Lean.Expr → List Lean.Expr
  | 0, _ => []
  | fuel + 1, tyRaw =>
    let d := tyRaw.consumeMData
    let fn := d.getAppFn.consumeMData
    let args := d.getAppArgs
    if d == mkConst ``Nat then [mkConst ``Nat.zero, mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero)]
    else if d == mkConst ``Bool then [mkConst ``Bool.false, mkConst ``Bool.true]
    else if d == mkConst ``Int then [mkApp (mkConst ``Int.ofNat) (mkConst ``Nat.zero)]
    else if d == mkConst ``UInt8 then [mkApp (mkConst ``UInt8.ofNat) (mkConst ``Nat.zero)]
    else if d == mkConst ``UInt32 then [mkApp (mkConst ``UInt32.ofNat) (mkConst ``Nat.zero)]
    else if d == mkConst ``Char then [mkApp (mkConst ``Char.ofNat) (mkConst ``Nat.zero)]
    else if d == mkConst ``String then [mkStrLit ""]
    else if d == mkConst ``Unit then [mkConst ``Unit.unit]
    else if fn.isConstOf ``PUnit && args.isEmpty then [mkConst ``PUnit.unit fn.constLevels!]
    else if fn.isConstOf ``List && args.size == 1 then [mkApp (mkConst ``List.nil fn.constLevels!) args[0]!]
    else if fn.isConstOf ``Option && args.size == 1 then [mkApp (mkConst ``Option.none fn.constLevels!) args[0]!]
    else if fn.isConstOf ``BitVec && args.size == 1 then [mkApp2 (mkConst ``BitVec.ofNat) args[0]! (mkNatLit 0)]
    else if fn.isConstOf ``Prod && args.size == 2 then
      match (synthSmallInhabitants env fuel args[0]!).head?, (synthSmallInhabitants env fuel args[1]!).head? with
      | some a, some b => [mkApp4 (mkConst ``Prod.mk fn.constLevels!) args[0]! args[1]! a b]
      | _, _ => []
    else if fn.isConstOf ``PProd && args.size == 2 then
      match (synthSmallInhabitants env fuel args[0]!).head?, (synthSmallInhabitants env fuel args[1]!).head? with
      | some a, some b => [mkApp4 (mkConst ``PProd.mk fn.constLevels!) args[0]! args[1]! a b]
      | _, _ => []
    else if fn.isConstOf ``Sum && args.size == 2 then
      match (synthSmallInhabitants env fuel args[0]!).head? with
      | some a => [mkApp3 (mkConst ``Sum.inl fn.constLevels!) args[0]! args[1]! a]
      | none =>
        (synthSmallInhabitants env fuel args[1]!).head?.map
          (mkApp3 (mkConst ``Sum.inr fn.constLevels!) args[0]! args[1]!) |>.toList
    else []

private def synthCleanPropInOuter (env : Environment) (outerValPremFvs : List FVarId) :
    Nat → LocalContext → LocalContext → List FVarId → Lean.Expr → Lean.Expr → Option Lean.Expr
  | 0, _, _, _, _, _ => none
  | fuel + 1, outerLctx, curLctx, innerLamFvs, goalProp, hintPrf =>
    let forbidFvs := innerLamFvs ++ outerValPremFvs
    let hRed := stripUnusedLambdas 8 (deepReduceProofForPremiseCheck env curLctx outerValPremFvs 8 hintPrf)
    if !hRed.hasLooseBVars &&
       forbidFvs.all (fun fv => !hRed.containsFVar fv) &&
       (match Kernel.check env outerLctx hRed with
        | .ok hTy => (match Kernel.isDefEq env outerLctx hTy goalProp with | .ok true => true | _ => false)
        | _ => false) then
      some hRed
    else
      let gw := (match Kernel.whnf env outerLctx goalProp with | .ok w => w | _ => goalProp).consumeMData
      if gw == mkConst ``True then
        some (mkConst ``True.intro)
      else if gw.getAppFn.isConstOf ``Eq && gw.getAppArgs.size == 3 then
        let candRefl := mkApp2 (mkConst ``Eq.refl gw.getAppFn.constLevels!) gw.getAppArgs[0]! gw.getAppArgs[1]!
        if !candRefl.hasLooseBVars &&
           forbidFvs.all (fun fv => !candRefl.containsFVar fv) &&
           (match Kernel.check env outerLctx candRefl with
            | .ok rTy => (match Kernel.isDefEq env outerLctx rTy goalProp with | .ok true => true | _ => false)
            | _ => false) then
          some candRefl
        else none
      else
        let hypMatch? := outerLctx.decls.toList.findSome? fun decl? =>
          match decl? with
          | some decl =>
            if !forbidFvs.contains decl.fvarId &&
               (match Kernel.isDefEq env outerLctx decl.type goalProp with | .ok true => true | _ => false) then
              some (mkFVar decl.fvarId)
            else none
          | none => none
        match hypMatch? with
        | some hypPrf => some hypPrf
        | none =>
          if gw.getAppFn.isConstOf ``And && gw.getAppArgs.size == 2 then
            match synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs gw.getAppArgs[0]! (mkProj ``And 0 hRed),
                  synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs gw.getAppArgs[1]! (mkProj ``And 1 hRed) with
            | some p0, some p1 => some (mkApp4 (mkConst ``And.intro) gw.getAppArgs[0]! gw.getAppArgs[1]! p0 p1)
            | _, _ => none
          else if gw.getAppFn.isConstOf ``Or && gw.getAppArgs.size == 2 then
            let a0 := gw.getAppArgs[0]!
            let a1 := gw.getAppArgs[1]!
            if hRed.getAppFn.isConstOf ``Or.inr && hRed.getAppArgs.size == 3 then
              match synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs a1 hRed.getAppArgs[2]! with
              | some p1 => some (mkApp3 (mkConst ``Or.inr) a0 a1 p1)
              | none =>
                (synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs a0 hRed).map
                  (mkApp3 (mkConst ``Or.inl) a0 a1)
            else
              match synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs a0
                      (if hRed.getAppFn.isConstOf ``Or.inl && hRed.getAppArgs.size == 3 then hRed.getAppArgs[2]! else hRed) with
              | some p0 => some (mkApp3 (mkConst ``Or.inl) a0 a1 p0)
              | none =>
                (synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs a1 hRed).map
                  (mkApp3 (mkConst ``Or.inr) a0 a1)
          else if gw.getAppFn.isConstOf ``Iff && gw.getAppArgs.size == 2 then
            let a0 := gw.getAppArgs[0]!
            let a1 := gw.getAppArgs[1]!
            let imp01 := mkForall `_iff0 .default a0 (a1.liftLooseBVars 0 1)
            let imp10 := mkForall `_iff1 .default a1 (a0.liftLooseBVars 0 1)
            match synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs imp01 (mkProj ``Iff 0 hRed),
                  synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs imp10 (mkProj ``Iff 1 hRed) with
            | some p01, some p10 => some (mkApp4 (mkConst ``Iff.intro) a0 a1 p01 p10)
            | _, _ => none
          else if gw.getAppFn.isConstOf ``Exists && gw.getAppArgs.size == 2 then
            let domEx := gw.getAppArgs[0]!
            let predEx := gw.getAppArgs[1]!
            let exLvls := gw.getAppFn.constLevels!
            let hintWitCands : List Lean.Expr :=
              if hRed.getAppFn.isConstOf ``Exists.intro && hRed.getAppArgs.size == 4 then
                [hRed.getAppArgs[2]!]
              else []
            let localWitCands : List Lean.Expr :=
              outerLctx.decls.toList.filterMap fun decl? =>
                match decl? with
                | some decl =>
                  if !forbidFvs.contains decl.fvarId &&
                     (match Kernel.isDefEq env outerLctx decl.type domEx with | .ok true => true | _ => false) then
                    some (mkFVar decl.fvarId)
                  else none
                | none => none
            let groundWitCands := synthSmallInhabitants env 4 domEx
            let allWitCands := hintWitCands ++ localWitCands ++ groundWitCands
            let bodyHint :=
              if hRed.getAppFn.isConstOf ``Exists.intro && hRed.getAppArgs.size == 4 then hRed.getAppArgs[3]! else hRed
            allWitCands.findSome? fun wCand =>
              if !wCand.hasLooseBVars &&
                 forbidFvs.all (fun fv => !wCand.containsFVar fv) &&
                 (match Kernel.check env outerLctx wCand with
                  | .ok wTy => (match Kernel.isDefEq env outerLctx wTy domEx with | .ok true => true | _ => false)
                  | _ => false) then
                match synthCleanPropInOuter env outerValPremFvs fuel outerLctx curLctx innerLamFvs (predEx.beta #[wCand]) bodyHint with
                | some pBody => some (mkApp4 (mkConst ``Exists.intro exLvls) domEx predEx wCand pBody)
                | none => none
              else none
          else
            match gw with
            | .forallE nm dom body bi =>
              if (Kernel.check env outerLctx dom).isOk then
                let fv : FVarId := { name := Name.mkNum `_synpi (fuel * 4096 + outerLctx.size + 1) }
                let outLc' := outerLctx.mkLocalDecl fv nm dom bi
                let curLc' := curLctx.mkLocalDecl fv nm dom bi
                let nextHint := match hRed.consumeMData with
                  | .lam _ _ hb _ => hb.instantiate1 (mkFVar fv)
                  | _ => mkApp hRed (mkFVar fv)
                match synthCleanPropInOuter env outerValPremFvs fuel outLc' curLc' innerLamFvs (body.instantiate1 (mkFVar fv)) nextHint with
                | some pBody => some (.lam nm dom (pBody.abstract #[mkFVar fv]) bi)
                | none => none
              else none
            | _ => none

private def stepBetaZetaProjLoop (env : Environment) : Nat → Lean.Expr → Lean.Expr
  | 0, e => e.consumeMData
  | k + 1, eRaw =>
    let projCtorStep (p : Lean.Expr) : Lean.Expr :=
      match p.consumeMData with
      | .proj _ idx s =>
        let sc := s.consumeMData
        match sc.getAppFn.consumeMData with
        | .const cnm _ =>
          match env.find? cnm with
          | some (.ctorInfo cv) =>
            let cArgs := sc.getAppArgs
            if cv.numParams + idx < cArgs.size then cArgs[cv.numParams + idx]!.consumeMData else p
          | _ => p
        | _ => p
      | _ => p
    let e0 := eRaw.consumeMData
    let e1 := match e0 with
      | .letE _ _ val body _ => (body.instantiate1 val).consumeMData
      | .proj _ idx s =>
        let s1 := stepBetaZetaProjLoop env k s
        projCtorStep (.proj `_ idx s1)
      | .app .. =>
        let fn := e0.getAppFn.consumeMData
        let args := e0.getAppArgs
        match fn with
        | .lam .. => (fn.beta args).consumeMData
        | .letE _ _ val body _ => ((body.instantiate1 val).beta args).consumeMData
        | .proj _ idx s =>
          let fn1 := projCtorStep (.proj `_ idx (stepBetaZetaProjLoop env k s))
          if !(fn1 matches .proj ..) then (fn1.beta args).consumeMData else e0
        | _ => e0
      | _ => e0
    if e1 == e0 then e0 else stepBetaZetaProjLoop env k e1

private def taintedNodesAtMost : Nat → Lean.Expr → Nat
  | 0, _ => 0
  | b + 1, e =>
    if !e.hasFVar then b + 1
    else
      match e with
      | .app f a =>
        let r1 := taintedNodesAtMost b f
        if r1 == 0 then 0 else taintedNodesAtMost r1 a
      | .lam _ d bd _ =>
        let r1 := taintedNodesAtMost b d
        if r1 == 0 then 0 else taintedNodesAtMost r1 bd
      | .forallE _ d bd _ =>
        let r1 := taintedNodesAtMost b d
        if r1 == 0 then 0 else taintedNodesAtMost r1 bd
      | .letE _ t v bd _ =>
        let r1 := taintedNodesAtMost b t
        if r1 == 0 then 0
        else
          let r2 := taintedNodesAtMost r1 v
          if r2 == 0 then 0 else taintedNodesAtMost r2 bd
      | .proj _ _ s => taintedNodesAtMost b s
      | .mdata _ s => taintedNodesAtMost b s
      | _ => b

private def scrubPremFreeExpr (env : Environment) (outerValPremFvs : List FVarId) :
    Nat → LocalContext → LocalContext → List FVarId → Lean.Expr → Option Lean.Expr
  | 0, _, _, _, _ => none
  | fuel + 1, outerLctx, curLctx, innerLamFvs, eRaw =>
    let forbidFvs := innerLamFvs ++ outerValPremFvs
    let isCleanInOuter (cand : Lean.Expr) : Bool :=
      !cand.hasLooseBVars &&
      forbidFvs.all (fun fv => !cand.containsFVar fv) &&
      (Kernel.check env outerLctx cand).isOk
    let e0 := stepBetaZetaProjLoop env 12 eRaw
    if isCleanInOuter e0 then some e0
    else if taintedNodesAtMost 256 e0 == 0 then none
    else
      let propScrubbed? : Option Lean.Expr :=
        if !e0.hasLooseBVars then
          match Kernel.check env curLctx e0 with
          | .ok eTy =>
            let eTyIsProp := match Kernel.check env curLctx eTy with
              | .ok eSort =>
                match Kernel.whnf env curLctx eSort with
                | .ok (.sort .zero) => true
                | _ => false
              | _ => false
            if eTyIsProp then
              match scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs eTy with
              | some eTyClean =>
                synthCleanPropInOuter env outerValPremFvs (Nat.min fuel 6) outerLctx curLctx innerLamFvs eTyClean e0
              | none => none
            else none
          | _ => none
        else none
      match propScrubbed? with
      | some pClean => some pClean
      | none =>
        let eStep := stepNonDataLoop env 6 e0
        let eRed := stepBetaZetaProjLoop env 8 eStep
        if isCleanInOuter eRed then some eRed
        else if taintedNodesAtMost 256 eRed == 0 then none
        else
            match eRed with
            | .letE _ _ val body _ =>
              scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs (body.instantiate1 val)
            | .lam nm dom body bi =>
              match scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs dom with
              | some domClean =>
                let fv : FVarId := { name := Name.mkNum `_scrlam (fuel * 4096 + outerLctx.size + 1) }
                let outLc' := outerLctx.mkLocalDecl fv nm domClean bi
                let curLc' := curLctx.mkLocalDecl fv nm domClean bi
                match scrubPremFreeExpr env outerValPremFvs fuel outLc' curLc' innerLamFvs (body.instantiate1 (mkFVar fv)) with
                | some bodyClean => some (.lam nm domClean (bodyClean.abstract #[mkFVar fv]) bi)
                | none => none
              | none => none
            | .forallE nm dom body bi =>
              match scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs dom with
              | some domClean =>
                let fv : FVarId := { name := Name.mkNum `_scrpi (fuel * 4096 + outerLctx.size + 2) }
                let outLc' := outerLctx.mkLocalDecl fv nm domClean bi
                let curLc' := curLctx.mkLocalDecl fv nm domClean bi
                match scrubPremFreeExpr env outerValPremFvs fuel outLc' curLc' innerLamFvs (body.instantiate1 (mkFVar fv)) with
                | some bodyClean => some (.forallE nm domClean (bodyClean.abstract #[mkFVar fv]) bi)
                | none => none
              | none => none
            | .proj tyNm idx s =>
              (scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs s).map (.proj tyNm idx)
            | .app .. =>
              let fn := eRed.getAppFn
              let args := eRed.getAppArgs
              match scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs fn with
              | none => none
              | some fnClean =>
                let rec scrubArgs : Nat → Array Lean.Expr → Option (Array Lean.Expr)
                  | 0, acc => some acc
                  | rem + 1, acc =>
                    let idx := args.size - (rem + 1)
                    match scrubPremFreeExpr env outerValPremFvs fuel outerLctx curLctx innerLamFvs args[idx]! with
                    | some aClean => scrubArgs rem (acc.push aClean)
                    | none => none
                (scrubArgs args.size #[]).map (mkAppN fnClean)
            | _ => none

private def scrubCleanDefEqInOuter? (env : Environment) (outerLctx curLctx : LocalContext)
    (outerValPremFvs innerLamFvs : List FVarId) (a : Lean.Expr) : Option Lean.Expr :=
  if a.hasLooseBVars then none
  else if innerLamFvs.all (fun ifv => !a.containsFVar ifv) &&
          outerValPremFvs.all (fun vfv => !a.containsFVar vfv) &&
          (Kernel.check env outerLctx a).isOk then
    some a
  else
    match scrubPremFreeExpr env outerValPremFvs 8 outerLctx curLctx innerLamFvs a with
    | some aClean =>
      if !aClean.hasLooseBVars &&
         innerLamFvs.all (fun ifv => !aClean.containsFVar ifv) &&
         outerValPremFvs.all (fun vfv => !aClean.containsFVar vfv) &&
         (match Kernel.check env outerLctx aClean with
          | .ok _ => (match Kernel.isDefEq env curLctx aClean a with | .ok true => true | _ => false)
          | _ => false) then
        some aClean
      else none
    | none => none

private def isDecompIntroHead (e : Lean.Expr) : Bool :=
  let fn := e.consumeMData.getAppFn
  fn.isConstOf ``Exists.intro || fn.isConstOf ``Or.inl || fn.isConstOf ``Or.inr

private def extractStuckDecompLeaves (env : Environment) (outerValPremFvs : List FVarId) :
    Nat → LocalContext → LocalContext → List FVarId → Lean.Expr →
    List (Lean.Expr × LocalContext × LocalContext × List FVarId)
  | 0, _, _, _, _ => []
  | fuel + 1, outLc, curLc, pfvs, eRaw =>
    let emitOrSplit (oLc cLc : LocalContext) (pf : List FVarId) (nodeRaw : Lean.Expr) :
        List (Lean.Expr × LocalContext × LocalContext × List FVarId) :=
      let node := deepReduceProofForPremiseCheck env cLc outerValPremFvs 8 nodeRaw
      if isDecompIntroHead node then
        [(node, oLc, cLc, pf)]
      else
        let sub := extractStuckDecompLeaves env outerValPremFvs fuel oLc cLc pf node
        if sub.isEmpty then [(node, oLc, cLc, pf)] else sub
    let e0 := eRaw.consumeMData
    let e := match e0 with
      | .proj .. => (unfoldTopBabelTheorem env curLc 8 e0).consumeMData
      | _ => stepNonDataLoop env 4 e0
    if e != e0 && (e0 matches .proj ..) then
      emitOrSplit outLc curLc pfvs e
    else
      match e with
      | .letE _ _ val body _ =>
        extractStuckDecompLeaves env outerValPremFvs fuel outLc curLc pfvs (body.instantiate1 val)
      | .proj .. =>
        let (projs, baseInner) := peelLinearProjChain 64 e
        let sLeaves := extractStuckDecompLeaves env outerValPremFvs fuel outLc curLc pfvs baseInner
        sLeaves.foldr (fun (lf, oLc, cLc, pf) acc =>
          let projE := projs.foldr
            (fun (tyNm, idx) cur =>
              (match Kernel.whnf env cLc (.proj tyNm idx cur) with | .ok w => w | _ => .proj tyNm idx cur).consumeMData)
            lf
          if projE != e then emitOrSplit oLc cLc pf projE ++ acc else acc) []
      | .app .. =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        match fn with
        | .proj .. =>
          let (projs, baseInner) := peelLinearProjChain 64 fn
          let fLeaves := extractStuckDecompLeaves env outerValPremFvs fuel outLc curLc pfvs baseInner
          fLeaves.foldr (fun (baseLf, oLc, cLc, pf) acc =>
            let fnLf := projs.foldr
              (fun (tyNm, idx) cur =>
                (match Kernel.whnf env cLc (.proj tyNm idx cur) with | .ok w => w | _ => .proj tyNm idx cur).consumeMData)
              baseLf
            let rawApp := fnLf.beta args
            let appE := match rawApp.consumeMData with
              | .proj .. => (match Kernel.whnf env cLc rawApp with | .ok w => w | _ => rawApp).consumeMData
              | _ => rawApp.consumeMData
            emitOrSplit oLc cLc pf appE ++ acc) []
        | .const rnm lvls =>
          match env.find? rnm with
          | some (.recInfo rv) =>
            let majIdx := rv.getMajorIdx
            let minStart := rv.getFirstMinorIdx
            let minEnd := Nat.min majIdx args.size
            let extraArgs :=
              if args.size > majIdx + 1 then args.extract (majIdx + 1) args.size else #[]
            let majAlreadyCtor :=
              if majIdx < args.size then
                match args[majIdx]!.consumeMData.getAppFn with
                | .const cnm _ =>
                  match env.find? cnm with
                  | some (.ctorInfo cv) => cv.induct == rv.getMajorInduct
                  | _ => false
                | _ => false
              else false
            if majAlreadyCtor then
              let red := (match Kernel.whnf env curLc e with | .ok w => w | _ => e).consumeMData
              if !(red.getAppFn.isConstOf rnm) then emitOrSplit outLc curLc pfvs red else []
            else
              let commutedLeaves :=
                if majIdx < args.size then
                  (extractStuckDecompLeaves env outerValPremFvs fuel outLc curLc pfvs args[majIdx]!).foldr
                    (fun (mlf, oLcM, cLcM, pfM) acc =>
                      let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                      let isMatchingCtor := match mlfStepped.getAppFn with
                        | .const cnm _ =>
                          match env.find? cnm with
                          | some (.ctorInfo cv) => cv.induct == rv.getMajorInduct
                          | _ => false
                        | _ => false
                      if isMatchingCtor then
                        let argsWithMaj := args.set! majIdx mlfStepped
                        let commRaw := mkAppN (mkConst rnm lvls) argsWithMaj
                        let commW := (match Kernel.whnf env cLcM commRaw with | .ok w => w | _ => commRaw).consumeMData
                        if !(commW.getAppFn.isConstOf rnm) then
                          emitOrSplit oLcM cLcM pfM commW ++ acc
                        else acc
                      else acc) []
                else []
              let minorLeaves := (List.range (minEnd - minStart)).foldr
                (fun off acc =>
                  let mArity := match rv.rules[off]? with
                    | some rr => getMinorPremiseArity rv rr
                    | none => 0
                  let seed := pfvs.length * 65536 + fuel * 512 + off * 32 + 64
                  let (oLc1, cLc1, pf1, openedMin) :=
                    openDecompMinorFields env seed mArity outLc curLc pfvs args[minStart + off]!
                  let appliedMin := if extraArgs.isEmpty then openedMin else openedMin.beta extraArgs
                  emitOrSplit oLc1 cLc1 pf1 appliedMin ++ acc) []
              commutedLeaves ++ minorLeaves
          | some (.quotInfo qv) =>
            let qMajIdx := match qv.kind with | .lift => 5 | .ind => 4 | _ => 999
            let extraArgs :=
              if args.size > qMajIdx + 1 then args.extract (qMajIdx + 1) args.size else #[]
            let qCommLeaves :=
              if qMajIdx < args.size then
                (extractStuckDecompLeaves env outerValPremFvs fuel outLc curLc pfvs args[qMajIdx]!).foldr
                  (fun (mlf, oLcM, cLcM, pfM) acc =>
                    let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                    let isQuotMk := match mlfStepped.getAppFn with
                      | .const cnm _ =>
                        match env.find? cnm with
                        | some (.quotInfo cq) => (cq.kind matches .ctor)
                        | _ => false
                      | _ => false
                    if isQuotMk then
                      let argsWithMaj := args.set! qMajIdx mlfStepped
                      let commW := unfoldTopBabelTheorem env cLcM 8 (mkAppN (mkConst rnm lvls) argsWithMaj)
                      if !(commW.consumeMData.getAppFn.isConstOf rnm) then
                        emitOrSplit oLcM cLcM pfM commW ++ acc
                      else acc
                    else acc) []
              else []
            let qMinorLeaves :=
              if (qv.kind matches .lift || qv.kind matches .ind) && 3 < args.size then
                let seed := pfvs.length * 65536 + fuel * 512 + 320
                let (oLc1, cLc1, pf1, openedMin) :=
                  openDecompMinorFields env seed 1 outLc curLc pfvs args[3]!
                let appliedMin := if extraArgs.isEmpty then openedMin else openedMin.beta extraArgs
                emitOrSplit oLc1 cLc1 pf1 appliedMin
              else []
            qCommLeaves ++ qMinorLeaves
          | _ => []
        | _ => []
      | _ => []

private def hasPremiseFreeSubproofOfType (env : Environment) (outerLctx curLctx : LocalContext)
    (outerValPremFvs innerLamFvs : List FVarId) (goalTy : Lean.Expr) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, eRaw =>
    if outerValPremFvs.isEmpty then false
    else
      let needsWhnf := match eRaw.consumeMData with
        | .proj .. => true
        | .app .. =>
          match eRaw.consumeMData.getAppFn.consumeMData with
          | .proj .. => true
          | .lam .. => true
          | .letE .. => true
          | .const fnm _ =>
            !isDataOnlyBabelConst fnm &&
            match env.find? fnm with
            | some (.quotInfo _) => true
            | some (.defnInfo _) =>
              !fnm.toString.endsWith ".noConfusion" ||
              hasNoConfusionContinuation env fnm eRaw.consumeMData.getAppArgs.size
            | _ => false
          | _ => false
        | _ => false
      let eProjRed := if needsWhnf then unfoldTopBabelTheorem env curLctx 8 eRaw else eRaw
      let cand := stripUnusedLambdas 8 eProjRed
      let directHit :=
        !cand.hasLooseBVars &&
        innerLamFvs.all (fun ifv => !cand.containsFVar ifv) &&
        outerValPremFvs.all (fun vfv => !cand.containsFVar vfv) &&
        (match Kernel.check env outerLctx cand with
         | .ok cTy => (match Kernel.isDefEq env outerLctx cTy goalTy with | .ok true => true | _ => false)
         | _ => false)
      if directHit then true
      else
        match cand with
        | .letE _ _ val body _ =>
          hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel val ||
          hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel (body.instantiate1 val)
        | .lam nm dom body bi =>
          if !goalTy.hasLooseBVars then
            let fv : FVarId := { name := Name.mkNum `_chlam (innerLamFvs.length * 65536 + fuel * 4 + 3) }
            let curLctx' := curLctx.mkLocalDecl fv nm dom bi
            hasPremiseFreeSubproofOfType env outerLctx curLctx' outerValPremFvs (fv :: innerLamFvs) goalTy fuel
              (body.instantiate1 (mkFVar fv))
          else false
        | .proj _ _ s =>
          let recProjHit :=
            (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy 4 curLctx innerLamFvs cand).any fun (lf, lc', ifvs') =>
              hasPremiseFreeSubproofOfType env outerLctx lc' outerValPremFvs ifvs' goalTy fuel lf
          recProjHit || hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel s
        | .app .. =>
          let fn := cand.getAppFn.consumeMData
          let args := cand.getAppArgs
          match fn with
          | .proj .. =>
            let projAppHit :=
              (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy 4 curLctx innerLamFvs cand).any fun (lf, lc', ifvs') =>
                hasPremiseFreeSubproofOfType env outerLctx lc' outerValPremFvs ifvs' goalTy fuel lf
            projAppHit ||
            hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel fn ||
            args.any (hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel)
          | .const rnm lvls =>
            match env.find? rnm with
            | some (.ctorInfo cv) =>
              let isPrimByteOrNatCtor :=
                [``Nat.succ, ``UInt8.mk, ``BitVec.ofFin, ``Fin.mk, ``Char.ofNat].contains rnm
              let allowCtor := !isPrimByteOrNatCtor && match env.find? cv.induct with
                | some (.inductInfo iv) =>
                  !(`BabelJs).isPrefixOf cv.induct || returnsPropSort 16 iv.type
                | _ => false
              if allowCtor && cv.numParams <= args.size then
                (List.range (args.size - cv.numParams)).any fun off =>
                  hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel args[cv.numParams + off]!
              else false
            | some (.recInfo rv) =>
              let majIdx := rv.getMajorIdx
              let minStart := rv.getFirstMinorIdx
              let minEnd := Nat.min majIdx args.size
              let extraArgs :=
                if args.size > majIdx + 1 then args.extract (majIdx + 1) args.size else #[]
              let minorHit := (List.range (minEnd - minStart)).any fun off =>
                let rawMin := args[minStart + off]!
                if extraArgs.isEmpty then
                  hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel rawMin
                else
                  let mArity := match rv.rules[off]? with
                    | some rr => getMinorPremiseArity rv rr
                    | none => 0
                  let seed := innerLamFvs.length * 65536 + fuel * 512 + off * 32
                  let (lc1, ifvs1, openedMin) :=
                    applyMinorFieldFVars env seed mArity curLctx innerLamFvs rawMin
                  hasPremiseFreeSubproofOfType env outerLctx lc1 outerValPremFvs ifvs1 goalTy fuel (openedMin.beta extraArgs) ||
                  hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel rawMin
              let majorHit :=
                if majIdx < args.size then
                  hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel args[majIdx]!
                else false
              let extraHit :=
                if args.size > majIdx + 1 then
                  (List.range (args.size - (majIdx + 1))).any fun off =>
                    hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel args[majIdx + 1 + off]!
                else false
              let commutedMajorHit :=
                if majIdx < args.size && rv.rules.any (fun rr => getMinorPremiseArity rv rr > 0) then
                  (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy 4 curLctx innerLamFvs args[majIdx]!).any fun (mlf, lcM, ifvsM) =>
                    let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                    let isMatchingCtor := match mlfStepped.getAppFn with
                      | .const cnm _ =>
                        match env.find? cnm with
                        | some (.ctorInfo cv) => cv.induct == rv.getMajorInduct
                        | _ => false
                      | _ => false
                    if isMatchingCtor then
                      let argsWithMaj := args.set! majIdx mlfStepped
                      let commW := unfoldTopBabelTheorem env lcM 8 (mkAppN (mkConst rnm lvls) argsWithMaj)
                      !(commW.consumeMData.getAppFn.isConstOf rnm) &&
                      hasPremiseFreeSubproofOfType env outerLctx lcM outerValPremFvs ifvsM goalTy fuel commW
                    else false
                else false
              let allMinorsPremFreeHit :=
                if minStart < minEnd && majIdx < args.size && !cand.hasLooseBVars then
                  let rec buildCleanArgs : Nat → Array Lean.Expr → Option (Array Lean.Expr)
                    | 0, acc => some acc
                    | rem + 1, acc =>
                      let idx := args.size - (rem + 1)
                      if minStart <= idx && idx < minEnd then
                        buildCleanArgs rem (acc.push args[idx]!)
                      else
                        match scrubCleanDefEqInOuter? env outerLctx curLctx outerValPremFvs innerLamFvs args[idx]! with
                        | some aClean => buildCleanArgs rem (acc.push aClean)
                        | none => none
                  match buildCleanArgs args.size #[] with
                  | none => false
                  | some cleanArgs =>
                    let goalClean :=
                      (!goalTy.hasLooseBVars &&
                       innerLamFvs.all (fun ifv => !goalTy.containsFVar ifv) &&
                       outerValPremFvs.all (fun vfv => !goalTy.containsFVar vfv)) ||
                      (scrubCleanDefEqInOuter? env outerLctx curLctx outerValPremFvs innerLamFvs goalTy).isSome
                    let candMatchesGoal :=
                      goalClean &&
                      (match Kernel.check env curLctx cand with
                       | .ok cTy => (match Kernel.isDefEq env curLctx cTy goalTy with | .ok true => true | _ => false)
                       | _ => false)
                    let cleanExtraArgs :=
                      if cleanArgs.size > majIdx + 1 then cleanArgs.extract (majIdx + 1) cleanArgs.size else #[]
                    candMatchesGoal &&
                    (List.range (minEnd - minStart)).all fun off =>
                      let rawMin := args[minStart + off]!
                      if !rawMin.hasLooseBVars &&
                         innerLamFvs.all (fun ifv => !rawMin.containsFVar ifv) &&
                         outerValPremFvs.all (fun vfv => !rawMin.containsFVar vfv) &&
                         (Kernel.check env outerLctx rawMin).isOk then
                        true
                      else
                        let mArity := match rv.rules[off]? with
                          | some rr => getMinorPremiseArity rv rr
                          | none => 0
                        let seed := innerLamFvs.length * 65536 + fuel * 512 + off * 32 + 16
                        let (lc1, _, openedMin) :=
                          applyMinorFieldFVars env seed mArity curLctx innerLamFvs rawMin
                        let branchPrf := if cleanExtraArgs.isEmpty then openedMin else openedMin.beta cleanExtraArgs
                        match Kernel.check env lc1 branchPrf with
                        | .ok rawBranchGoalTy =>
                          let bWhnf := (match Kernel.whnf env lc1 rawBranchGoalTy with | .ok w => w | _ => rawBranchGoalTy).consumeMData
                          let branchGoalTy? : Option Lean.Expr :=
                            if !bWhnf.hasLooseBVars &&
                               innerLamFvs.all (fun ifv => !bWhnf.containsFVar ifv) &&
                               outerValPremFvs.all (fun vfv => !bWhnf.containsFVar vfv) then
                              some bWhnf
                            else
                              scrubCleanDefEqInOuter? env lc1 lc1 outerValPremFvs innerLamFvs bWhnf
                          match branchGoalTy? with
                          | some branchGoalTy =>
                            isSpecDefReflOrTrueInLctx env lc1 (innerLamFvs ++ outerValPremFvs) branchGoalTy ||
                            hasPremiseFreeSubproofOfType env lc1 lc1 outerValPremFvs innerLamFvs branchGoalTy fuel branchPrf ||
                            (match scrubCleanDefEqInOuter? env lc1 lc1 outerValPremFvs innerLamFvs branchPrf with
                             | some bpClean =>
                               hasPremiseFreeSubproofOfType env lc1 lc1 outerValPremFvs innerLamFvs branchGoalTy fuel bpClean
                             | none => false)
                          | none => false
                        | _ => false
                else false
              minorHit || majorHit || extraHit || commutedMajorHit || allMinorsPremFreeHit
            | some (.quotInfo qv) =>
              let qMajIdx := match qv.kind with | .lift => 5 | .ind => 4 | _ => 999
              let extraArgs :=
                if args.size > qMajIdx + 1 then args.extract (qMajIdx + 1) args.size else #[]
              let qExtraMinorHit :=
                if !extraArgs.isEmpty && (qv.kind matches .lift || qv.kind matches .ind) && 3 < args.size then
                  let seed := innerLamFvs.length * 65536 + fuel * 512 + 288
                  let (lc1, ifvs1, openedMin) :=
                    applyMinorFieldFVars env seed 1 curLctx innerLamFvs args[3]!
                  hasPremiseFreeSubproofOfType env outerLctx lc1 outerValPremFvs ifvs1 goalTy fuel (openedMin.beta extraArgs)
                else false
              let qAllMinorHit :=
                if (qv.kind matches .lift || qv.kind matches .ind) && qMajIdx < args.size && !cand.hasLooseBVars then
                  let rec buildQCleanArgs : Nat → Array Lean.Expr → Option (Array Lean.Expr)
                    | 0, acc => some acc
                    | rem + 1, acc =>
                      let idx := args.size - (rem + 1)
                      if idx == 3 then
                        buildQCleanArgs rem (acc.push args[idx]!)
                      else
                        match scrubCleanDefEqInOuter? env outerLctx curLctx outerValPremFvs innerLamFvs args[idx]! with
                        | some aClean => buildQCleanArgs rem (acc.push aClean)
                        | none => none
                  match buildQCleanArgs args.size #[] with
                  | none => false
                  | some cleanArgs =>
                    let goalClean :=
                      (!goalTy.hasLooseBVars &&
                       innerLamFvs.all (fun ifv => !goalTy.containsFVar ifv) &&
                       outerValPremFvs.all (fun vfv => !goalTy.containsFVar vfv)) ||
                      (scrubCleanDefEqInOuter? env outerLctx curLctx outerValPremFvs innerLamFvs goalTy).isSome
                    let candMatchesGoal :=
                      goalClean &&
                      (match Kernel.check env curLctx cand with
                       | .ok cTy => (match Kernel.isDefEq env curLctx cTy goalTy with | .ok true => true | _ => false)
                       | _ => false)
                    let cleanExtraArgs :=
                      if cleanArgs.size > qMajIdx + 1 then cleanArgs.extract (qMajIdx + 1) cleanArgs.size else #[]
                    candMatchesGoal &&
                    (let seed := innerLamFvs.length * 65536 + fuel * 512 + 304
                     let (lc1, _, openedMin) :=
                       applyMinorFieldFVars env seed 1 curLctx innerLamFvs args[3]!
                     let branchPrf := if cleanExtraArgs.isEmpty then openedMin else openedMin.beta cleanExtraArgs
                     match Kernel.check env lc1 branchPrf with
                     | .ok rawBranchGoalTy =>
                       let bWhnf := (match Kernel.whnf env lc1 rawBranchGoalTy with | .ok w => w | _ => rawBranchGoalTy).consumeMData
                       let branchGoalTy? : Option Lean.Expr :=
                         if !bWhnf.hasLooseBVars &&
                            innerLamFvs.all (fun ifv => !bWhnf.containsFVar ifv) &&
                            outerValPremFvs.all (fun vfv => !bWhnf.containsFVar vfv) then
                           some bWhnf
                         else
                           scrubCleanDefEqInOuter? env lc1 lc1 outerValPremFvs innerLamFvs bWhnf
                       match branchGoalTy? with
                       | some branchGoalTy =>
                         isSpecDefReflOrTrueInLctx env lc1 (innerLamFvs ++ outerValPremFvs) branchGoalTy ||
                         hasPremiseFreeSubproofOfType env lc1 lc1 outerValPremFvs innerLamFvs branchGoalTy fuel branchPrf ||
                         (match scrubCleanDefEqInOuter? env lc1 lc1 outerValPremFvs innerLamFvs branchPrf with
                          | some bpClean =>
                            hasPremiseFreeSubproofOfType env lc1 lc1 outerValPremFvs innerLamFvs branchGoalTy fuel bpClean
                          | none => false)
                       | none => false
                     | _ => false)
                else false
              let qCommHit :=
                if qMajIdx < args.size then
                  (extractStuckRecLeaves env outerLctx outerValPremFvs goalTy 4 curLctx innerLamFvs args[qMajIdx]!).any fun (mlf, lcM, ifvsM) =>
                    let mlfStepped := (headStepNonDataConst env mlf).consumeMData
                    let isQuotMk := match mlfStepped.getAppFn with
                      | .const cnm _ =>
                        match env.find? cnm with
                        | some (.quotInfo cq) => (cq.kind matches .ctor)
                        | _ => false
                      | _ => false
                    if isQuotMk then
                      let argsWithMaj := args.set! qMajIdx mlfStepped
                      let commW := unfoldTopBabelTheorem env lcM 8 (mkAppN (mkConst rnm lvls) argsWithMaj)
                      !(commW.consumeMData.getAppFn.isConstOf rnm) &&
                      hasPremiseFreeSubproofOfType env outerLctx lcM outerValPremFvs ifvsM goalTy fuel commW
                    else false
                else false
              qExtraMinorHit || qAllMinorHit || qCommHit ||
              args.any (hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel)
            | some (.thmInfo tv) =>
              if lvls.length == tv.levelParams.length then
                let unfolded := (tv.value.instantiateLevelParams tv.levelParams lvls).beta args
                hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel unfolded
              else false
            | some (.defnInfo _) =>
              if rnm.toString.endsWith ".noConfusion" && args.size > 4 then
                (args.extract 4 args.size).any
                  (hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel)
              else false
            | _ => false
          | _ =>
            hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel fn ||
            args.any (hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerLamFvs goalTy fuel)
        | _ => false

private def existsHasInnerAnd : Nat → Lean.Expr → Bool
  | 0, _ => false
  | k + 1, eRaw =>
    let e := eRaw.consumeMData
    if e.getAppFn.isConstOf ``And && e.getAppArgs.size == 2 then true
    else if e.getAppFn.isConstOf ``Exists && e.getAppArgs.size == 2 then
      match e.getAppArgs[1]!.consumeMData with
      | .lam _ _ b _ => existsHasInnerAnd k b
      | other => existsHasInnerAnd k other
    else false

private def ignoredConjunctPaths (env : Environment) (outerValPremFvs : List FVarId) :
    Nat → LocalContext → LocalContext → List FVarId → Nat → Lean.Expr → Lean.Expr → List Nat
  | 0, _, _, _, _, _, _ => []
  | fuel + 1, oLc, cLc, pfvs, curPath, specRaw, prfRaw =>
    if outerValPremFvs.isEmpty then []
    else
      let sc := specRaw.consumeMData
      let subIgnores (subSpec subPrf : Lean.Expr) : Bool :=
        (pfvs.all (fun pfv => !subSpec.containsFVar pfv) &&
         isSpecDefReflOrTrueInLctx env oLc (pfvs ++ outerValPremFvs) subSpec) ||
        (!subPrf.hasLooseBVars &&
         pfvs.all (fun pfv => !subPrf.containsFVar pfv) &&
         outerValPremFvs.all (fun vfv => !subPrf.containsFVar vfv) &&
         (match Kernel.check env oLc subPrf with
          | .ok pTy => (match Kernel.isDefEq env oLc pTy subSpec with | .ok true => true | _ => false)
          | _ => false)) ||
        hasPremiseFreeSubproofOfType env oLc cLc outerValPremFvs pfvs subSpec 6 subPrf
      if sc.getAppFn.isConstOf ``And && sc.getAppArgs.size == 2 then
        let prfW := unfoldTopBabelTheorem env cLc 8 prfRaw
        let sArgs := sc.getAppArgs
        let p0 := deepReduceProofForPremiseCheck env cLc outerValPremFvs 8 (mkProj ``And 0 prfW)
        let p1 := deepReduceProofForPremiseCheck env cLc outerValPremFvs 8 (mkProj ``And 1 prfW)
        let lPaths :=
          if subIgnores sArgs[0]! p0 then [2 * curPath]
          else ignoredConjunctPaths env outerValPremFvs fuel oLc cLc pfvs (2 * curPath) sArgs[0]! p0
        let rPaths :=
          if subIgnores sArgs[1]! p1 then [2 * curPath + 1]
          else ignoredConjunctPaths env outerValPremFvs fuel oLc cLc pfvs (2 * curPath + 1) sArgs[1]! p1
        lPaths ++ rPaths
      else if sc.getAppFn.isConstOf ``Exists && sc.getAppArgs.size == 2 then
        let pLeaf := prfRaw.consumeMData
        if pLeaf.getAppFn.isConstOf ``Exists.intro && pLeaf.getAppArgs.size == 4 then
          let pArgs := pLeaf.getAppArgs
          let exBody := sc.getAppArgs[1]!.beta #[pArgs[2]!]
          ignoredConjunctPaths env outerValPremFvs fuel oLc cLc pfvs curPath exBody pArgs[3]!
        else
          match pLeaf.getAppFn.consumeMData with
          | .const rnm _ =>
            let rArgs := pLeaf.getAppArgs
            match env.find? rnm with
            | some (.recInfo rv) =>
              let majIdx := rv.getMajorIdx
              let minStart := rv.getFirstMinorIdx
              let minEnd := Nat.min majIdx rArgs.size
              if rv.numMinors > 0 && minEnd - minStart == rv.numMinors && majIdx < rArgs.size then
                let rec scrubNonMin : Nat → Array Lean.Expr → Option (Array Lean.Expr)
                  | 0, acc => some acc
                  | rem + 1, acc =>
                    let idx := rArgs.size - (rem + 1)
                    if minStart <= idx && idx < minEnd then
                      scrubNonMin rem (acc.push rArgs[idx]!)
                    else
                      match scrubCleanDefEqInOuter? env oLc cLc outerValPremFvs pfvs rArgs[idx]! with
                      | some aClean => scrubNonMin rem (acc.push aClean)
                      | none => none
                match scrubNonMin rArgs.size #[] with
                | none => []
                | some cleanArgs =>
                  let cleanExtra :=
                    if cleanArgs.size > majIdx + 1 then cleanArgs.extract (majIdx + 1) cleanArgs.size else #[]
                  let branchPaths? := (List.range rv.numMinors).foldl
                    (fun (acc? : Option (List Nat)) off =>
                      match acc? with
                      | none => none
                      | some prevPaths =>
                        let mArity := match rv.rules[off]? with
                          | some rr => getMinorPremiseArity rv rr
                          | none => 0
                        let seed := pfvs.length * 65536 + fuel * 512 + off * 32 + 192
                        let (oLc1, cLc1, pf1, openedMin) :=
                          openDecompMinorFields env seed mArity oLc cLc pfvs rArgs[minStart + off]!
                        let appliedMin := if cleanExtra.isEmpty then openedMin else openedMin.beta cleanExtra
                        let lf1 := deepReduceProofForPremiseCheck env cLc1 outerValPremFvs 8 appliedMin
                        match Kernel.check env cLc1 lf1 with
                        | .ok rawLfTy =>
                          let lfTy := (match Kernel.whnf env cLc1 rawLfTy with | .ok w => w | _ => rawLfTy).consumeMData
                          let curBranch := ignoredConjunctPaths env outerValPremFvs fuel oLc1 cLc1 pf1 curPath lfTy lf1
                          let next := if off == 0 then curBranch else prevPaths.filter curBranch.contains
                          if next.isEmpty then none else some next
                        | _ => none) (some [])
                  branchPaths?.getD []
              else []
            | _ => []
          | _ => []
      else if subIgnores sc prfRaw then [curPath]
      else []

private def hasSuperfluousValidatorPremiseAux (env : Environment)
    (validatorConsts : Std.HashSet Name) (outerLctx curLctx : LocalContext)
    (outerValPremFvs innerPropFvs : List FVarId) :
    Nat → Lean.Expr → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, specE, prfRaw =>
    let prfW := unfoldTopBabelTheorem env curLctx 16 prfRaw
    match specE.consumeMData with
    | .letE _ _ val body _ =>
      hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel
        (body.instantiate1 val) prfW
    | .forallE nm dom sBody bi =>
      let domC := dom.consumeMData
      let domIsProp := match Kernel.check env curLctx domC with
        | .ok dty => returnsPropSort 16 dty
        | .error _ => false
      if domIsProp && domC.getAppFn.isConstOf ``And && domC.getAppArgs.size == 2 then
        let da := domC.getAppArgs[0]!
        let db := domC.getAppArgs[1]!
        let andTerm := mkApp4 (mkConst ``And.intro)
          (da.liftLooseBVars 0 2) (db.liftLooseBVars 0 2) (mkBVar 1) (mkBVar 0)
        let sBodyInst := (sBody.liftLooseBVars 1 2).instantiate1 andTerm
        let curriedSpec :=
          mkForall (Name.mkStr nm "left") bi da
            (mkForall (Name.mkStr nm "right") bi (db.liftLooseBVars 0 1) sBodyInst)
        let curriedPrf :=
          mkLambda (Name.mkStr nm "left") bi da
            (mkLambda (Name.mkStr nm "right") bi (db.liftLooseBVars 0 1)
              (mkApp (prfW.liftLooseBVars 0 2) andTerm))
        hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel
          curriedSpec curriedPrf
      else
        let isValPrem := domIsProp && domC.getUsedConstants.any validatorConsts.contains
        let unusedHere :=
          if isValPrem && innerPropFvs.isEmpty then
            let fvTrue : FVarId := { name := Name.mkNum `_prem_true (fuel + 1000) }
            let lctxTrue := curLctx.mkLocalDecl fvTrue nm (mkConst ``True) .default
            let pCand := match prfW.consumeMData with
              | .lam _ _ pBody _ => pBody.instantiate1 (mkFVar fvTrue)
              | _ => mkApp prfW (mkFVar fvTrue)
            let sTrue := sBody.instantiate1 (mkFVar fvTrue)
            match Kernel.check env lctxTrue pCand with
            | .ok pTy => (match Kernel.isDefEq env lctxTrue pTy sTrue with | .ok true => true | _ => false)
            | .error _ =>
              match prfW.consumeMData with
              | .lam _ _ pBody _ => !pBody.hasLooseBVar 0
              | _ => true
          else false
        if unusedHere then true
        else
          let fv : FVarId := { name := Name.mkNum `_prem_fv (fuel + 2000) }
          let curLctx' := curLctx.mkLocalDecl fv nm dom bi
          let domInhabited := !domIsProp && (Kernel.check env outerLctx dom).isOk && isKnownInhabitedDataDom env outerLctx 8 dom
          let outerLctx' := if innerPropFvs.isEmpty || domInhabited then outerLctx.mkLocalDecl fv nm dom bi else outerLctx
          let nextPropFvs := if !innerPropFvs.isEmpty && !domInhabited then fv :: innerPropFvs else innerPropFvs
          let nextValFvs := if isValPrem then fv :: outerValPremFvs else outerValPremFvs
          let nextPrf := match prfW.consumeMData with
            | .lam _ _ pBody _ => pBody.instantiate1 (mkFVar fv)
            | _ => mkApp prfW (mkFVar fv)
          hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx' curLctx' nextValFvs nextPropFvs fuel
            (sBody.instantiate1 (mkFVar fv)) nextPrf
    | _ =>
      let sc := specE.consumeMData
      let subConjIgnoresVal (subSpec subPrf : Lean.Expr) : Bool :=
        if outerValPremFvs.isEmpty then false
        else
          let specDefReflOrTrue :=
            innerPropFvs.all (fun pfv => !subSpec.containsFVar pfv) &&
            isSpecDefReflOrTrueInLctx env outerLctx (innerPropFvs ++ outerValPremFvs) subSpec
          let cleanDirect :=
            !subPrf.hasLooseBVars &&
            innerPropFvs.all (fun pfv => !subPrf.containsFVar pfv) &&
            outerValPremFvs.all (fun vfv => !subPrf.containsFVar vfv) &&
            (match Kernel.check env outerLctx subPrf with
             | .ok pTy => (match Kernel.isDefEq env outerLctx pTy subSpec with | .ok true => true | _ => false)
             | _ => false)
          specDefReflOrTrue || cleanDirect ||
          hasPremiseFreeSubproofOfType env outerLctx curLctx outerValPremFvs innerPropFvs subSpec 10 subPrf
      if sc.getAppFn.isConstOf ``And && sc.getAppArgs.size == 2 then
        let sArgs := sc.getAppArgs
        let p0 := deepReduceProofForPremiseCheck env curLctx outerValPremFvs 16 (mkProj ``And 0 prfW)
        let p1 := deepReduceProofForPremiseCheck env curLctx outerValPremFvs 16 (mkProj ``And 1 prfW)
        subConjIgnoresVal sArgs[0]! p0 ||
        subConjIgnoresVal sArgs[1]! p1 ||
        hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel sArgs[0]! p0 ||
        hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel sArgs[1]! p1
      else
        let pLeaf := deepReduceProofForPremiseCheck env curLctx outerValPremFvs 16 prfW
        let checkStuckDecomp (targetGoal : Lean.Expr) (candLeaf : Lean.Expr) : Bool :=
          (extractStuckDecompLeaves env outerValPremFvs 6 outerLctx curLctx innerPropFvs candLeaf).any
            (fun (lf, oLc, cLc, pf) =>
              isDecompIntroHead lf &&
              (match Kernel.check env cLc lf with
               | .ok lfTy => (match Kernel.isDefEq env cLc lfTy targetGoal with | .ok true => true | _ => false)
               | _ => false) &&
              hasSuperfluousValidatorPremiseAux env validatorConsts oLc cLc outerValPremFvs pf fuel targetGoal lf) ||
          (existsHasInnerAnd 8 targetGoal &&
           !(ignoredConjunctPaths env outerValPremFvs 3 outerLctx curLctx innerPropFvs 1 targetGoal candLeaf).isEmpty)
        if sc.getAppFn.isConstOf ``Exists && sc.getAppArgs.size == 2 then
          if pLeaf.getAppFn.isConstOf ``Exists.intro && pLeaf.getAppArgs.size == 4 then
            let pArgs := pLeaf.getAppArgs
            let exBody := sc.getAppArgs[1]!.beta #[pArgs[2]!]
            subConjIgnoresVal sc pLeaf ||
            hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel exBody pArgs[3]!
          else
            subConjIgnoresVal sc pLeaf || checkStuckDecomp sc pLeaf
        else if sc.getAppFn.isConstOf ``Or && sc.getAppArgs.size == 2 then
          if (pLeaf.getAppFn.isConstOf ``Or.inl || pLeaf.getAppFn.isConstOf ``Or.inr) &&
             pLeaf.getAppArgs.size == 3 then
            let branchSpec := if pLeaf.getAppFn.isConstOf ``Or.inl then sc.getAppArgs[0]! else sc.getAppArgs[1]!
            subConjIgnoresVal sc pLeaf ||
            hasSuperfluousValidatorPremiseAux env validatorConsts outerLctx curLctx outerValPremFvs innerPropFvs fuel branchSpec pLeaf.getAppArgs[2]!
          else
            subConjIgnoresVal sc pLeaf || checkStuckDecomp sc pLeaf
        else
          subConjIgnoresVal sc pLeaf

private def hasSuperfluousValidatorPremiseInProof (env : Environment)
    (validatorConsts : Std.HashSet Name) (lctx : LocalContext)
    (outerValPremFvs : List FVarId) (fuel : Nat) (specE prfRaw : Lean.Expr) : Bool :=
  hasSuperfluousValidatorPremiseAux env validatorConsts lctx lctx outerValPremFvs [] fuel specE prfRaw

private def exprHasDescriptionsInAnyPremise (env : Environment)
    (allDescConsts : Std.HashSet Name) (lctx : LocalContext) : Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .forallE nm dom body bi =>
      let isPropDom := match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
        | .ok (.sort .zero) => true
        | _ => false
      let hitHere := isPropDom &&
        dom.getUsedConstants.any (fun u =>
          allDescConsts.contains u || (`BabelJs.Descriptions).isPrefixOf (unwrapPrivateInLibrary `BabelJs 8 u))
      if hitHere then true
      else
        let fv : FVarId := { name := Name.mkNum `_dprem fuel }
        let lctx' := lctx.mkLocalDecl fv nm dom bi
        exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel dom ||
        exprHasDescriptionsInAnyPremise env allDescConsts lctx' fuel (body.instantiate1 (mkFVar fv))
    | .app f a =>
      exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel f ||
      exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel a
    | .lam nm d b bi =>
      let fv : FVarId := { name := Name.mkNum `_dlam fuel }
      let lctx' := lctx.mkLocalDecl fv nm d bi
      exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel d ||
      exprHasDescriptionsInAnyPremise env allDescConsts lctx' fuel (b.instantiate1 (mkFVar fv))
    | .letE nm t v b _ =>
      let fv : FVarId := { name := Name.mkNum `_dlet fuel }
      let lctx' := lctx.mkLocalDecl fv nm t .default
      exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel t ||
      exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel v ||
      exprHasDescriptionsInAnyPremise env allDescConsts lctx' fuel (b.instantiate1 (mkFVar fv))
    | .proj _ _ s => exprHasDescriptionsInAnyPremise env allDescConsts lctx fuel s
    | _ => false

private def hasCurriedNonMemImpInConcl (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .letE nm ty val body _ =>
      hasCurriedNonMemImpInConcl env lctx fuel ty ||
      hasCurriedNonMemImpInConcl env lctx fuel val ||
      (let fv : FVarId := { name := Name.mkNum `_m5_let fuel }
       let lctx' := lctx.mkLocalDecl fv nm ty .default
       hasCurriedNonMemImpInConcl env lctx' fuel (body.instantiate1 (mkFVar fv)))
    | .forallE nm dom body bi =>
      let domC := dom.consumeMData
      let bodyC := body.consumeMData
      let isPropDom := match Kernel.check env lctx domC >>= Kernel.whnf env lctx with
        | .ok (.sort .zero) => true
        | _ => false
      if isPropDom then
        if body.hasLooseBVar 0 then true
        else
          let isNeg := bodyC == mkConst ``False
          let dArgs := domC.getAppArgs
          let isMem :=
            (domC.getAppFn.isConstOf ``Membership.mem && dArgs.size == 5 && dArgs[4]!.consumeMData.isFVar) ||
            (domC.getAppFn.isConstOf ``List.Mem && dArgs.size == 3 && dArgs[1]!.consumeMData.isFVar)
          if isNeg then hasCurriedNonMemImpInConcl env lctx fuel domC
          else if !isMem then true
          else
            hasCurriedNonMemImpInConcl env lctx fuel domC ||
            hasCurriedNonMemImpInConcl env lctx fuel (body.lowerLooseBVars 1 1)
      else
        let fv : FVarId := { name := Name.mkNum `_m5_concl fuel }
        let lctx' := lctx.mkLocalDecl fv nm dom bi
        hasCurriedNonMemImpInConcl env lctx fuel domC ||
        hasCurriedNonMemImpInConcl env lctx' fuel (body.instantiate1 (mkFVar fv))
    | .lam nm dom body bi =>
      let fv : FVarId := { name := Name.mkNum `_m5_lam fuel }
      let lctx' := lctx.mkLocalDecl fv nm dom bi
      hasCurriedNonMemImpInConcl env lctx fuel dom ||
      hasCurriedNonMemImpInConcl env lctx' fuel (body.instantiate1 (mkFVar fv))
    | .app .. =>
      hasCurriedNonMemImpInConcl env lctx fuel e.getAppFn ||
      e.getAppArgs.any (hasCurriedNonMemImpInConcl env lctx fuel)
    | .proj _ _ s =>
      hasCurriedNonMemImpInConcl env lctx fuel s
    | _ => false

private def extractM5ImplicationClauses (env : Environment) (lctx : LocalContext) :
    Nat → Lean.Expr → List Lean.Expr
  | 0, e => [e.consumeMData]
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .letE _ _ val body _ =>
      extractM5ImplicationClauses env lctx fuel (body.instantiate1 val)
    | .forallE nm dom body bi =>
      let isPropImp :=
        !body.hasLooseBVar 0 &&
        (match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
         | .ok (.sort .zero) => true
         | _ => false)
      if !isPropImp then
        let fv : FVarId := { name := Name.mkNum `_m5_dist fuel }
        let lctx' := lctx.mkLocalDecl fv nm dom bi
        let sub := extractM5ImplicationClauses env lctx' fuel (body.instantiate1 (mkFVar fv))
        sub.map fun cl => mkForall nm bi dom (cl.abstract #[mkFVar fv])
      else
        [e]
    | _ =>
      if e.getAppFn.isConstOf ``And && e.getAppArgs.size == 2 then
        extractM5ImplicationClauses env lctx fuel e.getAppArgs[0]! ++
        extractM5ImplicationClauses env lctx fuel e.getAppArgs[1]!
      else
        [e]

private def mkRightAssocAnd : List Lean.Expr → Lean.Expr
  | [] => mkConst ``True
  | [h] => h
  | h :: hs => mkApp2 (mkConst ``And) h (mkRightAssocAnd hs)

private def peelSpecBindersAndPremises (env : Environment) (e : Lean.Expr) :
    List (FVarId × Name × Lean.Expr × BinderInfo × Level) × List Lean.Expr × Lean.Expr := Id.run do
  let mut lctx : LocalContext := {}
  let mut cur := e
  let mut binders : List (FVarId × Name × Lean.Expr × BinderInfo × Level) := []
  let mut prems : List Lean.Expr := []
  let mut fuel := 128
  while fuel > 0 do
    fuel := fuel - 1
    match cur.consumeMData with
    | .letE _ _ val body _ =>
      cur := body.instantiate1 val
    | .forallE nm dom body bi =>
      match Kernel.check env lctx dom >>= Kernel.whnf env lctx with
      | .ok (.sort u) =>
        if u == .zero && !body.hasLooseBVar 0 then
          prems := prems ++ flattenAndHyps 16 dom
          cur := body.lowerLooseBVars 1 1
        else if u != .zero then
          let fv : FVarId := { name := Name.mkNum `_q5_obj binders.length }
          lctx := lctx.mkLocalDecl fv nm dom bi
          binders := binders ++ [(fv, nm, dom, bi, u)]
          cur := body.instantiate1 (mkFVar fv)
        else
          fuel := 0
      | _ => fuel := 0
    | _ => fuel := 0
  return (binders, prems, cur)

private def wrapExistsBinders
    (binders : List (FVarId × Name × Lean.Expr × BinderInfo × Level))
    (body : Lean.Expr) : Lean.Expr :=
  binders.foldr
    (fun (fv, nm, dom, bi, u) acc =>
      let lamBody := acc.abstract #[mkFVar fv]
      mkApp2 (mkConst ``Exists [u]) dom (mkLambda nm bi dom lamBody))
    body

private def auditSemanticKernelNonVacuity (env : Environment)
    (validatorConsts coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (objPairs : List (FVarId × FVarId)) (fuel : Nat) (e : Lean.Expr) : Bool :=
  auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false false lctx objPairs [] fuel e

def checkProved (library : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let header := env.header
  let here ← getMainModule
  let root := here.components.foldl (fun (p : System.FilePath) _ => p.parent.getD p) (← getFileName)
  let folder := root / library.toString

  -- 1. Walk `BabelJs/` on disk and reject any unimported `.lean` file
  for file in ← folder.walkDir do
    if file.extension == some "lean" then
      let below := (file.withExtension "").components.drop folder.components.length
      let name := below.foldl Name.mkStr library
      unless name == here || header.moduleNames.contains name do
        throwError "{name} is not imported"

  -- 2. Gate M1*: Strict module allowlist + Sysroot `.olean` provenance + Zero-`Validator`-TCB Transitive Import DAG
  let sysLibDir ← Lean.getLibDir (← Lean.findSysroot)
  let sysRootCanon ← IO.FS.realPath sysLibDir
  let allMods := header.moduleNames.zip header.moduleData
  let mut modDirectImports : Std.HashMap Name (Array Name) := {}
  for (mname, mdata) in allMods do
    let topRoot := mname.components.headD Name.anonymous
    unless [`Init, `Std, `Lean, library].contains topRoot do
      throwError "Unauthorized external/root module imported into TCB: {mname}"
    if topRoot != library then
      let oleanPath ← Lean.findOLean mname
      let oleanReal ← IO.FS.realPath oleanPath
      let sysComps := sysRootCanon.components
      let oleanComps := oleanReal.components
      unless oleanComps.length > sysComps.length && oleanComps.take sysComps.length == sysComps do
        throwError "Shadowed non-sysroot `.olean` rejected for {mname}: {oleanReal} outside {sysRootCanon}"
    modDirectImports := modDirectImports.insert mname (mdata.imports.map (·.module))

  let allTransImports (startMod : Name) : List Name := Id.run do
    let mut work : List Name := (modDirectImports[startMod]?.getD #[]).toList
    let mut vis : Std.HashSet Name := {}
    let mut out : List Name := []
    let mut fuel := 20000
    while !work.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | m :: rest =>
        work := rest
        if vis.contains m then continue
        vis := vis.insert m
        out := m :: out
        for sub in modDirectImports[m]?.getD #[] do
          if !vis.contains sub then work := sub :: work
    return out

  let babelTransImports (startMod : Name) : List Name :=
    (allTransImports startMod).filter (library.isPrefixOf ·)

  let modModel := Name.mkStr library "Model"
  let modDesc := Name.mkStr library "Descriptions"
  let modVal := Name.mkStr library "Validator"
  let modThms := Name.mkStr library "Theorems"
  let modConv := Name.mkStr library "Converse"
  let modSound := Name.mkStr (Name.mkStr library "Proofs") "Soundness"
  let modConvPrf := Name.mkStr (Name.mkStr library "Proofs") "ConverseProofs"
  let specAllowlist : List (Name × List Name) := [
    (modModel, []),
    (modDesc, [modModel]),
    (modVal, [modModel]),
    (modThms, [modModel, modDesc, modVal]),
    (modConv, [modModel, modDesc, modVal, modThms])
  ]
  for (smod, allowedDeps) in specAllowlist do
    for dep in babelTransImports smod do
      unless allowedDeps.contains dep do
        throwError "Transitive import DAG violation: {smod} transitively depends on {dep}"

  -- Core modules (`Model`, `Descriptions`, `Validator`, `Theorems`, `Converse`, `Soundness`, `ConverseProofs`)
  -- must be strictly `Init`-only (zero `Lean.*` or `Std.*` metaprogramming/tactic library imports!).
  for cmod in [modModel, modDesc, modVal, modThms, modConv, modSound, modConvPrf] do
    for dep in allTransImports cmod do
      let topRoot := dep.components.headD Name.anonymous
      unless topRoot == `Init || library.isPrefixOf dep do
        throwError "Core module {cmod} transitively imports non-Init module {dep}"

  let mut validatorConsts : Std.HashSet Name := {}
  let mut modelConsts : Std.HashSet Name := {}
  let mut descriptionsConsts : Std.HashSet Name := {}
  let mut allDescriptionsModConsts : Std.HashSet Name := {}
  for (mname, mdata) in allMods do
    if mname == modVal then
      for cn in mdata.constNames do
        if isCoreCouplingConst env cn then
          validatorConsts := validatorConsts.insert cn
    else if mname == modModel then
      for cn in mdata.constNames do
        if isCoreCouplingConst env cn then
          modelConsts := modelConsts.insert cn
    else if mname == modDesc then
      for cn in mdata.constNames do
        allDescriptionsModConsts := allDescriptionsModConsts.insert cn
        if isCoreCouplingConst env cn then
          descriptionsConsts := descriptionsConsts.insert cn

  -- 3. Gate M2: Module-keyed code-replacement & constant safety audit
  let modules := allMods.filter (library.isPrefixOf ·.1)
  let mut allCleanDefNames : Std.HashSet Name := {}
  for (_, md0) in modules do
    for cn0 in md0.constNames do
      if let some (.defnInfo _) := env.find? cn0 then
        let u0 := unwrapPrivateInLibrary library 8 cn0.eraseMacroScopes
        allCleanDefNames := allCleanDefNames.insert u0
  let mut kernelConsts : Array (Name × ConstantInfo) := #[]
  for (mname, d) in modules do
    for (ext, entries) in d.entries do
      let replaces := [``Compiler.implementedByAttr, ``externAttr, ``exportAttr,
                       ``regularInitAttr, ``builtinInitAttr, ``Compiler.CSimp.ext]
      if replaces.contains ext && !entries.isEmpty then
        throwError "{mname} replaces compiled code via {ext}"
    let modConstSet : Std.HashSet Name := Std.HashSet.ofArray d.constNames
    for cname in d.constNames do
      let userNm := unwrapPrivateInLibrary library 8 cname
      let verifiedAtSpec := isVerifiedAtSpecialization env modConstSet cname
      let hasSrcRange := (← findDeclarationRanges? cname).isSome
      unless library.isPrefixOf userNm || (verifiedAtSpec && !hasSrcRange) do
        throwError "Namespace escape in {mname}: constant {cname} lacks `{library}` prefix"
      let some ci := env.find? cname
        | throwError "{mname}: missing constant {cname} in kernel environment"
      let cleanUnwrapped := unwrapPrivateInLibrary library 8 cname.eraseMacroScopes
      let isCStage := cname.toString.endsWith "._cstage1" || cname.toString.endsWith "._cstage2"
      let cstageStem : Option Name :=
        match cname with
        | .str p "_cstage1" => some p
        | .str p "_cstage2" => some p
        | _ => none
      let stemInMod := match cstageStem with
        | some st =>
          modConstSet.contains st ||
          (match st with
           | .str p sub => (sub.startsWith "_closed_" || sub.startsWith "_lambda_" || sub == "_rarg") && modConstSet.contains p
           | _ => false)
        | none => false
      let autoEqParent? : Option Name :=
        match cleanUnwrapped with
        | .str p lastS =>
          if isAutoEqLemmaSuffix lastS then
            let rec stripAux : Nat → Name → Name
              | 0, n => n
              | k + 1, .str q s =>
                if isAutoEqLemmaSuffix s || s.startsWith "match_" || s.startsWith "_closed_" then
                  stripAux k q
                else .str q s
              | _, other => other
            some (stripAux 8 p)
          else none
        | _ => none
      let isAutoLazyAux : Bool :=
        !hasSrcRange &&
        (((ci.isTheorem || cleanUnwrapped.toString.endsWith ".splitter") &&
          (match autoEqParent? with
           | some p => allCleanDefNames.contains p
           | none => false)) ||
         (isCStage && stemInMod)) &&
        !(modThms.isPrefixOf cleanUnwrapped || modConv.isPrefixOf cleanUnwrapped)
      if library.isPrefixOf userNm && !(verifiedAtSpec && !hasSrcRange) && !isAutoLazyAux then
        let modProofRoot := Name.mkStr library "Proofs"
        if mname == modDesc && !(modDesc.isPrefixOf userNm) then
          throwError "Module-namespace mismatch in {mname}: {cname} must reside in `{modDesc}`"
        if mname != modDesc && modDesc.isPrefixOf userNm then
          throwError "Cross-module namespace hijack in {mname}: {cname} encroaches on `{modDesc}`"
        if mname == modThms && !(modThms.isPrefixOf userNm) then
          throwError "Module-namespace mismatch in {mname}: {cname} must reside in `{modThms}`"
        if mname != modThms && modThms.isPrefixOf userNm then
          throwError "Cross-module namespace hijack in {mname}: {cname} encroaches on `{modThms}`"
        if mname == modConv && !(modConv.isPrefixOf userNm) then
          throwError "Module-namespace mismatch in {mname}: {cname} must reside in `{modConv}`"
        if mname != modConv && modConv.isPrefixOf userNm then
          throwError "Cross-module namespace hijack in {mname}: {cname} encroaches on `{modConv}`"
        if modProofRoot.isPrefixOf mname && !(modProofRoot.isPrefixOf userNm) then
          throwError "Module-namespace mismatch in {mname}: {cname} must reside in `{modProofRoot}`"
        if !(modProofRoot.isPrefixOf mname) && modProofRoot.isPrefixOf userNm then
          throwError "Cross-module namespace hijack in {mname}: {cname} encroaches on `{modProofRoot}`"
        if hasSrcRange &&
           (cname.components.any fun cp =>
             match cp with
             | .str .anonymous s =>
               s == "_at" || s == "_cstage1" || s == "_cstage2" || s.startsWith "_closed_" || s.startsWith "match_"
             | _ => false) then
          throwError "User-declared constant {cname} in {mname} spoofs reserved compiler-auxiliary name"
      if isCStage then
        if ci.getUsedConstantsAsSet.contains `_obj || (stemInMod && !(← findDeclarationRanges? cname).isSome) then
          continue
      if ci.isUnsafe || ci.isPartial then
        let mut okCompilerGen := false
        if let some baseFn := Compiler.isUnsafeRecName? cname then
          if modConstSet.contains baseFn then
            if let some (.defnInfo bdv) := env.find? baseFn then
              if bdv.safety == .safe then
                okCompilerGen := true
        if !okCompilerGen && verifiedAtSpec && !(← findDeclarationRanges? cname).isSome then
          okCompilerGen := true
        unless okCompilerGen do
          throwError "{mname}: constant {cname} uses `unsafe` or `partial`"
      else if !(verifiedAtSpec && !(← findDeclarationRanges? cname).isSome) then
        kernelConsts := kernelConsts.push (mname, ci)
    for c in d.constants do
      unless modConstSet.contains c.name || d.extraConstNames.contains c.name do
        throwError "{mname}: unaccounted constant {c.name}"

  let allowedSelfHelpers : List Name := [
    `checkProved, `pinnedTheoremPairs, `pinnedImplicationQ2Q3, `pinnedPremiseNecessityQ1,
    `hasCurriedNonMemImpInConcl, `extractM5ImplicationClauses, `mkRightAssocAnd, `peelSpecBindersAndPremises, `wrapExistsBinders,
    `stripUnusedLambdas, `unfoldTopBabelTheorem, `deepReduceProofForPremiseCheck, `hasPremiseFreeSubproofOfType, `exprHasDescriptionsInAnyPremise, `isAutoEqLemmaSuffix,
    `unwrapPrivateInLibrary, `isCompilerAuxConstName, `isCoreCouplingConst,
    `stripTrailingCStageOrClosed, `rebuildName, `isVerifiedAtSpecialization, `returnsPropSort,
    `isPropValuedExpr, `extractNatGroundLit?, `extractIntGroundLit?, `extractUIntGroundLit?, `areDistinctGroundCtorTerms, `flattenAndHyps,
    `flattenOrDisjuncts, `mergeEqPairIntoClasses, `inSameEqClass, `extractBoolNotArg?,
    `collectShallowApps, `peelSameCtors, `stripIdentityWrappers, `isProperSuccChainOf,
    `decomposeBoolPremiseAtoms, `hypsHaveContradictionAux,
    `hypsHaveContradiction, `mkAndConjList, `negateDisjunctHypsAux, `negateDisjunctHyps,
    `hasAnyDeadBinderOrBetaRedex, `normSpecExpr,
    `hasDeadLetOrUnusedObjBinder, `isOrderTautology, `isForbiddenRecOrMatchHead,
    `hasTautologyOrVacuousDom, `defIgnoreFVar, `findValidatorCallSubexpr?, `replaceExactSubexpr,
    `collectMaximalCoreCalls, `collectDomainSites, `peelCtorFieldTypes, `extractKernelListElems, `synthGroundProbes, `groundProbesForType,
    `evalKernelListMem, `areKernelDistinctCtorTerms, `evalKernelListNotMem, `whnfEqSides, `isLeafDefTrivialAux, `isLeafDefTrivial, `isKernelDefinitelyFalse,
    `cartesianProbeAssignments, `applyProbeAssignment, `collectAtomicBoolSubexprs, `collectBoolAtomClasses, `applyBoolClassAssignment, `collectRawBoolAtoms,
    `collectBoolAtomsForTruthTable, `cartesianBoolClassAssignments, `arePremisesUnsatOnBoolTruthTable, `premWitnessPool,
    `hasKernelGroundPremiseWitness, `collectWitnessCandsOfType,
    `collectClosedCoreLambdas, `peelAllNestedLambdas, `isLeafAbsorbedByProbes,
    `isBareObjFVarOrProj, `peelSameCtorsWhnf, `isSemanticIdentityOfObjFVar,
    `hasPinnedObjFVarPremise, `isKernelStructProjFn, `isPurePremiseArg, `isBareProjChain, `isAllowedMemRhs, `isAllowedMemElem, `isDisallowedPremiseAtom, `mentionsSampleFixtureConst,
    `isBinderLivePostPremise, `peelNestedExistsBody, `countPiBinders, `hasUnderAppliedGateInExpr, `transitivelyMentionsConst, `isDerivedOrPrivateBabelConst, `evalEngineFamily?, `isValidCanonicalEvalCall?, `classifyUnivEvalEqLeaf?, `hasInvalidUnivEvalLeaf, `collectNormSpecAtomicLeaves, `exprHasStructProj, `exprHasNatOrUIntLit, `exprHasIntLit, `peelLeadingExistsBinders, `peelLeadingForallBinders, `buildTypeMatchedBijections, `substFVarMapping, `atomicConjAlphaSim, `areQuantifiedClausesAlphaPermuted, `isDefEqOrSymmEqConj, `hasDuplicateConjInList, `eraseBVarIdx, `leafModuloSymmAndBVar, `areSpecsPermutedClones, `canonSpecSExpr, `fnv1a64Bytes, `fnv1a64SpecDigest, `isPinnedCoreDigestConst, `computeCoreConstsAggregateDigest, `expectedCoreConstsDigest, `expectedRawSpecDigest?, `expectedCanonSpecDigest?, `violatesPinnedSemanticCoverage, `hasPartialExecOutcomeProj, `isSameHeadCongrEcho, `hasDisallowedLambdaInLeaf, `hasForbiddenConstUnderGatePrem, `peelConverseProjWithKind, `replaceTermDefEq, `reduceOptionIota, `substEqPremisesAndReduce,
    `auditSemanticKernelNonVacuityAux, `auditSemanticKernelNonVacuity,
    `getMinorPremiseArity, `applyMinorFieldFVars, `isDataOnlyBabelConst, `hasNoConfusionContinuation, `peelLinearProjChain, `headStepNonDataConst, `stepNonDataLoop, `isSpecDefReflOrTrueInLctx, `isPosNatBoundExpr, `isKnownInhabitedDataDom, `openDecompMinorFields, `isCleanGoalProofInOuter, `extractStuckRecLeaves, `synthSmallInhabitants, `synthCleanPropInOuter, `stepBetaZetaProjLoop, `taintedNodesAtMost, `scrubPremFreeExpr, `scrubCleanDefEqInOuter?, `isDecompIntroHead, `extractStuckDecompLeaves, `existsHasInnerAnd, `ignoredConjunctPaths, `hasSuperfluousValidatorPremiseAux, `hasSuperfluousValidatorPremiseInProof
  ]
  for (nm2, ci2) in env.constants.map₂ do
    let u2 := unwrapPrivateInLibrary library 8 nm2
    unless allowedSelfHelpers.any u2.components.contains do
      throwError "Unexpected declaration {nm2} inside Proved.lean"
    let isCheckProvedSpec :=
      !(← findDeclarationRanges? nm2).isSome &&
      (nm2.toString.splitOn "._at.").length > 1 &&
      (nm2.toString.splitOn "._spec_").length > 1
    if (ci2 matches .axiomInfo _ || ci2 matches .opaqueInfo _) && !isCheckProvedSpec then
      throwError "Forbidden axiom/opaque {nm2} inside Proved.lean"

  -- 4. Gates M3 & M4: Closed-`Prop`, Deep Beta/Zeta/Proj/Delta Non-Tautology, Pairwise Spec Distinctness,
  --    Post-Normalization Dual `Validator`+`Model` Ref, & Constructive Axioms
  let pinnedSpecSet : Std.HashSet Name := Std.HashSet.ofArray (pinnedTheoremPairs.map Prod.fst)
  let mut normalizedSpecs : Array (Name × Lean.Expr) := #[]
  for (mname, c) in kernelConsts do
    if c matches .axiomInfo _ then
      throwError "{mname}: {c.name} introduces a custom `axiom`"
    if c matches .opaqueInfo _ then
      throwError "{mname}: {c.name} introduces an `opaque` constant"
    let modIsProof := (Name.mkStr library "Proofs").isPrefixOf mname
    if !modIsProof then
      if let .inductInfo iv := c then
        if returnsPropSort 16 iv.type then
          throwError "{mname}: custom `Prop` inductive/structure forbidden in BabelJs spec/model/validator: {c.name}"
        if iv.numParams == 0 && iv.numIndices == 0 && iv.levelParams.isEmpty then
          let tyE := mkConst c.name
          let ps := groundProbesForType env tyE
          let wellTyped := ps.filter fun p =>
            match Kernel.check env {} p with
            | .ok pty => (match Kernel.isDefEq env {} pty tyE with | .ok true => true | _ => false)
            | .error _ => false
          if wellTyped.length < 2 then
            throwError "{mname}: insufficient well-typed ground probes ({wellTyped.length} < 2) for {c.name}"
          if (match Kernel.isDefEq env {} wellTyped[0]! wellTyped[1]! with | .ok true => true | _ => false) then
            throwError "{mname}: duplicate/non-distinct ground probes for {c.name}"
      if let .ctorInfo cv := c then
        if returnsPropSort 16 cv.type then
          throwError "{mname}: custom `Prop` constructor forbidden in BabelJs spec/model/validator: {c.name}"

    -- Forbid trivial `True`/`False` `Prop` helper definitions inside `BabelJs.Model` / `BabelJs.Descriptions` / `BabelJs.Validator`!
    if (mname == modModel || mname == modDesc || mname == modVal) && !isCompilerAuxConstName env c.name then
      if let .defnInfo mdv := c then
        if returnsPropSort 16 mdv.type then
          let normH := normSpecExpr env 64 mdv.value
          if normH == mkConst ``True || normH == mkConst ``False then
            throwError "{mname}: trivial True/False Prop helper forbidden: {c.name}"

    let inSpecMod := mname == modThms || mname == modConv
    if inSpecMod && !isCompilerAuxConstName env c.name then
      let userSpecNm := unwrapPrivateInLibrary library 8 c.name
      unless userSpecNm.getPrefix == modThms || userSpecNm.getPrefix == modConv do
        throwError "Nested sub-namespace forbidden inside specification module {mname}: {c.name}"
      if c.isTheorem then
        throwError "Proof theorem {c.name} declared inside specification module {mname}"
      let .defnInfo dv := c
        | throwError "Non-definition {c.name} declared inside specification module {mname}"
      unless pinnedSpecSet.contains c.name do
        throwError "Unpinned specification Prop {c.name} in {mname}"
      let (isPropBody, isClosed) ← Elab.Command.liftTermElabM do
        Meta.withTransparency .all do
          Meta.forallTelescopeReducing c.type fun xs body => do
            let bw ← Meta.whnf body
            return (bw.isProp, xs.isEmpty)
      unless isPropBody && isClosed do
        throwError "Specification declaration {c.name} in {mname} must be a closed `Prop`"
      if hasAnyDeadBinderOrBetaRedex 64 dv.value then
        throwError "Dead `let`/`.lam` binder, head-beta redex, or inline typeclass dictionary forbidden in {c.name}"
      let normVal := normSpecExpr env 64 dv.value
      let actualRaw := fnv1a64SpecDigest dv.value
      let actualCanon := fnv1a64SpecDigest normVal
      if (match expectedRawSpecDigest? c.name with | some exp => actualRaw != exp | none => true) then
        throwError "Raw specification AST digest mismatch in {c.name}: got {actualRaw}"
      if (match expectedCanonSpecDigest? c.name with | some exp => actualCanon != exp | none => true) then
        throwError "Canonical specification AST digest mismatch in {c.name}: got {actualCanon}"
      if hasDeadLetOrUnusedObjBinder env false 64 normVal then
        throwError "Unused object `∀` binder or constant-conclusion `∀` forbidden in {c.name}"
      if hasTautologyOrVacuousDom env [] 64 normVal then
        throwError "Tautological or contradictory-premise specification Prop forbidden: {c.name}"
      let allCoreConsts := descriptionsConsts.fold (fun s d => s.insert d)
        (modelConsts.fold (fun s m => s.insert m) validatorConsts)
      if violatesPinnedSemanticCoverage c.name normVal then
        throwError "Pinned semantic coverage contract violated in {c.name}"
      if auditSemanticKernelNonVacuity env validatorConsts allCoreConsts {} [] 64 normVal then
        throwError "Kernel definitional/probe tautology (`rfl`/`True`/absorbed) or definitionally ignored binder forbidden: {c.name}"
      let used := normVal.getUsedConstants
      unless used.any validatorConsts.contains do
        throwError "Specification Prop {c.name} does not reference any core validator definition in {modVal}"
      unless used.any modelConsts.contains do
        throwError "Specification Prop {c.name} does not reference any core model definition in {modModel}"
      for conj in flattenAndHyps 32 normVal do
        let cUsed := conj.getUsedConstants
        unless cUsed.any (fun u => validatorConsts.contains u || modelConsts.contains u) do
          throwError "Top-level conjunct in {c.name} lacks any core BabelJs.Validator/Model symbol"
      for (prevNm, prevNorm) in normalizedSpecs do
        if areSpecsPermutedClones prevNorm normVal then
          throwError "Duplicate/cloned specification Prop forbidden: {c.name} is alpha/permutation-equivalent to {prevNm}"
      normalizedSpecs := normalizedSpecs.push (c.name, normVal)

    -- Strict constructive kernel axiom gate: ONLY `propext` and `Quot.sound` (even `Classical.choice` refused!)
    for a in ← collectAxioms c.name do
      unless [``propext, ``Quot.sound].contains a do
        throwError "{c.name} depends on disallowed axiom {a}"

  let coreItems := kernelConsts.map fun (_, c) => (c.name, c)
  let actualCoreDigest := computeCoreConstsAggregateDigest coreItems
  if actualCoreDigest != expectedCoreConstsDigest then
    throwError "Pinned Model+Validator core AST digest mismatch in {library}: got {actualCoreDigest}, expected {expectedCoreConstsDigest}"

  for (specNm, thmNm) in pinnedTheoremPairs do
    let some (_, normSpec) := normalizedSpecs.find? (·.1 == specNm)
      | throwError "Pinned specification {specNm} missing from Theorems/Converse"
    let some (_, thmCi) := kernelConsts.find? fun (_, p) =>
        p.name == thmNm && p.isTheorem && p.type == mkConst specNm && !isPrivateName p.name
      | throwError "Pinned proof theorem {thmNm} missing or does not prove {specNm}"
    if let some prfVal := thmCi.value? then
      if hasSuperfluousValidatorPremiseInProof env validatorConsts {} [] 64 normSpec prfVal then
        throwError "Superfluous validator premise in proof theorem {thmNm} for {specNm}"

  -- 5. Gate M5*: Recursive `Descriptions`-in-Premise Ban + Top-Level `And`-Decomposed Kernel `Q1_i` + `Q2` + `Q3` Audit
  let isKernelClosedProp (x : Lean.Expr) : Bool :=
    match Kernel.check env {} x >>= Kernel.whnf env {} with
    | .ok (.sort .zero) => true
    | _ => false
  let isKernelClosedDefEq (x y : Lean.Expr) : Bool :=
    match Kernel.isDefEq env {} x y with
    | .ok true => true
    | _ => false
  let modProofRoot := Name.mkStr library "Proofs"
  let mut activeImplicationClauses : List (Name × Nat) := []
  let mut activeMultiPremClauses : List (Name × Nat) := []
  for (specNm, normSpec) in normalizedSpecs do
    if exprHasDescriptionsInAnyPremise env allDescriptionsModConsts {} 64 normSpec then
      throwError "Specification {specNm} uses `Descriptions` constant inside a premise (premises must gate via `Validator`!)"
    let topClauses := extractM5ImplicationClauses env {} 32 normSpec
    for cIdx in List.range topClauses.length do
      let clause := topClauses[cIdx]!
      let (objBinders, prems, concl) := peelSpecBindersAndPremises env clause
      for pr in prems do
        if pr.getUsedConstants.any allDescriptionsModConsts.contains then
          throwError "Specification {specNm} clause {cIdx} uses `Descriptions` constant inside a premise"
      if modThms.isPrefixOf specNm && !objBinders.isEmpty then
        let objLctx := objBinders.foldl (fun lc (fv, nm, dom, bi, _) => lc.mkLocalDecl fv nm dom bi) ({} : LocalContext)
        if hasCurriedNonMemImpInConcl env objLctx 64 concl then
          throwError "Gate M5*: curried non-Membership implication inside conclusion of {specNm} (clause {cIdx}) is forbidden"
      if modThms.isPrefixOf specNm && !objBinders.isEmpty && !prems.isEmpty then
        activeImplicationClauses := activeImplicationClauses ++ [(specNm, cIdx)]
        let some (_, _, q2Nm, q3Nm) := pinnedImplicationQ2Q3.find? (fun (s, ci, _, _) => s == specNm && ci == cIdx)
          | throwError "Gate M5*: universal implication {specNm} (clause {cIdx}) missing Q2/Q3 witnesses in pinnedImplicationQ2Q3"
        let expQ2 := wrapExistsBinders objBinders (mkRightAssocAnd prems)
        let expQ3 := wrapExistsBinders objBinders (mkApp (mkConst ``Not) concl)
        unless isKernelClosedProp expQ2 do
          throwError "Gate M5*: synthesized Q2 for {specNm} (clause {cIdx}) failed kernel Prop check"
        unless isKernelClosedProp expQ3 do
          throwError "Gate M5*: synthesized Q3 for {specNm} (clause {cIdx}) failed kernel Prop check"
        let some (_, q2Ci) := kernelConsts.find? fun (_, p) =>
            p.name == q2Nm && p.isTheorem && !isPrivateName p.name && modProofRoot.isPrefixOf p.name
          | throwError "Gate M5*: Q2 theorem {q2Nm} missing or not a public `{modProofRoot}` `.thmInfo`"
        unless isKernelClosedDefEq q2Ci.type expQ2 do
          throwError "Gate M5*: Q2 theorem {q2Nm} type does not match synthesized ∃ xs, H for {specNm} (clause {cIdx})"
        let some (_, q3Ci) := kernelConsts.find? fun (_, p) =>
            p.name == q3Nm && p.isTheorem && !isPrivateName p.name && modProofRoot.isPrefixOf p.name
          | throwError "Gate M5*: Q3 theorem {q3Nm} missing or not a public `{modProofRoot}` `.thmInfo`"
        unless isKernelClosedDefEq q3Ci.type expQ3 do
          throwError "Gate M5*: Q3 theorem {q3Nm} type does not match synthesized ∃ xs, ¬ C for {specNm} (clause {cIdx})"
        if prems.length >= 2 then
          activeMultiPremClauses := activeMultiPremClauses ++ [(specNm, cIdx)]
          let some (_, _, q1Arr) := pinnedPremiseNecessityQ1.find? (fun (s, ci, _) => s == specNm && ci == cIdx)
            | throwError "Gate M5*: multi-premise {specNm} (clause {cIdx}, {prems.length} premises) missing from pinnedPremiseNecessityQ1"
          unless q1Arr.size == prems.length do
            throwError "Gate M5*: {specNm} (clause {cIdx}) has {prems.length} premises, got {q1Arr.size} Q1 witnesses"
          for dropIdx in List.range prems.length do
            let q1Nm := q1Arr[dropIdx]!
            let keptPrems := (List.range prems.length).filterMap fun j =>
              if j == dropIdx then none else some prems[j]!
            let expQ1 := wrapExistsBinders objBinders
              (mkRightAssocAnd (keptPrems ++ [mkApp (mkConst ``Not) concl]))
            unless isKernelClosedProp expQ1 do
              throwError "Gate M5*: synthesized Q1_{dropIdx} for {specNm} (clause {cIdx}) failed kernel Prop check"
            let some (_, q1Ci) := kernelConsts.find? fun (_, p) =>
                p.name == q1Nm && p.isTheorem && !isPrivateName p.name && modProofRoot.isPrefixOf p.name
              | throwError "Gate M5*: Q1_{dropIdx} theorem {q1Nm} missing or not a public `{modProofRoot}` `.thmInfo`"
            unless isKernelClosedDefEq q1Ci.type expQ1 do
              throwError "Gate M5*: Q1_{dropIdx} theorem {q1Nm} type does not match synthesized necessity Prop for {specNm}"

  for (specNm, cIdx, _, _) in pinnedImplicationQ2Q3 do
    unless activeImplicationClauses.contains (specNm, cIdx) do
      throwError "Gate M5*: stale entry ({specNm}, {cIdx}) in pinnedImplicationQ2Q3"
  for (specNm, cIdx, _) in pinnedPremiseNecessityQ1 do
    unless activeMultiPremClauses.contains (specNm, cIdx) do
      throwError "Gate M5*: stale entry ({specNm}, {cIdx}) in pinnedPremiseNecessityQ1"

  if normalizedSpecs.size != pinnedTheoremPairs.size then
    throwError "Expected {pinnedTheoremPairs.size} proved specification statements, found {normalizedSpecs.size}"

run_cmd checkProved `BabelJs

end BabelJs
