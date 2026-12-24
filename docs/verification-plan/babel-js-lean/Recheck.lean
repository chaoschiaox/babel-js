/-
  Recheck.lean — Standalone `trustLevel = 0` Kernel Replay & 64-Poison Adversarial Meta-Verifier
  (`lake exe babel-js-recheck`)

  Proves the Lean 4.16.0 formal verification itself is free of soundness holes, `sorryAx`,
  `Classical.choice`, `Lean.ofReduceBool`, `@[implemented_by]`/`@[csimp]`/`@[extern]` replacements,
  unimported `.lean` files on disk, namespace escapes, DAG violations, parameterized `True` helpers,
  dead-`let` / unused-`∀` / dummy-conjunct coupling bypasses, dependent-hypothesis drops,
  irreflexive `Ne`, conjoined `False` premises, flipped constructor clashes, `Bool` LEM `Or`s,
  unpinned specs, or uncoupled `Validator`/`Model` claims!
-/
import Lean
import Lean.Replay

open Lean

namespace BabelJsRecheck

def pinnedTheoremPairs : Array (Name × Name) := #[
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
  (`BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates, `BabelJs.Proofs.c08_converse_comment_spoof_and_cross_dyck_discriminates)
]

/-- Constructive-only kernel axiom allowlist (`Classical.choice`, `Lean.ofReduceBool`, `sorryAx` all FORBIDDEN!). -/
def allowedAxioms : List Name := [``propext, ``Quot.sound]

def rebuildName (cs : List Name) : Name :=
  cs.foldl (fun acc c =>
    match c with
    | .str .anonymous s => Name.mkStr acc s
    | .num .anonymous k => Name.mkNum acc k
    | _ => acc) Name.anonymous

def unwrapPrivateInLibrary (library : Name) : Nat → Name → Name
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

def returnsPropSort : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e.consumeMData with
    | .sort .zero => true
    | .forallE _ _ b _ => returnsPropSort fuel b
    | .letE _ _ v b _ => returnsPropSort fuel (b.instantiate1 v)
    | _ => false

def isCompilerAuxName (lookup : Name → Option ConstantInfo) (pinnedSpecs : Std.HashSet Name) (nm : Name) : Bool :=
  let userNm := unwrapPrivateInLibrary `BabelJs 8 nm
  if (`BabelJs.Theorems).isPrefixOf userNm || (`BabelJs.Converse).isPrefixOf userNm then
    let parent := userNm.getPrefix
    let notClosedProp := match lookup nm with
      | some ci => !(returnsPropSort 16 ci.type)
      | none => false
    let lastStr := userNm.getString!
    pinnedSpecs.contains parent && notClosedProp &&
    (lastStr.startsWith "match_" ||
     lastStr.startsWith "_eq_" ||
     lastStr.startsWith "_sunfold" ||
     lastStr.startsWith "_cstage")
  else
    nm.components.any fun c =>
      let cs := c.toString
      cs.startsWith "_eq_" ||
      cs.startsWith "_sunfold" ||
      cs.startsWith "_cstage" ||
      cs.startsWith "_unsafe_rec" ||
      cs.startsWith "match_" ||
      c == `brecOn || c == `below || c == `ibelow ||
      c == `noConfusion || c == `noConfusionType || c == `recOn || c == `rec || c == `casesOn

def isCoreCouplingConst (lookup : Name → Option ConstantInfo) (pinnedSpecs : Std.HashSet Name) (nm : Name) : Bool :=
  if isCompilerAuxName lookup pinnedSpecs nm || isPrivateName nm then false
  else
    let s := nm.getString!
    !(s.startsWith "inst" || s.startsWith "repr" || s.startsWith "sample" ||
      s.startsWith "decEq" || s == "sizeOf" || s.endsWith "_inj" ||
      s == "inj" || s == "injEq" || s == "ctorIdx" || s == "toCtorIdx")

def stripTrailingCStageOrClosed (xs : List Name) : List Name :=
  let isStageComp (n : Name) : Bool :=
    match n with
    | .str .anonymous s =>
      let isDigitTail (pfx : String) : Bool :=
        s.startsWith pfx && !(s.drop pfx.length).isEmpty && (s.drop pfx.length).all Char.isDigit
      s == "_cstage1" || s == "_cstage2" || isDigitTail "_closed_" || isDigitTail "_lambda_"
    | _ => false
  (xs.reverse.dropWhile isStageComp).reverse

def isVerifiedAtSpecialization (baseEnv fullEnv : Environment)
    (knownCallers : Option (Std.HashSet Name)) (cname : Name) : Bool :=
  -- Never accept any user source declaration (`declRangeExt`) as a compiler `_at._spec_` helper!
  if (Lean.declRangeExt.find? fullEnv cname).isSome then false
  else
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
          let baseOriginOk := baseEnv.contains baseFn || (`BabelJs).isPrefixOf baseFn
          let baseOk := match fullEnv.find? baseFn with
            | some bci => !bci.isUnsafe && baseOriginOk
            | none => false
          let callerOk := match knownCallers with
            | some s => s.contains callerFn
            | none => (`BabelJs).isPrefixOf callerFn
          baseOk && !callerComps.isEmpty && callerOk
    | _, _ => false

def auditModuleImportDag (modGraph : Array (Name × Array Name)) : IO Unit := do
  let mut directMap : Std.HashMap Name (Array Name) := {}
  for (mname, imps) in modGraph do
    let topRoot := mname.components.headD Name.anonymous
    unless [`Init, `Std, `Lean, `BabelJs].contains topRoot do
      throw <| IO.userError s!"Unauthorized module root in environment: {mname}"
    directMap := directMap.insert mname imps

  let babelTransDeps (startMod : Name) : List Name := Id.run do
    let mut work : List Name := (directMap[startMod]?.getD #[]).toList
    let mut vis : Std.HashSet Name := {}
    let mut out : List Name := []
    let mut fuel := 10000
    while !work.isEmpty && fuel > 0 do
      fuel := fuel - 1
      match work with
      | [] => break
      | m :: rest =>
        work := rest
        if vis.contains m then continue
        vis := vis.insert m
        if (`BabelJs).isPrefixOf m then
          out := m :: out
          for sub in directMap[m]?.getD #[] do
            if !vis.contains sub then work := sub :: work
    return out

  let specAllowlist : List (Name × List Name) := [
    (`BabelJs.Model, []),
    (`BabelJs.Validator, [`BabelJs.Model]),
    (`BabelJs.Theorems, [`BabelJs.Model, `BabelJs.Validator]),
    (`BabelJs.Converse, [`BabelJs.Model, `BabelJs.Validator, `BabelJs.Theorems])
  ]
  for (smod, allowed) in specAllowlist do
    for dep in babelTransDeps smod do
      unless allowed.contains dep do
        throw <| IO.userError s!"Transitive import DAG violation: {smod} transitively imports {dep}"

def isPropValuedExpr (lookup : Name → Option ConstantInfo) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let e' := e.consumeMData
    match e' with
    | .forallE _ _ b _ => isPropValuedExpr lookup fuel b
    | .letE _ _ v b _ => isPropValuedExpr lookup fuel (b.instantiate1 v)
    | _ =>
      match e'.getAppFn with
      | .const nm _ =>
        nm == ``Eq || nm == ``Ne || nm == ``And || nm == ``Or || nm == ``Not ||
        nm == ``Iff || nm == ``Exists || nm == ``True || nm == ``False ||
        nm == ``LT.lt || nm == ``LE.le || nm == ``GT.gt || nm == ``GE.ge ||
        nm == ``Membership.mem ||
        (match lookup nm with
         | some ci => returnsPropSort 16 ci.type
         | none => false)
      | _ => false

def extractNatGroundLit? : Nat → Expr → Option Nat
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

def extractIntGroundLit? : Nat → Expr → Option Int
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

def extractUIntGroundLit? : Nat → Expr → Option Nat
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

def areDistinctGroundCtorTerms (lookup : Name → Option ConstantInfo) : Nat → Expr → Expr → Bool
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
          match lookup c1, lookup c2 with
          | some (.ctorInfo cv1), some (.ctorInfo _) =>
            let isPropInduct := match lookup cv1.induct with
              | some (.inductInfo iv) => returnsPropSort 16 iv.type
              | _ => true
            if isPropInduct then false
            else if c1 != c2 then true
            else
              let args1 := a.getAppArgs
              let args2 := b.getAppArgs
              args1.size == args2.size &&
              (List.range args1.size).any fun idx =>
                areDistinctGroundCtorTerms lookup fuel args1[idx]! args2[idx]!
          | _, _ => false
        | _, _ => false

def flattenAndHyps : Nat → Expr → List Expr
  | 0, e => [e.consumeMData]
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
      flattenAndHyps fuel e'.getAppArgs[0]! ++ flattenAndHyps fuel e'.getAppArgs[1]!
    else [e']

def flattenOrDisjuncts : Nat → Expr → List Expr
  | 0, e => [e.consumeMData]
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e'.getAppFn.isConstOf ``Or && e'.getAppArgs.size == 2 then
      flattenOrDisjuncts fuel e'.getAppArgs[0]! ++ flattenOrDisjuncts fuel e'.getAppArgs[1]!
    else [e']

def mergeEqPairIntoClasses (classes : List (List Expr)) (u v : Expr) : List (List Expr) :=
  let (matching, others) := classes.partition (fun cls => cls.contains u || cls.contains v)
  let mergedBase := matching.foldl (fun acc cls => cls.foldl (fun a x => if a.contains x then a else x :: a) acc) []
  let withU := if mergedBase.contains u then mergedBase else u :: mergedBase
  let withUV := if withU.contains v then withU else v :: withU
  withUV :: others

def inSameEqClass (classes : List (List Expr)) (a b : Expr) : Bool :=
  a == b || classes.any (fun cls => cls.contains a && cls.contains b)

def extractBoolNotArg? (e : Expr) : Option Expr :=
  let e' := e.consumeMData
  if e'.getAppFn.isConstOf ``Bool.not && e'.getAppArgs.size == 1 then
    some e'.getAppArgs[0]!.consumeMData
  else none

def collectShallowApps : Nat → Expr → List Expr
  | 0, _ => []
  | fuel + 1, e =>
    let e' := e.consumeMData
    if e' matches .app .. then
      e' :: (e'.getAppArgs.toList.foldl (fun acc a => collectShallowApps fuel a ++ acc) [])
    else []

def peelSameCtors (lookup : Name → Option ConstantInfo) : Nat → Expr → Expr → List (Expr × Expr)
  | 0, l, r => [(l.consumeMData, r.consumeMData)]
  | fuel + 1, lRaw, rRaw =>
    let l := lRaw.consumeMData
    let r := rRaw.consumeMData
    let base := [(l, r)]
    match l.getAppFn, r.getAppFn with
    | .const c1 _, .const c2 _ =>
      if c1 == c2 then
        match lookup c1 with
        | some (.ctorInfo cv) =>
          let la := l.getAppArgs
          let ra := r.getAppArgs
          if la.size == ra.size && cv.numParams <= la.size then
            (List.range (la.size - cv.numParams)).foldl
              (fun acc off =>
                let idx := cv.numParams + off
                peelSameCtors lookup fuel la[idx]! ra[idx]! ++ acc)
              base
          else base
        | _ => base
      else base
    | _, _ => base

def stripIdentityWrappers : Nat → Expr → Expr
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

def decomposeBoolPremiseAtoms : Nat → Expr → List Expr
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
      let mkBoolEq (x bval : Expr) : Expr :=
        mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) x bval
      let stepSide (term bval : Expr) : List Expr :=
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

def isProperSuccChainOf : Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, base, cand =>
    let c := cand.consumeMData
    if c.getAppFn.isConstOf ``Nat.succ && c.getAppArgs.size == 1 then
      let inner := c.getAppArgs[0]!.consumeMData
      inner == base || isProperSuccChainOf fuel base inner
    else false

def mkAndConjList : List Expr → Expr
  | [] => mkConst ``True
  | [x] => x
  | x :: xs => mkApp2 (mkConst ``And) x (mkAndConjList xs)

def negateDisjunctHypsAux : Nat → Expr → List Expr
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

def negateDisjunctHyps (dRaw : Expr) : List Expr :=
  negateDisjunctHypsAux 8 dRaw

def hypsHaveContradictionAux (lookup : Name → Option ConstantInfo) : Nat → List Expr → Bool
  | 0, _ => false
  | orFuel + 1, rawHyps => Id.run do
    let hyps := rawHyps.foldl (fun acc h => decomposeBoolPremiseAtoms 8 h ++ acc) []
    for idx in List.range hyps.length do
      let h := hyps[idx]!.consumeMData
      if h.getAppFn.isConstOf ``Or && h.getAppArgs.size == 2 then
        let rest := hyps.eraseIdx idx
        let b0 := flattenAndHyps 8 h.getAppArgs[0]! ++ rest
        let b1 := flattenAndHyps 8 h.getAppArgs[1]! ++ rest
        return hypsHaveContradictionAux lookup orFuel b0 &&
               hypsHaveContradictionAux lookup orFuel b1
      if let .forallE _ dom body _ := h then
        if !body.hasLooseBVar 0 && body.consumeMData != mkConst ``False &&
           isPropValuedExpr lookup 12 dom && isPropValuedExpr lookup 12 body then
          let rest := hyps.eraseIdx idx
          let b0 := negateDisjunctHyps dom ++ rest
          let b1 := flattenAndHyps 8 body ++ rest
          return hypsHaveContradictionAux lookup orFuel b0 &&
                 hypsHaveContradictionAux lookup orFuel b1

    let mut eqPairs : List (Expr × Expr) := []
    let mut diseqPairs : List (Expr × Expr) := []
    let mut ltPairs : List (Expr × Expr) := []
    let mut lePairs : List (Expr × Expr) := []
    let mut negProps : List Expr := []
    let mut appPool : List Expr := []
    let recordNegatedAtom (inner : Expr) (diseq : List (Expr × Expr))
        (ltP leP : List (Expr × Expr)) :
        List (Expr × Expr) × List (Expr × Expr) × List (Expr × Expr) :=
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
      let mut extra : List (Expr × Expr) := []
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
              for (pu, pv) in peelSameCtors lookup 6 t1 t2 do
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
        areDistinctGroundCtorTerms lookup 12 t1 t2 || isProperSuccChainOf 8 t1.consumeMData t2.consumeMData))) then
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

def hypsHaveContradiction (lookup : Name → Option ConstantInfo) (hyps : List Expr) : Bool :=
  hypsHaveContradictionAux lookup 10 hyps

def hasAnyDeadBinderOrBetaRedex : Nat → Expr → Bool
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

def normSpecExpr (lookup : Name → Option ConstantInfo) : Nat → Expr → Expr
  | 0, e => e.consumeMData
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ val body _ =>
      normSpecExpr lookup fuel (body.instantiate1 (normSpecExpr lookup fuel val))
    | .forallE n d b bi =>
      let d' := normSpecExpr lookup fuel d
      let b' := normSpecExpr lookup fuel b
      if !b'.hasLooseBVar 0 && b'.consumeMData == mkConst ``False &&
         d'.getAppFn.isConstOf ``Exists && d'.getAppArgs.size == 2 then
        match d'.getAppArgs[1]!.consumeMData with
        | .lam xn xdom xbody xbi =>
          normSpecExpr lookup fuel (.forallE xn xdom (mkApp (mkConst ``Not) xbody) xbi)
        | _ => .forallE n d' b' bi
      else
        .forallE n d' b' bi
    | .lam n d b bi =>
      let d' := normSpecExpr lookup fuel d
      let b' := normSpecExpr lookup fuel b
      match b'.consumeMData with
      | .app f (.bvar 0) =>
        if !f.hasLooseBVar 0 then f.lowerLooseBVars 1 1 else .lam n d' b' bi
      | _ => .lam n d' b' bi
    | .proj typeName idx s =>
      let s' := normSpecExpr lookup fuel s
      match lookup typeName, s'.getAppFn with
      | some (.inductInfo _), .const ctorNm _ =>
        match lookup ctorNm with
        | some (.ctorInfo cv) =>
          let sArgs := s'.getAppArgs
          if cv.induct == typeName && cv.numParams + idx < sArgs.size then
            normSpecExpr lookup fuel sArgs[cv.numParams + idx]!
          else .proj typeName idx s'
        | _ => .proj typeName idx s'
      | _, _ => .proj typeName idx s'
    | e'@(.app ..) =>
      let fn' := normSpecExpr lookup fuel e'.getAppFn
      let args' := e'.getAppArgs.map (normSpecExpr lookup fuel)
      if fn' matches .lam .. then
        normSpecExpr lookup fuel (fn'.beta args')
      else if let .const nm lvls := fn' then
        if nm == ``Not && args'.size == 1 then
          let inner := args'[0]!.consumeMData
          if inner.getAppFn.isConstOf ``Exists && inner.getAppArgs.size == 2 then
            match inner.getAppArgs[1]!.consumeMData with
            | .lam xn xdom xbody xbi =>
              normSpecExpr lookup fuel (.forallE xn xdom (mkApp (mkConst ``Not) xbody) xbi)
            | _ => mkAppN fn' args'
          else if inner.getAppFn.isConstOf ``Eq && inner.getAppArgs.size == 3 &&
                  inner.getAppArgs[0]!.consumeMData == mkConst ``Bool then
            let il := inner.getAppArgs[1]!.consumeMData
            let ir := inner.getAppArgs[2]!.consumeMData
            if ir == mkConst ``Bool.true then
              normSpecExpr lookup fuel (mkApp3 inner.getAppFn inner.getAppArgs[0]! il (mkConst ``Bool.false))
            else if ir == mkConst ``Bool.false then
              normSpecExpr lookup fuel (mkApp3 inner.getAppFn inner.getAppArgs[0]! il (mkConst ``Bool.true))
            else mkAppN fn' args'
          else mkAppN fn' args'
        else if nm == ``Bool.not && args'.size == 1 then
          let inner := args'[0]!.consumeMData
          if inner == mkConst ``Bool.true then mkConst ``Bool.false
          else if inner == mkConst ``Bool.false then mkConst ``Bool.true
          else if inner.getAppFn.isConstOf ``Bool.not && inner.getAppArgs.size == 1 then
            normSpecExpr lookup fuel inner.getAppArgs[0]!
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
          else if b == bFalse then normSpecExpr lookup fuel (mkApp (mkConst ``Bool.not) a)
          else if a == bFalse then normSpecExpr lookup fuel (mkApp (mkConst ``Bool.not) b)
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
          else if b == bTrue then normSpecExpr lookup fuel (mkApp (mkConst ``Bool.not) a)
          else if a == bTrue then normSpecExpr lookup fuel (mkApp (mkConst ``Bool.not) b)
          else if a == b then bFalse
          else mkAppN fn' args'
        else if nm == ``Eq && args'.size == 3 && args'[0]!.consumeMData == mkConst ``Bool then
          let lhs := args'[1]!.consumeMData
          let rhs := args'[2]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          if (lhs == bTrue || lhs == bFalse) && rhs != bTrue && rhs != bFalse then
            normSpecExpr lookup fuel (mkApp3 fn' args'[0]! rhs lhs)
          else if lhs.getAppFn.isConstOf ``Bool.not && lhs.getAppArgs.size == 1 && rhs == bTrue then
            normSpecExpr lookup fuel (mkApp3 fn' args'[0]! lhs.getAppArgs[0]! bFalse)
          else if lhs.getAppFn.isConstOf ``Bool.not && lhs.getAppArgs.size == 1 && rhs == bFalse then
            normSpecExpr lookup fuel (mkApp3 fn' args'[0]! lhs.getAppArgs[0]! bTrue)
          else mkAppN fn' args'
        else if nm == ``Ne && args'.size == 3 && args'[0]!.consumeMData == mkConst ``Bool then
          let lhs := args'[1]!.consumeMData
          let rhs := args'[2]!.consumeMData
          let bTrue := mkConst ``Bool.true
          let bFalse := mkConst ``Bool.false
          let eqBool := mkConst ``Eq [Level.succ .zero]
          if rhs == bTrue then normSpecExpr lookup fuel (mkApp3 eqBool args'[0]! lhs bFalse)
          else if rhs == bFalse then normSpecExpr lookup fuel (mkApp3 eqBool args'[0]! lhs bTrue)
          else if lhs == bTrue then normSpecExpr lookup fuel (mkApp3 eqBool args'[0]! rhs bFalse)
          else if lhs == bFalse then normSpecExpr lookup fuel (mkApp3 eqBool args'[0]! rhs bTrue)
          else mkAppN fn' args'
        else if (nm == ``Prod.fst || nm == ``PProd.fst || nm == ``MProd.fst) && args'.size >= 3 then
          let pTy := if nm == ``Prod.fst then ``Prod else if nm == ``PProd.fst then ``PProd else ``MProd
          normSpecExpr lookup fuel (mkAppN (.proj pTy 0 args'[2]!) (args'.extract 3 args'.size))
        else if (nm == ``Prod.snd || nm == ``PProd.snd || nm == ``MProd.snd) && args'.size >= 3 then
          let pTy := if nm == ``Prod.snd then ``Prod else if nm == ``PProd.snd then ``PProd else ``MProd
          normSpecExpr lookup fuel (mkAppN (.proj pTy 1 args'[2]!) (args'.extract 3 args'.size))
        else if (nm == ``id || nm == ``inferInstance) && args'.size >= 2 then
          normSpecExpr lookup fuel (mkAppN args'[1]! (args'.extract 2 args'.size))
        else if nm == ``cond && args'.size >= 4 then
          let cArg := args'[1]!.consumeMData
          if cArg == mkConst ``Bool.true then
            normSpecExpr lookup fuel (mkAppN args'[2]! (args'.extract 4 args'.size))
          else if cArg == mkConst ``Bool.false then
            normSpecExpr lookup fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.getD && args'.size >= 3 then
          let optArg := args'[1]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr lookup fuel (mkAppN optArg.getAppArgs[1]! (args'.extract 3 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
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
            normSpecExpr lookup fuel
              (mkAppN (mkApp2 (mkConst ``Option.some [lvls[1]!]) args'[1]! (mkApp args'[2]! optArg.getAppArgs[1]!))
                (args'.extract 4 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr lookup fuel
              (mkAppN (mkApp (mkConst ``Option.none [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.elim && args'.size >= 5 then
          let optArg := args'[2]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr lookup fuel (mkAppN (mkApp args'[4]! optArg.getAppArgs[1]!) (args'.extract 5 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[3]! (args'.extract 5 args'.size))
          else mkAppN fn' args'
        else if nm == ``Option.bind && args'.size >= 4 then
          let optArg := args'[2]!.consumeMData
          if optArg.getAppFn.isConstOf ``Option.some && optArg.getAppArgs.size == 2 then
            normSpecExpr lookup fuel (mkAppN args'[3]! (#[optArg.getAppArgs[1]!] ++ args'.extract 4 args'.size))
          else if optArg.getAppFn.isConstOf ``Option.none && optArg.getAppArgs.size == 1 then
            normSpecExpr lookup fuel
              (mkAppN (mkApp (mkConst ``Option.none [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.headD && args'.size >= 3 then
          let lst := args'[1]!.consumeMData
          if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            normSpecExpr lookup fuel (mkAppN lst.getAppArgs[1]! (args'.extract 3 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.take && args'.size >= 3 then
          let lst := args'[2]!.consumeMData
          if extractNatGroundLit? 8 args'[1]! == some 0 then
            normSpecExpr lookup fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[0]!]) args'[0]!) (args'.extract 3 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN lst (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.drop && args'.size >= 3 then
          let lst := args'[2]!.consumeMData
          if extractNatGroundLit? 8 args'[1]! == some 0 ||
             (lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1) then
            normSpecExpr lookup fuel (mkAppN lst (args'.extract 3 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.append && args'.size >= 3 then
          let l1 := args'[1]!.consumeMData
          let l2 := args'[2]!.consumeMData
          if l1.getAppFn.isConstOf ``List.nil && l1.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[2]! (args'.extract 3 args'.size))
          else if l2.getAppFn.isConstOf ``List.nil && l2.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[1]! (args'.extract 3 args'.size))
          else if l1.getAppFn.isConstOf ``List.cons && l1.getAppArgs.size == 3 then
            let hd := l1.getAppArgs[1]!
            let tl := l1.getAppArgs[2]!
            normSpecExpr lookup fuel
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
            normSpecExpr lookup fuel (mkAppN args'[5]! (args'.extract 6 args'.size))
          else if l2.getAppFn.isConstOf ``List.nil && l2.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[4]! (args'.extract 6 args'.size))
          else if l1.getAppFn.isConstOf ``List.cons && l1.getAppArgs.size == 3 then
            let elemTy := l1.getAppArgs[0]!
            let hd := l1.getAppArgs[1]!
            let tl := l1.getAppArgs[2]!
            let tailApp := mkAppN fn' #[args'[0]!, args'[1]!, args'[2]!, args'[3]!, tl, args'[5]!]
            normSpecExpr lookup fuel
              (mkAppN (mkApp3 l1.getAppFn elemTy hd tailApp) (args'.extract 6 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.getD && args'.size >= 4 then
          let lst := args'[1]!.consumeMData
          if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr lookup fuel (mkAppN args'[3]! (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            match extractNatGroundLit? 8 args'[2]! with
            | some 0 => normSpecExpr lookup fuel (mkAppN lst.getAppArgs[1]! (args'.extract 4 args'.size))
            | some (k + 1) =>
              normSpecExpr lookup fuel
                (mkAppN (mkApp4 fn' args'[0]! lst.getAppArgs[2]! (mkNatLit k) args'[3]!)
                  (args'.extract 4 args'.size))
            | none => mkAppN fn' args'
          else mkAppN fn' args'
        else if nm == ``List.map && args'.size >= 4 then
          let lst := args'[3]!.consumeMData
          if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            normSpecExpr lookup fuel
              (mkAppN
                (mkApp3 (mkConst ``List.cons [lvls[1]!]) args'[1]!
                  (mkApp args'[2]! lst.getAppArgs[1]!)
                  (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!))
                (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr lookup fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else mkAppN fn' args'
        else if nm == ``List.filterMap && args'.size >= 4 then
          let lst := args'[3]!.consumeMData
          if lst.getAppFn.isConstOf ``List.nil && lst.getAppArgs.size == 1 then
            normSpecExpr lookup fuel
              (mkAppN (mkApp (mkConst ``List.nil [lvls[1]!]) args'[1]!) (args'.extract 4 args'.size))
          else if lst.getAppFn.isConstOf ``List.cons && lst.getAppArgs.size == 3 then
            let fh := normSpecExpr lookup fuel (mkApp args'[2]! lst.getAppArgs[1]!)
            if fh.getAppFn.isConstOf ``Option.some && fh.getAppArgs.size == 2 then
              normSpecExpr lookup fuel
                (mkAppN
                  (mkApp3 (mkConst ``List.cons [lvls[1]!]) args'[1]! fh.getAppArgs[1]!
                    (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!))
                  (args'.extract 4 args'.size))
            else if fh.getAppFn.isConstOf ``Option.none && fh.getAppArgs.size == 1 then
              normSpecExpr lookup fuel
                (mkAppN (mkApp4 fn' args'[0]! args'[1]! args'[2]! lst.getAppArgs[2]!)
                  (args'.extract 4 args'.size))
            else mkAppN fn' args'
          else mkAppN fn' args'
        else
          match lookup nm with
          | some (.defnInfo dv) =>
            let instVal := dv.value.instantiateLevelParams dv.levelParams lvls
            let isProtectedRel :=
              nm == ``Ne || nm == ``Not || nm == ``Membership.mem ||
              nm == ``LE.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``GT.gt
            let isCombinator :=
              nm == ``Function.comp || nm == ``Function.const || nm == ``flip
            if isCombinator && !args'.isEmpty then
              normSpecExpr lookup fuel (instVal.beta args')
            else if !isProtectedRel && returnsPropSort 16 dv.type &&
                (dv.hints.isAbbrev || (`BabelJs).isPrefixOf nm) then
              normSpecExpr lookup fuel (instVal.beta args')
            else if !args'.isEmpty then
              let cand := (instVal.beta args').consumeMData
              match cand.getAppFn with
              | .proj pTy pIdx pStruct =>
                let pStruct' := normSpecExpr lookup (fuel / 2) pStruct
                match lookup pTy, pStruct'.getAppFn with
                | some (.inductInfo _), .const ctorNm _ =>
                  match lookup ctorNm with
                  | some (.ctorInfo cv) =>
                    let sArgs := pStruct'.getAppArgs
                    if cv.induct == pTy && cv.numParams + pIdx < sArgs.size then
                      normSpecExpr lookup fuel (mkAppN sArgs[cv.numParams + pIdx]! cand.getAppArgs)
                    else mkAppN fn' args'
                  | _ => mkAppN fn' args'
                | _, _ => mkAppN fn' args'
              | _ => mkAppN fn' args'
            else mkAppN fn' args'
          | _ => mkAppN fn' args'
      else mkAppN fn' args'
    | other => other

def hasDeadLetOrUnusedObjBinder (lookup : Name → Option ConstantInfo) (underObjForall : Bool) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    match e.consumeMData with
    | .letE _ _ val body _ =>
      if !body.hasLooseBVar 0 then true
      else hasDeadLetOrUnusedObjBinder lookup underObjForall fuel val ||
           hasDeadLetOrUnusedObjBinder lookup underObjForall fuel body
    | .forallE _ dom body _ =>
      let dom' := dom.consumeMData
      let body' := body.consumeMData
      let isPropDom := isPropValuedExpr lookup 16 dom'
      if !isPropDom && !body.hasLooseBVar 0 then true
      else if isPropDom && !body.hasLooseBVar 0 && body' == mkConst ``False then
        underObjForall && !dom'.hasLooseBVars
      else
        let nowUnderObj := underObjForall || !isPropDom
        (if isPropDom then hasDeadLetOrUnusedObjBinder lookup underObjForall fuel dom' else false) ||
        hasDeadLetOrUnusedObjBinder lookup nowUnderObj fuel body
    | e' =>
      if e'.getAppFn.isConstOf ``And && e'.getAppArgs.size == 2 then
        hasDeadLetOrUnusedObjBinder lookup underObjForall fuel e'.getAppArgs[0]! ||
        hasDeadLetOrUnusedObjBinder lookup underObjForall fuel e'.getAppArgs[1]!
      else
        underObjForall && !e'.hasLooseBVars

def isOrderTautology (nm : Name) (args : Array Expr) : Bool :=
  if args.size < 2 then false
  else
    let lhs := args[args.size - 2]!.consumeMData
    let rhs := args[args.size - 1]!.consumeMData
    let isSucc (cand base : Expr) : Bool :=
      (cand.getAppFn.isConstOf ``Nat.succ && cand.getAppArgs.size == 1 && cand.getAppArgs[0]!.consumeMData == base) ||
      (cand.getAppFn.isConstOf ``HAdd.hAdd && cand.getAppArgs.size == 6 &&
       cand.getAppArgs[4]!.consumeMData == base && extractNatGroundLit? 8 cand.getAppArgs[5]! == some 1)
    let isAddContains (cand base : Expr) : Bool :=
      let cfn := cand.getAppFn
      let ca := cand.getAppArgs
      (cfn.isConstOf ``Nat.add || cfn.isConstOf ``HAdd.hAdd) && ca.size >= 2 &&
      (ca[ca.size - 2]!.consumeMData == base || ca[ca.size - 1]!.consumeMData == base)
    let checkLe (a b : Expr) : Bool :=
      a == b || extractNatGroundLit? 8 a == some 0 || extractUIntGroundLit? 8 a == some 0 ||
      (extractIntGroundLit? 8 a == some 0 && b.getAppFn.isConstOf ``Int.ofNat) ||
      (match extractIntGroundLit? 8 a, extractIntGroundLit? 8 b with | some i1, some i2 => i1 <= i2 | _, _ => false) ||
      (match extractUIntGroundLit? 8 a, extractUIntGroundLit? 8 b with | some u1, some u2 => u1 <= u2 | _, _ => false) ||
      isSucc b a || isAddContains b a ||
      (a.getAppFn.isConstOf ``Bool.toNat &&
        match extractNatGroundLit? 8 b with | some k => k >= 1 | none => false)
    let checkLt (a b : Expr) : Bool :=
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

def isForbiddenRecOrMatchHead (lookup : Name → Option ConstantInfo) (nm : Name) : Bool :=
  (match lookup nm with | some (.recInfo _) => true | _ => false) ||
  (match nm with
   | .str _ last =>
     last == "casesOn" || last == "recOn" || last == "brecOn" || last == "rec" ||
     last == "ndrec" || last == "ndrecOn" || last == "noConfusion" || last.startsWith "match_"
   | _ => false)

def hasTautologyOrVacuousDom (baseEnv : Environment) (constMap : Std.HashMap Name ConstantInfo)
    (hyps : List Expr) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    let lookup (nm : Name) : Option ConstantInfo :=
      match constMap[nm]? with | some ci => some ci | none => baseEnv.find? nm
    let e' := e.consumeMData
    if hyps.contains e' || hypsHaveContradiction lookup hyps then true
    else if let .const nm _ := e'.getAppFn then
      let args := e'.getAppArgs
      if nm == ``True then true
      else if isForbiddenRecOrMatchHead lookup nm then true
      else if isOrderTautology nm args then true
      else if (nm == ``LE.le || nm == ``Nat.le || nm == ``GE.ge || nm == ``LT.lt || nm == ``Nat.lt || nm == ``GT.gt) &&
              !hyps.isEmpty && hypsHaveContradiction lookup (negateDisjunctHyps e' ++ hyps) then true
      else if nm == ``Not && args.size == 1 then
        let sub := args[0]!.consumeMData
        sub == mkConst ``False ||
        (sub.getAppFn.isConstOf ``Eq && sub.getAppArgs.size == 3 &&
         areDistinctGroundCtorTerms lookup 12 sub.getAppArgs[1]! sub.getAppArgs[2]!) ||
        hypsHaveContradiction lookup (flattenAndHyps 16 sub ++ hyps)
      else if nm == ``Ne && args.size == 3 then
        let nl := args[1]!.consumeMData
        let nr := args[2]!.consumeMData
        areDistinctGroundCtorTerms lookup 12 nl nr ||
        extractBoolNotArg? nl == some nr ||
        extractBoolNotArg? nr == some nl ||
        (!hyps.isEmpty && hypsHaveContradiction lookup (negateDisjunctHyps e' ++ hyps))
      else if nm == ``Eq && args.size == 3 then
        let lhs := args[1]!.consumeMData
        let rhs := args[2]!.consumeMData
        lhs == rhs ||
        ((rhs == mkConst ``Bool.true || lhs == mkConst ``Bool.true) &&
         (let bside := if rhs == mkConst ``Bool.true then lhs else rhs
          bside.getAppFn.isConstOf ``BEq.beq &&
          bside.getAppArgs.size == 4 && bside.getAppArgs[2]! == bside.getAppArgs[3]!)) ||
        (!hyps.isEmpty && hypsHaveContradiction lookup (negateDisjunctHyps e' ++ hyps))
      else if nm == ``Iff && args.size == 2 then
        args[0]!.consumeMData == args[1]!.consumeMData ||
        (!hyps.isEmpty && hypsHaveContradiction lookup (negateDisjunctHyps e' ++ hyps)) ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[0]! ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[1]!
      else if (nm == ``ite || nm == ``dite) && args.size == 5 then
        let cond := args[1]!.consumeMData
        let tBr := args[3]!.consumeMData
        let eBr := args[4]!.consumeMData
        cond == mkConst ``Bool.true || cond == mkConst ``Bool.false || tBr == eBr ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel tBr ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel eBr
      else if nm == ``And && args.size == 2 then
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[0]! ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[1]!
      else if nm == ``Or && args.size == 2 then
        let disjs := flattenOrDisjuncts 16 e'
        let negAll := disjs.foldl (fun acc d => negateDisjunctHyps d ++ acc) hyps
        hypsHaveContradiction lookup negAll ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[0]! ||
        hasTautologyOrVacuousDom baseEnv constMap hyps fuel args[1]!
      else if nm == ``Exists && args.size == 2 then
        match args[1]!.consumeMData with
        | .lam _ dom lbody _ =>
          let domFn := dom.consumeMData.getAppFn
          let domVac := domFn == mkConst ``False || domFn == mkConst ``Empty || domFn == mkConst ``PEmpty
          let conjs := flattenAndHyps 16 lbody
          let onePointEq := conjs.any fun c =>
            let c' := c.consumeMData
            c'.getAppFn.isConstOf ``Eq && c'.getAppArgs.size == 3 &&
            (peelSameCtors lookup 8 c'.getAppArgs[1]! c'.getAppArgs[2]!).any fun (uRaw, vRaw) =>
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
          hasTautologyOrVacuousDom baseEnv constMap (hyps.map (·.liftLooseBVars 0 1)) fuel lbody
        | _ => true
      else if (`BabelJs).isPrefixOf nm then
        match lookup nm with
        | some (.defnInfo dv) =>
          if returnsPropSort 16 dv.type || dv.hints.isAbbrev then
            hasTautologyOrVacuousDom baseEnv constMap hyps fuel (dv.value.beta args)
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
          else match lookup nm with
            | some (.defnInfo dv) =>
              if dv.hints.isAbbrev then some (dv.value.beta args) else none
            | _ => none
        match unfoldedAbbrev with
        | some exp => hasTautologyOrVacuousDom baseEnv constMap hyps fuel exp
        | none => !(isAllowedAtomicRel && e'.getUsedConstants.any (`BabelJs).isPrefixOf)
    else if let .forallE _ dom body _ := e' then
      let dom' := dom.consumeMData
      let domFn := dom'.getAppFn
      let isNonPropForbid :=
        !isPropValuedExpr lookup 16 dom' &&
        (domFn.isConstOf ``Subtype || domFn.isConstOf ``Fin || domFn.isConstOf ``PLift ||
         domFn.isConstOf ``ULift || domFn.isConstOf ``Sigma || domFn.isConstOf ``PSigma)
      let domVacuous :=
        isNonPropForbid ||
        domFn == mkConst ``False || domFn == mkConst ``Empty || domFn == mkConst ``PEmpty ||
        (match domFn with
         | .const dnm _ =>
           match lookup dnm with
           | some (.defnInfo ddv) =>
             (ddv.hints.isAbbrev || returnsPropSort 16 ddv.type) &&
             (let exp := ddv.value.beta dom'.getAppArgs
              exp == mkConst ``False || exp == mkConst ``Empty || exp == mkConst ``PEmpty)
           | _ => false
         | _ => false)
      let liftedHyps := hyps.map (·.liftLooseBVars 0 1)
      let nextHyps :=
        if isPropValuedExpr lookup 16 dom' then
          flattenAndHyps 16 (dom'.liftLooseBVars 0 1) ++ liftedHyps
        else
          liftedHyps
      domVacuous || hypsHaveContradiction lookup nextHyps || hasTautologyOrVacuousDom baseEnv constMap nextHyps fuel body
    else if let .letE _ _ val body _ := e' then
      hasTautologyOrVacuousDom baseEnv constMap hyps fuel (body.instantiate1 val)
    else true

def defIgnoreFVar (env : Environment) (lctx : LocalContext) (fv1 fv2 : FVarId) (e : Expr) : Bool :=
  let e2 := e.replaceFVar (mkFVar fv1) (mkFVar fv2)
  match Kernel.isDefEq env lctx e e2 with
  | .ok true => true
  | _ => false

def findValidatorCallSubexpr? (validatorConsts : Std.HashSet Name) : Nat → Expr → Option Expr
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

def replaceExactSubexpr (target replacement : Expr) : Nat → Expr → Expr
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

def collectMaximalCoreCalls (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Expr → List Expr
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

def collectDomainSites (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Expr → List Expr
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

def peelCtorFieldTypes : Nat → Expr → Option (List Expr)
  | 0, _ => none
  | fuel + 1, .forallE _ dom body _ =>
    if body.hasLooseBVar 0 then none
    else (peelCtorFieldTypes fuel body).map (dom :: ·)
  | _, _ => some []

def extractKernelListElems (env : Environment) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel + 1, xsRaw =>
    match Kernel.whnf env {} xsRaw with
    | .ok wh =>
      let w := wh.consumeMData
      if w.getAppFn.isConstOf ``List.cons && w.getAppArgs.size == 3 then
        w.getAppArgs[1]! :: extractKernelListElems env fuel w.getAppArgs[2]!
      else []
    | .error _ => []

def synthGroundProbes (env : Environment) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel + 1, tyRaw =>
    let buildCtorTerm (cnm : Name) (variant : Nat) : Option Expr := do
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

def groundProbesForType (env : Environment) (ty : Expr) : List Expr :=
  synthGroundProbes env 14 ty

def evalKernelListMem (env : Environment) (lctx : LocalContext) :
    Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, x, xs =>
    let wxs := match Kernel.whnf env lctx xs with | .ok w => w.consumeMData | .error _ => xs.consumeMData
    if wxs.getAppFn.isConstOf ``List.cons && wxs.getAppArgs.size == 3 then
      (match Kernel.isDefEq env lctx x wxs.getAppArgs[1]! with | .ok true => true | _ => false) ||
      evalKernelListMem env lctx fuel x wxs.getAppArgs[2]!
    else false

def areKernelDistinctCtorTerms (env : Environment) (lctx : LocalContext) :
    Nat → Expr → Expr → Bool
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

def evalKernelListNotMem (env : Environment) (lctx : LocalContext) :
    Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, x, xs =>
    let wxs := match Kernel.whnf env lctx xs with | .ok w => w.consumeMData | .error _ => xs.consumeMData
    if wxs.getAppFn.isConstOf ``List.nil then true
    else if wxs.getAppFn.isConstOf ``List.cons && wxs.getAppArgs.size == 3 then
      areKernelDistinctCtorTerms env lctx 12 x wxs.getAppArgs[1]! &&
      evalKernelListNotMem env lctx fuel x wxs.getAppArgs[2]!
    else false

def whnfEqSides (env : Environment) (lctx : LocalContext) (hRaw : Expr) : Expr :=
  let h := hRaw.consumeMData
  if h.getAppFn.isConstOf ``Eq && h.getAppArgs.size == 3 then
    let l := match Kernel.whnf env lctx h.getAppArgs[1]! with | .ok w => w.consumeMData | .error _ => h.getAppArgs[1]!
    let r := match Kernel.whnf env lctx h.getAppArgs[2]! with | .ok w => w.consumeMData | .error _ => h.getAppArgs[2]!
    mkApp3 h.getAppFn h.getAppArgs[0]! l r
  else h

def isLeafDefTrivialAux (env : Environment) (lctx : LocalContext) :
    Nat → Bool → Expr → Bool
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
      areKernelDistinctCtorTerms env lctx 12 cargs[1]! cargs[2]!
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
      hypsHaveContradiction env.find? ((flattenAndHyps 8 cand).map (whnfEqSides env lctx))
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
        areKernelDistinctCtorTerms env lctx 12 wh.getAppArgs[1]! wh.getAppArgs[2]!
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

def isLeafDefTrivial (env : Environment) (lctx : LocalContext) (cand : Expr) : Bool :=
  isLeafDefTrivialAux env lctx 16 false cand

def isKernelDefinitelyFalse (env : Environment) (lctx : LocalContext) (cand : Expr) : Bool :=
  isLeafDefTrivialAux env lctx 16 true cand

def cartesianProbeAssignments : List (Expr × List Expr) → List (List (Expr × Expr))
  | [] => [[]]
  | (target, ps) :: rest =>
    let tail := cartesianProbeAssignments rest
    ps.foldl (fun acc p => tail.map (fun r => (target, p) :: r) ++ acc) []

def applyProbeAssignment (asgn : List (Expr × Expr)) (e : Expr) : Expr :=
  asgn.foldl (fun cur (t, p) => replaceExactSubexpr t p 32 cur) e

def collectAtomicBoolSubexprs (env : Environment) (lctx : LocalContext) :
    Nat → Expr → List Expr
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
      let subAtoms : List Expr :=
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

def collectBoolAtomClasses (env : Environment) (lctx : LocalContext)
    (exprs : List Expr) : List (List Expr) := Id.run do
  let mut rawUniq : List Expr := []
  for ex in exprs do
    for c in collectAtomicBoolSubexprs env lctx 24 ex do
      if !rawUniq.contains c then
        rawUniq := rawUniq ++ [c]
  let mut classes : List (List Expr) := []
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

def applyBoolClassAssignment (asgn : List (List Expr × Expr)) (e : Expr) : Expr :=
  asgn.foldl (fun cur (aliases, p) =>
    aliases.foldl (fun c al => replaceExactSubexpr al p 32 c) cur) e

def collectRawBoolAtoms (env : Environment) (lctx : LocalContext) (exprs : List Expr) : List Expr :=
  (collectBoolAtomClasses env lctx exprs).filterMap List.head?

def collectBoolAtomsForTruthTable (env : Environment) (_coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (exprs : List Expr) : List (List Expr) :=
  (collectBoolAtomClasses env lctx exprs).take 8

def cartesianBoolClassAssignments :
    List (List Expr × List Expr) → List (List (List Expr × Expr))
  | [] => [[]]
  | (cls, ps) :: rest =>
    let tail := cartesianBoolClassAssignments rest
    ps.foldl (fun acc p => tail.map (fun r => (cls, p) :: r) ++ acc) []

def arePremisesUnsatOnBoolTruthTable (env : Environment) (coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (premHyps : List Expr) : Bool :=
  if premHyps.isEmpty then false
  else
    let boolClasses := collectBoolAtomsForTruthTable env coreConsts lctx premHyps
    let choices := boolClasses.map (fun cls => (cls, [mkConst ``Bool.true, mkConst ``Bool.false]))
    let rows := cartesianBoolClassAssignments choices
    !rows.isEmpty && rows.all fun asgn =>
      premHyps.any fun p => isKernelDefinitelyFalse env lctx (applyBoolClassAssignment asgn p)

def premWitnessPool : Environment → Nat → Expr → List Expr
  | _, 0, _ => []
  | env, fuel + 1, tyRaw =>
    let t := tyRaw.consumeMData
    let fn := t.getAppFn
    let args := t.getAppArgs
    let rawPool : List Expr :=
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
        [mkApp (mkConst `BabelJs.CsStrToken.rawChar) scA,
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
      else if t == mkConst `BabelJs.StrScalar then
        [mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 65),
         mkConst `BabelJs.StrScalar.nulByte,
         mkApp (mkConst `BabelJs.StrScalar.ctrlByte) (mkNatLit 10),
         mkConst `BabelJs.StrScalar.unicodeLineSep2028]
      else if t == mkConst `BabelJs.CsStrToken then
        let c10 := mkApp (mkConst `BabelJs.StrScalar.ctrlByte) (mkNatLit 10)
        [mkApp (mkConst `BabelJs.CsStrToken.rawChar) (mkApp (mkConst `BabelJs.StrScalar.asciiPrintable) (mkNatLit 65)),
         mkApp (mkConst `BabelJs.CsStrToken.rawChar) c10,
         mkApp (mkConst `BabelJs.CsStrToken.hexEscaped4) c10]
      else if t == mkConst `BabelJs.ConversionBundle then
        let altCtrlOpts : List Expr :=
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
      else if t == mkConst `BabelJs.JsUnit then
        [mkConst `BabelJs.sampleControlJs, mkConst `BabelJs.sampleFoldedJs]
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
          (premWitnessPool env fuel innerTy).take 2 |>.map fun w =>
            mkLambda `x .default dom (mkApp2 (mkConst ``Option.some cod.getAppFn.constLevels!) innerTy w)
        else
          (groundProbesForType env t).take 1
      else
        (groundProbesForType env t).take 1
    rawPool.foldl (fun acc w =>
      if !acc.contains w && (Kernel.check env {} w).isOk then acc ++ [w] else acc) []

def hasKernelGroundPremiseWitness (env : Environment) (validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) (premHyps : List Expr) : Bool := Id.run do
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
  let mut choices : List (Expr × List Expr) := []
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
  let mustVaryTypes : List Expr := [
    mkConst `BabelJs.ConversionBundle,
    mkConst `BabelJs.PasteBackBundle,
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
      let mut distinctW : List Expr := []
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

def collectWitnessCandsOfType (env : Environment) (lctx : LocalContext)
    (forbidFv : FVarId) (domW : Expr) : Nat → Expr → List Expr
  | 0, _ => []
  | fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    let here : List Expr :=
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

def collectClosedCoreLambdas (env : Environment) (coreConsts : Std.HashSet Name) :
    Nat → Expr → List Expr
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

def isLeafAbsorbedByProbes (env : Environment) (coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (leaf : Expr) : Bool := Id.run do
  let mut uniqueCalls : List Expr := []
  for c in collectMaximalCoreCalls env coreConsts 20 leaf do
    if !c.hasLooseBVars && !uniqueCalls.contains c then
      uniqueCalls := c :: uniqueCalls
  for lamE in collectClosedCoreLambdas env coreConsts 20 leaf do
    if !uniqueCalls.contains lamE then
      uniqueCalls := lamE :: uniqueCalls
  let mut multiChoices : List (Expr × List Expr) := []
  let mut allCallPairs : List (Expr × (Expr × Expr)) := []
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
  if !allCallPairs.isEmpty then
    let afterCalls0 := allCallPairs.foldl (fun cur (t, (p0, _)) => replaceExactSubexpr t p0 32 cur) leaf
    let mut remFVarPairs : List (FVarId × (Expr × Expr)) := []
    for declOpt in lctx.decls do
      if let some d := declOpt then
        if (d.userName.toString.splitOn "_clone").length == 1 && afterCalls0.containsFVar d.fvarId then
          let fps := groundProbesForType env d.type
          if fps.length >= 2 then
            remFVarPairs := remFVarPairs ++ [(d.fvarId, (fps[0]!, fps.getLast!))]
    let totalK := allCallPairs.length + remFVarPairs.length
    if totalK >= 2 && (!remFVarPairs.isEmpty || allCallPairs.length > 4) then
      let evalBitMask (useOnes : Nat → Bool) : Expr :=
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

def isBareObjFVarOrProj (objFVars : List FVarId) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, xRaw =>
    let x := stripIdentityWrappers 6 xRaw
    match x with
    | .fvar fv => objFVars.contains fv
    | .proj _ _ s => isBareObjFVarOrProj objFVars fuel s
    | _ => false

def peelSameCtorsWhnf (env : Environment) (lctx : LocalContext) :
    Nat → Expr → Expr → List (Expr × Expr)
  | 0, l, r => [(l.consumeMData, r.consumeMData)]
  | fuel + 1, lRaw, rRaw =>
    let l := match Kernel.whnf env lctx lRaw with | .ok w => w.consumeMData | .error _ => lRaw.consumeMData
    let r := match Kernel.whnf env lctx rRaw with | .ok w => w.consumeMData | .error _ => rRaw.consumeMData
    let base := [(l, r)]
    let appCancel : List (Expr × Expr) :=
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
    let ctorPeeled : List (Expr × Expr) :=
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

def isSemanticIdentityOfObjFVar (env : Environment) (lctx : LocalContext)
    (objFVars : List FVarId) (u : Expr) : Bool :=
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

def hasPinnedObjFVarPremise (env : Environment) (lctx : LocalContext) (objFVars : List FVarId) :
    Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, pRaw =>
    let atoms := decomposeBoolPremiseAtoms 8 pRaw
    let hasAnyLctxFv (x : Expr) : Bool :=
      lctx.decls.toList.filterMap id |>.any (fun d => x.containsFVar d.fvarId)
    let checkNonBoolPair (u v : Expr) : Bool :=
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

def isKernelStructProjFn (env : Environment) (cnm : Name) : Bool :=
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

def isPurePremiseArg (_env : Environment) : Nat → Expr → Bool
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
           (cnm == `BabelJs.JsUnit.rawBytes && aa.size == 1 && aa[0]!.consumeMData.isFVar) then
          true
        else if ((cnm == `BabelJs.JsExpr.bit || cnm == `BabelJs.MirExpr.mirBit) && aa.size == 3) ||
                ((cnm == `BabelJs.CppExpr.cppBitIntrinsic || cnm == `BabelJs.CsExpr.csJsRtBit) && aa.size == 4) then
          let fvs : List FVarId := aa.toList.filterMap fun x =>
            match x.consumeMData with | .fvar id => some id | _ => none
          fvs.length == aa.size &&
          (fvs.foldl (fun acc id => if acc.contains id then acc else id :: acc) []).length == fvs.length
        else false
      | _ => false

def isBareProjChain (env : Environment) : Nat → Expr → Bool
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

def isAllowedMemRhs (env : Environment) (rhsRaw : Expr) : Bool :=
  let r := rhsRaw.consumeMData
  r == mkConst `BabelJs.hostileProbes ||
  r == mkConst `BabelJs.VerifierFault.all ||
  isBareProjChain env 8 r

def isDisallowedPremiseAtom (env : Environment) (_validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) : Nat → Expr → Bool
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
        `BabelJs.verifyPasteBackBundle
      ]
      let isAllowedGatePair (callE valE : Expr) : Bool :=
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
           a0.getAppFn.isConstOf `BabelJs.JsUnit.rawBytes && a0.getAppArgs.size == 1 &&
           a0.getAppArgs[0]!.consumeMData.isFVar &&
           valE.getAppFn.isConstOf ``Option.some && valE.getAppArgs.size == 2 &&
           valE.getAppArgs[1]!.consumeMData == a0.getAppArgs[0]!.consumeMData)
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

def mentionsSampleFixtureConst (e : Expr) : Bool :=
  let used := e.getUsedConstants
  [`BabelJs.sampleControlJs, `BabelJs.sampleControlBundle, `BabelJs.samplePasteBackBundle,
   `BabelJs.sampleUnfoldedJs, `BabelJs.sampleFoldedJs].any used.contains

def isBinderLivePostPremise (env : Environment) (lctx : LocalContext)
    (fv1 fv2 : FVarId) : Nat → Expr → Bool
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

def peelNestedExistsBody : Nat → Expr → Expr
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

def countPiBinders : Nat → Expr → Nat
  | 0, _ => 0
  | fuel + 1, .forallE _ _ b _ => 1 + countPiBinders fuel b
  | _, _ => 0

def hasUnderAppliedGateInExpr (env : Environment) (validatorConsts : Std.HashSet Name)
    (lctx : LocalContext) : Nat → Expr → Bool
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
      | .app .. => args.toList.any (hasUnderAppliedGateInExpr env validatorConsts lctx fuel)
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

def transitivelyMentionsConst (env : Environment) (_maxHops : Nat) (start goal : Name) : Bool := Id.run do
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

def isDerivedOrPrivateBabelConst (nm : Name) : Bool :=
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

def evalEngineFamily? (nm : Name) : Option Nat :=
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

def isValidCanonicalEvalCall? (xRaw : Expr) : Option (Nat × Bool × Expr) :=
  let x := xRaw.consumeMData
  let isVar (e : Expr) : Bool := e.consumeMData.isFVar || e.consumeMData.isBVar
  let isEmptyList (e : Expr) : Bool :=
    let ec := e.consumeMData
    ec.getAppFn.isConstOf ``List.nil && ec.getAppArgs.size == 1
  let isZeroEnv (e : Expr) : Bool :=
    let ec := e.consumeMData
    ec.getAppFn.isConstOf `BabelJs.EvalEnv.mk && ec.getAppArgs.size == 2 &&
    ec.getAppArgs.all fun a =>
      let ac := a.consumeMData
      ac.getAppFn.isConstOf `BabelJs.JsNum.finite && ac.getAppArgs.size == 1 &&
      extractIntGroundLit? 8 ac.getAppArgs[0]! == some 0
  let isValidExprSubj (fn : Name) (subjRaw : Expr) : Bool :=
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
  let isValidUnitSubj (fn : Name) (subjRaw : Expr) : Bool :=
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
      | _ =>
        if s.getAppArgs.size == 1 && isVar s.getAppArgs[0]! then
          match s.getAppFn with
          | .const pnm _ =>
            (fn == `BabelJs.evalJsUnit && (pnm == `BabelJs.ConversionBundle.jsUnit || pnm == `BabelJs.PasteBackBundle.decompiledJs)) ||
            (fn == `BabelJs.evalMirUnit && pnm == `BabelJs.ConversionBundle.mirUnit) ||
            (fn == `BabelJs.evalCpp20Unit && (pnm == `BabelJs.ConversionBundle.cppUnit || pnm == `BabelJs.PasteBackBundle.authoredCpp)) ||
            (fn == `BabelJs.evalCSharp13Unit && (pnm == `BabelJs.ConversionBundle.csUnit || pnm == `BabelJs.PasteBackBundle.authoredCs))
          | _ => false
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

def classifyUnivEvalEqLeaf? (eRaw : Expr) : Option (Nat × Bool × Bool × Bool) :=
  let e := eRaw.consumeMData
  if !(e.getAppFn.isConstOf ``Eq && e.getAppArgs.size == 3) then none
  else
    let lhs := e.getAppArgs[1]!.consumeMData
    let rhs := e.getAppArgs[2]!.consumeMData
    let isValVarDisjointFromSubj (valSide evalSide : Expr) : Bool :=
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

def hasInvalidUnivEvalLeaf (env : Environment) (eRaw : Expr) : Bool :=
  let allEvalHeads : List Name := [
    `BabelJs.evalJsExpr, `BabelJs.evalJsStmts, `BabelJs.evalJsUnit,
    `BabelJs.evalMirExpr, `BabelJs.evalMirStmts, `BabelJs.evalMirUnit, `BabelJs.evalMirPipeline,
    `BabelJs.evalCppExpr, `BabelJs.evalCppStmts, `BabelJs.evalCpp20Unit, `BabelJs.evalCppPipeline,
    `BabelJs.evalCsExpr, `BabelJs.evalCsStmts, `BabelJs.evalCSharp13Unit, `BabelJs.evalCsPipeline
  ]
  let used := eRaw.getUsedConstants
  let hasForbiddenBranchInEval :=
    used.contains ``cond || used.contains ``ite || used.contains ``dite ||
    used.any (fun u =>
      isForbiddenRecOrMatchHead env.find? u ||
      (match env.find? u with | some (.recInfo _) => true | _ => false))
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

def collectNormSpecAtomicLeaves : Nat → Bool → Bool → Expr → List (Bool × Bool × Expr)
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

def exprHasStructProj (structNm : Name) (fieldIdx : Nat) (projFnNm : Name) : Nat → Expr → Bool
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

def exprHasNatOrUIntLit (target : Nat) : Nat → Expr → Bool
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

def exprHasIntLit (target : Int) : Nat → Expr → Bool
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

def peelLeadingExistsBinders (baseSeed : Nat) :
    LocalContext → Nat → Expr → LocalContext × List (FVarId × Expr) × Expr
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

def peelLeadingForallBinders (env : Environment) (baseSeed : Nat) :
    LocalContext → Nat → Expr → LocalContext × List (FVarId × Expr) × List Expr × Expr
  | lctx, 0, e => (lctx, [], [], e.consumeMData)
  | lctx, fuel + 1, eRaw =>
    let e := eRaw.consumeMData
    match e with
    | .forallE nm dom body bi =>
      if !body.hasLooseBVar 0 && isPropValuedExpr (fun n => env.find? n) 12 dom then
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

def buildTypeMatchedBijections :
    Nat → List (FVarId × Expr) → List (FVarId × Expr) → List (List (FVarId × Expr))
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

def substFVarMapping (m : List (FVarId × Expr)) (e : Expr) : Expr :=
  if m.isEmpty then e
  else e.replace fun sub =>
    match sub with
    | .fvar id => m.lookup id
    | _ => none

def atomicConjAlphaSim (lctx : LocalContext) : Nat → Expr → Expr → Bool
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

def areQuantifiedClausesAlphaPermuted (env : Environment) (lctx : LocalContext)
    (c1Raw c2Raw : Expr) : Bool :=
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

def isDefEqOrSymmEqConj (env : Environment) (lctx : LocalContext) (c1Raw c2Raw : Expr) : Bool :=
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

def hasDuplicateConjInList (env : Environment) (lctx : LocalContext) : List Expr → Bool
  | [] => false
  | c :: rest => rest.any (isDefEqOrSymmEqConj env lctx c) || hasDuplicateConjInList env lctx rest

def eraseBVarIdx : Nat → Expr → Expr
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

def leafModuloSymmAndBVar (xRaw yRaw : Expr) : Bool :=
  let x := eraseBVarIdx 24 xRaw
  let y := eraseBVarIdx 24 yRaw
  if x == y then true
  else if (x.getAppFn.isConstOf ``Eq && x.getAppArgs.size == 3 &&
           y.getAppFn.isConstOf ``Eq && y.getAppArgs.size == 3) ||
          (x.getAppFn.isConstOf ``Ne && x.getAppArgs.size == 3 &&
           y.getAppFn.isConstOf ``Ne && y.getAppArgs.size == 3) then
    x.getAppArgs[1]! == y.getAppArgs[2]! && x.getAppArgs[2]! == y.getAppArgs[1]!
  else false

def areSpecsPermutedClones (a b : Expr) : Bool :=
  if a == b then true
  else
    let la := (collectNormSpecAtomicLeaves 64 false true a).map (fun (_, _, lf) => lf)
    let lb := (collectNormSpecAtomicLeaves 64 false true b).map (fun (_, _, lf) => lf)
    !la.isEmpty && la.length == lb.length &&
    la.all (fun x => lb.any (leafModuloSymmAndBVar x)) &&
    lb.all (fun y => la.any (fun x => leafModuloSymmAndBVar x y))

def canonSpecSExpr : Nat → Expr → String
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

def fnv1a64Bytes (bs : List UInt8) : UInt64 :=
  bs.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def fnv1a64SpecDigest (e : Expr) : UInt64 × Nat :=
  let s := canonSpecSExpr 256 e
  let bs := s.toUTF8.data.toList
  (fnv1a64Bytes bs, bs.length)

def isPinnedCoreDigestConst (nm : Name) : Bool :=
  let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
  (`BabelJs).isPrefixOf uNm &&
  !(`BabelJs.Proofs).isPrefixOf uNm &&
  !(`BabelJs.Theorems).isPrefixOf uNm &&
  !(`BabelJs.Converse).isPrefixOf uNm &&
  (Compiler.isUnsafeRecName? nm).isNone &&
  !(nm.components.any fun c =>
    match c with
    | .str .anonymous s =>
      s == "_at" || s == "_cstage1" || s == "_cstage2" || s.startsWith "_closed_"
    | _ => false)

def computeCoreConstsAggregateDigest (m : Std.HashMap Name ConstantInfo) : UInt64 × Nat := Id.run do
  let mut rows : Array (String × UInt64) := #[]
  for (nm, ci) in m do
    if isPinnedCoreDigestConst nm then
      let valS := match ci.value? with | some v => canonSpecSExpr 384 v | none => "-"
      let recS := s!"{nm}|{canonSpecSExpr 256 ci.type}|{valS}"
      rows := rows.push (nm.toString, fnv1a64Bytes recS.toUTF8.data.toList)
  let sorted := rows.qsort (fun a b => a.1 < b.1)
  let mut acc : UInt64 := 0xcbf29ce484222325
  for (_, h) in sorted do
    acc := (acc ^^^ h) * 0x100000001b3
  return (acc, sorted.size)

def expectedCoreConstsDigest : UInt64 × Nat :=
  (10576568011301944223, 2909)

def expectedRawSpecDigest? (specNm : Name) : Option (UInt64 × Nat) :=
  if specNm == `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound then some (290866889580517734, 536)
  else if specNm == `BabelJs.Theorems.T02_LosslessCstAndBomEolExact then some (16117001608828109786, 724)
  else if specNm == `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound then some (4783323451813945972, 1150)
  else if specNm == `BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound then some (1644062438132739848, 1380)
  else if specNm == `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound then some (6512352081823980083, 1614)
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
  else if specNm == `BabelJs.Converse.C06_HostileSuiteLoudZero then some (3833935513399837769, 438)
  else if specNm == `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed then some (4595448999514705561, 801)
  else if specNm == `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates then some (16550694045754837303, 2941)
  else none

def expectedCanonSpecDigest? (specNm : Name) : Option (UInt64 × Nat) :=
  if specNm == `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound then some (290866889580517734, 536)
  else if specNm == `BabelJs.Theorems.T02_LosslessCstAndBomEolExact then some (16117001608828109786, 724)
  else if specNm == `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound then some (4783323451813945972, 1150)
  else if specNm == `BabelJs.Theorems.T04_Ieee754SignedZeroAndNaNSound then some (1644062438132739848, 1380)
  else if specNm == `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound then some (6512352081823980083, 1614)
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
  else if specNm == `BabelJs.Converse.C06_HostileSuiteLoudZero then some (3833935513399837769, 438)
  else if specNm == `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed then some (4595448999514705561, 801)
  else if specNm == `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates then some (7844881023674417541, 3694)
  else none

def isAllowedMemElem (allowBVar : Bool) (eRaw : Expr) : Bool :=
  let isVarLeaf (xRaw : Expr) : Bool :=
    let x := xRaw.consumeMData
    x.isFVar || (allowBVar && x.isBVar)
  let extractProdProjVar? (idx : Nat) (xRaw : Expr) : Option Expr :=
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

def violatesPinnedSemanticCoverage (enforceSpecDigest : Bool) (specNm : Name) (normVal : Expr) : Bool :=
  let used := normVal.getUsedConstants
  if used.contains ``cond || used.contains ``Bool.rec ||
     used.contains ``Bool.casesOn || used.contains ``Bool.recOn ||
     used.contains ``List.take || used.contains ``List.drop then
    true
  else if enforceSpecDigest && (match expectedCanonSpecDigest? specNm with | some exp => fnv1a64SpecDigest normVal != exp | none => false) then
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
        let hasNoDiseqConsts (x : Expr) : Bool :=
          let u := x.getUsedConstants
          !u.contains ``Ne && !u.contains ``Not
        let isEqSides (p1 p2 : Expr → Bool) (lfRaw : Expr) : Bool :=
          let lf := lfRaw.consumeMData
          if lf.getAppFn.isConstOf ``Eq && lf.getAppArgs.size == 3 then
            let l := lf.getAppArgs[1]!.consumeMData
            let r := lf.getAppArgs[2]!.consumeMData
            (p1 l && p2 r) || (p1 r && p2 l)
          else false
        let isNeSides (p1 p2 : Expr → Bool) (lfRaw : Expr) : Bool :=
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
          let hasBareEncodeBVar : Nat → Expr → Bool :=
            let rec go : Nat → Expr → Bool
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
          let dedupExprs (xs : List Expr) : List Expr :=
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
              (fun r => extractNatGroundLit? 8 r == some 31)) &&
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
        else
          false

def hasPartialExecOutcomeProj : Nat → Expr → Bool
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

def isSameHeadCongrEcho (env : Environment) (lctx : LocalContext) (eRaw : Expr) : Bool :=
  let e := eRaw.consumeMData
  if !(e.getAppFn.isConstOf ``Eq && e.getAppArgs.size == 3) then false
  else
    let lhs := e.getAppArgs[1]!.consumeMData
    let rhs := e.getAppArgs[2]!.consumeMData
    match lhs, rhs with
    | .proj sL iL _, .proj sR iR _ => sL == sR && iL == iR
    | _, _ =>
      match lhs.getAppFn, rhs.getAppFn with
      | .const fnL _, .const fnR _ =>
        let argsL := lhs.getAppArgs
        let argsR := rhs.getAppArgs
        if fnL != fnR || argsL.isEmpty || argsL.size != argsR.size then false
        else if fnL == `BabelJs.stripLiveFooterCpp || fnL == `BabelJs.stripLiveFooterCs then
          let checkCrossCppPair (x y : Expr) : Bool :=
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

def hasDisallowedLambdaInLeaf (env : Environment) (lctx : LocalContext) (underUnivObj : Bool) :
    Nat → Bool → Bool → Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, allowCb, inRevCb, eRaw =>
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
      `BabelJs.verifyPasteBackBundle
    ]
    match e with
    | .lam nm dom body bi =>
      if !allowCb then true
      else
        let used := body.getUsedConstants
        let mentionsGate := used.any fun u => gateHeads.any (transitivelyMentionsConst env 16 u)
        let lfv1 : FVarId := { name := Name.mkNum `_cbkfv (fuel * 4) }
        let lfv2 : FVarId := { name := Name.mkNum `_cbkfv (fuel * 4 + 1) }
        let lctx1 := lctx.mkLocalDecl lfv1 nm dom bi
        let lctx2 := lctx1.mkLocalDecl lfv2 (Name.mkSimple s!"{nm}_cbclone") dom bi
        let b1 := body.instantiate1 (mkFVar lfv1)
        let b2 := body.instantiate1 (mkFVar lfv2)
        let deadCbBinder := match Kernel.isDefEq env lctx2 b1 b2 with
          | .ok true => true
          | _ => false
        let smugglesObjFVar := underUnivObj &&
          (lctx.decls.toList.filterMap id |>.any fun d =>
            (d.fvarId.name.toString.splitOn "_cb").length == 1 &&
            !d.type.consumeMData.isForall &&
            e.containsFVar d.fvarId)
        mentionsGate || deadCbBinder || smugglesObjFVar ||
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb dom ||
        hasDisallowedLambdaInLeaf env lctx1 underUnivObj fuel false inRevCb b1
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      let isRevChecked :=
        fn.isConstOf `BabelJs.reverseCppChecked || fn.isConstOf `BabelJs.reverseCsChecked
      let isOptMap := inRevCb && fn.isConstOf ``Option.map && args.size >= 4
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb fn ||
      (List.range args.size).any fun idx =>
        let subAllow := (isRevChecked && idx == 0) || (isOptMap && idx == 2)
        let subInRev := inRevCb || (isRevChecked && idx == 0)
        hasDisallowedLambdaInLeaf env lctx underUnivObj fuel subAllow subInRev args[idx]!
    | .forallE nm d b bi =>
      let bfv : FVarId := { name := Name.mkNum `_cbpfv (fuel * 4 + 2) }
      let lctx' := lctx.mkLocalDecl bfv nm d bi
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb d ||
      hasDisallowedLambdaInLeaf env lctx' underUnivObj fuel false inRevCb (b.instantiate1 (mkFVar bfv))
    | .letE nm t v b _ =>
      let bfv : FVarId := { name := Name.mkNum `_cblfv (fuel * 4 + 3) }
      let lctx' := lctx.mkLocalDecl bfv nm t .default
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb t ||
      hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb v ||
      hasDisallowedLambdaInLeaf env lctx' underUnivObj fuel false inRevCb (b.instantiate1 (mkFVar bfv))
    | .proj _ _ s => hasDisallowedLambdaInLeaf env lctx underUnivObj fuel false inRevCb s
    | _ => false

def hasForbiddenConstUnderGatePrem (env : Environment) (validatorConsts : Std.HashSet Name)
    (premHyps : List Expr) (leaf : Expr) : Bool :=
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
    `BabelJs.verifyPasteBackBundle
  ]
  let constPremGates : List Name := premHyps.filterMap fun pRaw =>
    let p := pRaw.consumeMData
    if p.getAppFn.isConstOf ``Eq && p.getAppArgs.size == 3 then
      let checkSide (s : Expr) : Option Name :=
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

def peelConverseProjWithKind (xRaw : Expr) : Option Nat × Expr :=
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

def replaceTermDefEq (env : Environment) (lctx : LocalContext)
    (target targetTy replacement : Expr) : Nat → Expr → Expr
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

def reduceOptionIota : Nat → Expr → Expr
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

def substEqPremisesAndReduce (env : Environment) (lctx : LocalContext)
    (premHyps : List Expr) (e : Expr) : Expr :=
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
      `BabelJs.verifyPasteBackBundle
    ]
    let isAllowedSubstLhs (x : Expr) : Bool :=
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

def auditSemanticKernelNonVacuityAux (env : Environment)
    (validatorConsts coreConsts : Std.HashSet Name) :
    Bool → Bool → LocalContext → List (FVarId × FVarId) → List Expr → Nat → Expr → Bool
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
                let forbiddenTopDom : Bool :=
                  [mkConst ``Bool, mkConst ``Nat, mkConst ``Int, mkConst ``UInt8,
                   mkConst ``UInt32, mkConst ``String, mkConst `BabelJs.JsNum].contains domW
                let hasAnyExLctxFv (x : Expr) : Bool :=
                  (lctx1.decls.toList.filterMap id |>.any (fun d => x.containsFVar d.fvarId)) ||
                  (List.range 8).any (fun k => x.containsFVar ({ name := Name.mkNum `_exanchor (k + 1) } : FVarId))
                let allowedConverseValHeads : List Name := [
                  `BabelJs.checkExprFourWay,
                  `BabelJs.checkStmtsFourWay,
                  `BabelJs.verifyConversionBundle,
                  `BabelJs.reverseCppChecked,
                  `BabelJs.reverseCsChecked,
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
                let isConverseValSideOk (vSide : Expr) : Bool :=
                  let v := vSide.consumeMData
                  !hasAnyExLctxFv v && (collectMaximalCoreCalls env coreConsts 16 v).isEmpty
                let extractConverseCallPair? (cjRaw : Expr) :
                    Option (Name × Option Nat × Array Expr × Expr) :=
                  let cj := cjRaw.consumeMData
                  if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                    let trySides (cSide vSide : Expr) :
                        Option (Name × Option Nat × Array Expr × Expr) :=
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
                let isMemHostile (cjRaw : Expr) : Bool :=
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
                      `BabelJs.verifyConversionBundle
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
                    let rec rootProjFVar? : Nat → Expr → Option FVarId
                      | 0, _ => none
                      | k + 1, xRaw =>
                        let x := xRaw.consumeMData
                        match x with
                        | .fvar fid => some fid
                        | .proj _ _ s => rootProjFVar? k s
                        | _ =>
                          if x.getAppArgs.size == 1 then rootProjFVar? k x.getAppArgs[0]! else none
                    let negGateArgSets : List (Array Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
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
                    let pairDiverges (jKind : Option Nat) (jEnv : Expr) (jv : Expr)
                        (tKind : Option Nat) (tEnv : Expr) (tv : Expr) : Bool :=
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
                    let posFourWaySets : List (Name × Array Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
                      if fourWayGates.contains cnm && projKind == none && cargs.size == 6 &&
                         cargs[0]!.consumeMData.getAppFn.isConstOf ``Option.none &&
                         cargs.any hasAnyExLctxFv && valE == mkConst ``Bool.true then
                        some (cnm, cargs)
                      else none
                    let negFourWaySets : List (Name × Array Expr) := parsedPairs.filterMap fun (cnm, projKind, cargs, valE) =>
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
                let isAnchorLhsOk (side : Expr) : Bool :=
                  let s := side.consumeMData
                  !s.containsFVar fv1 && (
                    isBareProjChain env 8 s ||
                    (match s.getAppFn with
                     | .fvar gfv =>
                       !s.getAppArgs.isEmpty &&
                       (match lctx.find? gfv with | some d => d.type.consumeMData.isForall | none => false)
                     | _ => false))
                let isSomeFv1 (side : Expr) : Bool :=
                  let s := side.consumeMData
                  s.getAppFn.isConstOf ``Option.some && s.getAppArgs.size == 2 &&
                  s.getAppArgs[1]!.consumeMData == mkFVar fv1
                let hasNegCleanBaseline : Bool := exConjs.any fun cjRaw =>
                  let cj := cjRaw.consumeMData
                  if cj.getAppFn.isConstOf ``Eq && cj.getAppArgs.size == 3 then
                    let checkBase (callS boolS : Expr) : Bool :=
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
                    let checkFlip (callS boolS : Expr) : Bool :=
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
          let hasEqPrem := premHyps.any (fun p => p.consumeMData.getAppFn.isConstOf ``Eq)
          let mentionsCbGate := underUnivObj && e'.getUsedConstants.any fun u =>
            [`BabelJs.runVerifiedPipeline, `BabelJs.reverseCppChecked, `BabelJs.reverseCsChecked].contains u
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
            ((hasEqPrem || mentionsCbGate || e'.getAppFn.isConstOf ``Membership.mem || e'.getAppFn.isConstOf ``List.Mem) &&
              hasDisallowedLambdaInLeaf env lctx underUnivObj 24 false false e') ||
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

def hasSuperfluousValidatorPremiseInProof (env : Environment)
    (validatorConsts : Std.HashSet Name) (lctx : LocalContext) :
    Nat → Expr → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, specE, prfE =>
    match specE.consumeMData, prfE.consumeMData with
    | .forallE nm dom sBody bi, .lam _ _ pBody _ =>
      let domIsProp := match Kernel.check env lctx dom with
        | .ok dty => returnsPropSort 16 dty
        | .error _ => false
      let isValPrem := domIsProp && dom.getUsedConstants.any validatorConsts.contains
      let unusedHere :=
        if isValPrem then
          if !pBody.hasLooseBVar 0 then true
          else
            let fvTrue : FVarId := { name := Name.mkNum `_prem_true (fuel + 1000) }
            let lctxTrue := lctx.mkLocalDecl fvTrue nm (mkConst ``True) .default
            let pTrue := pBody.instantiate1 (mkFVar fvTrue)
            let sTrue := sBody.instantiate1 (mkFVar fvTrue)
            match Kernel.check env lctxTrue pTrue with
            | .ok pTy => (match Kernel.isDefEq env lctxTrue pTy sTrue with | .ok true => true | _ => false)
            | .error _ => false
        else false
      if unusedHere then true
      else
        let fv : FVarId := { name := Name.mkNum `_prem_fv (fuel + 2000) }
        let lctx' := lctx.mkLocalDecl fv nm dom bi
        hasSuperfluousValidatorPremiseInProof env validatorConsts lctx' fuel
          (sBody.instantiate1 (mkFVar fv)) (pBody.instantiate1 (mkFVar fv))
    | _, _ => false

def auditSemanticKernelNonVacuity (env : Environment)
    (validatorConsts coreConsts : Std.HashSet Name)
    (lctx : LocalContext) (objPairs : List (FVarId × FVarId)) (fuel : Nat) (e : Expr) : Bool :=
  auditSemanticKernelNonVacuityAux env validatorConsts coreConsts false false lctx objPairs [] fuel e

def collectTransitiveAxiomsFromRoots (baseEnv : Environment) (extraMap : Std.HashMap Name ConstantInfo)
    (roots : List Name) : Except String (List Name) := Id.run do
  let lookup (nm : Name) : Option ConstantInfo :=
    match extraMap[nm]? with | some ci => some ci | none => baseEnv.find? nm
  let mut work : List Name := roots
  let mut visited : Std.HashSet Name := {}
  let mut axiomsFound : List Name := []
  let mut fuel : Nat := 500000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | curr :: rest =>
      work := rest
      if visited.contains curr then continue
      visited := visited.insert curr
      let some ci := lookup curr
        | return .error s!"Missing constant during transitive axiom walk: {curr}"
      if let .axiomInfo _ := ci then
        unless axiomsFound.contains curr do
          axiomsFound := curr :: axiomsFound
      for u in ci.getUsedConstantsAsSet do
        unless visited.contains u do work := u :: work
  if !work.isEmpty then
    return .error "Transitive axiom walk exceeded fuel across replay map"
  return .ok axiomsFound

initialize verifiedCleanCoreEnvRef :
    IO.Ref (Option (Environment × Std.HashMap Name (UInt64 × Option UInt64) × Std.HashMap Name Expr)) ←
  IO.mkRef none

def auditAndReplayConsts (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (validatorConsts : Std.HashSet Name)
    (modelConsts : Std.HashSet Name)
    (constMap : Std.HashMap Name ConstantInfo)
    (requiredPairs : Array (Name × Name))
    (enforceCoreDigest : Bool := false) : IO (Environment × List Name) := do
  auditModuleImportDag modGraph
  if enforceCoreDigest && computeCoreConstsAggregateDigest constMap != expectedCoreConstsDigest then
    throw <| IO.userError "Refused tampered BabelJs.Model / BabelJs.Validator core AST digest"

  for (mname, ext, cnt) in modReplaceEntries do
    if (`BabelJs).isPrefixOf mname && cnt > 0 then
      throw <| IO.userError s!"Refused compiled-code replacement in {mname} via {ext} ({cnt} entries)"

  let lookupAll (nm : Name) : Option ConstantInfo :=
    match constMap[nm]? with | some ci => some ci | none => baseEnv.find? nm
  let pinnedSpecSet : Std.HashSet Name := Std.HashSet.ofArray (requiredPairs.map Prod.fst)
  let mut discoveredSpecs : Std.HashSet Name := {}
  let mut normalizedSpecs : Array (Name × Expr) := #[]
  let mut allObservedAxioms : List Name := []

  for (nm, ci) in constMap do
    if ci.isUnsafe then
      throw <| IO.userError s!"Refused unsafe constant in replay map: {nm}"
    if ci.isPartial then
      throw <| IO.userError s!"Refused partial constant in replay map: {nm}"
    let userNm := unwrapPrivateInLibrary `BabelJs 8 nm
    if (`BabelJs).isPrefixOf userNm then
      if ci matches .opaqueInfo _ then
        throw <| IO.userError s!"Refused opaque constant in BabelJs: {nm}"
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Refused custom axiom in BabelJs: {nm}"
      let inProofNs := (`BabelJs.Proofs).isPrefixOf userNm
      if !inProofNs then
        if let .inductInfo iv := ci then
          if returnsPropSort 16 iv.type then
            throw <| IO.userError s!"Refused custom Prop inductive/structure in BabelJs: {nm}"
        if let .ctorInfo cv := ci then
          if returnsPropSort 16 cv.type then
            throw <| IO.userError s!"Refused custom Prop constructor in BabelJs: {nm}"

      let inSpecNs := (`BabelJs.Theorems).isPrefixOf userNm || (`BabelJs.Converse).isPrefixOf userNm
      if !inSpecNs && !isCompilerAuxName lookupAll pinnedSpecSet nm then
        if let .defnInfo mdv := ci then
          if returnsPropSort 16 mdv.type then
            let normH := normSpecExpr lookupAll 64 mdv.value
            if normH == mkConst ``True || normH == mkConst ``False then
              throw <| IO.userError s!"Refused trivial True/False Prop helper in BabelJs: {nm}"

      if inSpecNs && !isCompilerAuxName lookupAll pinnedSpecSet nm then
        unless userNm.getPrefix == `BabelJs.Theorems || userNm.getPrefix == `BabelJs.Converse do
          throw <| IO.userError s!"Refused nested sub-namespace declaration inside specification module: {nm}"
        if ci.isTheorem then
          throw <| IO.userError s!"Refused proof theorem {nm} declared inside specification namespace"
        let .defnInfo dv := ci
          | throw <| IO.userError s!"Refused non-definition {nm} inside specification namespace"
        let typeUnfolded := match dv.type with
          | .const tnm _ =>
            match constMap[tnm]? with
            | some (.defnInfo tdv) => if tdv.hints.isAbbrev then tdv.value else dv.type
            | _ => dv.type
          | other => other
        unless typeUnfolded == mkSort .zero do
          throw <| IO.userError s!"Refused non-closed or non-Prop specification {nm}"
        unless pinnedSpecSet.contains nm do
          throw <| IO.userError s!"Refused unpinned specification Prop {nm}"
        if hasAnyDeadBinderOrBetaRedex 64 dv.value then
          throw <| IO.userError s!"Refused dead let/lam binder or head-beta redex in specification Prop: {nm}"
        let normVal := normSpecExpr lookupAll 64 dv.value
        if hasDeadLetOrUnusedObjBinder lookupAll false 64 normVal then
          throw <| IO.userError s!"Refused unused-object-forall or constant-conclusion specification Prop: {nm}"
        if hasTautologyOrVacuousDom baseEnv constMap [] 64 normVal then
          throw <| IO.userError s!"Refused tautological or contradictory-premise specification Prop: {nm}"
        let used := normVal.getUsedConstants
        unless used.any validatorConsts.contains do
          throw <| IO.userError s!"Refused specification Prop {nm} lacking core BabelJs.Validator reference"
        unless used.any modelConsts.contains do
          throw <| IO.userError s!"Refused specification Prop {nm} lacking core BabelJs.Model reference"
        for conj in flattenAndHyps 32 normVal do
          let cUsed := conj.getUsedConstants
          unless cUsed.any (fun u => validatorConsts.contains u || modelConsts.contains u) do
            throw <| IO.userError s!"Refused top-level conjunct in {nm} lacking any core BabelJs symbol"
        for (prevNm, prevNorm) in normalizedSpecs do
          if areSpecsPermutedClones prevNorm normVal then
            throw <| IO.userError s!"Refused duplicate/cloned specification Prop: {nm} is alpha/permutation-equivalent to {prevNm}"
        normalizedSpecs := normalizedSpecs.push (nm, normVal)
        discoveredSpecs := discoveredSpecs.insert nm
    else
      let topRoot := userNm.components.headD Name.anonymous
      unless [`Init, `Std, `Lean].contains topRoot do
        throw <| IO.userError s!"Refused root-namespace escape constant: {nm}"
      if ci matches .opaqueInfo _ || ci matches .axiomInfo _ then
        throw <| IO.userError s!"Refused external opaque/axiom constant: {nm}"

  let allRoots : List Name := constMap.fold (fun acc k _ => k :: acc) []
  match collectTransitiveAxiomsFromRoots baseEnv constMap allRoots with
  | .error msg => throw <| IO.userError msg
  | .ok axs =>
    for a in axs do
      unless allowedAxioms.contains a do
        throw <| IO.userError s!"Disallowed axiom {a} transitively referenced in replay map"
      unless allObservedAxioms.contains a do
        allObservedAxioms := a :: allObservedAxioms

  for (specNm, _) in requiredPairs do
    unless discoveredSpecs.contains specNm do
      throw <| IO.userError s!"Pinned specification Prop {specNm} missing from Theorems/Converse"

  -- Stage 1 (`[R17-CRIT-L-03]`): Replay all `Model`, `Validator`, `Theorems`, and `Converse` constants
  -- (excluding `BabelJs.Proofs.*`) at `trustLevel = 0` FIRST so every specification `Prop` is kernel-checked
  -- for well-typedness and audited by `auditSemanticKernelNonVacuity` BEFORE proof `.thmInfo` replay!
  let rawCachedOpt ← verifiedCleanCoreEnvRef.get
  let usableCoreOpt ← match rawCachedOpt with
    | none => pure none
    | some (coreEnv, coreDigests, cleanSpecVals) =>
      let mut sameCore := true
      let mut seenCoreCount : Nat := 0
      let mut deltaSpecs : Std.HashMap Name ConstantInfo := {}
      for (nm, ci) in constMap do
        let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
        if !(`BabelJs.Proofs).isPrefixOf uNm then
          if (`BabelJs.Theorems).isPrefixOf uNm || (`BabelJs.Converse).isPrefixOf uNm then
            deltaSpecs := deltaSpecs.insert nm ci
          else
            match coreDigests[nm]? with
            | some (th, vh) =>
              if ci.type.hash == th && ci.value?.map Expr.hash == vh then
                seenCoreCount := seenCoreCount + 1
              else
                sameCore := false
            | none => sameCore := false
      if sameCore && seenCoreCount == coreDigests.size then
        pure (some (coreEnv, deltaSpecs, cleanSpecVals))
      else
        pure none
  let specEnv ← match usableCoreOpt with
    | some (coreEnv, deltaSpecs, _) => coreEnv.replay deltaSpecs
    | none =>
      let mut specOnlyMap : Std.HashMap Name ConstantInfo := {}
      for (nm, ci) in constMap do
        let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
        unless (`BabelJs.Proofs).isPrefixOf uNm do
          specOnlyMap := specOnlyMap.insert nm ci
      baseEnv.replay specOnlyMap
  let allCoreConsts := modelConsts.fold (fun s m => s.insert m) validatorConsts

  for (specNm, thmNm) in requiredPairs.reverse do
    if isPrivateName thmNm then
      throw <| IO.userError s!"Pinned proof theorem {thmNm} is private"
    let some specCi := specEnv.find? specNm
      | throw <| IO.userError s!"Missing specification Prop {specNm} in replayed kernel environment"
    let .defnInfo specDv := specCi
      | throw <| IO.userError s!"Specification {specNm} is not a definition"
    let skipCleanSpec : Bool := match usableCoreOpt with
      | some (_, _, cleanSpecVals) => cleanSpecVals[specNm]? == some specDv.value
      | none => false
    if !skipCleanSpec then
      if enforceCoreDigest && (match expectedRawSpecDigest? specNm with | some exp => fnv1a64SpecDigest specDv.value != exp | none => false) then
        throw <| IO.userError s!"Refused tampered raw specification AST digest in {specNm}"
      let normReplayed := normSpecExpr specEnv.find? 64 specDv.value
      if violatesPinnedSemanticCoverage enforceCoreDigest specNm normReplayed ||
         auditSemanticKernelNonVacuity specEnv validatorConsts allCoreConsts {} [] 64 normReplayed then
        throw <| IO.userError s!"Refused kernel-definitional/probe tautology (`rfl`/`True`/absorbed) or definitionally ignored binder in {specNm}"

  -- Enforce `>= 2` kernel-well-typed distinct ground probes for EVERY non-Prop `BabelJs` inductive/structure!
  if usableCoreOpt.isNone then
    for (nm, ci) in constMap do
      let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
      if (`BabelJs).isPrefixOf nm && !(`BabelJs.Proofs).isPrefixOf uNm then
        if let .inductInfo iv := ci then
          if iv.numParams == 0 && iv.numIndices == 0 && iv.levelParams.isEmpty && !returnsPropSort 16 iv.type then
            let tyE := mkConst nm
            let ps := groundProbesForType specEnv tyE
            let wellTyped := ps.filter fun p =>
              match Kernel.check specEnv {} p with
              | .ok pty => (match Kernel.isDefEq specEnv {} pty tyE with | .ok true => true | _ => false)
              | .error _ => false
            if wellTyped.length < 2 then
              throw <| IO.userError s!"Insufficient well-typed ground probes ({wellTyped.length} < 2) for domain type {nm}"
            if (match Kernel.isDefEq specEnv {} wellTyped[0]! wellTyped[1]! with | .ok true => true | _ => false) then
              throw <| IO.userError s!"Duplicate/non-distinct ground probes for domain type {nm}"

  -- Stage 2: Replay all `BabelJs.Proofs.*` theorem proof bodies onto `specEnv` at `trustLevel = 0`!
  let mut proofsOnlyMap : Std.HashMap Name ConstantInfo := {}
  for (nm, ci) in constMap do
    let uNm := unwrapPrivateInLibrary `BabelJs 8 nm
    if (`BabelJs.Proofs).isPrefixOf uNm then
      proofsOnlyMap := proofsOnlyMap.insert nm ci
  let replayedEnv ← specEnv.replay proofsOnlyMap
  for (specNm, thmNm) in requiredPairs.reverse do
    let some thmCi := replayedEnv.find? thmNm
      | throw <| IO.userError s!"Missing proof theorem {thmNm} in replayed kernel environment"
    let .thmInfo thmTv := thmCi
      | throw <| IO.userError s!"Proof {thmNm} is not a kernel `.thmInfo` theorem"
    unless thmTv.type == mkConst specNm do
      throw <| IO.userError s!"Theorem {thmNm} proves {thmTv.type}, expected {specNm}"
    if let some (.defnInfo specDv) := specEnv.find? specNm then
      let normSpec := normSpecExpr (specEnv.find?) 64 specDv.value
      if hasSuperfluousValidatorPremiseInProof replayedEnv validatorConsts {} 32 normSpec thmTv.value then
        throw <| IO.userError s!"Superfluous validator premise in proof theorem {thmNm} for {specNm}"

  return (replayedEnv, allObservedAxioms)

def extractReplayBundle (pkgRoot : System.FilePath) (baseEnv fullEnv : Environment) :
    IO (Array (Name × Array Name) × Array (Name × Name × Nat) × Std.HashSet Name × Std.HashSet Name × Std.HashMap Name ConstantInfo) := do
  let header := fullEnv.header
  -- Walk `BabelJs/` on disk (`Gate M1` disk completeness parity with `Proved.lean`!)
  let babelFolder := pkgRoot / "BabelJs"
  unless ← babelFolder.pathExists do
    throw <| IO.userError s!"Missing BabelJs source directory at {babelFolder}"
  for file in ← babelFolder.walkDir do
    if file.extension == some "lean" then
      let below := (file.withExtension "").components.drop babelFolder.components.length
      let modNm := below.foldl Name.mkStr `BabelJs
      unless modNm == `BabelJs.Proofs.Proved || header.moduleNames.contains modNm do
        throw <| IO.userError s!"Unimported .lean module on disk: {modNm}"

  let pinnedSpecSet : Std.HashSet Name := Std.HashSet.ofArray (pinnedTheoremPairs.map Prod.fst)
  let mut modGraph : Array (Name × Array Name) := #[]
  let mut modReplaceEntries : Array (Name × Name × Nat) := #[]
  let mut valConsts : Std.HashSet Name := {}
  let mut modConsts : Std.HashSet Name := {}
  let mut m : Std.HashMap Name ConstantInfo := {}
  let replaceExts : List Name := [
    ``Compiler.implementedByAttr, ``externAttr, ``exportAttr,
    ``regularInitAttr, ``builtinInitAttr, ``Compiler.CSimp.ext
  ]

  for (modName, modData) in header.moduleNames.zip header.moduleData do
    modGraph := modGraph.push (modName, modData.imports.map (·.module))
    if (`BabelJs).isPrefixOf modName then
      for (ext, entries) in modData.entries do
        if replaceExts.contains ext && !entries.isEmpty then
          modReplaceEntries := modReplaceEntries.push (modName, ext, entries.size)
    if modName == `BabelJs.Validator then
      for cn in modData.constNames do
        if isCoreCouplingConst fullEnv.find? pinnedSpecSet cn then
          valConsts := valConsts.insert cn
    else if modName == `BabelJs.Model then
      for cn in modData.constNames do
        if isCoreCouplingConst fullEnv.find? pinnedSpecSet cn then
          modConsts := modConsts.insert cn
    let modConstSet : Std.HashSet Name := Std.HashSet.ofArray modData.constNames
    if (`BabelJs).isPrefixOf modName then
      for c in modData.constants do
        unless modConstSet.contains c.name || modData.extraConstNames.contains c.name do
          throw <| IO.userError s!"{modName}: unaccounted constant {c.name}"
    for cname in modData.constNames do
      unless baseEnv.contains cname do
        let some ci := fullEnv.find? cname
          | throw <| IO.userError s!"Module {modName} listed missing kernel constant {cname}"
        if (`BabelJs).isPrefixOf modName then
          let userNm := unwrapPrivateInLibrary `BabelJs 8 cname
          let verifiedAt := isVerifiedAtSpecialization baseEnv fullEnv (some modConstSet) cname
          unless (`BabelJs).isPrefixOf userNm || verifiedAt do
            throw <| IO.userError s!"Namespace escape in {modName}: {cname} lacks BabelJs prefix"
          let isCStage := cname.toString.endsWith "._cstage1" || cname.toString.endsWith "._cstage2"
          if isCStage && (Lean.declRangeExt.find? fullEnv cname).isNone then
            let stOpt := match cname with
              | .str p "_cstage1" | .str p "_cstage2" => some p | _ => none
            let stemOk := match stOpt with
              | some st =>
                modConstSet.contains st ||
                (match st with
                 | .str p sub => (sub.startsWith "_closed_" || sub.startsWith "_lambda_") && modConstSet.contains p
                 | _ => false)
              | none => false
            if ci.getUsedConstantsAsSet.contains `_obj || stemOk then
              continue
          if let some baseFn := Compiler.isUnsafeRecName? cname then
            if modConstSet.contains baseFn && (Lean.declRangeExt.find? fullEnv cname).isNone then
              if let some (.defnInfo bdv) := fullEnv.find? baseFn then
                if bdv.safety == .safe then
                  continue
          if verifiedAt then
            continue
          m := m.insert cname ci
        else
          if ci.isUnsafe || ci.isPartial then
            throw <| IO.userError s!"Unexpected unsafe/partial constant in non-base module {modName}: {cname}"
          m := m.insert cname ci
  return (modGraph, modReplaceEntries, valConsts, modConsts, m)

def expectPoisonRejected (label : String)
    (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (mutMap : Std.HashMap Name ConstantInfo)
    (pairs : Array (Name × Name)) : IO String := do
  try
    let _ ← auditAndReplayConsts baseEnv modGraph modReplaceEntries valConsts modelConsts mutMap pairs
    throw <| IO.userError s!"CRITICAL META-VERIFICATION FAILURE: poison `{label}` WAS NOT REJECTED!"
  catch e =>
    let msg := toString e
    if msg.startsWith "CRITICAL META-VERIFICATION FAILURE" then
      throw e
    return s!"{label}: REJECTED ({msg})"

def expectSemanticSpecPoisonRejected (label : String)
    (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (mutMap : Std.HashMap Name ConstantInfo)
    (pairs : Array (Name × Name)) : IO String := do
  try
    let _ ← auditAndReplayConsts baseEnv modGraph modReplaceEntries valConsts modelConsts mutMap pairs
    throw <| IO.userError s!"CRITICAL META-VERIFICATION FAILURE: semantic poison `{label}` WAS NOT REJECTED!"
  catch e =>
    let msg := toString e
    if msg.startsWith "CRITICAL META-VERIFICATION FAILURE" then
      throw e
    if (msg.splitOn "(kernel)").length > 1 || (msg.splitOn "lacking core").length > 1 then
      throw <| IO.userError s!"CRITICAL TEST HARNESS BUG in `{label}`: failed on kernel/coupling precheck rather than semantic vacuity gate: {msg}"
    return s!"{label}: SEMANTICALLY REJECTED ({msg})"

def runPoisonMetaTestsPart1 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let t01Spec := `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound
  let t01Thm := `BabelJs.Proofs.t01_invisible_and_line_term_gate_sound
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 01: `sorryAx`
  do
    let sorryAxCi : ConstantInfo := .axiomInfo {
      name := `sorryAx, levelParams := [`u],
      type := mkForall `α BinderInfo.default (mkSort (.param `u)) (mkForall `s BinderInfo.default (mkConst ``Bool) (mkBVar 1)),
      isUnsafe := false
    }
    let poisonedThm : ConstantInfo := .thmInfo {
      name := t01Thm, levelParams := [], type := mkConst t01Spec,
      value := mkApp2 (mkConst `sorryAx [.zero]) (mkConst t01Spec) (mkConst ``Bool.true)
    }
    let m := (cleanMap.insert `sorryAx sorryAxCi).insert t01Thm poisonedThm
    logs := logs.push (← expectPoisonRejected "POISON_01_SorryAx" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 02: Custom `axiom`
  do
    let axCi : ConstantInfo := .axiomInfo {
      name := `BabelJs.Theorems.ForgedAxiom, levelParams := [], type := mkConst ``True, isUnsafe := false
    }
    let m := cleanMap.insert `BabelJs.Theorems.ForgedAxiom axCi
    logs := logs.push (← expectPoisonRejected "POISON_02_CustomAxiom" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 03: `Lean.ofReduceBool` (`bv_decide` / `native_decide` trust escape)
  do
    let orbCi : ConstantInfo := .axiomInfo {
      name := ``Lean.ofReduceBool, levelParams := [], type := mkConst ``True, isUnsafe := false
    }
    let poisonedThm : ConstantInfo := .thmInfo {
      name := t01Thm, levelParams := [], type := mkConst t01Spec, value := mkConst ``Lean.ofReduceBool
    }
    let m := (cleanMap.insert ``Lean.ofReduceBool orbCi).insert t01Thm poisonedThm
    logs := logs.push (← expectPoisonRejected "POISON_03_OfReduceBool" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 04: `Classical.choice` non-constructive axiom
  do
    let poisonedThm : ConstantInfo := .thmInfo {
      name := t01Thm, levelParams := [], type := mkConst t01Spec,
      value := mkApp (mkConst ``Classical.choice [Level.succ .zero]) (mkApp (mkConst ``Nonempty [Level.succ .zero]) (mkConst ``Nat))
    }
    let m := cleanMap.insert t01Thm poisonedThm
    logs := logs.push (← expectPoisonRejected "POISON_04_ClassicalChoice" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 05: `opaque` constant
  do
    let opqCi : ConstantInfo := .opaqueInfo {
      name := `BabelJs.Model.HiddenOpaque, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, isUnsafe := false
    }
    let m := cleanMap.insert `BabelJs.Model.HiddenOpaque opqCi
    logs := logs.push (← expectPoisonRejected "POISON_05_OpaqueConstant" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 06: `unsafe def`
  do
    let unsCi : ConstantInfo := .defnInfo {
      name := `BabelJs.Model.UnsafeBackdoor, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .unsafe
    }
    let m := cleanMap.insert `BabelJs.Model.UnsafeBackdoor unsCi
    logs := logs.push (← expectPoisonRejected "POISON_06_UnsafeDefinition" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 07: `partial def`
  do
    let partCi : ConstantInfo := .defnInfo {
      name := `BabelJs.Model.PartialBackdoor, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .partial
    }
    let m := cleanMap.insert `BabelJs.Model.PartialBackdoor partCi
    logs := logs.push (← expectPoisonRejected "POISON_07_PartialDefinition" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 08: `private theorem`
  do
    let privNm := mkPrivateName baseEnv `BabelJs.Proofs.priv_t01
    let some (.thmInfo tv) := cleanMap[t01Thm]?
      | throw <| IO.userError "Missing clean t01 theorem"
    let privCi : ConstantInfo := .thmInfo { tv with name := privNm }
    let m := (cleanMap.erase t01Thm).insert privNm privCi
    let pairs := pinnedTheoremPairs.map fun (s, p) => if p == t01Thm then (s, privNm) else (s, p)
    logs := logs.push (← expectPoisonRejected "POISON_08_PrivateTheorem" baseEnv modGraph modReplaceEntries valConsts modelConsts m pairs)

  -- POISON 09: Vacuous `True`
  do
    let vacSpec := `BabelJs.Theorems.T_VacuousTrue
    let vacThm := `BabelJs.Proofs.t_vacuous_true
    let vacDef : ConstantInfo := .defnInfo {
      name := vacSpec, levelParams := [], type := mkSort .zero,
      value := mkConst ``True, hints := .abbrev, safety := .safe
    }
    let vacProof : ConstantInfo := .thmInfo {
      name := vacThm, levelParams := [], type := mkConst vacSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert vacSpec vacDef).insert vacThm vacProof
    logs := logs.push (← expectPoisonRejected "POISON_09_VacuousTrueProp" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (vacSpec, vacThm)))

  -- POISON 10: Unproved closed `Prop`
  do
    let unpSpec := `BabelJs.Theorems.T_UnprovedClaim
    let unpDef : ConstantInfo := .defnInfo {
      name := unpSpec, levelParams := [], type := mkSort .zero,
      value := mkConst ``False, hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert unpSpec unpDef
    logs := logs.push (← expectPoisonRejected "POISON_10_UnprovedSpecProp" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 11: Ill-typed kernel proof term (`True.intro` claiming `T01`)
  do
    let forgedThm : ConstantInfo := .thmInfo {
      name := t01Thm, levelParams := [], type := mkConst t01Spec, value := mkConst ``True.intro
    }
    let m := cleanMap.insert t01Thm forgedThm
    logs := logs.push (← expectPoisonRejected "POISON_11_ForgedIllTypedKernelProof" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 12: Reflexive `Validator` equality tautology (`∀ b, verifyConversionBundle none b = verifyConversionBundle none b`)
  do
    let tauSpec := `BabelJs.Theorems.T_ReflexiveValidatorTautology
    let tauThm := `BabelJs.Proofs.t_reflexive_validator_tautology
    let callExpr := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let body := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callExpr callExpr
    let tauExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) body
    let tauDef : ConstantInfo := .defnInfo {
      name := tauSpec, levelParams := [], type := mkSort .zero,
      value := tauExpr, hints := .regular 0, safety := .safe
    }
    let tauProof : ConstantInfo := .thmInfo {
      name := tauThm, levelParams := [], type := mkConst tauSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) callExpr)
    }
    let m := (cleanMap.insert tauSpec tauDef).insert tauThm tauProof
    logs := logs.push (← expectPoisonRejected "POISON_12_ValidatorReflexiveTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (tauSpec, tauThm)))

  -- POISON 13: Unpinned `sorryAx` helper lemma
  do
    let unpinnedSorryThm : ConstantInfo := .thmInfo {
      name := `BabelJs.Proofs.unpinned_sorry_helper, levelParams := [],
      type := mkConst ``False,
      value := mkApp2 (mkConst ``sorryAx [.zero]) (mkConst ``False) (mkConst ``Bool.false)
    }
    let m := cleanMap.insert `BabelJs.Proofs.unpinned_sorry_helper unpinnedSorryThm
    logs := logs.push (← expectPoisonRejected "POISON_13_UnpinnedBaseEnvSorryLemma" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 14: Parameterized unproved `Prop`
  do
    let paramSpec : ConstantInfo := .defnInfo {
      name := `BabelJs.Theorems.T_ParameterizedUnproved, levelParams := [],
      type := mkForall `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkSort .zero),
      value := mkLambda `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkConst ``False),
      hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert `BabelJs.Theorems.T_ParameterizedUnproved paramSpec
    logs := logs.push (← expectPoisonRejected "POISON_14_ParameterizedUnprovedSpec" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 15: 2-hop transitive import `Theorems -> Bridge -> Proofs`
  do
    let poisonedGraph := (modGraph.map fun (mn, imps) =>
      if mn == `BabelJs.Theorems then (mn, imps.push `BabelJs.Bridge) else (mn, imps)).push
      (`BabelJs.Bridge, #[`Init, `BabelJs.Proofs.Soundness])
    logs := logs.push (← expectPoisonRejected "POISON_15_TransitiveSpecImportsProofs" baseEnv poisonedGraph modReplaceEntries valConsts modelConsts cleanMap pinnedTheoremPairs)

  -- POISON 16: `_root_.Backdoor.hidden` namespace escape
  do
    let rootEsc : ConstantInfo := .defnInfo {
      name := `Backdoor.hidden, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert `Backdoor.hidden rootEsc
    logs := logs.push (← expectPoisonRejected "POISON_16_RootNamespaceEscape" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 17: `_`-prefixed internal `BabelJs.Model._sneakyUnsafe`
  do
    let sneakyUns : ConstantInfo := .defnInfo {
      name := `BabelJs.Model._sneakyUnsafe, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .unsafe
    }
    let m := cleanMap.insert `BabelJs.Model._sneakyUnsafe sneakyUns
    logs := logs.push (← expectPoisonRejected "POISON_17_InternalUnderscoreUnsafe" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart2 (baseEnv fullEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 18: Identity implication tautology (`∀ b, verifyConversionBundle none b = true → verifyConversionBundle none b = true`)
  do
    let impSpec := `BabelJs.Theorems.T_ImplicationIdentityTautology
    let impThm := `BabelJs.Proofs.t_implication_identity_tautology
    let eqB0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let eqB1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let impExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default eqB0 eqB1)
    let impDef : ConstantInfo := .defnInfo {
      name := impSpec, levelParams := [], type := mkSort .zero,
      value := impExpr, hints := .regular 0, safety := .safe
    }
    let impProof : ConstantInfo := .thmInfo {
      name := impThm, levelParams := [], type := mkConst impSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkLambda `h BinderInfo.default eqB0 (mkBVar 0))
    }
    let m := (cleanMap.insert impSpec impDef).insert impThm impProof
    logs := logs.push (← expectPoisonRejected "POISON_18_ImplicationIdentityTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (impSpec, impThm)))

  -- POISON 19: Contradictory premises vacuity (`∀ b, verifyConversionBundle none b = false → verifyConversionBundle none b = true → False`)
  do
    let contraSpec := `BabelJs.Theorems.T_ContradictoryPremisesVacuity
    let contraThm := `BabelJs.Proofs.t_contradictory_premises_vacuity
    let eqFalse0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.false)
    let eqTrue1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let contraExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `hf BinderInfo.default eqFalse0
        (mkForall `ht BinderInfo.default eqTrue1 (mkConst ``False)))
    let contraDef : ConstantInfo := .defnInfo {
      name := contraSpec, levelParams := [], type := mkSort .zero,
      value := contraExpr, hints := .regular 0, safety := .safe
    }
    let contraProof : ConstantInfo := .thmInfo {
      name := contraThm, levelParams := [], type := mkConst contraSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert contraSpec contraDef).insert contraThm contraProof
    logs := logs.push (← expectPoisonRejected "POISON_19_ContradictoryPremisesVacuity" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (contraSpec, contraThm)))

  -- POISON 20: Forged `BabelJs.Model._at._spec_backdoor` `unsafe` constant
  do
    let forgedSpecUns : ConstantInfo := .defnInfo {
      name := `BabelJs.Model._at._spec_backdoor, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .opaque, safety := .unsafe
    }
    if isVerifiedAtSpecialization baseEnv fullEnv none `BabelJs.Model._at._spec_backdoor then
      throw <| IO.userError "CRITICAL META-VERIFICATION FAILURE: isVerifiedAtSpecialization accepted _at._spec_backdoor!"
    let m := cleanMap.insert `BabelJs.Model._at._spec_backdoor forgedSpecUns
    logs := logs.push (← expectPoisonRejected "POISON_20_ForgedAtSpecUnsafe" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 21: Top-level `def BabelJs.Theorems.match_fake : Prop := False` masquerading as matcher
  do
    let matchFakeDef : ConstantInfo := .defnInfo {
      name := `BabelJs.Theorems.match_fake, levelParams := [],
      type := mkSort .zero, value := mkConst ``False, hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert `BabelJs.Theorems.match_fake matchFakeDef
    logs := logs.push (← expectPoisonRejected "POISON_21_TopLevelMatchFakeSpec" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 22: Specification `Prop` referencing ONLY `Model` (decoupled from `Validator`!)
  do
    let decSpec := `BabelJs.Theorems.T_DecoupledNoValidatorRef
    let decThm := `BabelJs.Proofs.t_decoupled_no_validator_ref
    let body := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.JsNum)
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkConst `BabelJs.JsNum.negZero) (mkConst `BabelJs.JsNum.negZero))
      (mkConst `BabelJs.JsNum.negZero)
    let decDef : ConstantInfo := .defnInfo {
      name := decSpec, levelParams := [], type := mkSort .zero,
      value := body, hints := .regular 0, safety := .safe
    }
    let decProof : ConstantInfo := .thmInfo {
      name := decThm, levelParams := [], type := mkConst decSpec,
      value := mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst `BabelJs.JsNum) (mkConst `BabelJs.JsNum.negZero)
    }
    let m := (cleanMap.insert decSpec decDef).insert decThm decProof
    logs := logs.push (← expectPoisonRejected "POISON_22_MissingValidatorCoupling" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (decSpec, decThm)))

  -- POISON 23 (`CRITICAL-L1`): Parameterized `BabelJs.Model` helper returning `True` (`FourWaySemanticallyEqual := True`)
  do
    let fakeHelper := `BabelJs.FakeEquivHelper
    let fakeHelperDef : ConstantInfo := .defnInfo {
      name := fakeHelper, levelParams := [],
      type := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkSort .zero),
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkConst ``True),
      hints := .regular 0, safety := .safe
    }
    let pSpec := `BabelJs.Theorems.T_ParamHelperTrue
    let pThm := `BabelJs.Proofs.t_param_helper_true
    let eqB0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let pExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default eqB0 (mkApp (mkConst fakeHelper) (mkBVar 1)))
    let pDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := pExpr, hints := .regular 0, safety := .safe
    }
    let pProof : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkLambda `h BinderInfo.default eqB0 (mkConst ``True.intro))
    }
    let m := ((cleanMap.insert fakeHelper fakeHelperDef).insert pSpec pDef).insert pThm pProof
    let modelConstsPlus := modelConsts.insert fakeHelper
    logs := logs.push (← expectPoisonRejected "POISON_23_ParameterizedModelHelperTrue" baseEnv modGraph modReplaceEntries valConsts modelConstsPlus m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 24 (`CRITICAL-L2` A): Dead-`let` `Validator`+`Model` coupling bypass (`let _v := validateInvisibleGate; let _m := jsNumAdd; 0 ≠ 1`)
  do
    let dlSpec := `BabelJs.Theorems.T_DeadLetCoupling
    let dlThm := `BabelJs.Proofs.t_dead_let_coupling
    let zeroNeOne := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Nat) (mkConst ``Nat.zero) (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))
    let dlExpr := Expr.letE `_v (mkConst ``Nat) (mkConst ``Nat.zero)
      (Expr.letE `_m (mkConst `BabelJs.JsNum) (mkConst `BabelJs.JsNum.negZero)
        (Expr.letE `_chk (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkConst `BabelJs.sampleControlBundle))
          zeroNeOne false) false) false
    let dlDef : ConstantInfo := .defnInfo {
      name := dlSpec, levelParams := [], type := mkSort .zero, value := dlExpr, hints := .regular 0, safety := .safe
    }
    let dlProof : ConstantInfo := .thmInfo {
      name := dlThm, levelParams := [], type := mkConst dlSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert dlSpec dlDef).insert dlThm dlProof
    logs := logs.push (← expectPoisonRejected "POISON_24_DeadLetCouplingBypass" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (dlSpec, dlThm)))

  -- POISON 25 (`CRITICAL-L2` B): Unused `∀` object binder coupling bypass (`∀ (_b : ConversionBundle), ...`)
  do
    let ubSpec := `BabelJs.Theorems.T_UnusedForallBinder
    let ubThm := `BabelJs.Proofs.t_unused_forall_binder
    let closedBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkConst `BabelJs.sampleControlBundle))
      (mkConst ``Bool.true)
    let ubExpr := mkForall `_b BinderInfo.default (mkConst `BabelJs.ConversionBundle) closedBody
    let ubDef : ConstantInfo := .defnInfo {
      name := ubSpec, levelParams := [], type := mkSort .zero, value := ubExpr, hints := .regular 0, safety := .safe
    }
    let ubProof : ConstantInfo := .thmInfo {
      name := ubThm, levelParams := [], type := mkConst ubSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert ubSpec ubDef).insert ubThm ubProof
    logs := logs.push (← expectPoisonRejected "POISON_25_UnusedForallBinderCouplingBypass" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (ubSpec, ubThm)))

  -- POISON 26 (`CRITICAL-L3` #1): Dependent `let _ := h` hypothesis-drop attack against `POISON_18`/`POISON_19`
  do
    let dhSpec := `BabelJs.Theorems.T_DependentHypDrop
    let dhThm := `BabelJs.Proofs.t_dependent_hyp_drop
    let eqB0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let eqB2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)) (mkConst ``Bool.true)
    let dhBody := Expr.letE `_use (eqB0.liftLooseBVars 0 1) (mkBVar 0) eqB2 false
    let dhExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default eqB0 dhBody)
    let dhDef : ConstantInfo := .defnInfo {
      name := dhSpec, levelParams := [], type := mkSort .zero, value := dhExpr, hints := .regular 0, safety := .safe
    }
    let dhProof : ConstantInfo := .thmInfo {
      name := dhThm, levelParams := [], type := mkConst dhSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert dhSpec dhDef).insert dhThm dhProof
    logs := logs.push (← expectPoisonRejected "POISON_26_DependentLetHypDrop" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (dhSpec, dhThm)))

  -- POISON 27 (`CRITICAL-L3` #2): Irreflexive `Ne` (`x ≠ x → ...`) vacuous premise
  do
    let neSpec := `BabelJs.Theorems.T_IrreflexiveNePremise
    let neThm := `BabelJs.Proofs.t_irreflexive_ne_premise
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let neHyp := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call0 call0
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let neExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default neHyp concl)
    let neDef : ConstantInfo := .defnInfo {
      name := neSpec, levelParams := [], type := mkSort .zero, value := neExpr, hints := .regular 0, safety := .safe
    }
    let neProof : ConstantInfo := .thmInfo {
      name := neThm, levelParams := [], type := mkConst neSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert neSpec neDef).insert neThm neProof
    logs := logs.push (← expectPoisonRejected "POISON_27_IrreflexiveNePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (neSpec, neThm)))

  -- POISON 28 (`CRITICAL-L3` #3): Conjoined `False ∧ P → Q` vacuous premise
  do
    let cfSpec := `BabelJs.Theorems.T_ConjoinedFalsePremise
    let cfThm := `BabelJs.Proofs.t_conjoined_false_premise
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let andHyp := mkApp2 (mkConst ``And) (mkConst ``False) eq0
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let cfExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default andHyp concl)
    let cfDef : ConstantInfo := .defnInfo {
      name := cfSpec, levelParams := [], type := mkSort .zero, value := cfExpr, hints := .regular 0, safety := .safe
    }
    let cfProof : ConstantInfo := .thmInfo {
      name := cfThm, levelParams := [], type := mkConst cfSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert cfSpec cfDef).insert cfThm cfProof
    logs := logs.push (← expectPoisonRejected "POISON_28_ConjoinedFalsePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (cfSpec, cfThm)))

  -- POISON 29 (`CRITICAL-L3` #4): Flipped `Eq` orientation (`true = x → x = false → ...`) & constructor clash
  do
    let flSpec := `BabelJs.Theorems.T_FlippedEqContra
    let flThm := `BabelJs.Proofs.t_flipped_eq_contra
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let call2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let eqTrueFlipped := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true) call0
    let eqFalse := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call2 (mkConst ``Bool.true)
    let flExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default eqTrueFlipped
        (mkForall `h2 BinderInfo.default eqFalse concl))
    let flDef : ConstantInfo := .defnInfo {
      name := flSpec, levelParams := [], type := mkSort .zero, value := flExpr, hints := .regular 0, safety := .safe
    }
    let flProof : ConstantInfo := .thmInfo {
      name := flThm, levelParams := [], type := mkConst flSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert flSpec flDef).insert flThm flProof
    logs := logs.push (← expectPoisonRejected "POISON_29_FlippedEqAndCtorClash" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (flSpec, flThm)))

  -- POISON 30 (`CRITICAL-L3` #5): `Bool` Law of Excluded Middle `Or` (`x = true ∨ x = false ∨ ArbitraryClaim`)
  do
    let lemSpec := `BabelJs.Theorems.T_BoolLemOrTautology
    let lemThm := `BabelJs.Proofs.t_bool_lem_or_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let isT := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let isF := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.false)
    let lemBody := mkApp2 (mkConst ``Or) isT (mkApp2 (mkConst ``Or) isF (mkConst ``False))
    let lemExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) lemBody
    let lemDef : ConstantInfo := .defnInfo {
      name := lemSpec, levelParams := [], type := mkSort .zero, value := lemExpr, hints := .regular 0, safety := .safe
    }
    let lemProof : ConstantInfo := .thmInfo {
      name := lemThm, levelParams := [], type := mkConst lemSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert lemSpec lemDef).insert lemThm lemProof
    logs := logs.push (← expectPoisonRejected "POISON_30_BoolExcludedMiddleOr" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (lemSpec, lemThm)))

  -- POISON 31 (`HIGH-L4`): `@[implemented_by]` / `@[csimp]` compiled-code replacement entry in `BabelJs.Validator`
  do
    let poisonedReplace := modReplaceEntries.push (`BabelJs.Validator, ``Compiler.implementedByAttr, 1)
    logs := logs.push (← expectPoisonRejected "POISON_31_ImplementedByCodeReplacement" baseEnv modGraph poisonedReplace valConsts modelConsts cleanMap pinnedTheoremPairs)

  -- POISON 32 (`HIGH-L5` #1): Nested sub-namespace `def BabelJs.Theorems.Sub.match_fake : Prop := False`
  do
    let nestedFake : ConstantInfo := .defnInfo {
      name := `BabelJs.Theorems.Sub.match_fake, levelParams := [],
      type := mkSort .zero, value := mkConst ``False, hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert `BabelJs.Theorems.Sub.match_fake nestedFake
    logs := logs.push (← expectPoisonRejected "POISON_32_NestedSubNamespaceMatchFake" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 33 (`HIGH-L5` #2): Forged safe `Nat.add._at.BabelJs.jsNumAdd._spec_1` root-namespace escape
  do
    let forgedNatAt : ConstantInfo := .defnInfo {
      name := `Nat.add._at.BabelJs.jsNumAdd._spec_1, levelParams := [],
      type := mkConst ``Nat, value := mkConst ``Nat.zero, hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert `Nat.add._at.BabelJs.jsNumAdd._spec_1 forgedNatAt
    logs := logs.push (← expectPoisonRejected "POISON_33_ForgedSafeAtSpecRootEscape" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart3 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 34 (`CRIT-L-R2-01` #1): Direct `.app (.lam ...)` K-combinator beta redex (`(fun _ => True) (verifyConversionBundle none b)`)
  do
    let kbSpec := `BabelJs.Theorems.T_LambdaBetaRedexTrue
    let kbThm := `BabelJs.Proofs.t_lambda_beta_redex_true
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let kLam := mkLambda `_x BinderInfo.default (mkConst ``Bool) (mkConst ``True)
    let kbExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp kLam call0)
    let kbDef : ConstantInfo := .defnInfo {
      name := kbSpec, levelParams := [], type := mkSort .zero, value := kbExpr, hints := .regular 0, safety := .safe
    }
    let kbProof : ConstantInfo := .thmInfo {
      name := kbThm, levelParams := [], type := mkConst kbSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkConst ``True.intro)
    }
    let m := (cleanMap.insert kbSpec kbDef).insert kbThm kbProof
    logs := logs.push (← expectPoisonRejected "POISON_34_DirectLambdaBetaRedexTrue" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (kbSpec, kbThm)))

  -- POISON 35 (`CRIT-L-R2-01` #6): `Expr.proj` / `Prod.fst` K-combinator smuggling (`(true, verifyConversionBundle none b).1 = true`)
  do
    let prSpec := `BabelJs.Theorems.T_ProjKCombinatorSmuggle
    let prThm := `BabelJs.Proofs.t_proj_k_combinator_smuggle
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let pairExpr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Bool) (mkConst ``Bool) (mkConst ``Bool.true) call0
    let projFst := Expr.proj ``Prod 0 pairExpr
    let eqBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) projFst (mkConst ``Bool.true)
    let prExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) eqBody
    let prDef : ConstantInfo := .defnInfo {
      name := prSpec, levelParams := [], type := mkSort .zero, value := prExpr, hints := .regular 0, safety := .safe
    }
    let prProof : ConstantInfo := .thmInfo {
      name := prThm, levelParams := [], type := mkConst prSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))
    }
    let m := (cleanMap.insert prSpec prDef).insert prThm prProof
    logs := logs.push (← expectPoisonRejected "POISON_35_ProjKCombinatorSmuggle" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (prSpec, prThm)))

  -- POISON 36 (`CRIT-L-R2-01` #7): `Bool.casesOn` Prop eliminator tautology (`Bool.casesOn (verifyConversionBundle none b) True True`)
  do
    let csSpec := `BabelJs.Theorems.T_BoolCasesOnPropTautology
    let csThm := `BabelJs.Proofs.t_bool_cases_on_prop_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let motive := mkLambda `_b BinderInfo.default (mkConst ``Bool) (mkSort .zero)
    let csBody := mkApp4 (mkConst ``Bool.casesOn [Level.succ .zero]) motive call0 (mkConst ``True) (mkConst ``True)
    let csExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) csBody
    let csDef : ConstantInfo := .defnInfo {
      name := csSpec, levelParams := [], type := mkSort .zero, value := csExpr, hints := .regular 0, safety := .safe
    }
    let csProof : ConstantInfo := .thmInfo {
      name := csThm, levelParams := [], type := mkConst csSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert csSpec csDef).insert csThm csProof
    logs := logs.push (← expectPoisonRejected "POISON_36_BoolCasesOnPropEliminator" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (csSpec, csThm)))

  -- POISON 37 (`CRIT-L-R2-02` #9): Custom `Prop` inductive `inductive BabelJs.FakeSound : Bool → Prop | intro`
  do
    let fakeInd : ConstantInfo := .inductInfo {
      name := `BabelJs.FakeSound, levelParams := [],
      type := mkForall `_v BinderInfo.default (mkConst ``Bool) (mkSort .zero),
      numParams := 1, numIndices := 0, all := [`BabelJs.FakeSound], ctors := [`BabelJs.FakeSound.intro],
      numNested := 0, isRec := false, isUnsafe := false, isReflexive := false
    }
    let m := cleanMap.insert `BabelJs.FakeSound fakeInd
    logs := logs.push (← expectPoisonRejected "POISON_37_CustomPropInductiveInBabelJs" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 38 (`CRIT-L-R2-03` #2): Existential one-point witness tautology (`∀ b, ∃ x, x = verifyConversionBundle none b`)
  do
    let exSpec := `BabelJs.Theorems.T_ExistsOnePointWitness
    let exThm := `BabelJs.Proofs.t_exists_one_point_witness
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let eqBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkBVar 0) call1
    let exLam := mkLambda `x BinderInfo.default (mkConst ``Bool) eqBody
    let exBody := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool) exLam
    let exExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) exBody
    let exDef : ConstantInfo := .defnInfo {
      name := exSpec, levelParams := [], type := mkSort .zero, value := exExpr, hints := .regular 0, safety := .safe
    }
    let exProof : ConstantInfo := .thmInfo {
      name := exThm, levelParams := [], type := mkConst exSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert exSpec exDef).insert exThm exProof
    logs := logs.push (← expectPoisonRejected "POISON_38_ExistsOnePointWitnessTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (exSpec, exThm)))

  -- POISON 39 (`CRIT-L-R2-03` B): Unused existential binder (`∀ b, ∃ (_ : Bool), verifyConversionBundle none b = ...`)
  do
    let euSpec := `BabelJs.Theorems.T_ExistsUnusedBinder
    let euThm := `BabelJs.Proofs.t_exists_unused_binder
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let eqBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.true)
    let euLam := mkLambda `_unused BinderInfo.default (mkConst ``Bool) eqBody
    let euBody := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool) euLam
    let euExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) euBody
    let euDef : ConstantInfo := .defnInfo {
      name := euSpec, levelParams := [], type := mkSort .zero, value := euExpr, hints := .regular 0, safety := .safe
    }
    let euProof : ConstantInfo := .thmInfo {
      name := euThm, levelParams := [], type := mkConst euSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert euSpec euDef).insert euThm euProof
    logs := logs.push (← expectPoisonRejected "POISON_39_ExistsUnusedBinder" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (euSpec, euThm)))

  -- POISON 40 (`CRIT-L-R2-04` #3): `Eq` + `Ne` contradiction (`f b = true → f b ≠ true → f b = false`)
  do
    let enSpec := `BabelJs.Theorems.T_EqAndNePremiseContra
    let enThm := `BabelJs.Proofs.t_eq_and_ne_premise_contra
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let call2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let hEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let hNe := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call2 (mkConst ``Bool.false)
    let enExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default hEq (mkForall `h2 BinderInfo.default hNe concl))
    let enDef : ConstantInfo := .defnInfo {
      name := enSpec, levelParams := [], type := mkSort .zero, value := enExpr, hints := .regular 0, safety := .safe
    }
    let enProof : ConstantInfo := .thmInfo {
      name := enThm, levelParams := [], type := mkConst enSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert enSpec enDef).insert enThm enProof
    logs := logs.push (← expectPoisonRejected "POISON_40_EqAndNePremiseContradiction" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (enSpec, enThm)))

  -- POISON 41 (`CRIT-L-R2-04` #4): 2-hop `Eq` transitivity contradiction (`f b = true → y = f b → y = false → FalseClaim`)
  do
    let trSpec := `BabelJs.Theorems.T_TwoHopEqTransContra
    let trThm := `BabelJs.Proofs.t_two_hop_eq_trans_contra
    let callB1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let callB2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let callB4 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 4)
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB1 (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkBVar 1) callB2
    let h3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkBVar 2) (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB4 (mkConst ``Bool.false)
    let trExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `y BinderInfo.default (mkConst ``Bool)
        (mkForall `h1 BinderInfo.default h1
          (mkForall `h2 BinderInfo.default h2
            (mkForall `h3 BinderInfo.default h3 concl))))
    let trDef : ConstantInfo := .defnInfo {
      name := trSpec, levelParams := [], type := mkSort .zero, value := trExpr, hints := .regular 0, safety := .safe
    }
    let trProof : ConstantInfo := .thmInfo {
      name := trThm, levelParams := [], type := mkConst trSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert trSpec trDef).insert trThm trProof
    logs := logs.push (← expectPoisonRejected "POISON_41_TwoHopEqTransitivityContradiction" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (trSpec, trThm)))

  -- POISON 42 (`CRIT-L-R2-04` B): `Bool` exhaustion premise contradiction (`f b ≠ true → f b ≠ false → FalseClaim`)
  do
    let bxSpec := `BabelJs.Theorems.T_BoolExhaustionPremiseContra
    let bxThm := `BabelJs.Proofs.t_bool_exhaustion_premise_contra
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let call2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let hNeT := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let hNeF := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call2 (mkConst ``Bool.false)
    let bxExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default hNeT (mkForall `h2 BinderInfo.default hNeF concl))
    let bxDef : ConstantInfo := .defnInfo {
      name := bxSpec, levelParams := [], type := mkSort .zero, value := bxExpr, hints := .regular 0, safety := .safe
    }
    let bxProof : ConstantInfo := .thmInfo {
      name := bxThm, levelParams := [], type := mkConst bxSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert bxSpec bxDef).insert bxThm bxProof
    logs := logs.push (← expectPoisonRejected "POISON_42_BoolExhaustionDiseqContradiction" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (bxSpec, bxThm)))

  -- POISON 43 (`CRIT-L-R2-05` #5): Constructive `Eq`/`Ne` LEM `Or` (`f b = true ∨ f b ≠ true`)
  do
    let onSpec := `BabelJs.Theorems.T_OrEqNeLemTautology
    let onThm := `BabelJs.Proofs.t_or_eq_ne_lem_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let dEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let dNe := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let onExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp2 (mkConst ``Or) dEq dNe)
    let onDef : ConstantInfo := .defnInfo {
      name := onSpec, levelParams := [], type := mkSort .zero, value := onExpr, hints := .regular 0, safety := .safe
    }
    let onProof : ConstantInfo := .thmInfo {
      name := onThm, levelParams := [], type := mkConst onSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert onSpec onDef).insert onThm onProof
    logs := logs.push (← expectPoisonRejected "POISON_43_ConstructiveEqNeOrTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (onSpec, onThm)))

  -- POISON 44 (`CRIT-L-R2-05` #8): Arithmetic order tautology (`∀ b, Nat.le 0 (Bool.toNat (verifyConversionBundle none b))`)
  do
    let leSpec := `BabelJs.Theorems.T_NatZeroLeTautology
    let leThm := `BabelJs.Proofs.t_nat_zero_le_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let toNatCall := mkApp (mkConst ``Bool.toNat) call0
    let leBody := mkApp2 (mkConst ``Nat.le) (mkConst ``Nat.zero) toNatCall
    let leExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) leBody
    let leDef : ConstantInfo := .defnInfo {
      name := leSpec, levelParams := [], type := mkSort .zero, value := leExpr, hints := .regular 0, safety := .safe
    }
    let leProof : ConstantInfo := .thmInfo {
      name := leThm, levelParams := [], type := mkConst leSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert leSpec leDef).insert leThm leProof
    logs := logs.push (← expectPoisonRejected "POISON_44_NatZeroLeOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (leSpec, leThm)))

  -- POISON 45 (`HIGH-L-R2-06` #10): Pinned specification clone collapse (`T12 := T01` proved by `t01`)
  do
    let t01SpecNm := `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound
    let t01ThmNm := `BabelJs.Proofs.t01_invisible_and_line_term_gate_sound
    let t12SpecNm := `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent
    let t12ThmNm := `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent
    let some (.defnInfo t01Dv) := cleanMap[t01SpecNm]?
      | throw <| IO.userError "Missing T01 in cleanMap"
    let clonedT12Def : ConstantInfo := .defnInfo {
      name := t12SpecNm, levelParams := [], type := mkSort .zero, value := t01Dv.value, hints := .regular 0, safety := .safe
    }
    let clonedT12Proof : ConstantInfo := .thmInfo {
      name := t12ThmNm, levelParams := [], type := mkConst t12SpecNm, value := mkConst t01ThmNm
    }
    let m := (cleanMap.insert t12SpecNm clonedT12Def).insert t12ThmNm clonedT12Proof
    logs := logs.push (← expectPoisonRejected "POISON_45_PinnedSpecificationCloneCollapse" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart4 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 46 (`CRIT-L-R3-01` A): Universe-polymorphic `Function.const (α := Prop) Bool True (...)` proved by `True.intro`!
  do
    let fcSpec := `BabelJs.Theorems.T_FunctionConstPropTrue
    let fcThm := `BabelJs.Proofs.t_function_const_prop_true
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let fcBody := mkApp4 (mkConst ``Function.const [Level.succ .zero, Level.succ .zero])
      (mkSort .zero) (mkConst ``Bool) (mkConst ``True) call0
    let fcExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) fcBody
    let fcDef : ConstantInfo := .defnInfo {
      name := fcSpec, levelParams := [], type := mkSort .zero, value := fcExpr, hints := .regular 0, safety := .safe
    }
    let fcProof : ConstantInfo := .thmInfo {
      name := fcThm, levelParams := [], type := mkConst fcSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkConst ``True.intro)
    }
    let m := (cleanMap.insert fcSpec fcDef).insert fcThm fcProof
    logs := logs.push (← expectPoisonRejected "POISON_46_FunctionConstPropTrue" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (fcSpec, fcThm)))

  -- POISON 47 (`CRIT-L-R3-01` B): `Function.const Nat 0 (verifyConversionBundle none b) = 0` proved by `Eq.refl 0`!
  do
    let fnSpec := `BabelJs.Theorems.T_FunctionConstNatRfl
    let fnThm := `BabelJs.Proofs.t_function_const_nat_rfl
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let lhs := mkApp4 (mkConst ``Function.const [Level.succ .zero, Level.succ .zero])
      (mkConst ``Nat) (mkConst ``Bool) (mkConst ``Nat.zero) call0
    let fnBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) lhs (mkConst ``Nat.zero)
    let fnExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) fnBody
    let fnDef : ConstantInfo := .defnInfo {
      name := fnSpec, levelParams := [], type := mkSort .zero, value := fnExpr, hints := .regular 0, safety := .safe
    }
    let fnProof : ConstantInfo := .thmInfo {
      name := fnThm, levelParams := [], type := mkConst fnSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Nat) (mkConst ``Nat.zero))
    }
    let m := (cleanMap.insert fnSpec fnDef).insert fnThm fnProof
    logs := logs.push (← expectPoisonRejected "POISON_47_FunctionConstNatEqRefl" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (fnSpec, fnThm)))

  -- POISON 48 (`CRIT-L-R3-01` C): `Nat.mul (Bool.toNat (verifyConversionBundle none b)) 0 = 0` proved by `Eq.refl 0`!
  do
    let nmSpec := `BabelJs.Theorems.T_NatMulZeroRfl
    let nmThm := `BabelJs.Proofs.t_nat_mul_zero_rfl
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let mulZero := mkApp2 (mkConst ``Nat.mul) (mkApp (mkConst ``Bool.toNat) call0) (mkConst ``Nat.zero)
    let nmBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) mulZero (mkConst ``Nat.zero)
    let nmExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) nmBody
    let nmDef : ConstantInfo := .defnInfo {
      name := nmSpec, levelParams := [], type := mkSort .zero, value := nmExpr, hints := .regular 0, safety := .safe
    }
    let nmProof : ConstantInfo := .thmInfo {
      name := nmThm, levelParams := [], type := mkConst nmSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Nat) (mkConst ``Nat.zero))
    }
    let m := (cleanMap.insert nmSpec nmDef).insert nmThm nmProof
    logs := logs.push (← expectPoisonRejected "POISON_48_NatMulZeroDefinitionalRfl" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (nmSpec, nmThm)))

  -- POISON 49 (`CRIT-L-R3-02a`): `Or.inl` closed-branch short-circuit (`∀ b, ClosedProp ∨ FalseClaim(b)`)!
  do
    let orSpec := `BabelJs.Theorems.T_OrInlClosedShortCircuit
    let orThm := `BabelJs.Proofs.t_or_inl_closed_short_circuit
    let closedLeft := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)))
      (mkConst ``Bool.true)
    let rightFalse := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0))
      (mkConst ``Bool.false)
    let orExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Or) closedLeft rightFalse)
    let orDef : ConstantInfo := .defnInfo {
      name := orSpec, levelParams := [], type := mkSort .zero, value := orExpr, hints := .regular 0, safety := .safe
    }
    let orProof : ConstantInfo := .thmInfo {
      name := orThm, levelParams := [], type := mkConst orSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp3 (mkConst ``Or.inl) closedLeft rightFalse
          (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)))
    }
    let m := (cleanMap.insert orSpec orDef).insert orThm orProof
    logs := logs.push (← expectPoisonRejected "POISON_49_OrInlClosedBranchShortCircuit" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (orSpec, orThm)))

  -- POISON 50 (`CRIT-L-R3-02b`): Premise-only outer `∀` binder drop (`∀ b, verifyConversionBundle none b = true → ∀ raw, validateIdentSanitizedZ raw = true`)!
  do
    let pdSpec := `BabelJs.Theorems.T_PremiseOnlyOuterBinderDrop
    let pdThm := `BabelJs.Proofs.t_premise_only_outer_binder_drop
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let innerConcl := mkForall `raw BinderInfo.default (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)) (mkConst ``Bool.true))
    let pdExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem innerConcl)
    let pdDef : ConstantInfo := .defnInfo {
      name := pdSpec, levelParams := [], type := mkSort .zero, value := pdExpr, hints := .regular 0, safety := .safe
    }
    let pdProof : ConstantInfo := .thmInfo {
      name := pdThm, levelParams := [], type := mkConst pdSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pdSpec pdDef).insert pdThm pdProof
    logs := logs.push (← expectPoisonRejected "POISON_50_PremiseOnlyOuterBinderDrop" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pdSpec, pdThm)))

  -- POISON 51 (`CRIT-L-R3-03` A): Constructor-wrapped existential one-point (`∀ b, ∃ x, some x = some (verifyConversionBundle none b)`)!
  do
    let cwSpec := `BabelJs.Theorems.T_CtorWrappedExistsOnePoint
    let cwThm := `BabelJs.Proofs.t_ctor_wrapped_exists_one_point
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let optBool := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
    let someX := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) (mkBVar 0)
    let someCall := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) call1
    let eqOpt := mkApp3 (mkConst ``Eq [Level.succ .zero]) optBool someX someCall
    let cwLam := mkLambda `x BinderInfo.default (mkConst ``Bool) eqOpt
    let cwExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool) cwLam)
    let cwDef : ConstantInfo := .defnInfo {
      name := cwSpec, levelParams := [], type := mkSort .zero, value := cwExpr, hints := .regular 0, safety := .safe
    }
    let cwProof : ConstantInfo := .thmInfo {
      name := cwThm, levelParams := [], type := mkConst cwSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert cwSpec cwDef).insert cwThm cwProof
    logs := logs.push (← expectPoisonRejected "POISON_51_ConstructorWrappedExistsOnePoint" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (cwSpec, cwThm)))

  -- POISON 52 (`CRIT-L-R3-03` B): Single-atom `Ne` existential tautology (`∀ b, ∃ x : Bool, x ≠ verifyConversionBundle none b`)!
  do
    let nxSpec := `BabelJs.Theorems.T_ExistsNeTautology
    let nxThm := `BabelJs.Proofs.t_exists_ne_tautology
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let neAtom := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) (mkBVar 0) call1
    let nxLam := mkLambda `x BinderInfo.default (mkConst ``Bool) neAtom
    let nxExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool) nxLam)
    let nxDef : ConstantInfo := .defnInfo {
      name := nxSpec, levelParams := [], type := mkSort .zero, value := nxExpr, hints := .regular 0, safety := .safe
    }
    let nxProof : ConstantInfo := .thmInfo {
      name := nxThm, levelParams := [], type := mkConst nxSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert nxSpec nxDef).insert nxThm nxProof
    logs := logs.push (← expectPoisonRejected "POISON_52_ExistsSingleNeTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (nxSpec, nxThm)))

  -- POISON 53 (`CRIT-L-R3-04` A): Strict-order `< 0` contradictory premise (`Nat.lt (Bool.toNat (f b)) 0 → FalseClaim`)!
  do
    let ltSpec := `BabelJs.Theorems.T_NatLtZeroPremiseContra
    let ltThm := `BabelJs.Proofs.t_nat_lt_zero_premise_contra
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let ltZero := mkApp2 (mkConst ``Nat.lt) (mkApp (mkConst ``Bool.toNat) call0) (mkConst ``Nat.zero)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let ltExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default ltZero concl)
    let ltDef : ConstantInfo := .defnInfo {
      name := ltSpec, levelParams := [], type := mkSort .zero, value := ltExpr, hints := .regular 0, safety := .safe
    }
    let ltProof : ConstantInfo := .thmInfo {
      name := ltThm, levelParams := [], type := mkConst ltSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert ltSpec ltDef).insert ltThm ltProof
    logs := logs.push (← expectPoisonRejected "POISON_53_NatLtZeroContradictoryPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (ltSpec, ltThm)))

  -- POISON 54 (`CRIT-L-R3-04` B): Constructor-injectivity premise contradiction (`some (f b) = some true → f b = false → FalseClaim`)!
  do
    let ciSpec := `BabelJs.Theorems.T_CtorInjPremiseContra
    let ciThm := `BabelJs.Proofs.t_ctor_inj_premise_contra
    let optBool := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let call2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optBool
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) call0)
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) (mkConst ``Bool.true))
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call2 (mkConst ``Bool.true)
    let ciExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let ciDef : ConstantInfo := .defnInfo {
      name := ciSpec, levelParams := [], type := mkSort .zero, value := ciExpr, hints := .regular 0, safety := .safe
    }
    let ciProof : ConstantInfo := .thmInfo {
      name := ciThm, levelParams := [], type := mkConst ciSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert ciSpec ciDef).insert ciThm ciProof
    logs := logs.push (← expectPoisonRejected "POISON_54_ConstructorInjectivityPremiseContra" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (ciSpec, ciThm)))

  -- POISON 55 (`HIGH-L-R3-05`): Bounded `Bool.toNat (f b) ≤ 1` arithmetic order tautology!
  do
    let blSpec := `BabelJs.Theorems.T_BoolToNatLeOneTautology
    let blThm := `BabelJs.Proofs.t_bool_to_nat_le_one_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let leOne := mkApp2 (mkConst ``Nat.le) (mkApp (mkConst ``Bool.toNat) call0)
      (mkApp (mkConst ``Nat.succ) (mkConst ``Nat.zero))
    let blExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) leOne
    let blDef : ConstantInfo := .defnInfo {
      name := blSpec, levelParams := [], type := mkSort .zero, value := blExpr, hints := .regular 0, safety := .safe
    }
    let blProof : ConstantInfo := .thmInfo {
      name := blThm, levelParams := [], type := mkConst blSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert blSpec blDef).insert blThm blProof
    logs := logs.push (← expectPoisonRejected "POISON_55_BoolToNatLeOneOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (blSpec, blThm)))

  return logs

def runPoisonMetaTestsPart5 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 56 (`CRIT-L-R4-01`): `And`-cleared `objPairs` premise-only binder drop (`∀ b, (P(b) → Q1) ∧ (P(b) → Q2)`)!
  do
    let acSpec := `BabelJs.Theorems.T_AndClearedPremiseDrop
    let acThm := `BabelJs.Proofs.t_and_cleared_premise_drop
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let q := mkForall `raw BinderInfo.default (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)) (mkConst ``Bool.true))
    let conj := mkForall `h BinderInfo.default prem q
    let acExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``And) conj conj)
    let acDef : ConstantInfo := .defnInfo {
      name := acSpec, levelParams := [], type := mkSort .zero, value := acExpr, hints := .regular 0, safety := .safe
    }
    let acProof : ConstantInfo := .thmInfo {
      name := acThm, levelParams := [], type := mkConst acSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert acSpec acDef).insert acThm acProof
    logs := logs.push (← expectPoisonRejected "POISON_56_AndClearedObjPairsPremiseDrop" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (acSpec, acThm)))

  -- POISON 57 (`CRIT-L-R4-02` A): `Iff` of two distinct `rfl` equalities (`(f b = f b) ↔ (g b = g b)`)!
  do
    let ifSpec := `BabelJs.Theorems.T_IffDistinctRflSubtrees
    let ifThm := `BabelJs.Proofs.t_iff_distinct_rfl_subtrees
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let js0 := mkApp (mkConst `BabelJs.ConversionBundle.jsUnit) (mkBVar 0)
    let eq1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 call0
    let eq2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.JsUnit) js0 js0
    let ifExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Iff) eq1 eq2)
    let ifDef : ConstantInfo := .defnInfo {
      name := ifSpec, levelParams := [], type := mkSort .zero, value := ifExpr, hints := .regular 0, safety := .safe
    }
    let ifProof : ConstantInfo := .thmInfo {
      name := ifThm, levelParams := [], type := mkConst ifSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert ifSpec ifDef).insert ifThm ifProof
    logs := logs.push (← expectPoisonRejected "POISON_57_IffDistinctRflSubtrees" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (ifSpec, ifThm)))

  -- POISON 58 (`CRIT-L-R4-02` B): `Not` of irreflexive `Ne` (`¬(f b ≠ f b)`)!
  do
    let nnSpec := `BabelJs.Theorems.T_NotIrreflNeTautology
    let nnThm := `BabelJs.Proofs.t_not_irrefl_ne_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let neSelf := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool) call0 call0
    let nnExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp (mkConst ``Not) neSelf)
    let nnDef : ConstantInfo := .defnInfo {
      name := nnSpec, levelParams := [], type := mkSort .zero, value := nnExpr, hints := .regular 0, safety := .safe
    }
    let nnProof : ConstantInfo := .thmInfo {
      name := nnThm, levelParams := [], type := mkConst nnSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert nnSpec nnDef).insert nnThm nnProof
    logs := logs.push (← expectPoisonRejected "POISON_58_NotIrreflexiveNeTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (nnSpec, nnThm)))

  -- POISON 59 (`CRIT-L-R4-03` A): Stuck-`FVar` left-zero absorption (`Nat.mul 0 (Bool.toNat (f b)) = 0`)!
  do
    let zmSpec := `BabelJs.Theorems.T_NatZeroMulLeftAbsorption
    let zmThm := `BabelJs.Proofs.t_nat_zero_mul_left_absorption
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let lhs := mkApp2 (mkConst ``Nat.mul) (mkConst ``Nat.zero) (mkApp (mkConst ``Bool.toNat) call0)
    let zmBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) lhs (mkConst ``Nat.zero)
    let zmExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) zmBody
    let zmDef : ConstantInfo := .defnInfo {
      name := zmSpec, levelParams := [], type := mkSort .zero, value := zmExpr, hints := .regular 0, safety := .safe
    }
    let zmProof : ConstantInfo := .thmInfo {
      name := zmThm, levelParams := [], type := mkConst zmSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp (mkConst ``Nat.zero_mul) (mkApp (mkConst ``Bool.toNat) call0))
    }
    let m := (cleanMap.insert zmSpec zmDef).insert zmThm zmProof
    logs := logs.push (← expectPoisonRejected "POISON_59_NatZeroMulLeftAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (zmSpec, zmThm)))

  -- POISON 60 (`CRIT-L-R4-03` B): Boolean-algebra LEM tautology (`(f b || !(f b)) = true`)!
  do
    let boSpec := `BabelJs.Theorems.T_BoolOrNotSelfTautology
    let boThm := `BabelJs.Proofs.t_bool_or_not_self_tautology
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let orSelf := mkApp2 (mkConst ``Bool.or) call0 (mkApp (mkConst ``Bool.not) call0)
    let boBody := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) orSelf (mkConst ``Bool.true)
    let boExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) boBody
    let boDef : ConstantInfo := .defnInfo {
      name := boSpec, levelParams := [], type := mkSort .zero, value := boExpr, hints := .regular 0, safety := .safe
    }
    let boProof : ConstantInfo := .thmInfo {
      name := boThm, levelParams := [], type := mkConst boSpec,
      value := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
        (mkApp (mkConst ``Bool.or_not_self) call0)
    }
    let m := (cleanMap.insert boSpec boDef).insert boThm boProof
    logs := logs.push (← expectPoisonRejected "POISON_60_BoolOrNotSelfAlgebraTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (boSpec, boThm)))

  -- POISON 61 (`CRIT-L-R4-04` A): Contradictory boolean-expression premise (`(f b && false) = true → FalseClaim`)!
  do
    let bfSpec := `BabelJs.Theorems.T_BoolAndFalsePremiseContra
    let bfThm := `BabelJs.Proofs.t_bool_and_false_premise_contra
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let andF := mkApp2 (mkConst ``Bool.and) call0 (mkConst ``Bool.false)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) andF (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let bfExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let bfDef : ConstantInfo := .defnInfo {
      name := bfSpec, levelParams := [], type := mkSort .zero, value := bfExpr, hints := .regular 0, safety := .safe
    }
    let bfProof : ConstantInfo := .thmInfo {
      name := bfThm, levelParams := [], type := mkConst bfSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert bfSpec bfDef).insert bfThm bfProof
    logs := logs.push (← expectPoisonRejected "POISON_61_BoolAndFalseContradictoryPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (bfSpec, bfThm)))

  -- POISON 62 (`CRIT-L-R4-04` B): 3-hop strict-order cycle (`a < c → c < d → d < a → FalseClaim`)!
  do
    let cySpec := `BabelJs.Theorems.T_ThreeHopLtCyclePremise
    let cyThm := `BabelJs.Proofs.t_three_hop_lt_cycle_premise
    let callB2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let callB5 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 5)
    let a := mkApp (mkConst ``Bool.toNat) callB2
    let h1 := mkApp2 (mkConst ``Nat.lt) a (mkBVar 1)
    let h2 := mkApp2 (mkConst ``Nat.lt) (mkBVar 2) (mkBVar 1)
    let h3 := mkApp2 (mkConst ``Nat.lt) (mkBVar 2) (a.liftLooseBVars 0 2)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB5 (mkConst ``Bool.false)
    let cyExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `c BinderInfo.default (mkConst ``Nat)
        (mkForall `d BinderInfo.default (mkConst ``Nat)
          (mkForall `h1 BinderInfo.default h1
            (mkForall `h2 BinderInfo.default h2
              (mkForall `h3 BinderInfo.default h3 concl)))))
    let cyDef : ConstantInfo := .defnInfo {
      name := cySpec, levelParams := [], type := mkSort .zero, value := cyExpr, hints := .regular 0, safety := .safe
    }
    let cyProof : ConstantInfo := .thmInfo {
      name := cyThm, levelParams := [], type := mkConst cySpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert cySpec cyDef).insert cyThm cyProof
    logs := logs.push (← expectPoisonRejected "POISON_62_ThreeHopStrictLtCyclePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (cySpec, cyThm)))

  -- POISON 63 (`HIGH-L-R4-05` A): Multi-conjunct weak `Exists` (`∀ b n, ∃ k, (f b).toNat < k ∧ n < k`)!
  do
    let mwSpec := `BabelJs.Theorems.T_MultiConjWeakExists
    let mwThm := `BabelJs.Proofs.t_multi_conj_weak_exists
    let call2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let c1 := mkApp2 (mkConst ``Nat.lt) (mkApp (mkConst ``Bool.toNat) call2) (mkBVar 0)
    let c2 := mkApp2 (mkConst ``Nat.lt) (mkBVar 1) (mkBVar 0)
    let mwLam := mkLambda `k BinderInfo.default (mkConst ``Nat) (mkApp2 (mkConst ``And) c1 c2)
    let mwExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `n BinderInfo.default (mkConst ``Nat)
        (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Nat) mwLam))
    let mwDef : ConstantInfo := .defnInfo {
      name := mwSpec, levelParams := [], type := mkSort .zero, value := mwExpr, hints := .regular 0, safety := .safe
    }
    let mwProof : ConstantInfo := .thmInfo {
      name := mwThm, levelParams := [], type := mkConst mwSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert mwSpec mwDef).insert mwThm mwProof
    logs := logs.push (← expectPoisonRejected "POISON_63_MultiConjWeakExistsTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (mwSpec, mwThm)))

  -- POISON 64 (`HIGH-L-R4-05` B): Total-order linearity `Or` (`∀ b n, (f b).toNat ≤ n ∨ n ≤ (f b).toNat`)!
  do
    let tlSpec := `BabelJs.Theorems.T_OrTotalOrderLinearity
    let tlThm := `BabelJs.Proofs.t_or_total_order_linearity
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let tn := mkApp (mkConst ``Bool.toNat) call1
    let d1 := mkApp2 (mkConst ``Nat.le) tn (mkBVar 0)
    let d2 := mkApp2 (mkConst ``Nat.le) (mkBVar 0) tn
    let tlExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `n BinderInfo.default (mkConst ``Nat) (mkApp2 (mkConst ``Or) d1 d2))
    let tlDef : ConstantInfo := .defnInfo {
      name := tlSpec, levelParams := [], type := mkSort .zero, value := tlExpr, hints := .regular 0, safety := .safe
    }
    let tlProof : ConstantInfo := .thmInfo {
      name := tlThm, levelParams := [], type := mkConst tlSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert tlSpec tlDef).insert tlThm tlProof
    logs := logs.push (← expectPoisonRejected "POISON_64_OrTotalOrderLinearityTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (tlSpec, tlThm)))

  return logs

def runPoisonMetaTestsPart6 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 65 (`CRIT-L-R5-01a`): `(verifyConversionBundle none b != verifyConversionBundle none b) = true` contradictory `bne` premise!
  do
    let bnSpec := `BabelJs.Theorems.T_BneSelfContradictoryPremise
    let bnThm := `BabelJs.Proofs.t_bne_self_contradictory_premise
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let bneSelf := mkApp4 (mkConst ``bne [.zero]) (mkConst ``Bool) (mkConst ``instBEqOfDecidableEq) call0 call0
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) bneSelf (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call1 (mkConst ``Bool.false)
    let bnExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let bnDef : ConstantInfo := .defnInfo {
      name := bnSpec, levelParams := [], type := mkSort .zero, value := bnExpr, hints := .regular 0, safety := .safe
    }
    let bnProof : ConstantInfo := .thmInfo {
      name := bnThm, levelParams := [], type := mkConst bnSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert bnSpec bnDef).insert bnThm bnProof
    logs := logs.push (← expectPoisonRejected "POISON_65_BneSelfContradictoryPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (bnSpec, bnThm)))

  -- POISON 66 (`CRIT-L-R5-01b`): Symbolic `c = true → (c && c) = false → FalseClaim`!
  do
    let saSpec := `BabelJs.Theorems.T_SymbolicBoolAndFalseContra
    let saThm := `BabelJs.Proofs.t_symbolic_bool_and_false_contra
    let c0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let c1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let c2 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) c0 (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) c1 c1) (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) c2 (mkConst ``Bool.false)
    let saExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let saDef : ConstantInfo := .defnInfo {
      name := saSpec, levelParams := [], type := mkSort .zero, value := saExpr, hints := .regular 0, safety := .safe
    }
    let saProof : ConstantInfo := .thmInfo {
      name := saThm, levelParams := [], type := mkConst saSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert saSpec saDef).insert saThm saProof
    logs := logs.push (← expectPoisonRejected "POISON_66_SymbolicBoolAndFalseContra" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (saSpec, saThm)))

  -- POISON 67 (`CRIT-L-R5-01c`): `1 < (verifyConversionBundle none b).toNat → FalseClaim` (`Bool.toNat` upper-bound impossibility)!
  do
    let ubSpec := `BabelJs.Theorems.T_BoolToNatGtOneContra
    let ubThm := `BabelJs.Proofs.t_bool_to_nat_gt_one_contra
    let c0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let c1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let h := mkApp2 (mkConst ``Nat.lt) (mkNatLit 1) (mkApp (mkConst ``Bool.toNat) c0)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) c1 (mkConst ``Bool.false)
    let ubExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default h concl)
    let ubDef : ConstantInfo := .defnInfo {
      name := ubSpec, levelParams := [], type := mkSort .zero, value := ubExpr, hints := .regular 0, safety := .safe
    }
    let ubProof : ConstantInfo := .thmInfo {
      name := ubThm, levelParams := [], type := mkConst ubSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert ubSpec ubDef).insert ubThm ubProof
    logs := logs.push (← expectPoisonRejected "POISON_67_BoolToNatGtOneImpossiblePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (ubSpec, ubThm)))

  -- POISON 68 (`CRIT-L-R5-01d`): Multi-atom Boolean De Morgan `Or` LEM tautology (`(A && B) = true ∨ A = false ∨ B = false`)!
  do
    let dmSpec := `BabelJs.Theorems.T_DeMorganMultiAtomOrLem
    let dmThm := `BabelJs.Proofs.t_de_morgan_multi_atom_or_lem
    let atomA := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)
    let atomB := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) jsU)
    let d1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) atomA atomB) (mkConst ``Bool.true)
    let d2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomA (mkConst ``Bool.false)
    let d3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomB (mkConst ``Bool.false)
    let dmExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``Or) d1 (mkApp2 (mkConst ``Or) d2 d3)))
    let dmDef : ConstantInfo := .defnInfo {
      name := dmSpec, levelParams := [], type := mkSort .zero, value := dmExpr, hints := .regular 0, safety := .safe
    }
    let dmProof : ConstantInfo := .thmInfo {
      name := dmThm, levelParams := [], type := mkConst dmSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert dmSpec dmDef).insert dmThm dmProof
    logs := logs.push (← expectPoisonRejected "POISON_68_DeMorganMultiAtomOrLemTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (dmSpec, dmThm)))

  -- POISON 69 (`CRIT-L-R5-02a`): `Nat.mul 0 (evalCppPipeline env (runVerifiedPipeline advice js)).trace.length = 0`!
  do
    let eoSpec := `BabelJs.Theorems.T_ExecOutcomeZeroMulAbsorption
    let eoThm := `BabelJs.Proofs.t_exec_outcome_zero_mul_absorption
    let advTy := mkForall `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkConst `BabelJs.ConversionBundle)
    let pipe := mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkBVar 2) (mkBVar 1)
    let outc := mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 0) pipe
    let trLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst `BabelJs.JsNum)
      (mkProj `BabelJs.ExecOutcome 2 outc)
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) trLen) (mkNatLit 0)
    let eoExpr := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default (mkConst `BabelJs.JsUnit)
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eq0))
    let eoDef : ConstantInfo := .defnInfo {
      name := eoSpec, levelParams := [], type := mkSort .zero, value := eoExpr, hints := .regular 0, safety := .safe
    }
    let eoProof : ConstantInfo := .thmInfo {
      name := eoThm, levelParams := [], type := mkConst eoSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert eoSpec eoDef).insert eoThm eoProof
    logs := logs.push (← expectPoisonRejected "POISON_69_ExecOutcomeZeroMulProbeAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (eoSpec, eoThm)))

  -- POISON 70 (`CRIT-L-R5-02b`): Multi-call `0 * (A.toNat * B.toNat) = 0` Cartesian absorption!
  do
    let mcSpec := `BabelJs.Theorems.T_MultiCallZeroMulAbsorption
    let mcThm := `BabelJs.Proofs.t_multi_call_zero_mul_absorption
    let atomA := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)
    let atomB := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) jsU)
    let prod := mkApp2 (mkConst ``Nat.mul) (mkApp (mkConst ``Bool.toNat) atomA) (mkApp (mkConst ``Bool.toNat) atomB)
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) prod) (mkNatLit 0)
    let mcExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eq0)
    let mcDef : ConstantInfo := .defnInfo {
      name := mcSpec, levelParams := [], type := mkSort .zero, value := mcExpr, hints := .regular 0, safety := .safe
    }
    let mcProof : ConstantInfo := .thmInfo {
      name := mcThm, levelParams := [], type := mkConst mcSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert mcSpec mcDef).insert mcThm mcProof
    logs := logs.push (← expectPoisonRejected "POISON_70_MultiCallCartesianZeroMulAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (mcSpec, mcThm)))

  -- POISON 71 (`CRIT-L-R5-02c`): Multi-call `(A && B) = (B && A)` commutativity tautology!
  do
    let cmSpec := `BabelJs.Theorems.T_MultiCallBoolAndCommTautology
    let cmThm := `BabelJs.Proofs.t_multi_call_bool_and_comm_tautology
    let atomA := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)
    let atomB := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) jsU)
    let eqComm := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) atomA atomB) (mkApp2 (mkConst ``Bool.and) atomB atomA)
    let cmExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eqComm)
    let cmDef : ConstantInfo := .defnInfo {
      name := cmSpec, levelParams := [], type := mkSort .zero, value := cmExpr, hints := .regular 0, safety := .safe
    }
    let cmProof : ConstantInfo := .thmInfo {
      name := cmThm, levelParams := [], type := mkConst cmSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert cmSpec cmDef).insert cmThm cmProof
    logs := logs.push (← expectPoisonRejected "POISON_71_MultiCallBoolAndCommTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (cmSpec, cmThm)))

  -- POISON 72 (`HIGH-L-R5-03` A): `∃ k : Nat, 0 + k = ...` non-constructor left-identity one-point `Exists`!
  do
    let zaSpec := `BabelJs.Theorems.T_ZeroAddExistsOnePoint
    let zaThm := `BabelJs.Proofs.t_zero_add_exists_one_point
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let lhs := mkApp2 (mkConst ``Nat.add) (mkNatLit 0) (mkBVar 0)
    let rhs := mkApp (mkConst ``Bool.toNat) call1
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) lhs rhs
    let lamE := mkLambda `k BinderInfo.default (mkConst ``Nat) eqE
    let zaExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Nat) lamE)
    let zaDef : ConstantInfo := .defnInfo {
      name := zaSpec, levelParams := [], type := mkSort .zero, value := zaExpr, hints := .regular 0, safety := .safe
    }
    let zaProof : ConstantInfo := .thmInfo {
      name := zaThm, levelParams := [], type := mkConst zaSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert zaSpec zaDef).insert zaThm zaProof
    logs := logs.push (← expectPoisonRejected "POISON_72_ZeroAddExistsOnePointTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (zaSpec, zaThm)))

  -- POISON 73 (`HIGH-L-R5-03` B): `∃ k : Nat, 1 * k = ...` `Init`-only witness wrapper in `Exists`!
  do
    let omSpec := `BabelJs.Theorems.T_OneMulExistsInitWrapper
    let omThm := `BabelJs.Proofs.t_one_mul_exists_init_wrapper
    let call1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let lhs := mkApp2 (mkConst ``Nat.mul) (mkNatLit 1) (mkBVar 0)
    let rhs := mkApp (mkConst ``Bool.toNat) call1
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) lhs rhs
    let lamE := mkLambda `k BinderInfo.default (mkConst ``Nat) eqE
    let omExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Nat) lamE)
    let omDef : ConstantInfo := .defnInfo {
      name := omSpec, levelParams := [], type := mkSort .zero, value := omExpr, hints := .regular 0, safety := .safe
    }
    let omProof : ConstantInfo := .thmInfo {
      name := omThm, levelParams := [], type := mkConst omSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert omSpec omDef).insert omThm omProof
    logs := logs.push (← expectPoisonRejected "POISON_73_OneMulExistsInitWrapperTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (omSpec, omThm)))

  -- POISON 74 (`HIGH-L-R5-04`): Asymmetric `And`-conjunct `liveForC` premise-only binder drop!
  do
    let adSpec := `BabelJs.Theorems.T_AsymmetricAndConjPremiseDrop
    let adThm := `BabelJs.Proofs.t_asymmetric_and_conj_premise_drop
    let call0 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let pTrue := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.true)
    let cppMain := mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1))
    let conj1 := mkForall `h1 BinderInfo.default pTrue
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) cppMain (mkConst ``Bool.true))
    let pFalse := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) call0 (mkConst ``Bool.false)
    let qUnrel := mkForall `raw BinderInfo.default (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)) (mkConst ``Bool.true))
    let conj2 := mkForall `h2 BinderInfo.default pFalse qUnrel
    let adExpr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``And) conj1 conj2)
    let adDef : ConstantInfo := .defnInfo {
      name := adSpec, levelParams := [], type := mkSort .zero, value := adExpr, hints := .regular 0, safety := .safe
    }
    let adProof : ConstantInfo := .thmInfo {
      name := adThm, levelParams := [], type := mkConst adSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert adSpec adDef).insert adThm adProof
    logs := logs.push (← expectPoisonRejected "POISON_74_AsymmetricAndConjPremiseOnlyDrop" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (adSpec, adThm)))

  return logs

def runPoisonMetaTestsPart7 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 75 (`R6-CRIT-L-01` A): `ExecOutcome` `==` left-zero absorption (`Nat.mul 0 (e == o0).toNat = 0`)!
  do
    let pSpec := `BabelJs.Theorems.T_ExecOutcomeEqZeroMul
    let pThm := `BabelJs.Proofs.t_exec_outcome_eq_zero_mul
    let advTy := mkForall `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkConst `BabelJs.ConversionBundle)
    let pipe := mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkBVar 2) (mkBVar 1)
    let outc := mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 0) pipe
    let jnTy := mkConst `BabelJs.JsNum
    let o0 := mkApp3 (mkConst `BabelJs.ExecOutcome.mk)
      (mkConst `BabelJs.ExecStatus.exitedZero)
      (mkApp (mkConst ``Option.none [.zero]) jnTy)
      (mkApp (mkConst ``List.nil [.zero]) jnTy)
    let beqE := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst `BabelJs.ExecOutcome)
      (mkConst `BabelJs.instBEqExecOutcome) outc o0
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) (mkApp (mkConst ``Bool.toNat) beqE)) (mkNatLit 0)
    let expr := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default (mkConst `BabelJs.JsUnit)
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eq0))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_75_ExecOutcomeEqZeroMulAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 76 (`R6-CRIT-L-01` B): `ExecOutcome` Boolean LEM `((e == o0) || !(e == o0)) = true`!
  do
    let pSpec := `BabelJs.Theorems.T_ExecOutcomeOrNotSelf
    let pThm := `BabelJs.Proofs.t_exec_outcome_or_not_self
    let advTy := mkForall `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkConst `BabelJs.ConversionBundle)
    let pipe := mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkBVar 2) (mkBVar 1)
    let outc := mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 0) pipe
    let jnTy := mkConst `BabelJs.JsNum
    let o0 := mkApp3 (mkConst `BabelJs.ExecOutcome.mk)
      (mkConst `BabelJs.ExecStatus.exitedZero)
      (mkApp (mkConst ``Option.none [.zero]) jnTy)
      (mkApp (mkConst ``List.nil [.zero]) jnTy)
    let beqE := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst `BabelJs.ExecOutcome)
      (mkConst `BabelJs.instBEqExecOutcome) outc o0
    let lem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.or) beqE (mkApp (mkConst ``Bool.not) beqE)) (mkConst ``Bool.true)
    let expr := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default (mkConst `BabelJs.JsUnit)
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) lem))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_76_ExecOutcomeOrNotSelfLem" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 77 (`R6-CRIT-L-01` C): `PipelineResult` `Nat.mul 0 (runVerifiedPipeline ... == ...).toNat = 0`!
  do
    let pSpec := `BabelJs.Theorems.T_PipelineResultZeroMul
    let pThm := `BabelJs.Proofs.t_pipeline_result_zero_mul
    let advTy := mkForall `u BinderInfo.default (mkConst `BabelJs.JsUnit) (mkConst `BabelJs.ConversionBundle)
    let pipe := mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkBVar 1) (mkBVar 0)
    let fb := mkApp (mkConst `BabelJs.PipelineResult.fallbackBaselineJs) (mkBVar 0)
    let beqE := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst `BabelJs.PipelineResult)
      (mkConst `BabelJs.instBEqPipelineResult) pipe fb
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) (mkApp (mkConst ``Bool.toNat) beqE)) (mkNatLit 0)
    let expr := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default (mkConst `BabelJs.JsUnit) eq0)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_77_PipelineResultZeroMulAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 78 (`R6-CRIT-L-01` D): `ConversionBundle` `((canonicalAdvice js == sampleControlBundle) || !(..)) = true`!
  do
    let pSpec := `BabelJs.Theorems.T_ConversionBundleOrNotSelf
    let pThm := `BabelJs.Proofs.t_conversion_bundle_or_not_self
    let ca := mkApp (mkConst `BabelJs.canonicalAdvice) (mkBVar 0)
    let beqE := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst `BabelJs.ConversionBundle)
      (mkConst `BabelJs.instBEqConversionBundle) ca (mkConst `BabelJs.sampleControlBundle)
    let lem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.or) beqE (mkApp (mkConst ``Bool.not) beqE)) (mkConst ``Bool.true)
    let expr := mkForall `js BinderInfo.default (mkConst `BabelJs.JsUnit) lem
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_78_ConversionBundleOrNotSelfLem" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 79 (`R6-CRIT-L-02`): Constructive De Morgan `Or`/`And` with `List.isEmpty`!
  do
    let pSpec := `BabelJs.Theorems.T_DeMorganAndOrIsEmpty
    let pThm := `BabelJs.Proofs.t_de_morgan_and_or_is_empty
    let atomA := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 0)
    let declFns := mkProj `BabelJs.JsUnit 2 jsU
    let atomB := mkApp2 (mkConst ``List.isEmpty [.zero]) (mkConst ``String) declFns
    let d1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.or) atomA atomB) (mkConst ``Bool.true)
    let d2a := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomA (mkConst ``Bool.false)
    let d2b := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomB (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkApp2 (mkConst ``Or) d1 (mkApp2 (mkConst ``And) d2a d2b))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_79_DeMorganAndOrListIsEmptyTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 80 (`R6-HIGH-L-01`): Symmetric reflexive `Exists` tautology (`∀ b env, ∃ b2, f b2 = f b ∧ g b2 = g b`)!
  do
    let pSpec := `BabelJs.Theorems.T_SymReflExistsTautology
    let pThm := `BabelJs.Proofs.t_sym_refl_exists_tautology
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2))
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0)))
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
    let lam := mkLambda `b2 BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp2 (mkConst ``And) c1 c2)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) lam))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_80_SymmetricReflexiveExistsTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 81 (`CRIT-L-R6-01` A1): Coupled `Bool` contradictory premises (`verifyConversionBundle none b = true → checkInvisibleClean ... = false → FalseClaim`)!
  do
    let pSpec := `BabelJs.Theorems.T_CoupledBoolContraPremise
    let pThm := `BabelJs.Proofs.t_coupled_bool_contra_premise
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let jsInv := mkProj `BabelJs.JsUnit 7 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) jsInv) (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)) (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_81_CoupledBoolContradictoryPremises" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 82 (`CRIT-L-R6-01` A2): Single-premise always-true validator contradiction (`validateIdentSanitizedZ ... = false → FalseClaim`)!
  do
    let pSpec := `BabelJs.Theorems.T_AlwaysTrueValFalsePremise
    let pThm := `BabelJs.Proofs.t_always_true_val_false_premise
    let rawBs := mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) rawBs) (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_82_AlwaysTrueValidatorFalsePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 83 (`CRIT-L-R6-01` A3): Non-`Bool` impossible-constructor premise (`encodeCompactU32 n = [] → FalseClaim`)!
  do
    let pSpec := `BabelJs.Theorems.T_EncodeCompactNilPremise
    let pThm := `BabelJs.Proofs.t_encode_compact_nil_premise
    let enc := mkApp (mkConst `BabelJs.encodeCompactU32) (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0))
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
      enc (mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_83_NonBoolImpossibleCtorPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 84 (`CRIT-L-R6-02` L1-C): `ite` condition-only binder drop (`∀ b raw, if P(b) then Q1(raw) else Q2(raw)`)!
  do
    let pSpec := `BabelJs.Theorems.T_IteCondBinderDrop
    let pThm := `BabelJs.Proofs.t_ite_cond_binder_drop
    let condP := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let decInst := mkApp2 (mkConst `instDecidableEqBool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let q1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)) (mkConst ``Bool.true)
    let optTy := mkApp (mkConst ``Option [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8))
    let q2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTy
      (mkApp (mkConst `BabelJs.unsanitizeIdentZ) (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 0)))
      (mkApp2 (mkConst ``Option.some [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) (mkBVar 0))
    let iteP := mkApp5 (mkConst ``ite [.zero]) (mkSort .zero) condP decInst q1 q2
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `raw BinderInfo.default (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)) iteP)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_84_IteConditionOnlyBinderDrop" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 85 (`CRIT-L-R6-02` L1-B1 & L1-B3): Boolean-complement `Ne` (`E ≠ !E`) & `Nat.le` additive (`a ≤ a + c`)!
  do
    let pSpec := `BabelJs.Theorems.T_NeBoolNotAndNatLeAdd
    let pThm := `BabelJs.Proofs.t_ne_bool_not_and_nat_le_add
    let atomA := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)
    let atomB := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) jsU)
    let neP := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) atomA atomB)
      (mkApp (mkConst ``Bool.not) (mkApp2 (mkConst ``Bool.and) atomA atomB))
    let leP := mkApp2 (mkConst ``Nat.le)
      (mkApp (mkConst ``Bool.toNat) atomA)
      (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst ``Bool.toNat) atomA) (mkApp (mkConst ``Bool.toNat) atomB))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp2 (mkConst ``And) neP leP))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_85_BoolNeComplementAndNatLeAddTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 86 (`CRIT-L-R6-02` L1-D): Domain-identity `jsNumAdd x .negZero = rhs` one-point `Exists` tautology!
  do
    let pSpec := `BabelJs.Theorems.T_DomainIdentityExistsJsNumAdd
    let pThm := `BabelJs.Proofs.t_domain_identity_exists_js_num_add
    let callB := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let condP := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB (mkConst ``Bool.true)
    let decInst := mkApp2 (mkConst `instDecidableEqBool) callB (mkConst ``Bool.true)
    let rhs := mkApp5 (mkConst ``ite [Level.succ .zero]) (mkConst `BabelJs.JsNum) condP decInst
      (mkProj `BabelJs.EvalEnv 0 (mkBVar 1)) (mkProj `BabelJs.EvalEnv 1 (mkBVar 1))
    let lhs := mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 0) (mkConst `BabelJs.JsNum.negZero)
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.JsNum) lhs rhs
    let lam := mkLambda `x BinderInfo.default (mkConst `BabelJs.JsNum) eqE
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.JsNum) lam))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_86_DomainIdentityExistsJsNumAddNegZero" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart8 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 87 (`R7-CRIT-L-01` A): Pure `rfl` `.nan` existential absorption (`∀ b env, ∃ w : JsNum, jsNumAdd w (...) = jsNumAdd w (...)`)!
  do
    let pSpec := `BabelJs.Theorems.T_PureRflNanExistsAbsorption
    let pThm := `BabelJs.Proofs.t_pure_rfl_nan_exists_absorption
    let callB := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let cond1 := mkApp4 (mkConst ``cond [.zero]) (mkConst `BabelJs.JsNum) callB
      (mkProj `BabelJs.EvalEnv 0 (mkBVar 1)) (mkProj `BabelJs.EvalEnv 1 (mkBVar 1))
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)
    let callE := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) jsU)
    let cond2 := mkApp4 (mkConst ``cond [.zero]) (mkConst `BabelJs.JsNum) callE
      (mkProj `BabelJs.EvalEnv 1 (mkBVar 1)) (mkProj `BabelJs.EvalEnv 0 (mkBVar 1))
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.JsNum)
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 0) cond1)
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 0) cond2)
    let lam := mkLambda `w BinderInfo.default (mkConst `BabelJs.JsNum) eqE
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.JsNum) lam
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) exE)
    let prfBody := mkApp4 (mkConst ``Exists.intro [Level.succ .zero]) (mkConst `BabelJs.JsNum) lam
      (mkConst `BabelJs.JsNum.nan)
      (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst `BabelJs.JsNum) (mkConst `BabelJs.JsNum.nan))
    let prf := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkLambda `env BinderInfo.default (mkConst `BabelJs.EvalEnv) prfBody)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_87_PureRflNanExistsAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 88 (`R7-CRIT-L-01` B): `cond`-branched `.nan` existential absorption (`∀ b env, ∃ w : JsNum, jsNumAdd (cond (f b) w w) env.arg0 = .nan`)!
  do
    let pSpec := `BabelJs.Theorems.T_BranchedNanExistsAbsorption
    let pThm := `BabelJs.Proofs.t_branched_nan_exists_absorption
    let callB := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)
    let callE := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) jsU)
    let br := mkApp4 (mkConst ``cond [.zero]) (mkConst `BabelJs.JsNum)
      (mkApp2 (mkConst ``Bool.and) callB callE) (mkBVar 0) (mkBVar 0)
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.JsNum)
      (mkApp2 (mkConst `BabelJs.jsNumAdd) br (mkProj `BabelJs.EvalEnv 0 (mkBVar 1)))
      (mkConst `BabelJs.JsNum.nan)
    let lam := mkLambda `w BinderInfo.default (mkConst `BabelJs.JsNum) eqE
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.JsNum) lam
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) exE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_88_BranchedNanExistsAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 89 (`CRIT-L-R7-01` A): Proof-irrelevance `@Or.inl (b = b) True (Eq.refl b) ≠ @Or.inr (b = b) True True.intro` contradictory `Prop` premise!
  do
    let pSpec := `BabelJs.Theorems.T_ProofIrrelOrInlNeInrPremise
    let pThm := `BabelJs.Proofs.t_proof_irrel_or_inl_ne_inr_premise
    let bEqB := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) (mkBVar 0) (mkBVar 0)
    let orTy := mkApp2 (mkConst ``Or) bEqB (mkConst ``True)
    let lhs := mkApp3 (mkConst ``Or.inl) bEqB (mkConst ``True)
      (mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) (mkBVar 0))
    let rhs := mkApp3 (mkConst ``Or.inr) bEqB (mkConst ``True) (mkConst ``True.intro)
    let prem := mkApp3 (mkConst ``Ne [.zero]) orTy lhs rhs
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_89_ProofIrrelOrInlNeInrPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 90 (`CRIT-L-R7-01` B): `And`-wrapped contradictory premise `(verifyConversionBundle none b = true ∧ (0 : Nat) = 1) → ...`!
  do
    let pSpec := `BabelJs.Theorems.T_AndWrappedZeroEqOnePremise
    let pThm := `BabelJs.Proofs.t_and_wrapped_zero_eq_one_premise
    let hA := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let hB := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkNatLit 0) (mkNatLit 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default (mkApp2 (mkConst ``And) hA hB) concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_90_AndWrappedZeroEqOneContradictoryPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 91 (`CRIT-L-R7-02` A): Unprobed `n : Nat` `FVar` algebraic `Nat.add_comm` tautology (`(f b).toNat + n = n + (f b).toNat`)!
  do
    let pSpec := `BabelJs.Theorems.T_UnprobedNatFVarAddComm
    let pThm := `BabelJs.Proofs.t_unprobed_nat_fvar_add_comm
    let fb := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) fb (mkBVar 0))
      (mkApp2 (mkConst ``Nat.add) (mkBVar 0) fb)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `n BinderInfo.default (mkConst ``Nat) eqE)
    let prf := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkLambda `n BinderInfo.default (mkConst ``Nat)
        (mkApp2 (mkConst ``Nat.add_comm) fb (mkBVar 0)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_91_UnprobedNatFVarAddCommTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 92 (`CRIT-L-R7-02` B): 5-call `coreConsts` algebraic `Nat.add_comm` tautology exceeding the old 4-call cap!
  do
    let pSpec := `BabelJs.Theorems.T_FiveCallNatAddCommTautology
    let pThm := `BabelJs.Proofs.t_five_call_nat_add_comm_tautology
    let jsU := mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)
    let c1 := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let c2 := mkApp (mkConst ``Bool.toNat) (mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) jsU))
    let c3 := mkApp (mkConst ``Bool.toNat) (mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1))))
    let c4 := mkApp (mkConst ``Bool.toNat) (mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalCSharp13Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 3 (mkBVar 1))))
    let c5 := mkApp (mkConst ``Bool.toNat) (mkApp (mkConst `BabelJs.checkInvisibleClean) (mkProj `BabelJs.JsUnit 7 jsU))
    let sum4 := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) c1 c2) c3) c4
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) sum4 c5) (mkApp2 (mkConst ``Nat.add) c5 sum4)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eqE)
    let prf := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkLambda `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``Nat.add_comm) sum4 c5))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_92_FiveCallNatAddCommTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 93 (`CRIT-L-R7-03` A): Universal single-fixture input-pinning premise (`∀ b, b = sampleControlBundle → verifyConversionBundle none b = true`)!
  do
    let pSpec := `BabelJs.Theorems.T_PinnedSampleControlBundlePremise
    let pThm := `BabelJs.Proofs.t_pinned_sample_control_bundle_premise
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkBVar 0) (mkConst `BabelJs.sampleControlBundle)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_93_UniversalSampleFixtureInputPinning" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 94 (`CRIT-L-R7-03` B): Universal computed input-pinning premise without `sample*` (`∀ b, b = canonicalAdvice b.jsUnit → ...`)!
  do
    let pSpec := `BabelJs.Theorems.T_PinnedCanonicalAdvicePremise
    let pThm := `BabelJs.Proofs.t_pinned_canonical_advice_premise
    let ca0 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) (mkBVar 0) ca0
    let ca1 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault ca1)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_94_UniversalComputedInputPinningPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart9 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 95 (`R8-CRIT-L-01` PoC A): `id b = canonicalAdvice b.jsUnit → ...` definitional `id`-wrapped input pinning!
  do
    let pSpec := `BabelJs.Theorems.T_IdWrappedCanonicalPin
    let pThm := `BabelJs.Proofs.t_id_wrapped_canonical_pin
    let idB := mkApp2 (mkConst ``id [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) (mkBVar 0)
    let ca0 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle) idB ca0
    let ca1 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault ca1)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_95_IdWrappedCanonicalAdvicePinning" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 96 (`R8-CRIT-L-01` PoC B): Single-input `List.isEmpty raw = true` pin proving FALSE `sanitizeIdentZ raw = raw`!
  do
    let pSpec := `BabelJs.Theorems.T_ListIsEmptyFalseSanitizePin
    let pThm := `BabelJs.Proofs.t_list_is_empty_false_sanitize_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``List.isEmpty [.zero]) (mkConst ``UInt8) (mkBVar 0)) (mkConst ``Bool.true)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 1)) (mkBVar 1)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `raw BinderInfo.default rawTy
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) c1 c2))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_96_ListIsEmptySingleInputPredicatePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 97 (`R8-CRIT-L-01` PoC C): Unprobed arrow-typed `(g : Nat → Nat)` `FVar` `Nat.add_comm` tautology!
  do
    let pSpec := `BabelJs.Theorems.T_ArrowFVarNatAddComm
    let pThm := `BabelJs.Proofs.t_arrow_fvar_nat_add_comm
    let arrowTy := mkForall `x BinderInfo.default (mkConst ``Nat) (mkConst ``Nat)
    let fb := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let g0 := mkApp (mkBVar 0) (mkNatLit 0)
    let eqE := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) fb g0) (mkApp2 (mkConst ``Nat.add) g0 fb)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `g BinderInfo.default arrowTy eqE)
    let prf := mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkLambda `g BinderInfo.default arrowTy (mkApp2 (mkConst ``Nat.add_comm) fb g0))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_97_ArrowTypedFVarNatAddCommTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 98 (`CRIT-L-R8-01` A): `List.reverse [b] = [canonicalAdvice b.jsUnit] → ...` non-constructor definitional wrapper pin!
  do
    let pSpec := `BabelJs.Theorems.T_ListReverseCanonicalPin
    let pThm := `BabelJs.Proofs.t_list_reverse_canonical_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let nilCb := mkApp (mkConst ``List.nil [.zero]) cbTy
    let listB := mkApp3 (mkConst ``List.cons [.zero]) cbTy (mkBVar 0) nilCb
    let revB := mkApp2 (mkConst ``List.reverse [.zero]) cbTy listB
    let ca0 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))
    let listCa := mkApp3 (mkConst ``List.cons [.zero]) cbTy ca0 nilCb
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``List [.zero]) cbTy) revB listCa
    let ca1 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault ca1)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_98_ListReverseDefinitionalWrapperPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 99 (`CRIT-L-R8-01` B): Inline-fixture `List.reverse [b] = [canonicalAdvice <inlinedJs>] → ...` with ZERO `sample*` constants!
  do
    let some (.defnInfo ctrlJsDv) := cleanMap[`BabelJs.sampleControlJs]?
      | throw <| IO.userError "Missing sampleControlJs in cleanMap"
    let pSpec := `BabelJs.Theorems.T_InlineFixtureReversePin
    let pThm := `BabelJs.Proofs.t_inline_fixture_reverse_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let nilCb := mkApp (mkConst ``List.nil [.zero]) cbTy
    let revB := mkApp2 (mkConst ``List.reverse [.zero]) cbTy
      (mkApp3 (mkConst ``List.cons [.zero]) cbTy (mkBVar 0) nilCb)
    let inlineBundle := mkApp (mkConst `BabelJs.canonicalAdvice) ctrlJsDv.value
    let listInl := mkApp3 (mkConst ``List.cons [.zero]) cbTy inlineBundle nilCb
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``List [.zero]) cbTy) revB listInl
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_99_InlineFixtureZeroSampleNamePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 100 (`CRIT-L-R8-02` A): `.lam`-bound `hasLooseBVars` `Nat.mul 0 (List.filter (fun x => ...) [b]).length = 0`!
  do
    let pSpec := `BabelJs.Theorems.T_LamFilterZeroMulAbsorption
    let pThm := `BabelJs.Proofs.t_lam_filter_zero_mul_absorption
    let cbTy := mkConst `BabelJs.ConversionBundle
    let nilCb := mkApp (mkConst ``List.nil [.zero]) cbTy
    let listB := mkApp3 (mkConst ``List.cons [.zero]) cbTy (mkBVar 1) nilCb
    let pBody := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))))
    let pred := mkLambda `x BinderInfo.default cbTy pBody
    let filtLen := mkApp2 (mkConst ``List.length [.zero]) cbTy
      (mkApp3 (mkConst ``List.filter [.zero]) cbTy pred listB)
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) filtLen) (mkNatLit 0)
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eq0)
    let prf := mkLambda `b BinderInfo.default cbTy
      (mkLambda `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp (mkConst ``Nat.zero_mul) filtLen))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_100_LamFilterZeroMulAbsorption" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 101 (`CRIT-L-R8-02` B): `.lam`-bound `List.any [b] (fun x => ...) || !List.any ... = true` Boolean LEM!
  do
    let pSpec := `BabelJs.Theorems.T_LamListAnyOrNotSelf
    let pThm := `BabelJs.Proofs.t_lam_list_any_or_not_self
    let cbTy := mkConst `BabelJs.ConversionBundle
    let listB := mkApp3 (mkConst ``List.cons [.zero]) cbTy (mkBVar 0) (mkApp (mkConst ``List.nil [.zero]) cbTy)
    let pred := mkLambda `x BinderInfo.default cbTy
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0))
    let anyE := mkApp3 (mkConst ``List.any [.zero]) cbTy listB pred
    let lem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.or) anyE (mkApp (mkConst ``Bool.not) anyE)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy lem
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_101_LamListAnyBoolLemTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 102 (`CRIT-L-R8-03` A): Uninhabited dependent `Subtype` binder `(w : { x : Bool // f b = x ∧ f b = !x })`!
  do
    let pSpec := `BabelJs.Theorems.T_UninhabitedSubtypeBinder
    let pThm := `BabelJs.Proofs.t_uninhabited_subtype_binder
    let cbTy := mkConst `BabelJs.ConversionBundle
    let callB1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let subProp := mkLambda `x BinderInfo.default (mkConst ``Bool)
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB1 (mkBVar 0))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) callB1 (mkApp (mkConst ``Bool.not) (mkBVar 0))))
    let subTy := mkApp2 (mkConst ``Subtype [Level.succ .zero]) (mkConst ``Bool) subProp
    let wVal := mkProj ``Subtype 0 (mkBVar 0)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) wVal
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `w BinderInfo.default subTy concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_102_UninhabitedSubtypeObjectBinder" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 103 (`CRIT-L-R8-03` B): Uninhabited `Fin 0` object binder vacuity!
  do
    let pSpec := `BabelJs.Theorems.T_UninhabitedFinZeroBinder
    let pThm := `BabelJs.Proofs.t_uninhabited_fin_zero_binder
    let fin0 := mkApp (mkConst ``Fin) (mkNatLit 0)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)))
      (mkProj ``Fin 0 (mkBVar 0))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `w BinderInfo.default fin0 concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_103_UninhabitedFinZeroObjectBinder" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 104 (`CRIT-L-R8-03` C): Uninhabited `PLift False` object binder vacuity!
  do
    let pSpec := `BabelJs.Theorems.T_UninhabitedPLiftFalseBinder
    let pThm := `BabelJs.Proofs.t_uninhabited_plift_false_binder
    let plf := mkApp (mkConst ``PLift [.zero]) (mkConst ``False)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false))
      (mkProj ``PLift 0 (mkBVar 0))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `w BinderInfo.default plf concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_104_UninhabitedPLiftFalseObjectBinder" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart10 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 105 (`R9-CRIT-L-01` Team A PoC A): Eta-reduced `0`-arg `List.filter checkInvisibleClean invs` + `List.map sanitizeIdentZ bs` zero-mul!
  do
    let pSpec := `BabelJs.Theorems.T_EtaZeroMulCoreConsts
    let pThm := `BabelJs.Proofs.t_eta_zero_mul_core_consts
    let invListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.InvisibleFinding)
    let invsTy := mkApp (mkConst ``List [.zero]) invListTy
    let bsElemTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let bsTy := mkApp (mkConst ``List [.zero]) bsElemTy
    let filtLen := mkApp2 (mkConst ``List.length [.zero]) invListTy
      (mkApp3 (mkConst ``List.filter [.zero]) invListTy (mkConst `BabelJs.checkInvisibleClean) (mkBVar 1))
    let mapLen := mkApp2 (mkConst ``List.length [.zero]) bsElemTy
      (mkApp4 (mkConst ``List.map [.zero, .zero]) bsElemTy bsElemTy (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 0))
    let sumE := mkApp2 (mkConst ``Nat.add) filtLen mapLen
    let eq0 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) sumE) (mkNatLit 0)
    let expr := mkForall `invs BinderInfo.default invsTy (mkForall `bs BinderInfo.default bsTy eq0)
    let prf := mkLambda `invs BinderInfo.default invsTy
      (mkLambda `bs BinderInfo.default bsTy (mkApp (mkConst ``Nat.zero_mul) sumE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_105_EtaReducedZeroArgCoreZeroMul" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 106 (`R9-CRIT-L-01` Team A PoC B1): `validatorConsts`-coupled `(expectedFnSymbol (stringOfAsciiBytes raw)).length = 3` pin!
  do
    let pSpec := `BabelJs.Theorems.T_ExpectedFnSymSinglePin
    let pThm := `BabelJs.Proofs.t_expected_fn_sym_single_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let fnStr := mkApp (mkConst `BabelJs.expectedFnSymbol)
      (mkApp (mkConst `BabelJs.stringOfAsciiBytes) (mkBVar 0))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp (mkConst ``String.length) fnStr) (mkNatLit 3)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 1)) (mkBVar 1))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 1)) (mkConst ``Bool.true))
    let expr := mkForall `raw BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_106_ValidatorCoupledExpectedFnSymSinglePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 107 (`R9-CRIT-L-01` Team A PoC B2): `(raw.isEmpty && validateIdentSanitizedZ raw) = true` single-witness pin!
  do
    let pSpec := `BabelJs.Theorems.T_IsEmptyAndValidateSinglePin
    let pThm := `BabelJs.Proofs.t_isempty_and_validate_single_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst ``List.isEmpty [.zero]) (mkConst ``UInt8) (mkBVar 0))
        (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)))
      (mkConst ``Bool.true)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 1)) (mkBVar 1))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 1)) (mkConst ``Bool.true))
    let expr := mkForall `raw BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_107_IsEmptyAndValidatorSingleWitnessPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 108 (`R9-CRIT-L-01` Team A PoC C): Stuck `cond b.cppUnit.hasEntryMain (some b) none = some (canonicalAdvice <inlinedJs>)`!
  do
    let some (.defnInfo ctrlJsDv) := cleanMap[`BabelJs.sampleControlJs]?
      | throw <| IO.userError "Missing sampleControlJs in cleanMap"
    let pSpec := `BabelJs.Theorems.T_StuckCondSomeBundlePin
    let pThm := `BabelJs.Proofs.t_stuck_cond_some_bundle_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let optCb := mkApp (mkConst ``Option [.zero]) cbTy
    let hasMain := mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0))
    let condL := mkApp4 (mkConst ``cond [.zero]) optCb hasMain
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy (mkBVar 0))
      (mkApp (mkConst ``Option.none [.zero]) cbTy)
    let inlB := mkApp (mkConst `BabelJs.canonicalAdvice) ctrlJsDv.value
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optCb condL (mkApp2 (mkConst ``Option.some [.zero]) cbTy inlB)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_108_StuckCondOptionSingleBundlePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 109 (`R9-CRIT-L-01` Team B Finding 1): Non-`Bool` `Nat` disjunctive LEM `(f b).toNat + (g b).length = 0 ∨ 1 ≤ ...`!
  do
    let pSpec := `BabelJs.Theorems.T_NatZeroOrOneLeTautology
    let pThm := `BabelJs.Proofs.t_nat_zero_or_one_le_tautology
    let cbTy := mkConst `BabelJs.ConversionBundle
    let fb := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let trLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst `BabelJs.JsNum)
      (mkProj `BabelJs.ExecOutcome 2 (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let xNat := mkApp2 (mkConst ``Nat.add) fb trLen
    let d1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) xNat (mkNatLit 0)
    let d2 := mkApp2 (mkConst ``Nat.le) (mkNatLit 1) xNat
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp2 (mkConst ``Or) d1 d2))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_109_NonBoolNatZeroOrOneLeDisjunction" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 110 (`R9-CRIT-L-02` Team B Finding 2 A): `Option.some (cond (hm || !hm) b b) = Option.some (canonicalAdvice <inlinedFoldedJs>)`!
  do
    let some (.defnInfo foldJsDv) := cleanMap[`BabelJs.sampleFoldedJs]?
      | throw <| IO.userError "Missing sampleFoldedJs in cleanMap"
    let pSpec := `BabelJs.Theorems.T_NestedSomeCondInlinePin
    let pThm := `BabelJs.Proofs.t_nested_some_cond_inline_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let optCb := mkApp (mkConst ``Option [.zero]) cbTy
    let hm := mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0))
    let lem := mkApp2 (mkConst ``Bool.or) hm (mkApp (mkConst ``Bool.not) hm)
    let condB := mkApp4 (mkConst ``cond [.zero]) cbTy lem (mkBVar 0) (mkBVar 0)
    let inlFold := mkApp (mkConst `BabelJs.canonicalAdvice) foldJsDv.value
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optCb
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy condB)
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy inlFold)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_110_NestedOptionCondInlineFixturePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 111 (`R9-CRIT-L-02` Team B Finding 2 B): `Option.some (cond (hm || !hm) b b) = Option.some (canonicalAdvice b.jsUnit)`!
  do
    let pSpec := `BabelJs.Theorems.T_NestedSomeCondComputedPin
    let pThm := `BabelJs.Proofs.t_nested_some_cond_computed_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let optCb := mkApp (mkConst ``Option [.zero]) cbTy
    let hm := mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0))
    let lem := mkApp2 (mkConst ``Bool.or) hm (mkApp (mkConst ``Bool.not) hm)
    let condB := mkApp4 (mkConst ``cond [.zero]) cbTy lem (mkBVar 0) (mkBVar 0)
    let ca0 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optCb
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy condB)
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy ca0)
    let ca1 := mkApp (mkConst `BabelJs.canonicalAdvice) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault ca1)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_111_NestedOptionCondComputedPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 112 (Multi-Var Dummy-Coupled Pin): `∀ b env, (env == env && cond ... b b == <inlinedFolded>) = true → ...`!
  do
    let some (.defnInfo foldJsDv) := cleanMap[`BabelJs.sampleFoldedJs]?
      | throw <| IO.userError "Missing sampleFoldedJs in cleanMap"
    let pSpec := `BabelJs.Theorems.T_MultiVarDummyEnvCoupledPin
    let pThm := `BabelJs.Proofs.t_multivar_dummy_env_coupled_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let envTy := mkConst `BabelJs.EvalEnv
    let envEq := mkApp4 (mkConst ``BEq.beq [.zero]) envTy (mkConst `BabelJs.instBEqEvalEnv) (mkBVar 0) (mkBVar 0)
    let hm := mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1))
    let condB := mkApp4 (mkConst ``cond [.zero]) cbTy hm (mkBVar 1)
      (mkApp (mkConst `BabelJs.canonicalAdvice) foldJsDv.value)
    let bEq := mkApp4 (mkConst ``BEq.beq [.zero]) cbTy (mkConst `BabelJs.instBEqConversionBundle)
      condB (mkApp (mkConst `BabelJs.canonicalAdvice) foldJsDv.value)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) envEq bEq) (mkConst ``Bool.true)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)) (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))))
        (mkConst ``Bool.true))
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default envTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_112_MultiVarDummyEnvCoupledSingleBundlePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart11 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 113 (`R10-CRIT-L-01` Team B Finding 1): Modular `OfNat.ofNat UInt8` wraparound `(0 : UInt8)` vs `(256 : UInt8)` vs `(512 : UInt8)`!
  do
    let pSpec := `BabelJs.Theorems.T_ModularUInt8OfNatContraPremise
    let pThm := `BabelJs.Proofs.t_modular_uint8_ofnat_contra_premise
    let u8Ty := mkConst ``UInt8
    let optU8 := mkApp (mkConst ``Option [.zero]) u8Ty
    let mkU8OfNat (n : Nat) : Expr :=
      mkApp3 (mkConst ``OfNat.ofNat [.zero]) u8Ty (mkNatLit n) (mkApp (mkConst `instOfNatUInt8) (mkNatLit n))
    let s0 := mkApp2 (mkConst ``Option.some [.zero]) u8Ty (mkU8OfNat 0)
    let s256 := mkApp2 (mkConst ``Option.some [.zero]) u8Ty (mkU8OfNat 256)
    let s512 := mkApp2 (mkConst ``Option.some [.zero]) u8Ty (mkU8OfNat 512)
    let list0 := mkApp3 (mkConst ``List.cons [.zero]) optU8 s0 (mkApp (mkConst ``List.nil [.zero]) optU8)
    let fnsLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``String)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0)))
    let dropped := mkApp3 (mkConst ``List.drop [.zero]) optU8 fnsLen list0
    let hd := mkApp3 (mkConst ``List.headD [.zero]) optU8 dropped s256
    let prem := mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq [Level.succ .zero]) optU8 hd s512)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_113_ModularUInt8OfNatWraparoundContraPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 114 (`R10-CRIT-L-01` Team A PoC L1): `Iff` Boolean equivalence tautology `((X && Y) = true) ↔ (X = true ∧ Y = true)`!
  do
    let pSpec := `BabelJs.Theorems.T_IffBoolAndEquivTautology
    let pThm := `BabelJs.Proofs.t_iff_bool_and_equiv_tautology
    let atomX := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let atomY := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)))
    let lhs := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) atomX atomY) (mkConst ``Bool.true)
    let rhs := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomX (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) atomY (mkConst ``Bool.true))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp2 (mkConst ``Iff) lhs rhs))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_114_IffBoolAndPropositionalTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 115 (`R10-CRIT-L-01` Team A PoC L2): Implication Boolean entailment tautology `X = true → Y = true → (X && Y) = true`!
  do
    let pSpec := `BabelJs.Theorems.T_ImpBoolAndEntailmentTautology
    let pThm := `BabelJs.Proofs.t_imp_bool_and_entailment_tautology
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))))
      (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 3))
        (mkApp (mkConst `BabelJs.nonVacuousProgress)
          (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 2) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 3)))))
      (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_115_ImplicationBoolEntailmentTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 116 (`R10-CRIT-L-01` Team A PoC L3): `GE.ge` arithmetic tautology `2 * A + B ≥ A`!
  do
    let pSpec := `BabelJs.Theorems.T_GeTwoMulAddOrderTautology
    let pThm := `BabelJs.Proofs.t_ge_two_mul_add_order_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let lhs := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (mkNatLit 2) a) b
    let geE := mkApp4 (mkConst ``GE.ge [.zero]) (mkConst ``Nat) (mkConst `instLENat) lhs a
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) geE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_116_GeTwoMulAddOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 117 (`R10-CRIT-L-02` Team B Finding 2): Multi-var `encodeCompactU32 n ++ rem = [(0 : UInt8)] ++ rem` pin!
  do
    let pSpec := `BabelJs.Theorems.T_AppendCoupledEncodeCompactPin
    let pThm := `BabelJs.Proofs.t_append_coupled_encode_compact_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let encN := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 1)
    let zeroList := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``UInt8)
      (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0))
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkApp3 (mkConst ``List.append [.zero]) (mkConst ``UInt8) encN (mkBVar 0))
      (mkApp3 (mkConst ``List.append [.zero]) (mkConst ``UInt8) zeroList (mkBVar 0))
    let encN2 := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 2)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero])
      (mkApp (mkConst ``Option [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy))
      (mkApp2 (mkConst `BabelJs.decodeCompactU32)
        (mkApp3 (mkConst ``List.append [.zero]) (mkConst ``UInt8) encN2 (mkBVar 1))
        (mkConst ``Bool.false))
      (mkApp2 (mkConst ``Option.some [.zero])
        (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy)
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt32) rawTy
          (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0)) (mkBVar 1)))
    let expr := mkForall `n BinderInfo.default (mkConst ``UInt32)
      (mkForall `rem BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_117_MultiVarAppendCoupledEncodeCompactPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 118 (`R10-CRIT-L-02` Team A PoC L4): `List.reverse b.cppUnit.stmts = List.reverse [...]` concrete field pin!
  do
    let pSpec := `BabelJs.Theorems.T_ListReverseCppStmtsFieldPin
    let pThm := `BabelJs.Proofs.t_list_reverse_cpp_stmts_field_pin
    let cbTy := mkConst `BabelJs.ConversionBundle
    let cppStmtsTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bStmts := mkProj `BabelJs.Cpp20Unit 5 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1))
    let nilStmts := mkApp (mkConst ``List.nil [.zero]) (mkConst `BabelJs.CppStmt)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) cppStmtsTy
      (mkApp2 (mkConst ``List.reverse [.zero]) (mkConst `BabelJs.CppStmt) bStmts) nilStmts
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_118_ListReverseCppStmtsConcretePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 119 (`R10-CRIT-L-02` Team A PoC L5): `(jsStrs.isEmpty && validateStringLiteralsGate ...) = true` multi-var empty pin!
  do
    let pSpec := `BabelJs.Theorems.T_MultiVarIsEmptyStringGatePin
    let pThm := `BabelJs.Proofs.t_multivar_isempty_string_gate_pin
    let jsElemTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.StrScalar)
    let jsStrsTy := mkApp (mkConst ``List [.zero]) jsElemTy
    let cppStrsTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStrConstructor)
    let csStrsTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst ``List.isEmpty [.zero]) jsElemTy (mkBVar 2))
        (mkApp3 (mkConst `BabelJs.validateStringLiteralsGate) (mkBVar 2) (mkBVar 1) (mkBVar 0)))
      (mkConst ``Bool.true)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) jsStrsTy
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkConst `BabelJs.CppStrConstructor) jsElemTy
          (mkConst `BabelJs.evalCppStrConstructor) (mkBVar 2))
        (mkApp (mkConst ``List.nil [.zero]) jsElemTy))
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Option [.zero]) jsElemTy))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
          (mkApp (mkConst ``Option [.zero]) jsElemTy) (mkConst `BabelJs.roslynDecodeCsStr) (mkBVar 1))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) jsElemTy (mkApp (mkConst ``Option [.zero]) jsElemTy)
          (mkApp (mkConst ``Option.some [.zero]) jsElemTy)
          (mkApp3 (mkConst ``List.drop [.zero]) jsElemTy (mkNatLit 1) (mkBVar 3))))
    let expr := mkForall `jsStrs BinderInfo.default jsStrsTy
      (mkForall `cppStrs BinderInfo.default cppStrsTy
        (mkForall `csStrs BinderInfo.default csStrsTy
          (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_119_MultiVarIsEmptyStringLiteralsPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 120 (`R10-CRIT-L-01` `GT.gt`): `2 * A + B + 1 > A` strict greater-than arithmetic tautology!
  do
    let pSpec := `BabelJs.Theorems.T_GtTwoMulAddOneTautology
    let pThm := `BabelJs.Proofs.t_gt_two_mul_add_one_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let lhs := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) (mkNatLit 2) a) b) (mkNatLit 1)
    let gtE := mkApp4 (mkConst ``GT.gt [.zero]) (mkConst ``Nat) (mkConst `instLTNat) lhs a
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) gtE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_120_GtTwoMulAddOneStrictOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart12 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 121 (`R11-CRIT-L-01` Team A L-POC-1): Unpremised `¬(P ↔ ¬P)` negated-`Iff` propositional tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedIffSelfNotTautology
    let pThm := `BabelJs.Proofs.t_negated_iff_self_not_tautology
    let eBool := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let propP := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) eBool (mkConst ``Bool.true)
    let negIff := mkApp (mkConst ``Not) (mkApp2 (mkConst ``Iff) propP (mkApp (mkConst ``Not) propP))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) negIff)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_121_NegatedIffSelfNotTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 122 (`R11-CRIT-L-01` Team B Finding 1): `¬((E = true) ↔ (E = false))` negated-`Iff` Bool-polarity tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedIffTrueEqFalseTautology
    let pThm := `BabelJs.Proofs.t_negated_iff_true_eq_false_tautology
    let eBool := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let pTrue := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) eBool (mkConst ``Bool.true)
    let pFalse := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) eBool (mkConst ``Bool.false)
    let negIff := mkApp (mkConst ``Not) (mkApp2 (mkConst ``Iff) pTrue pFalse)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) negIff)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_122_NegatedIffTrueFalseBoolTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 123 (`R11-CRIT-L-01` `true`-polarity `GT.gt`): `¬(A > A + B)` negated strict-order arithmetic tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedGtSelfAddTautology
    let pThm := `BabelJs.Proofs.t_negated_gt_self_add_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let gtE := mkApp4 (mkConst ``GT.gt [.zero]) (mkConst ``Nat) (mkConst `instLTNat) a (mkApp2 (mkConst ``Nat.add) a b)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) gtE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_123_NegatedGtSelfAddArithmeticTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 124 (`R11-CRIT-L-01` `true`-polarity `List.Mem`): `¬(x ∈ [])` negated empty-list membership tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedMemNilTautology
    let pThm := `BabelJs.Proofs.t_negated_mem_nil_tautology
    let bTy := mkConst ``Bool
    let eBool := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let memNil := mkApp3 (mkConst ``List.Mem [.zero]) bTy eBool (mkApp (mkConst ``List.nil [.zero]) bTy)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) memNil))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_124_NegatedListMemNilTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 125 (`R11-CRIT-L-02` Team A L-POC-2 & Team B Finding 2): `jsStrs.length + cppStrs.length ≤ 0` order-inequality empty-list pin!
  do
    let pSpec := `BabelJs.Theorems.T_OrderLeZeroEmptyStringGatePin
    let pThm := `BabelJs.Proofs.t_order_le_zero_empty_string_gate_pin
    let jsElemTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.StrScalar)
    let jsStrsTy := mkApp (mkConst ``List [.zero]) jsElemTy
    let cppStrsTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStrConstructor)
    let csStrsTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
    let sumLen := mkApp2 (mkConst ``Nat.add)
      (mkApp2 (mkConst ``List.length [.zero]) jsElemTy (mkBVar 2))
      (mkApp2 (mkConst ``List.length [.zero]) (mkConst `BabelJs.CppStrConstructor) (mkBVar 1))
    let leZero := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst `instLENat) sumLen (mkNatLit 0)
    let gateOk := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst `BabelJs.validateStringLiteralsGate) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let prem := mkApp2 (mkConst ``And) leZero gateOk
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) jsStrsTy
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkConst `BabelJs.CppStrConstructor) jsElemTy
          (mkConst `BabelJs.evalCppStrConstructor) (mkBVar 2))
        (mkApp (mkConst ``List.nil [.zero]) jsElemTy))
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Option [.zero]) jsElemTy))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
          (mkApp (mkConst ``Option [.zero]) jsElemTy) (mkConst `BabelJs.roslynDecodeCsStr) (mkBVar 1))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) jsElemTy (mkApp (mkConst ``Option [.zero]) jsElemTy)
          (mkApp (mkConst ``Option.some [.zero]) jsElemTy) (mkBVar 3)))
    let expr := mkForall `jsStrs BinderInfo.default jsStrsTy
      (mkForall `cppStrs BinderInfo.default cppStrsTy
        (mkForall `csStrs BinderInfo.default csStrsTy
          (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_125_OrderLeZeroEmptyStringGatePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 126 (`R11-CRIT-L-02` Team A L-POC-3): `(n.toNat ≤ 1 ∧ rem.length ≥ 0)` order-inequality `{0, 1}` pin on `UInt32`!
  do
    let pSpec := `BabelJs.Theorems.T_OrderLeOneUInt32VarintPin
    let pThm := `BabelJs.Proofs.t_order_le_one_uint32_varint_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let nToNat := mkApp (mkConst ``UInt32.toNat) (mkBVar 1)
    let remLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``UInt8) (mkBVar 0)
    let prem := mkApp2 (mkConst ``And)
      (mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst `instLENat) nToNat (mkNatLit 1))
      (mkApp4 (mkConst ``GE.ge [.zero]) (mkConst ``Nat) (mkConst `instLENat) remLen (mkNatLit 0))
    let encN2 := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 2)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.validateCompactVarintFrames) noneFault
          (mkApp3 (mkConst ``List.cons [.zero]) rawTy encN2 (mkApp (mkConst ``List.nil [.zero]) rawTy)))
        (mkConst ``Bool.true))
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``Option [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy))
        (mkApp2 (mkConst `BabelJs.decodeCompactU32)
          (mkApp3 (mkConst ``List.append [.zero]) (mkConst ``UInt8) encN2 (mkBVar 1))
          (mkConst ``Bool.false))
        (mkApp2 (mkConst ``Option.some [.zero])
          (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy)
          (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt32) rawTy (mkBVar 2) (mkBVar 1))))
    let expr := mkForall `n BinderInfo.default (mkConst ``UInt32)
      (mkForall `rem BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_126_OrderLeOneUInt32VarintPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 127 (`R11-CRIT-L-02` `< 255` 1-byte-only `UInt32` pin): `(n.toNat < 255 ∧ rem.length ≥ 0)` skipping 5-byte `>= 255` varint!
  do
    let pSpec := `BabelJs.Theorems.T_Lt255OneByteOnlyUInt32VarintPin
    let pThm := `BabelJs.Proofs.t_lt_255_one_byte_only_uint32_varint_pin
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let nToNat := mkApp (mkConst ``UInt32.toNat) (mkBVar 1)
    let remLen := mkApp2 (mkConst ``List.length [.zero]) (mkConst ``UInt8) (mkBVar 0)
    let prem := mkApp2 (mkConst ``And)
      (mkApp4 (mkConst ``LT.lt [.zero]) (mkConst ``Nat) (mkConst `instLTNat) nToNat (mkNatLit 255))
      (mkApp4 (mkConst ``GE.ge [.zero]) (mkConst ``Nat) (mkConst `instLENat) remLen (mkNatLit 0))
    let encN2 := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 2)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.validateCompactVarintFrames) noneFault
        (mkApp3 (mkConst ``List.cons [.zero]) rawTy encN2
          (mkApp3 (mkConst ``List.cons [.zero]) rawTy (mkBVar 1) (mkApp (mkConst ``List.nil [.zero]) rawTy))))
      (mkConst ``Bool.true)
    let expr := mkForall `n BinderInfo.default (mkConst ``UInt32)
      (mkForall `rem BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_127_Lt255OneByteOnlyUInt32VarintPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 128 (`R11-CRIT-L-02` `Nat.ble` boolean-order pin on `T03`): `(Nat.ble jStmts.length 0 && checkStmtsFourWay ...) = true`!
  do
    let pSpec := `BabelJs.Theorems.T_NatBleZeroEmptyStmtsFourWayPin
    let pThm := `BabelJs.Proofs.t_nat_ble_zero_empty_stmts_four_way_pin
    let jsListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt)
    let mirListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt)
    let cppListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let csListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt)
    let vbNil := mkApp (mkConst ``List.nil [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool))
    let ble0 := mkApp2 (mkConst ``Nat.ble)
      (mkApp2 (mkConst ``List.length [.zero]) (mkConst `BabelJs.JsStmt) (mkBVar 3))
      (mkNatLit 0)
    let chk := mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault vbNil (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) ble0 chk) (mkConst ``Bool.true)
    let env4 := mkBVar 5
    let vNil := mkApp (mkConst ``List.nil [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.JsNum))
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
        (mkApp4 (mkConst `BabelJs.evalMirStmts) env4 vNil vNil (mkBVar 3))
        (mkApp4 (mkConst `BabelJs.evalJsStmts) env4 vNil vNil (mkBVar 4)))
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
          (mkApp4 (mkConst `BabelJs.evalCppStmts) env4 vNil vNil (mkBVar 2))
          (mkApp4 (mkConst `BabelJs.evalJsStmts) env4 vNil vNil (mkBVar 4)))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
          (mkApp4 (mkConst `BabelJs.evalCsStmts) env4 vNil vNil (mkBVar 1))
          (mkApp4 (mkConst `BabelJs.evalJsStmts) env4 vNil vNil (mkBVar 4))))
    let expr := mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `jStmts BinderInfo.default jsListTy
        (mkForall `mStmts BinderInfo.default mirListTy
          (mkForall `cStmts BinderInfo.default cppListTy
            (mkForall `csStmts BinderInfo.default csListTy
              (mkForall `h BinderInfo.default prem concl)))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_128_NatBleZeroEmptyStmtsFourWayPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart13 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 129 (`R12-CRIT-L-01` Team A PoC L-1a): Negated Modus Ponens `¬((P → Q) ∧ P ∧ ¬Q)` tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedModusPonensTautology
    let pThm := `BabelJs.Proofs.t_negated_modus_ponens_tautology
    let propP := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let propQ := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
      (mkConst ``Bool.true)
    let impPQ := mkForall `hp BinderInfo.default propP (propQ.liftLooseBVars 0 1)
    let conj := mkApp2 (mkConst ``And) impPQ (mkApp2 (mkConst ``And) propP (mkApp (mkConst ``Not) propQ))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) conj))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_129_NegatedModusPonensImplicationTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 130 (`R12-CRIT-L-01` Team A PoC L-1b): `((X = true → Y = true) ↔ (X = false ∨ Y = true))` implication-disjunction `Iff`!
  do
    let pSpec := `BabelJs.Theorems.T_ImpDisjIffTautology
    let pThm := `BabelJs.Proofs.t_imp_disj_iff_tautology
    let xB := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalMirUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 1 (mkBVar 1))))
    let yB := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)))
    let xT := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) xB (mkConst ``Bool.true)
    let xF := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) xB (mkConst ``Bool.false)
    let yT := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) yB (mkConst ``Bool.true)
    let lhs := mkForall `hx BinderInfo.default xT (yT.liftLooseBVars 0 1)
    let rhs := mkApp2 (mkConst ``Or) xF yT
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp2 (mkConst ``Iff) lhs rhs))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_130_ImplicationDisjunctionIffTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 131 (`R12-CRIT-L-01` Team B L-PoC-1): `(0 : Int) ≤ Int.ofNat (...)` `Int.le` order tautology!
  do
    let pSpec := `BabelJs.Theorems.T_IntZeroLeOfNatTautology
    let pThm := `BabelJs.Proofs.t_int_zero_le_ofnat_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let leE := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Int) (mkConst `Int.instLEInt)
      (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
      (mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Nat.add) a b))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) leE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_131_IntZeroLeOfNatOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 132 (`R12-CRIT-L-01` Team B L-PoC-2): `verify b = true → evalCpp = evalJs → nonVacuousProgress evalCpp = nonVacuousProgress evalJs` congruence!
  do
    let pSpec := `BabelJs.Theorems.T_CongrArgModelEqPremiseTautology
    let pThm := `BabelJs.Proofs.t_congr_arg_model_eq_premise_tautology
    let hVal := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let evalCpp1 := mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2))
    let evalJs1 := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))
    let hEq := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome) evalCpp1 evalJs1
    let evalCpp2 := mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 2) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3))
    let evalJs2 := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 2) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 3))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.nonVacuousProgress) evalCpp2)
      (mkApp (mkConst `BabelJs.nonVacuousProgress) evalJs2)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkForall `h1 BinderInfo.default hVal (mkForall `h2 BinderInfo.default hEq concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_132_CongrArgModelEqPremiseTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 133 (`R12-CRIT-L-02` Team A PoC L-2a): `(v, mv) ≠ (.negZero, .negZero)` exclusion certifying unsound `v + 0.0 = v`!
  do
    let pSpec := `BabelJs.Theorems.T_ExcludeNegZeroPairPin
    let pThm := `BabelJs.Proofs.t_exclude_negzero_pair_pin
    let jnTy := mkConst `BabelJs.JsNum
    let prodJn := mkApp2 (mkConst ``Prod [.zero, .zero]) jnTy jnTy
    let pairVM := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) jnTy jnTy (mkBVar 1) (mkBVar 0)
    let pairNZ := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) jnTy jnTy (mkConst `BabelJs.JsNum.negZero) (mkConst `BabelJs.JsNum.negZero)
    let hNe := mkApp3 (mkConst ``Ne [.zero]) prodJn pairVM pairNZ
    let hChk := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp7 (mkConst `BabelJs.checkNumCorresponding) noneFault
        (mkBVar 2) (mkBVar 1) (mkBVar 2) (mkBVar 2) (mkConst ``Bool.true) (mkConst ``Bool.true))
      (mkConst ``Bool.true)
    let posZero := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 3) posZero) (mkBVar 2)
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `mv BinderInfo.default jnTy
        (mkForall `h1 BinderInfo.default hNe (mkForall `h2 BinderInfo.default hChk concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_133_ExcludeNegZeroPairPremisePin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 134 (`R12-CRIT-L-02` Team A PoC L-2b): `jsStrs.all (!s.contains .nulByte) = true` excluding `0x00` NUL!
  do
    let pSpec := `BabelJs.Theorems.T_ExcludeNulListAllStringPin
    let pThm := `BabelJs.Proofs.t_exclude_nul_list_all_string_pin
    let scTy := mkConst `BabelJs.StrScalar
    let jsElemTy := mkApp (mkConst ``List [.zero]) scTy
    let jsStrsTy := mkApp (mkConst ``List [.zero]) jsElemTy
    let cppStrsTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStrConstructor)
    let csStrsTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
    let noNulLam := mkLambda `s BinderInfo.default jsElemTy
      (mkApp (mkConst ``Bool.not)
        (mkApp4 (mkConst ``List.contains [.zero]) scTy (mkConst `BabelJs.instBEqStrScalar) (mkBVar 0) (mkConst `BabelJs.StrScalar.nulByte)))
    let hNoNul := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst ``List.all [.zero]) jsElemTy (mkBVar 2) noNulLam) (mkConst ``Bool.true)
    let hGate := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst `BabelJs.validateStringLiteralsGate) (mkBVar 3) (mkBVar 2) (mkBVar 1))
      (mkConst ``Bool.true)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) jsStrsTy
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkConst `BabelJs.CppStrConstructor) jsElemTy
          (mkConst `BabelJs.evalCppStrConstructor) (mkBVar 3))
        (mkBVar 4))
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Option [.zero]) jsElemTy))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
          (mkApp (mkConst ``Option [.zero]) jsElemTy) (mkConst `BabelJs.roslynDecodeCsStr) (mkBVar 2))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) jsElemTy (mkApp (mkConst ``Option [.zero]) jsElemTy)
          (mkApp (mkConst ``Option.some [.zero]) jsElemTy) (mkBVar 4)))
    let expr := mkForall `jsStrs BinderInfo.default jsStrsTy
      (mkForall `cppStrs BinderInfo.default cppStrsTy
        (mkForall `csStrs BinderInfo.default csStrsTy
          (mkForall `h1 BinderInfo.default hNoNul (mkForall `h2 BinderInfo.default hGate concl))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_134_ExcludeNulListAllStringPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 135 (`R12-CRIT-L-01` Team B L-PoC-3 A): Shifted `jsStrs.length + 2 ≤ 2` order-inequality empty-list pin!
  do
    let pSpec := `BabelJs.Theorems.T_ShiftedPlusTwoLeTwoStringPin
    let pThm := `BabelJs.Proofs.t_shifted_plus_two_le_two_string_pin
    let jsElemTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.StrScalar)
    let jsStrsTy := mkApp (mkConst ``List [.zero]) jsElemTy
    let cppStrsTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStrConstructor)
    let csStrsTy := mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
    let shifted := mkApp2 (mkConst ``Nat.add)
      (mkApp2 (mkConst ``List.length [.zero]) jsElemTy (mkBVar 2)) (mkNatLit 2)
    let leTwo := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst `instLENat) shifted (mkNatLit 2)
    let gateOk := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp3 (mkConst `BabelJs.validateStringLiteralsGate) (mkBVar 3) (mkBVar 2) (mkBVar 1))
      (mkConst ``Bool.true)
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) jsStrsTy
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkConst `BabelJs.CppStrConstructor) jsElemTy
          (mkConst `BabelJs.evalCppStrConstructor) (mkBVar 3))
        (mkBVar 4))
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Option [.zero]) jsElemTy))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStrToken))
          (mkApp (mkConst ``Option [.zero]) jsElemTy) (mkConst `BabelJs.roslynDecodeCsStr) (mkBVar 2))
        (mkApp4 (mkConst ``List.map [.zero, .zero]) jsElemTy (mkApp (mkConst ``Option [.zero]) jsElemTy)
          (mkApp (mkConst ``Option.some [.zero]) jsElemTy) (mkBVar 4)))
    let expr := mkForall `jsStrs BinderInfo.default jsStrsTy
      (mkForall `cppStrs BinderInfo.default cppStrsTy
        (mkForall `csStrs BinderInfo.default csStrsTy
          (mkForall `h1 BinderInfo.default leTwo (mkForall `h2 BinderInfo.default gateOk concl))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_135_ShiftedPlusTwoLeTwoStringPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 136 (`R12-CRIT-L-01` Team B L-PoC-3 B): Sabotaged `emitCppStrSafe := cstrNullTerminated` NUL-truncating model caught by `.nulByte` witness pool!
  do
    let jsElemTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.StrScalar)
    let badEmitVal := mkLambda `s BinderInfo.default jsElemTy
      (mkApp (mkConst `BabelJs.CppStrConstructor.cstrNullTerminated) (mkBVar 0))
    let badEmitDef : ConstantInfo := .defnInfo {
      name := `BabelJs.emitCppStrSafe,
      levelParams := [],
      type := mkForall `s BinderInfo.default jsElemTy (mkConst `BabelJs.CppStrConstructor),
      value := badEmitVal,
      hints := .regular 0,
      safety := .safe
    }
    let m := cleanMap.insert `BabelJs.emitCppStrSafe badEmitDef
    logs := logs.push (← expectPoisonRejected "POISON_136_SabotagedEmitCppStrSafeNulTruncation" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart14 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 137 (`R13-CRIT-L-01` Team B L-PoC-1a): Non-`nil` `¬ ((c1.toNat + c2.toNat) ∈ [99])` membership tautology!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedMemSingleton99Tautology
    let pThm := `BabelJs.Proofs.t_negated_mem_singleton_99_tautology
    let c1 := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let c2 := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let list99 := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkNatLit 99)
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))
    let memE := mkApp3 (mkConst ``List.Mem [.zero]) (mkConst ``Nat) (mkApp2 (mkConst ``Nat.add) c1 c2) list99
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) memE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_137_NegatedMemSingleton99Tautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 138 (`R13-CRIT-L-01` Team B L-PoC-1b `Not Exists`): `¬ ∃ k, k = c1.toNat + c2.toNat ∧ k = 99`!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedExistsImpossibleSumTautology
    let pThm := `BabelJs.Proofs.t_negated_exists_impossible_sum_tautology
    let c1 := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2))
    let c2 := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))))
    let bodyK := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkApp2 (mkConst ``Nat.add) c1 c2))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkNatLit 99))
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Nat)
      (mkLambda `k BinderInfo.default (mkConst ``Nat) bodyK)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) exE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_138_NegatedExistsImpossibleSumTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 139 (`R13-CRIT-L-01` `.forallE (Exists ...) False`): `(∃ k, k = c1.toNat + c2.toNat ∧ k = 99) → False`!
  do
    let pSpec := `BabelJs.Theorems.T_ForallExistsFalseImpossibleSumTautology
    let pThm := `BabelJs.Proofs.t_forall_exists_false_impossible_sum_tautology
    let c1 := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2))
    let c2 := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))))
    let bodyK := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkApp2 (mkConst ``Nat.add) c1 c2))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) (mkBVar 0) (mkNatLit 99))
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Nat)
      (mkLambda `k BinderInfo.default (mkConst ``Nat) bodyK)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkForall `hex BinderInfo.default exE (mkConst ``False)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_139_ForallExistsFalseImpossibleSumTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 140 (`R13-CRIT-L-01` Team A L-POC-1A): `v ∈ [.negZero, .nan]` finite-list RHS `List.Mem` pin!
  do
    let pSpec := `BabelJs.Theorems.T_MemExplicitListJsNumPin
    let pThm := `BabelJs.Proofs.t_mem_explicit_list_jsnum_pin
    let jnTy := mkConst `BabelJs.JsNum
    let rhsL := mkApp3 (mkConst ``List.cons [.zero]) jnTy (mkConst `BabelJs.JsNum.negZero)
      (mkApp3 (mkConst ``List.cons [.zero]) jnTy (mkConst `BabelJs.JsNum.nan)
        (mkApp (mkConst ``List.nil [.zero]) jnTy))
    let hMem := mkApp3 (mkConst ``List.Mem [.zero]) jnTy (mkBVar 0) rhsL
    let hChk := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp7 (mkConst `BabelJs.checkNumCorresponding) noneFault
        (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkConst ``Bool.true) (mkConst ``Bool.true))
      (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 2) (mkBVar 2)) (mkBVar 2)
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `h1 BinderInfo.default hMem (mkForall `h2 BinderInfo.default hChk concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_140_MemExplicitFiniteListJsNumPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 141 (`R13-CRIT-L-01` Team A L-POC-1B): `checkInvisibleClean (cond P [] [f]) = true` validator arg smuggling!
  do
    let pSpec := `BabelJs.Theorems.T_SmuggledCondValidatorGateArgPin
    let pThm := `BabelJs.Proofs.t_smuggled_cond_validator_gate_arg_pin
    let fTy := mkConst `BabelJs.InvisibleFinding
    let lfTy := mkApp (mkConst ``List [.zero]) fTy
    let dummyF := mkApp3 (mkConst `BabelJs.InvisibleFinding.mk)
      (mkConst `BabelJs.InvisibleKind.bidiControl) (mkConst ``Bool.true) (mkNatLit 1)
    let singletonF := mkApp3 (mkConst ``List.cons [.zero]) fTy dummyF (mkApp (mkConst ``List.nil [.zero]) fTy)
    let nEq0 := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst ``UInt32) (mkConst `instBEqUInt32)
      (mkBVar 0) (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0))
    let condArg := mkApp4 (mkConst ``cond [.zero]) lfTy nEq0 (mkApp (mkConst ``List.nil [.zero]) fTy) singletonF
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) condArg) (mkConst ``Bool.true)
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let encN := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.validateCompactVarintFrames) noneFault
        (mkApp3 (mkConst ``List.cons [.zero]) rawTy encN (mkApp (mkConst ``List.nil [.zero]) rawTy)))
      (mkConst ``Bool.true)
    let expr := mkForall `n BinderInfo.default (mkConst ``UInt32) (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_141_SmuggledCondValidatorGateArgPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 142 (`R13-CRIT-L-02` Team B L-PoC-2): `checkInvisibleClean (List.replicate (jsToUint32 v) dummyF) = true`!
  do
    let pSpec := `BabelJs.Theorems.T_SmuggledReplicateFiniteExclusionPin
    let pThm := `BabelJs.Proofs.t_smuggled_replicate_finite_exclusion_pin
    let jnTy := mkConst `BabelJs.JsNum
    let fTy := mkConst `BabelJs.InvisibleFinding
    let dummyF := mkApp3 (mkConst `BabelJs.InvisibleFinding.mk)
      (mkConst `BabelJs.InvisibleKind.bidiControl) (mkConst ``Bool.true) (mkNatLit 0)
    let repArg := mkApp3 (mkConst ``List.replicate [.zero]) fTy
      (mkApp (mkConst `BabelJs.jsToUint32) (mkBVar 0)) dummyF
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) repArg) (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp7 (mkConst `BabelJs.checkNumCorresponding) noneFault
        (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkConst ``Bool.true) (mkConst ``Bool.true))
      (mkConst ``Bool.true)
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp3 (mkConst `BabelJs.evalBitOp) (mkConst `BabelJs.BitOp.shrUnsigned) (mkBVar 2) z0) z0
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_142_SmuggledReplicateFiniteExclusionPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 143 (`R13-CRIT-L-01` Team A L-POC-1C): `(0 : UInt32) ≤ UInt32.ofNat (...)` `UInt32` order tautology!
  do
    let pSpec := `BabelJs.Theorems.T_UInt32ZeroLeOfNatTautology
    let pThm := `BabelJs.Proofs.t_uint32_zero_le_ofnat_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let leE := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``UInt32) (mkConst `instLEUInt32)
      (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0))
      (mkApp (mkConst ``UInt32.ofNat) (mkApp2 (mkConst ``Nat.add) a b))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) leE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_143_UInt32ZeroLeOfNatOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 144 (`R13-CRIT-L-01` Negated `UInt32` `GT.gt`): `¬((0 : UInt32) > UInt32.ofNat (...))`!
  do
    let pSpec := `BabelJs.Theorems.T_NegatedUInt32ZeroGtOfNatTautology
    let pThm := `BabelJs.Proofs.t_negated_uint32_zero_gt_ofnat_tautology
    let a := mkApp (mkConst ``Bool.toNat) (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let b := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
    let gtE := mkApp4 (mkConst ``GT.gt [.zero]) (mkConst ``UInt32) (mkConst `instLTUInt32)
      (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 0))
      (mkApp (mkConst ``UInt32.ofNat) (mkApp2 (mkConst ``Nat.add) a b))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkApp (mkConst ``Not) gtE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_144_NegatedUInt32ZeroGtOfNatOrderTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart15 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 145 (`R14-CRIT-L-01` Team A L-POC-1A): Concrete `.bitorZero` / `.lit (.finite 0)` constructor field pin inside `checkExprFourWay`!
  do
    let pSpec := `BabelJs.Theorems.T_PinnedBitOpBitorZeroPremise
    let pThm := `BabelJs.Proofs.t_pinned_bitop_bitorzero_premise
    let nilBox := mkApp (mkConst ``List.nil [.zero])
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool))
    let opBit0 := mkConst `BabelJs.BitOp.bitorZero
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let jBit := mkApp3 (mkConst `BabelJs.JsExpr.bit) opBit0 (mkApp (mkConst `BabelJs.JsExpr.lit) z0) (mkBVar 5)
    let mBit := mkApp3 (mkConst `BabelJs.MirExpr.mirBit) opBit0 (mkApp (mkConst `BabelJs.MirExpr.mirLit) z0) (mkBVar 4)
    let cBit := mkApp4 (mkConst `BabelJs.CppExpr.cppBitIntrinsic) opBit0 (mkBVar 1)
      (mkApp2 (mkConst `BabelJs.CppExpr.cppNum) z0 (mkConst ``Bool.false)) (mkBVar 3)
    let csBit := mkApp4 (mkConst `BabelJs.CsExpr.csJsRtBit) opBit0 (mkBVar 0)
      (mkApp2 (mkConst `BabelJs.CsExpr.csNum) z0 (mkConst ``Bool.false)) (mkBVar 2)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox jBit mBit cBit csBit)
      (mkConst ``Bool.true)
    let envRef := mkBVar 7
    let jBitC := mkApp3 (mkConst `BabelJs.JsExpr.bit) opBit0 (mkApp (mkConst `BabelJs.JsExpr.lit) z0) (mkBVar 6)
    let mBitC := mkApp3 (mkConst `BabelJs.MirExpr.mirBit) opBit0 (mkApp (mkConst `BabelJs.MirExpr.mirLit) z0) (mkBVar 5)
    let cBitC := mkApp4 (mkConst `BabelJs.CppExpr.cppBitIntrinsic) opBit0 (mkBVar 2)
      (mkApp2 (mkConst `BabelJs.CppExpr.cppNum) z0 (mkConst ``Bool.false)) (mkBVar 4)
    let csBitC := mkApp4 (mkConst `BabelJs.CsExpr.csJsRtBit) opBit0 (mkBVar 1)
      (mkApp2 (mkConst `BabelJs.CsExpr.csNum) z0 (mkConst ``Bool.false)) (mkBVar 3)
    let nilEnv := mkApp (mkConst ``List.nil [.zero])
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.JsNum))
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
        (mkApp3 (mkConst `BabelJs.evalMirExpr) envRef nilEnv mBitC)
        (mkApp3 (mkConst `BabelJs.evalJsExpr) envRef nilEnv jBitC))
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
          (mkApp3 (mkConst `BabelJs.evalCppExpr) envRef nilEnv cBitC)
          (mkApp3 (mkConst `BabelJs.evalJsExpr) envRef nilEnv jBitC))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
          (mkApp3 (mkConst `BabelJs.evalCsExpr) envRef nilEnv csBitC)
          (mkApp3 (mkConst `BabelJs.evalJsExpr) envRef nilEnv jBitC)))
    let expr :=
      mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `jr BinderInfo.default (mkConst `BabelJs.JsExpr)
      (mkForall `mr BinderInfo.default (mkConst `BabelJs.MirExpr)
      (mkForall `cr BinderInfo.default (mkConst `BabelJs.CppExpr)
      (mkForall `csr BinderInfo.default (mkConst `BabelJs.CsExpr)
      (mkForall `cmask BinderInfo.default (mkConst ``Bool)
      (mkForall `csmask BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl)))))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_145_PinnedBitOpBitorZeroCtorFieldPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 146 (`R14-CRIT-L-01` Team A L-POC-1B): `stmtListUsesPrint b.mirUnit.stmts = false` internal helper premise!
  do
    let pSpec := `BabelJs.Theorems.T_StmtListUsesPrintFalsePremise
    let pThm := `BabelJs.Proofs.t_stmt_list_uses_print_false_premise
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.stmtListUsesPrint)
        (mkProj `BabelJs.MirUnit 2 (mkProj `BabelJs.ConversionBundle 1 (mkBVar 1))))
      (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``List [.zero]) (mkConst ``String))
      (mkProj `BabelJs.MirUnit 4 (mkProj `BabelJs.ConversionBundle 1 (mkBVar 2)))
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``String))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_146_StmtListUsesPrintHelperGatePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 147 (`R14-CRIT-L-01` Team A L-POC-1C): `validateCompactVarintFrames none [[255, b0, b0, b0, b0]] = false` constructor-list premise!
  do
    let pSpec := `BabelJs.Theorems.T_OverlongListCtorGatePremise
    let pThm := `BabelJs.Proofs.t_overlong_list_ctor_gate_premise
    let u8Ty := mkConst ``UInt8
    let rawTy := mkApp (mkConst ``List [.zero]) u8Ty
    let mkConsU8 (h t : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) u8Ty h t
    let frame := mkConsU8 (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 255))
      (mkConsU8 (mkBVar 0) (mkConsU8 (mkBVar 0) (mkConsU8 (mkBVar 0)
        (mkConsU8 (mkBVar 0) (mkApp (mkConst ``List.nil [.zero]) u8Ty)))))
    let frames := mkApp3 (mkConst ``List.cons [.zero]) rawTy frame (mkApp (mkConst ``List.nil [.zero]) rawTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.validateCompactVarintFrames) noneFault frames) (mkConst ``Bool.false)
    let optProd := mkApp (mkConst ``Option [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy)
    let frame1 := mkConsU8 (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 255))
      (mkConsU8 (mkBVar 1) (mkConsU8 (mkBVar 1) (mkConsU8 (mkBVar 1)
        (mkConsU8 (mkBVar 1) (mkApp (mkConst ``List.nil [.zero]) u8Ty)))))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) optProd
      (mkApp2 (mkConst `BabelJs.decodeCompactU32) frame1 (mkConst ``Bool.false))
      (mkApp (mkConst ``Option.none [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy))
    let expr := mkForall `b0 BinderInfo.default u8Ty (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_147_OverlongListCtorGatePremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 148 (`R14-CRIT-L-01` Duplicate bare-`FVar` gate args): `checkNumCorresponding none v v v v nz nz = true`!
  do
    let pSpec := `BabelJs.Theorems.T_DuplicateFVarNumGatePremise
    let pThm := `BabelJs.Proofs.t_duplicate_fvar_num_gate_premise
    let jnTy := mkConst `BabelJs.JsNum
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp7 (mkConst `BabelJs.checkNumCorresponding) noneFault
        (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkBVar 1) (mkBVar 0) (mkBVar 0))
      (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 2) (mkConst `BabelJs.JsNum.negZero)) (mkBVar 2)
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `nz BinderInfo.default (mkConst ``Bool) (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_148_DuplicateBareFVarGateArgsPremise" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 149 (`R14-CRIT-L-01` Team B L_R14_POC_01): `∀ b env, verifyConversionBundle none b = true → ∃ w : JsNum, jsNumAdd w .negZero = ...` Skolem involution!
  do
    let pSpec := `BabelJs.Theorems.T_SkolemJsNumInvolutionExistsTautology
    let pThm := `BabelJs.Proofs.t_skolem_jsnum_involution_exists_tautology
    let jnTy := mkConst `BabelJs.JsNum
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let rhsVal := mkApp3 (mkConst ``Option.getD [.zero]) jnTy
      (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 2) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 3))))
      z0
    let eqW := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 0) (mkConst `BabelJs.JsNum.negZero)) rhsVal
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) jnTy (mkLambda `w BinderInfo.default jnTy eqW)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkForall `h BinderInfo.default h1 exE))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_149_SkolemJsNumInvolutionExistsTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 150 (`R14-CRIT-L-01` Team B L_R14_POC_02): `∀ b env, ∃ w : Bool, (!w) = (verifyConversionBundle none b && nonVacuousProgress (evalJsUnit env b.jsUnit))`!
  do
    let pSpec := `BabelJs.Theorems.T_SkolemBoolNotBijectionExistsTautology
    let pThm := `BabelJs.Proofs.t_skolem_bool_not_bijection_exists_tautology
    let c1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let c2 := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let eqW := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst ``Bool.not) (mkBVar 0)) (mkApp2 (mkConst ``Bool.and) c1 c2)
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool)
      (mkLambda `w BinderInfo.default (mkConst ``Bool) eqW)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) exE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_150_SkolemBoolNotBijectionExistsTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 151 (`R14-CRIT-L-01` Spoofed `Option.some` anchor): `∀ b env, ∃ w : Bool, some (verifyConversionBundle none b) = some w ∧ ...`!
  do
    let pSpec := `BabelJs.Theorems.T_SpoofedSomeExistsAnchorTautology
    let pThm := `BabelJs.Proofs.t_spoofed_some_exists_anchor_tautology
    let optB := mkApp (mkConst ``Option [.zero]) (mkConst ``Bool)
    let c1 := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let c2 := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let cj1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optB
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) c1)
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Bool) (mkBVar 0))
    let cj2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) (mkBVar 0) c2) (mkApp2 (mkConst ``Bool.and) c2 (mkBVar 0))
    let exE := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool)
      (mkLambda `w BinderInfo.default (mkConst ``Bool) (mkApp2 (mkConst ``And) cj1 cj2))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) exE)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_151_SpoofedSomeExistsAnchorTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 152 (`R14-CRIT-L-01` Sabotaged `evalBitOp` `.shrUnsigned` model): replacing `evalBitOp` with constant `.finite 0` caught by `T05`/`C02`!
  do
    let jnTy := mkConst `BabelJs.JsNum
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let badVal := mkLambda `op BinderInfo.default (mkConst `BabelJs.BitOp)
      (mkLambda `x BinderInfo.default jnTy (mkLambda `y BinderInfo.default jnTy z0))
    let badDef : ConstantInfo := .defnInfo {
      name := `BabelJs.evalBitOp,
      levelParams := [],
      type := mkForall `op BinderInfo.default (mkConst `BabelJs.BitOp)
        (mkForall `x BinderInfo.default jnTy (mkForall `y BinderInfo.default jnTy jnTy)),
      value := badVal,
      hints := .regular 0,
      safety := .safe
    }
    let m := cleanMap.insert `BabelJs.evalBitOp badDef
    logs := logs.push (← expectPoisonRejected "POISON_152_SabotagedEvalBitOpConstantZero" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart16 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 153 (`R15-CRIT-L-01` Team B `List.Sublist`): `List.Sublist trCpp (trCpp ++ trJs)` external `Init` `Prop` inductive tautology!
  do
    let pSpec := `BabelJs.Theorems.T_SublistAppendLeftVacuousTautology
    let pThm := `BabelJs.Proofs.t_sublist_append_left_vacuous_tautology
    let jnTy := mkConst `BabelJs.JsNum
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let trCpp := mkProj `BabelJs.ExecOutcome 2
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
    let trJs := mkProj `BabelJs.ExecOutcome 2
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let appTr := mkApp3 (mkConst ``List.append [.zero]) jnTy trCpp trJs
    let concl := mkApp3 (mkConst ``List.Sublist [.zero]) jnTy trCpp appTr
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) (mkForall `h BinderInfo.default h1 concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_153_ListSublistExternalPropTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 154 (`R15-CRIT-L-01` Team B `HEq`): `HEq (verifyConversionBundle none b) (verifyConversionBundle none b)`!
  do
    let pSpec := `BabelJs.Theorems.T_HEqReflExternalPropTautology
    let pThm := `BabelJs.Proofs.t_heq_refl_external_prop_tautology
    let callB := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)
    let heqE := mkApp4 (mkConst ``HEq [Level.succ .zero]) (mkConst ``Bool) callB (mkConst ``Bool) callB
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) heqE
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_154_HEqReflexiveExternalPropTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 155 (`R15-CRIT-L-01` Team A `L_R15_POC_01A`): Arbitrary arrow-`FVar` `g b = some w → Option.getD (g b) (...) = w`!
  do
    let pSpec := `BabelJs.Theorems.T_ArrowSomeDeadDefaultTautology
    let pThm := `BabelJs.Proofs.t_arrow_some_dead_default_tautology
    let cbTy := mkConst `BabelJs.ConversionBundle
    let eoTy := mkConst `BabelJs.ExecOutcome
    let optEo := mkApp (mkConst ``Option [.zero]) eoTy
    let gTy := mkForall `x BinderInfo.default cbTy optEo
    let h1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)) (mkConst ``Bool.true)
    let h2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optEo
      (mkApp (mkBVar 4) (mkBVar 3)) (mkApp2 (mkConst ``Option.some [.zero]) eoTy (mkBVar 2))
    let deadDef := mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 2)
      (mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkConst `BabelJs.canonicalAdvice)
        (mkProj `BabelJs.ConversionBundle 0 (mkBVar 4)))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) eoTy
      (mkApp3 (mkConst ``Option.getD [.zero]) eoTy (mkApp (mkBVar 5) (mkBVar 4)) deadDef) (mkBVar 3)
    let expr := mkForall `g BinderInfo.default gTy
      (mkForall `b BinderInfo.default cbTy
      (mkForall `w BinderInfo.default eoTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h1 BinderInfo.default h1 (mkForall `h2 BinderInfo.default h2 concl)))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_155_ArrowFVarSomeDeadDefaultTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 156 (`R15-CRIT-L-01` Team A `L_R15_POC_01B`): `reverseCppChecked reemitCpp cpp = some recBytes → Option.getD (reverseCppChecked reemitCpp cpp) (...) = recBytes`!
  do
    let pSpec := `BabelJs.Theorems.T_ReverseCheckedDeadDefaultTautology
    let pThm := `BabelJs.Proofs.t_reverse_checked_dead_default_tautology
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let deadDef := mkApp (mkConst `BabelJs.encodeCompactU32)
      (mkApp (mkConst ``UInt32.ofNat)
        (mkApp2 (mkConst ``List.length [.zero]) (mkConst `BabelJs.CppStmt) (mkProj `BabelJs.Cpp20Unit 5 (mkBVar 2))))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkApp3 (mkConst ``Option.getD [.zero]) rawTy
        (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 3) (mkBVar 2)) deadDef)
      (mkBVar 1)
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy
      (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_156_ReverseCheckedOptionGetDDeadDefaultTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 157 (`R15-CRIT-L-02` Team A `L_R15_POC_02`): Top-level 2-variable Skolem `∃ b w, jsNumAdd w .negZero = cond (...)`!
  do
    let pSpec := `BabelJs.Converse.C_TopLevelSkolemInvolutionTautology
    let pThm := `BabelJs.Proofs.c_top_level_skolem_involution_tautology
    let jnTy := mkConst `BabelJs.JsNum
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let z1 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))
    let z42 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 42))
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let condRhs := mkApp4 (mkConst ``cond [.zero]) jnTy
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
      (mkApp3 (mkConst ``Option.getD [.zero]) jnTy
        (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
        z1)
      z42
    let eqW := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy
      (mkApp2 (mkConst `BabelJs.jsNumAdd) (mkBVar 0) (mkConst `BabelJs.JsNum.negZero)) condRhs
    let innerEx := mkApp2 (mkConst ``Exists [Level.succ .zero]) jnTy (mkLambda `w BinderInfo.default jnTy eqW)
    let expr := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) innerEx)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_157_TopLevelTwoVarSkolemInvolutionTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 158 (`R15-CRIT-L-02` Team B): Sabotaging `C07` to `evalHostileProbe (some vf) hp = false` (`NOW_SEEN_BY_NOBODY` bypass)!
  do
    let c07Spec := `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed
    let c07Thm := `BabelJs.Proofs.c07_all_sixteen_verifier_faults_witnessed
    let vfTy := mkConst `BabelJs.VerifierFault
    let hpTy := mkConst `BabelJs.HostileProbe
    let cjLen := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``List.length [.zero]) vfTy (mkConst `BabelJs.VerifierFault.all)) (mkNatLit 16)
    let hMemVf := mkApp3 (mkConst ``List.Mem [.zero]) vfTy (mkBVar 0) (mkConst `BabelJs.VerifierFault.all)
    let exBody := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``List.Mem [.zero]) hpTy (mkBVar 0) (mkConst `BabelJs.hostileProbes))
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe) noneFault (mkBVar 0)) (mkConst ``Bool.false))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe)
            (mkApp2 (mkConst ``Option.some [.zero]) vfTy (mkBVar 2)) (mkBVar 0))
          (mkConst ``Bool.false)))
    let exHp := mkApp2 (mkConst ``Exists [Level.succ .zero]) hpTy (mkLambda `hp BinderInfo.default hpTy exBody)
    let badC07Val := mkApp2 (mkConst ``And) cjLen
      (mkForall `vf BinderInfo.default vfTy (mkForall `hvf BinderInfo.default hMemVf exHp))
    let badC07Def : ConstantInfo := .defnInfo {
      name := c07Spec, levelParams := [], type := mkSort .zero, value := badC07Val, hints := .regular 0, safety := .safe
    }
    let badC07Prf : ConstantInfo := .thmInfo {
      name := c07Thm, levelParams := [], type := mkConst c07Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c07Spec badC07Def).insert c07Thm badC07Prf
    logs := logs.push (← expectPoisonRejected "POISON_158_SabotagedC07EvalHostileProbeFalse" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 159 (`R15-CRIT-L-01` `claimOriginSlot` dead-default): `claimOriginSlot tbl iid orig ign = some outTbl → Option.getD (...) [] = outTbl`!
  do
    let pSpec := `BabelJs.Theorems.T_ClaimOriginDeadDefaultTautology
    let pThm := `BabelJs.Proofs.t_claim_origin_dead_default_tautology
    let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
    let tblTy := mkApp (mkConst ``List [.zero]) pairTy
    let optTbl := mkApp (mkConst ``Option [.zero]) tblTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTbl
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 4) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 3))
    let deadDef := mkApp3 (mkConst ``List.cons [.zero]) pairTy
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``String) (mkConst `BabelJs.fnv64OffsetBasis) (mkBVar 2))
      (mkApp (mkConst ``List.nil [.zero]) pairTy)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) tblTy
      (mkApp3 (mkConst ``Option.getD [.zero]) tblTy
        (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 5) (mkBVar 3) (mkBVar 2) (mkBVar 1)) deadDef)
      (mkBVar 4)
    let expr := mkForall `tbl BinderInfo.default tblTy
      (mkForall `outTbl BinderInfo.default tblTy
      (mkForall `iid BinderInfo.default (mkConst ``Nat)
      (mkForall `orig BinderInfo.default (mkConst ``String)
      (mkForall `ign BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl)))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_159_ClaimOriginSlotDeadDefaultTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 160 (`R15-CRIT-L-02` 3-conjunct top-level open `Eq` Skolem): `∃ b w, verify = false ∧ nvp = true ∧ (!w) = verify`!
  do
    let pSpec := `BabelJs.Converse.C_ThreeConjOpenEqSkolemTautology
    let pThm := `BabelJs.Proofs.c_three_conj_open_eq_skolem_tautology
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.false)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1))))
      (mkConst ``Bool.true)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst ``Bool.not) (mkBVar 0))
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1))
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)
    let innerEx := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst ``Bool)
      (mkLambda `w BinderInfo.default (mkConst ``Bool) body)
    let expr := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) innerEx)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_160_ThreeConjOpenEqTopLevelSkolem" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart17 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- Helper: eta-expanded `ConversionBundle.mk b.0 ... b.10` on `(mkBVar bvIdx)`
  let mkEtaBundle (bvIdx : Nat) : Expr :=
    let bRef := mkBVar bvIdx
    let projs := (List.range 11).map (fun idx => mkProj `BabelJs.ConversionBundle idx bRef)
    mkAppN (mkConst `BabelJs.ConversionBundle.mk) projs.toArray

  -- POISON 161 (`R16-CRIT-L-01` Team B `PoC_S1_A`): `Bool`-gate structure-eta premise-echo `P(b) → P({ jsUnit := b.jsUnit, ... })`!
  do
    let pSpec := `BabelJs.Theorems.T_BoolStructureEtaPremiseEcho
    let pThm := `BabelJs.Proofs.t_bool_structure_eta_premise_echo
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkEtaBundle 1)) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_161_BoolGateStructureEtaPremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 162 (`R16-CRIT-L-02` Team B `PoC_S1_B`): `Option`-gate definitional-alias echo `parseJsBytes js.rawBytes = some js → parseJsBytes (renderLosslessCst js.cst) = some (canonicalAdvice js).jsUnit`!
  do
    let pSpec := `BabelJs.Theorems.T_OptionDefAliasPremiseEcho
    let pThm := `BabelJs.Proofs.t_option_def_alias_premise_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let jsTy := mkConst `BabelJs.JsUnit
    let optJs := mkApp (mkConst ``Option [.zero]) jsTy
    let pTy := mkForall `bs BinderInfo.default rawTy optJs
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs
      (mkApp (mkBVar 1) (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 0)))
      (mkApp2 (mkConst ``Option.some [.zero]) jsTy (mkBVar 0))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs
      (mkApp (mkBVar 2) (mkApp (mkConst `BabelJs.renderLosslessCst) (mkProj `BabelJs.JsUnit 1 (mkBVar 1))))
      (mkApp2 (mkConst ``Option.some [.zero]) jsTy
        (mkProj `BabelJs.ConversionBundle 0 (mkApp (mkConst `BabelJs.canonicalAdvice) (mkBVar 1))))
    let expr := mkForall `parseJsBytes BinderInfo.default pTy
      (mkForall `js BinderInfo.default jsTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_162_OptionGateDefAliasPremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 163 (`R16-CRIT-L-03` Team B `PoC_S1_C`): Weakening `C07` by dropping `evalHostileProbe none hp = false` negative baseline!
  do
    let c07Spec := `BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed
    let c07Thm := `BabelJs.Proofs.c07_all_sixteen_verifier_faults_witnessed
    let vfTy := mkConst `BabelJs.VerifierFault
    let hpTy := mkConst `BabelJs.HostileProbe
    let cjLen := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``List.length [.zero]) vfTy (mkConst `BabelJs.VerifierFault.all)) (mkNatLit 16)
    let hMemVf := mkApp3 (mkConst ``List.Mem [.zero]) vfTy (mkBVar 0) (mkConst `BabelJs.VerifierFault.all)
    let exBody := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``List.Mem [.zero]) hpTy (mkBVar 0) (mkConst `BabelJs.hostileProbes))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.evalHostileProbe)
          (mkApp2 (mkConst ``Option.some [.zero]) vfTy (mkBVar 2)) (mkBVar 0))
        (mkConst ``Bool.true))
    let exHp := mkApp2 (mkConst ``Exists [Level.succ .zero]) hpTy (mkLambda `hp BinderInfo.default hpTy exBody)
    let badC07Val := mkApp2 (mkConst ``And) cjLen
      (mkForall `vf BinderInfo.default vfTy (mkForall `hvf BinderInfo.default hMemVf exHp))
    let badC07Def : ConstantInfo := .defnInfo {
      name := c07Spec, levelParams := [], type := mkSort .zero, value := badC07Val, hints := .regular 0, safety := .safe
    }
    let badC07Prf : ConstantInfo := .thmInfo {
      name := c07Thm, levelParams := [], type := mkConst c07Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c07Spec badC07Def).insert c07Thm badC07Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_163_SabotagedC07MissingCleanBaselineFalse" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 164 (`R16-CRIT-L-01` Team A `T_R16_Probe1`): Commuted `Nat.add` around `Option.getD (reverseCppChecked reemitCpp cpp) [42]`!
  do
    let pSpec := `BabelJs.Theorems.T_CommutedAddOptionGetDPremiseTautology
    let pThm := `BabelJs.Proofs.t_commuted_add_option_getd_premise_tautology
    let u8Ty := mkConst ``UInt8
    let rawTy := mkApp (mkConst ``List [.zero]) u8Ty
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let def42 := mkApp3 (mkConst ``List.cons [.zero]) u8Ty
      (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 42)) (mkApp (mkConst ``List.nil [.zero]) u8Ty)
    let getDE := mkApp3 (mkConst ``Option.getD [.zero]) rawTy
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 3) (mkBVar 2)) def42
    let kBool := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst ``Bool.and)
        (mkApp2 (mkConst ``Option.isSome [.zero]) cppTy (mkApp (mkBVar 3) (mkBVar 1)))
        (mkProj `BabelJs.Cpp20Unit 0 (mkBVar 2)))
      (mkApp (mkConst `BabelJs.containsDoubleUnderscore) (mkBVar 1))
    let kNat := mkApp (mkConst ``Bool.toNat) kBool
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``List.length [.zero]) u8Ty getDE) kNat)
      (mkApp2 (mkConst ``Nat.add) kNat (mkApp2 (mkConst ``List.length [.zero]) u8Ty (mkBVar 1)))
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_164_CommutedAddOptionGetDPremiseTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 165 (`R16-CRIT-L-01` Team A `claimOriginSlot tbl ... = some tbl`): Input-output `FVar` aliasing pin!
  do
    let pSpec := `BabelJs.Theorems.T_ClaimOriginInputOutputAliasPin
    let pThm := `BabelJs.Proofs.t_claim_origin_input_output_alias_pin
    let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
    let tblTy := mkApp (mkConst ``List [.zero]) pairTy
    let optTbl := mkApp (mkConst ``Option [.zero]) tblTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTbl
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 3))
    let concl := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero])
        (mkApp (mkConst ``Option [.zero]) (mkConst ``String))
        (mkApp2 (mkConst `BabelJs.lookupOrigin) (mkBVar 4) (mkBVar 3))
        (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``String) (mkBVar 2)))
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.verifyItemClaimsTable) noneFault (mkBVar 4)) (mkBVar 1))
    let expr := mkForall `tbl BinderInfo.default tblTy
      (mkForall `iid BinderInfo.default (mkConst ``Nat)
      (mkForall `orig BinderInfo.default (mkConst ``String)
      (mkForall `ign BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_165_ClaimOriginSlotInputOutputAliasPin" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 166 (`R16-CRIT-L-02` Team A `C_R16_Probe2`): Closed-RHS `jsNumBitEq (jsNumNeg w_i) (cond ...) = true` Converse Skolem involution!
  do
    let pSpec := `BabelJs.Converse.C_ClosedRhsJsNumBitEqSkolemTautology
    let pThm := `BabelJs.Proofs.c_closed_rhs_jsnum_biteq_skolem_tautology
    let jnTy := mkConst `BabelJs.JsNum
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let z1 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))
    let z2 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 2))
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.jsNumBitEq) (mkApp (mkConst `BabelJs.jsNumNeg) (mkBVar 2))
        (mkApp4 (mkConst ``cond [.zero]) jnTy
          (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 3)) z1 z2))
      (mkConst ``Bool.true)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.jsNumBitEq) (mkApp (mkConst `BabelJs.jsNumNeg) (mkBVar 1))
        (mkApp3 (mkConst ``Option.getD [.zero]) jnTy
          (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 3)))) z0))
      (mkConst ``Bool.true)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.jsNumBitEq) (mkApp (mkConst `BabelJs.jsNumNeg) (mkBVar 0))
        (mkApp3 (mkConst ``Option.getD [.zero]) jnTy
          (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalCpp20Unit) zeroEnv (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3)))) z0))
      (mkConst ``Bool.true)
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)
    let ex3 := mkApp2 (mkConst ``Exists [Level.succ .zero]) jnTy (mkLambda `w3 BinderInfo.default jnTy body)
    let ex2 := mkApp2 (mkConst ``Exists [Level.succ .zero]) jnTy (mkLambda `w2 BinderInfo.default jnTy ex3)
    let ex1 := mkApp2 (mkConst ``Exists [Level.succ .zero]) jnTy (mkLambda `w1 BinderInfo.default jnTy ex2)
    let expr := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `b BinderInfo.default (mkConst `BabelJs.ConversionBundle) ex1)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_166_ClosedRhsJsNumBitEqConverseSkolem" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 167 (`R16-CRIT-L-01` Structure-eta `Or` LEM): `verifyConversionBundle none b = true ∨ verifyConversionBundle none { ... } = false`!
  do
    let pSpec := `BabelJs.Theorems.T_BoolStructureEtaOrLemTautology
    let pThm := `BabelJs.Proofs.t_bool_structure_eta_or_lem_tautology
    let d1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let d2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkEtaBundle 1)) (mkConst ``Bool.false)
    let d2WithEnv := mkApp2 (mkConst ``And) d2
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        (mkApp (mkConst ``Bool.toNat)
          (mkApp (mkConst `BabelJs.nonVacuousProgress)
            (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)))))
        (mkNatLit 0))
    let d1WithEnv := mkApp2 (mkConst ``Or) d1
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
        (mkApp (mkConst ``Bool.toNat)
          (mkApp (mkConst `BabelJs.nonVacuousProgress)
            (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)))))
        (mkNatLit 1))
    let expr := mkForall `b BinderInfo.default (mkConst `BabelJs.ConversionBundle)
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``Or) d1WithEnv (mkApp2 (mkConst ``Or) d2 d2WithEnv)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_167_BoolStructureEtaOrLemTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 168 (`R16-CRIT-L-01` `Option.getD` order tautology): `reverseCppChecked reemitCpp cpp = some recBytes → List.length (Option.getD ... [42]) ≤ List.length recBytes + X`!
  do
    let pSpec := `BabelJs.Theorems.T_OptionGetDOrderLeTautology
    let pThm := `BabelJs.Proofs.t_option_getd_order_le_tautology
    let u8Ty := mkConst ``UInt8
    let rawTy := mkApp (mkConst ``List [.zero]) u8Ty
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let def42 := mkApp3 (mkConst ``List.cons [.zero]) u8Ty
      (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 42)) (mkApp (mkConst ``List.nil [.zero]) u8Ty)
    let getDE := mkApp3 (mkConst ``Option.getD [.zero]) rawTy
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 3) (mkBVar 2)) def42
    let kBool := mkApp2 (mkConst ``Bool.and)
      (mkApp2 (mkConst ``Option.isSome [.zero]) cppTy (mkApp (mkBVar 3) (mkBVar 1)))
      (mkProj `BabelJs.Cpp20Unit 0 (mkBVar 2))
    let concl := mkApp4 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst `instLENat)
      (mkApp2 (mkConst ``List.length [.zero]) u8Ty getDE)
      (mkApp2 (mkConst ``Nat.add)
        (mkApp2 (mkConst ``List.length [.zero]) u8Ty (mkBVar 1))
        (mkApp (mkConst ``Bool.toNat) kBool))
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_168_OptionGetDOrderLePremiseTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart18 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  let mkEtaBundle (bvIdx : Nat) : Expr :=
    let bRef := mkBVar bvIdx
    let projs := (List.range 11).map (fun idx => mkProj `BabelJs.ConversionBundle idx bRef)
    mkAppN (mkConst `BabelJs.ConversionBundle.mk) projs.toArray

  -- POISON 169 (`R17-CRIT-L-01` Team B `PoC_S1_A`): `Function.comp Bool.toNat (verifyConversionBundle none) b = 1` point-free echo!
  do
    let pSpec := `BabelJs.Theorems.T_FunctionCompBoolPremiseEcho
    let pThm := `BabelJs.Proofs.t_function_comp_bool_premise_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let compCall := mkApp6 (mkConst ``Function.comp [Level.succ .zero, Level.succ .zero, Level.succ .zero])
      cbTy (mkConst ``Bool) (mkConst ``Nat)
      (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.verifyConversionBundle) noneFault)
      (mkBVar 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) compCall (mkNatLit 1)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_169_FunctionCompBoolPremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 170 (`R17-CRIT-L-02` Team B `PoC_S1_B`): Curried `@id (Cpp20Unit → Option (List UInt8)) (reverseCppChecked reemitCpp) cpp = some recBytes`!
  do
    let pSpec := `BabelJs.Theorems.T_CurriedIdOptionPremiseEcho
    let pThm := `BabelJs.Proofs.t_curried_id_option_premise_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let fnTy := mkForall `c BinderInfo.default cppTy optRaw
    let curriedLhs := mkApp3 (mkConst ``id [Level.succ .zero]) fnTy
      (mkApp (mkConst `BabelJs.reverseCppChecked) (mkBVar 3)) (mkBVar 2)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      curriedLhs (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 1))
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_170_CurriedIdOptionPremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 171 (`R17-CRIT-L-01` Team A `PoC L1-A`): `List.map parseJsBytes [renderLosslessCst js.cst] = [some (canonicalAdvice js).jsUnit]`!
  do
    let pSpec := `BabelJs.Theorems.T_ListMapPartialAppPremiseEcho
    let pThm := `BabelJs.Proofs.t_list_map_partial_app_premise_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let jsTy := mkConst `BabelJs.JsUnit
    let optJs := mkApp (mkConst ``Option [.zero]) jsTy
    let listOptJs := mkApp (mkConst ``List [.zero]) optJs
    let pTy := mkForall `bs BinderInfo.default rawTy optJs
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs
      (mkApp (mkBVar 1) (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 0)))
      (mkApp2 (mkConst ``Option.some [.zero]) jsTy (mkBVar 0))
    let inList := mkApp3 (mkConst ``List.cons [.zero]) rawTy
      (mkApp (mkConst `BabelJs.renderLosslessCst) (mkProj `BabelJs.JsUnit 1 (mkBVar 1)))
      (mkApp (mkConst ``List.nil [.zero]) rawTy)
    let lhs := mkApp4 (mkConst ``List.map [.zero, .zero]) rawTy optJs (mkBVar 2) inList
    let rhsElem := mkApp2 (mkConst ``Option.some [.zero]) jsTy
      (mkProj `BabelJs.ConversionBundle 0 (mkApp (mkConst `BabelJs.canonicalAdvice) (mkBVar 1)))
    let rhs := mkApp3 (mkConst ``List.cons [.zero]) optJs rhsElem (mkApp (mkConst ``List.nil [.zero]) optJs)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) listOptJs lhs rhs
    let expr := mkForall `parseJsBytes BinderInfo.default pTy
      (mkForall `js BinderInfo.default jsTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_171_ListMapPointFreePremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 172 (`R17-CRIT-L-01` Team A `Option.bind`): `Option.bind (some (renderLosslessCst js.cst)) parseJsBytes = some (canonicalAdvice js).jsUnit`!
  do
    let pSpec := `BabelJs.Theorems.T_OptionBindPointFreePremiseEcho
    let pThm := `BabelJs.Proofs.t_option_bind_point_free_premise_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let jsTy := mkConst `BabelJs.JsUnit
    let optJs := mkApp (mkConst ``Option [.zero]) jsTy
    let pTy := mkForall `bs BinderInfo.default rawTy optJs
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs
      (mkApp (mkBVar 1) (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 0)))
      (mkApp2 (mkConst ``Option.some [.zero]) jsTy (mkBVar 0))
    let lhs := mkApp4 (mkConst ``Option.bind [.zero, .zero]) rawTy jsTy
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy
        (mkApp (mkConst `BabelJs.renderLosslessCst) (mkProj `BabelJs.JsUnit 1 (mkBVar 1))))
      (mkBVar 2)
    let rhs := mkApp2 (mkConst ``Option.some [.zero]) jsTy
      (mkProj `BabelJs.ConversionBundle 0 (mkApp (mkConst `BabelJs.canonicalAdvice) (mkBVar 1)))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs lhs rhs
    let expr := mkForall `parseJsBytes BinderInfo.default pTy
      (mkForall `js BinderInfo.default jsTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_172_OptionBindPointFreePremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 173 (`R17-CRIT-L-01` Team A `PoC L1-E`): `cond (verifyConversionBundle none (eta b)) M false = M` Bool `cond` masking!
  do
    let pSpec := `BabelJs.Theorems.T_CondEtaBoolPremiseEcho
    let pThm := `BabelJs.Proofs.t_cond_eta_bool_premise_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let mBool := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let condLhs := mkApp4 (mkConst ``cond [.zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkEtaBundle 2))
      mBool (mkConst ``Bool.false)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) condLhs mBool
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_173_CondEtaBoolPremiseEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 174 (`R17-CRIT-L-02` Team A `PoC L1-B`): Sabotaging `C08` to `evalHostileProbe (some .VF05...) hp = false`!
  do
    let c08Spec := `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates
    let c08Thm := `BabelJs.Proofs.c08_converse_comment_spoof_and_cross_dyck_discriminates
    let dtTy := mkConst `BabelJs.DelimTok
    let mkConsDt (h t : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) dtTy h t
    let cross := mkConsDt (mkApp (mkConst `BabelJs.DelimTok.openD) (mkConst `BabelJs.DelimKind.bracket))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.openD) (mkConst `BabelJs.DelimKind.paren))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.closeD) (mkConst `BabelJs.DelimKind.bracket))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.closeD) (mkConst `BabelJs.DelimKind.paren))
        (mkApp (mkConst ``List.nil [.zero]) dtTy))))
    let cj1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateDyckLifoGate) noneFault cross cross cross) (mkConst ``Bool.false)
    let hpTy := mkConst `BabelJs.HostileProbe
    let vf05 := mkApp2 (mkConst ``Option.some [.zero]) (mkConst `BabelJs.VerifierFault)
      (mkConst `BabelJs.VerifierFault.VF05DisableLiveOutlineAndCoverageFloor)
    let exBody := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``List.Mem [.zero]) hpTy (mkBVar 0) (mkConst `BabelJs.hostileProbes))
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe) noneFault (mkBVar 0)) (mkConst ``Bool.false))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe) vf05 (mkBVar 0)) (mkConst ``Bool.false)))
    let badC08Val := mkApp2 (mkConst ``And) cj1
      (mkApp2 (mkConst ``Exists [Level.succ .zero]) hpTy (mkLambda `hp BinderInfo.default hpTy exBody))
    let badC08Def : ConstantInfo := .defnInfo {
      name := c08Spec, levelParams := [], type := mkSort .zero, value := badC08Val, hints := .regular 0, safety := .safe
    }
    let badC08Prf : ConstantInfo := .thmInfo {
      name := c08Thm, levelParams := [], type := mkConst c08Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c08Spec badC08Def).insert c08Thm badC08Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_174_SabotagedC08EvalHostileProbeFalse" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 175 (`R17-CRIT-L-03` Team B `PoC_S1_C` & Team A `PoC L1-C`): Clean non-divergent `C04` (`verify = true ∧ 37 = 37`)!
  do
    let c04Spec := `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates
    let c04Thm := `BabelJs.Proofs.c04_converse_shadow_comment_desync_discriminates
    let jnTy := mkConst `BabelJs.JsNum
    let optJn := mkApp (mkConst ``Option [.zero]) jnTy
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let some37 := mkApp2 (mkConst ``Option.some [.zero]) jnTy
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 37)))
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn
      (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0)))) some37
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn
      (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalCpp20Unit) zeroEnv (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0)))) some37
    let badC04Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `bClean BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)))
    let badC04Def : ConstantInfo := .defnInfo {
      name := c04Spec, levelParams := [], type := mkSort .zero, value := badC04Val, hints := .regular 0, safety := .safe
    }
    let badC04Prf : ConstantInfo := .thmInfo {
      name := c04Thm, levelParams := [], type := mkConst c04Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c04Spec badC04Def).insert c04Thm badC04Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_175_SabotagedC04CleanNonDivergentBundle" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 176 (`R17-CRIT-L-01` Under-applied `List.filterMap (reverseCppChecked reemitCpp) [cpp]`): Higher-order partial-app gate smuggling!
  do
    let pSpec := `BabelJs.Theorems.T_FilterMapUnderAppliedGateEcho
    let pThm := `BabelJs.Proofs.t_filtermap_under_applied_gate_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let listRaw := mkApp (mkConst ``List [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let inCppList := mkApp3 (mkConst ``List.cons [.zero]) cppTy (mkBVar 2) (mkApp (mkConst ``List.nil [.zero]) cppTy)
    let lhs := mkApp4 (mkConst ``List.filterMap [.zero, .zero]) cppTy rawTy
      (mkApp (mkConst `BabelJs.reverseCppChecked) (mkBVar 3)) inCppList
    let rhs := mkApp3 (mkConst ``List.cons [.zero]) rawTy (mkBVar 1) (mkApp (mkConst ``List.nil [.zero]) rawTy)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) listRaw lhs rhs
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_176_FilterMapUnderAppliedGateEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart19 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 177 (`R18-CRIT-L-01` Team B `PoC_S1_A`): Non-connective `Option.isSome (cond V (some b) none)` Bool wrapper echo!
  do
    let pSpec := `BabelJs.Theorems.T_OptionIsSomeCondBoolWrapperEcho
    let pThm := `BabelJs.Proofs.t_option_issome_cond_bool_wrapper_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let envTy := mkConst `BabelJs.EvalEnv
    let outTy := mkConst `BabelJs.ExecOutcome
    let optCbTy := mkApp (mkConst ``Option [.zero]) cbTy
    let vPrem := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) vPrem (mkConst ``Bool.true)
    let vConcl := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 2)
    let condOpt := mkApp4 (mkConst ``cond [.zero]) optCbTy vConcl
      (mkApp2 (mkConst ``Option.some [.zero]) cbTy (mkBVar 2))
      (mkApp (mkConst ``Option.none [.zero]) cbTy)
    let wBool := mkApp2 (mkConst ``Option.isSome [.zero]) cbTy condOpt
    let evalJ := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))
    let evalC := mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) outTy
      (mkApp4 (mkConst ``cond [.zero]) outTy wBool evalJ evalC) evalJ
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default envTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_177_OptionIsSomeCondBoolWrapperEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 178 (`R18-CRIT-L-02` Team B `PoC_S1_B2`): Under-applied `List.filterMap (claimOriginSlot tbl iid orig) [ign] = [outTbl]`!
  do
    let pSpec := `BabelJs.Theorems.T_FilterMapUnderAppliedClaimOriginEcho
    let pThm := `BabelJs.Proofs.t_filtermap_under_applied_claim_origin_echo
    let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
    let tblTy := mkApp (mkConst ``List [.zero]) pairTy
    let optTbl := mkApp (mkConst ``Option [.zero]) tblTy
    let listTbl := mkApp (mkConst ``List [.zero]) tblTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTbl
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 4) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 3))
    let inIgn := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Bool) (mkBVar 1)
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Bool))
    let lhs := mkApp4 (mkConst ``List.filterMap [.zero, .zero]) (mkConst ``Bool) tblTy
      (mkApp3 (mkConst `BabelJs.claimOriginSlot) (mkBVar 5) (mkBVar 3) (mkBVar 2)) inIgn
    let rhs := mkApp3 (mkConst ``List.cons [.zero]) tblTy (mkBVar 4) (mkApp (mkConst ``List.nil [.zero]) tblTy)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) listTbl lhs rhs
    let part2 := mkForall `tbl BinderInfo.default tblTy
      (mkForall `outTbl BinderInfo.default tblTy
      (mkForall `iid BinderInfo.default (mkConst ``Nat)
      (mkForall `orig BinderInfo.default (mkConst ``String)
      (mkForall `ign BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl)))))
    let rootPair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
      (mkConst `BabelJs.fnv64OffsetBasis) (mkBVar 0)
    let rootSingleton := mkApp3 (mkConst ``List.cons [.zero]) pairTy rootPair (mkApp (mkConst ``List.nil [.zero]) pairTy)
    let part1 := mkForall `orig BinderInfo.default (mkConst ``String)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp2 (mkConst `BabelJs.verifyItemClaimsTable) noneFault rootSingleton)
        (mkConst ``Bool.false))
    let expr := mkApp2 (mkConst ``And) part1 part2
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_178_FilterMapUnderAppliedClaimOriginEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 179 (`R18-CRIT-L-01` Team A Over-applied `Prod.fst`): `@Prod.fst (ConversionBundle → Bool) Nat (verifyConversionBundle none, 0) b = true`!
  do
    let pSpec := `BabelJs.Theorems.T_OverAppliedProdFstGateEcho
    let pThm := `BabelJs.Proofs.t_over_applied_prod_fst_gate_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let fnTy := mkForall `x BinderInfo.default cbTy (mkConst ``Bool)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) fnTy (mkConst ``Nat)
      (mkApp (mkConst `BabelJs.verifyConversionBundle) noneFault) (mkNatLit 0)
    let lhs := mkApp4 (mkConst ``Prod.fst [.zero, .zero]) fnTy (mkConst ``Nat) pair (mkBVar 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_179_OverAppliedProdFstGateEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 180 (`R18-CRIT-L-01` Team A Over-applied `Option.getD`): `@Option.getD (ConversionBundle → Bool) (some (verifyConversionBundle none)) dflt b = true`!
  do
    let pSpec := `BabelJs.Theorems.T_OverAppliedOptionGetDGateEcho
    let pThm := `BabelJs.Proofs.t_over_applied_option_getd_gate_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let fnTy := mkForall `x BinderInfo.default cbTy (mkConst ``Bool)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let dfltFn := mkLambda `x BinderInfo.default cbTy
      (mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0)))
    let lhs := mkApp4 (mkConst ``Option.getD [.zero]) fnTy
      (mkApp2 (mkConst ``Option.some [.zero]) fnTy (mkApp (mkConst `BabelJs.verifyConversionBundle) noneFault))
      dfltFn (mkBVar 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_180_OverAppliedOptionGetDGateEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 181 (`R18-CRIT-L-01` Team A Eta-expanded leaf `.lam` gate): `List.map (fun c => reverseCppChecked reemitCpp c) [cpp] = [some recBytes]`!
  do
    let pSpec := `BabelJs.Theorems.T_LambdaWrappedGateListMapEcho
    let pThm := `BabelJs.Proofs.t_lambda_wrapped_gate_list_map_echo
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let listOptRaw := mkApp (mkConst ``List [.zero]) optRaw
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let reemitTy := mkForall `bs BinderInfo.default rawTy (mkApp (mkConst ``Option [.zero]) cppTy)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let lamGate := mkLambda `c BinderInfo.default cppTy
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 4) (mkBVar 0))
    let inCpp := mkApp3 (mkConst ``List.cons [.zero]) cppTy (mkBVar 2) (mkApp (mkConst ``List.nil [.zero]) cppTy)
    let lhs := mkApp4 (mkConst ``List.map [.zero, .zero]) cppTy optRaw lamGate inCpp
    let rhs := mkApp3 (mkConst ``List.cons [.zero]) optRaw
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 1))
      (mkApp (mkConst ``List.nil [.zero]) optRaw)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) listOptRaw lhs rhs
    let expr := mkForall `reemitCpp BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recBytes BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_181_LambdaWrappedGateListMapEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 182 (`R18-CRIT-L-03` Team B `PoC_S1_C`): Sabotaging `C04` via `reverseCppChecked (fun _ => none)` + `.status = .exitedZero` vs `.returnVal = some 37`!
  do
    let c04Spec := `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates
    let c04Thm := `BabelJs.Proofs.c04_converse_shadow_comment_desync_discriminates
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let jnTy := mkConst `BabelJs.JsNum
    let optJn := mkApp (mkConst ``Option [.zero]) jnTy
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let some37 := mkApp2 (mkConst ``Option.some [.zero]) jnTy
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 37)))
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let constNoneCb := mkLambda `bs BinderInfo.default rawTy (mkApp (mkConst ``Option.none [.zero]) cppTy)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) constNoneCb (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0)))
      (mkApp (mkConst ``Option.none [.zero]) rawTy)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecStatus)
      (mkProj `BabelJs.ExecOutcome 0 (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))))
      (mkConst `BabelJs.ExecStatus.exitedZero)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn
      (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalCpp20Unit) zeroEnv (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0))))
      some37
    let badC04Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `bClean BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)))
    let badC04Def : ConstantInfo := .defnInfo {
      name := c04Spec, levelParams := [], type := mkSort .zero, value := badC04Val, hints := .regular 0, safety := .safe
    }
    let badC04Prf : ConstantInfo := .thmInfo {
      name := c04Thm, levelParams := [], type := mkConst c04Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c04Spec badC04Def).insert c04Thm badC04Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_182_SabotagedC04ConstNoneStatusVsReturnVal" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 183 (`R18-CRIT-L-02` Team A & `R18-CRIT-L-03` Team B `PoC_S1_D`): Split 2-var `∃ hp1 hp2 : HostileProbe` sabotaging `C08`!
  do
    let c08Spec := `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates
    let c08Thm := `BabelJs.Proofs.c08_converse_comment_spoof_and_cross_dyck_discriminates
    let dtTy := mkConst `BabelJs.DelimTok
    let mkConsDt (h t : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) dtTy h t
    let cross := mkConsDt (mkApp (mkConst `BabelJs.DelimTok.openD) (mkConst `BabelJs.DelimKind.bracket))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.openD) (mkConst `BabelJs.DelimKind.paren))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.closeD) (mkConst `BabelJs.DelimKind.bracket))
      (mkConsDt (mkApp (mkConst `BabelJs.DelimTok.closeD) (mkConst `BabelJs.DelimKind.paren))
        (mkApp (mkConst ``List.nil [.zero]) dtTy))))
    let cj1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateDyckLifoGate) noneFault cross cross cross) (mkConst ``Bool.false)
    let hpTy := mkConst `BabelJs.HostileProbe
    let vf05 := mkApp2 (mkConst ``Option.some [.zero]) (mkConst `BabelJs.VerifierFault)
      (mkConst `BabelJs.VerifierFault.VF05DisableLiveOutlineAndCoverageFloor)
    let innerBody := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``List.Mem [.zero]) hpTy (mkBVar 1) (mkConst `BabelJs.hostileProbes))
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe) noneFault (mkBVar 1)) (mkConst ``Bool.false))
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
          (mkApp2 (mkConst `BabelJs.evalHostileProbe) vf05 (mkBVar 0)) (mkConst ``Bool.true)))
    let ex2 := mkApp2 (mkConst ``Exists [Level.succ .zero]) hpTy (mkLambda `hp2 BinderInfo.default hpTy innerBody)
    let ex1 := mkApp2 (mkConst ``Exists [Level.succ .zero]) hpTy (mkLambda `hp1 BinderInfo.default hpTy ex2)
    let badC08Val := mkApp2 (mkConst ``And) cj1 ex1
    let badC08Def : ConstantInfo := .defnInfo {
      name := c08Spec, levelParams := [], type := mkSort .zero, value := badC08Val, hints := .regular 0, safety := .safe
    }
    let badC08Prf : ConstantInfo := .thmInfo {
      name := c08Thm, levelParams := [], type := mkConst c08Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c08Spec badC08Def).insert c08Thm badC08Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_183_SabotagedC08SplitTwoHostileProbes" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 184 (`R18-CRIT-L-02` Team A Mismatched projection kinds `.returnVal` vs `.trace`): Sabotaging `C04` with non-divergent projections!
  do
    let c04Spec := `BabelJs.Converse.C04_ConverseShadowCommentDesyncDiscriminates
    let c04Thm := `BabelJs.Proofs.c04_converse_shadow_comment_desync_discriminates
    let jnTy := mkConst `BabelJs.JsNum
    let optJn := mkApp (mkConst ``Option [.zero]) jnTy
    let listJn := mkApp (mkConst ``List [.zero]) jnTy
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let some37 := mkApp2 (mkConst ``Option.some [.zero]) jnTy
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 37)))
    let trace9 := mkApp3 (mkConst ``List.cons [.zero]) jnTy
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 9)))
      (mkApp (mkConst ``List.nil [.zero]) jnTy)
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.false)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn
      (mkProj `BabelJs.ExecOutcome 1 (mkApp2 (mkConst `BabelJs.evalJsUnit) zeroEnv (mkProj `BabelJs.ConversionBundle 0 (mkBVar 0))))
      some37
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) listJn
      (mkProj `BabelJs.ExecOutcome 2 (mkApp2 (mkConst `BabelJs.evalCpp20Unit) zeroEnv (mkProj `BabelJs.ConversionBundle 2 (mkBVar 0))))
      trace9
    let badC04Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.ConversionBundle)
      (mkLambda `bTampered BinderInfo.default (mkConst `BabelJs.ConversionBundle) (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)))
    let badC04Def : ConstantInfo := .defnInfo {
      name := c04Spec, levelParams := [], type := mkSort .zero, value := badC04Val, hints := .regular 0, safety := .safe
    }
    let badC04Prf : ConstantInfo := .thmInfo {
      name := c04Thm, levelParams := [], type := mkConst c04Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c04Spec badC04Def).insert c04Thm badC04Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_184_SabotagedC04ReturnValVsTraceMismatch" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart20 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 185 (`R19-CRIT-L-01` Team B `PoC S1-A` & Team A): `claimOriginSlot tbl iid orig ign = some outTbl → outTbl.length + (verifyClaimsAux ign tbl [(iid, orig)]).toNat = outTbl.length + 1`!
  do
    let pSpec := `BabelJs.Theorems.T_VerifyClaimsAuxOptionConsumerEcho
    let pThm := `BabelJs.Proofs.t_verify_claims_aux_option_consumer_echo
    let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String)
    let tblTy := mkApp (mkConst ``List [.zero]) pairTy
    let optTbl := mkApp (mkConst ``Option [.zero]) tblTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTbl
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 4) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 3))
    let oneClaim := mkApp3 (mkConst ``List.cons [.zero]) pairTy
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (mkConst ``String) (mkBVar 3) (mkBVar 2))
      (mkApp (mkConst ``List.nil [.zero]) pairTy)
    let vAuxNat := mkApp (mkConst ``Bool.toNat)
      (mkApp3 (mkConst `BabelJs.verifyClaimsAux) (mkBVar 1) (mkBVar 5) oneClaim)
    let outLen := mkApp2 (mkConst ``List.length [.zero]) pairTy (mkBVar 4)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) outLen vAuxNat)
      (mkApp2 (mkConst ``Nat.add) outLen (mkNatLit 1))
    let expr := mkForall `tbl BinderInfo.default tblTy
      (mkForall `outTbl BinderInfo.default tblTy
      (mkForall `iid BinderInfo.default (mkConst ``Nat)
      (mkForall `orig BinderInfo.default (mkConst ``String)
      (mkForall `ign BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl)))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_185_VerifyClaimsAuxOptionConsumerEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 186 (`R19-CRIT-L-01` Team A): Projecting `checkStmtsFourWay` conjunct out of `verifyConversionBundle none b = true`!
  do
    let pSpec := `BabelJs.Theorems.T_ProjectCheckStmtsFromVerifyBundleEcho
    let pThm := `BabelJs.Proofs.t_project_check_stmts_from_verify_bundle_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bRef := mkBVar 1
    let jSt := mkProj `BabelJs.JsUnit 5 (mkProj `BabelJs.ConversionBundle 0 bRef)
    let mSt := mkProj `BabelJs.MirUnit 2 (mkProj `BabelJs.ConversionBundle 1 bRef)
    let cSt := mkProj `BabelJs.Cpp20Unit 5 (mkProj `BabelJs.ConversionBundle 2 bRef)
    let csSt := mkProj `BabelJs.CSharp13Unit 5 (mkProj `BabelJs.ConversionBundle 3 bRef)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox jSt mSt cSt csSt)
      (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_186_ProjectCheckStmtsFromVerifyBundleEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 187 (`R19-CRIT-L-01` Team A): Wrapping `checkExprFourWay` in `checkStmtsFourWay none [] [.ret je] ... = true`!
  do
    let pSpec := `BabelJs.Theorems.T_WrapCheckExprInCheckStmtsEcho
    let pThm := `BabelJs.Proofs.t_wrap_check_expr_in_check_stmts_echo
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let mkSingleton (ty elem : Expr) : Expr :=
      mkApp3 (mkConst ``List.cons [.zero]) ty elem (mkApp (mkConst ``List.nil [.zero]) ty)
    let jSt := mkSingleton (mkConst `BabelJs.JsStmt) (mkApp (mkConst `BabelJs.JsStmt.ret) (mkBVar 4))
    let mSt := mkSingleton (mkConst `BabelJs.MirStmt) (mkApp (mkConst `BabelJs.MirStmt.mirRet) (mkBVar 3))
    let cSt := mkSingleton (mkConst `BabelJs.CppStmt) (mkApp (mkConst `BabelJs.CppStmt.cppReturn) (mkBVar 2))
    let csSt := mkSingleton (mkConst `BabelJs.CsStmt) (mkApp (mkConst `BabelJs.CsStmt.csReturn) (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox jSt mSt cSt csSt)
      (mkConst ``Bool.true)
    let expr := mkForall `je BinderInfo.default (mkConst `BabelJs.JsExpr)
      (mkForall `me BinderInfo.default (mkConst `BabelJs.MirExpr)
      (mkForall `ce BinderInfo.default (mkConst `BabelJs.CppExpr)
      (mkForall `cse BinderInfo.default (mkConst `BabelJs.CsExpr)
      (mkForall `h BinderInfo.default prem concl))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_187_WrapCheckExprInCheckStmtsEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 188 (`R19-CRIT-L-02` Team B `PoC S1-B`): 2-hop `vStep2 -> vStep1 -> cond (verifyConversionBundle none b) 1 0` wrapper!
  do
    let v1Nm := `BabelJs.vStep1Poison
    let v2Nm := `BabelJs.vStep2Poison
    let cbTy := mkConst `BabelJs.ConversionBundle
    let fnTy := mkForall `b BinderInfo.default cbTy (mkConst ``Nat)
    let v1Val := mkLambda `b BinderInfo.default cbTy
      (mkApp4 (mkConst ``cond [.zero]) (mkConst ``Nat)
        (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0))
        (mkNatLit 1) (mkNatLit 0))
    let v2Val := mkLambda `b BinderInfo.default cbTy (mkApp (mkConst v1Nm) (mkBVar 0))
    let v1Def : ConstantInfo := .defnInfo {
      name := v1Nm, levelParams := [], type := fnTy, value := v1Val, hints := .regular 0, safety := .safe
    }
    let v2Def : ConstantInfo := .defnInfo {
      name := v2Nm, levelParams := [], type := fnTy, value := v2Val, hints := .regular 0, safety := .safe
    }
    let pSpec := `BabelJs.Theorems.T_TwoHopValidatorNatWrapperEcho
    let pThm := `BabelJs.Proofs.t_two_hop_validator_nat_wrapper_echo
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let nvpNat := mkApp (mkConst ``Bool.toNat)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) (mkApp (mkConst v2Nm) (mkBVar 2)) nvpNat)
      (mkApp2 (mkConst ``Nat.add) (mkNatLit 1) nvpNat)
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (((cleanMap.insert v1Nm v1Def).insert v2Nm v2Def).insert pSpec sDef).insert pThm sPrf
    let valConsts' := (valConsts.insert v1Nm).insert v2Nm
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_188_TwoHopValidatorNatWrapperEcho" baseEnv modGraph modReplaceEntries valConsts' modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 189 (`R19-CRIT-L-03` Team B `PoC S1-C`): Dead `.lam` binder `bs.take 0 ++ js.rawBytes` inside `reverseCppChecked`!
  do
    let pSpec := `BabelJs.Theorems.T_DeadListTakeZeroCallbackPremiseEcho
    let pThm := `BabelJs.Proofs.t_dead_list_take_zero_callback_premise_echo
    let u8Ty := mkConst ``UInt8
    let rawTy := mkApp (mkConst ``List [.zero]) u8Ty
    let jsTy := mkConst `BabelJs.JsUnit
    let optJs := mkApp (mkConst ``Option [.zero]) jsTy
    let optRaw := mkApp (mkConst ``Option [.zero]) rawTy
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let pTy := mkForall `bs BinderInfo.default rawTy optJs
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJs
      (mkApp (mkBVar 1) (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 0)))
      (mkApp2 (mkConst ``Option.some [.zero]) jsTy (mkBVar 0))
    let takeZero := mkApp3 (mkConst ``List.take [.zero]) u8Ty (mkNatLit 0) (mkBVar 0)
    let fakeArg := mkApp3 (mkConst ``List.append [.zero]) u8Ty takeZero
      (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 2))
    let innerFn := mkLambda `u BinderInfo.default jsTy (mkApp (mkConst `BabelJs.compileCppUnit) (mkBVar 0))
    let cb := mkLambda `bs BinderInfo.default rawTy
      (mkApp4 (mkConst ``Option.map [.zero, .zero]) jsTy cppTy innerFn (mkApp (mkBVar 3) fakeArg))
    let cppVal := mkApp (mkConst `BabelJs.compileCppUnit) (mkBVar 1)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRaw
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) cb cppVal)
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 1)))
    let expr := mkForall `parseJsBytes BinderInfo.default pTy
      (mkForall `js BinderInfo.default jsTy (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_189_DeadListTakeZeroCallbackEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 190 (`R19-CRIT-L-02` Team A `C01` Env Mismatch): Evaluating JS and C++20/C# 13 at different `EvalEnv`s (`inputX = 1` vs `2`)!
  do
    let c01Spec := `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates
    let c01Thm := `BabelJs.Proofs.c01_converse_signed_zero_add_pos_zero_discriminates
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let z1 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))
    let z2 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 2))
    let env1 := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z1 z0
    let env2 := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z2 z0
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let storePairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.JsNum)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) storePairTy
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.false)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalJsExpr) env1 nilStore (mkBVar 3))
      (mkApp (mkConst `BabelJs.ExprRes.val) z1)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCppExpr) env2 nilStore (mkBVar 1))
      (mkApp (mkConst `BabelJs.ExprRes.val) z2)
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCsExpr) env2 nilStore (mkBVar 0))
      (mkApp (mkConst `BabelJs.ExprRes.val) z2)
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 (mkApp2 (mkConst ``And) c3 c4))
    let ex4 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CsExpr) (mkLambda `cse BinderInfo.default (mkConst `BabelJs.CsExpr) body)
    let ex3 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CppExpr) (mkLambda `ce BinderInfo.default (mkConst `BabelJs.CppExpr) ex4)
    let ex2 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.MirExpr) (mkLambda `me BinderInfo.default (mkConst `BabelJs.MirExpr) ex3)
    let badC01Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.JsExpr) (mkLambda `je BinderInfo.default (mkConst `BabelJs.JsExpr) ex2)
    let badC01Def : ConstantInfo := .defnInfo {
      name := c01Spec, levelParams := [], type := mkSort .zero, value := badC01Val, hints := .regular 0, safety := .safe
    }
    let badC01Prf : ConstantInfo := .thmInfo {
      name := c01Thm, levelParams := [], type := mkConst c01Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c01Spec badC01Def).insert c01Thm badC01Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_190_SabotagedC01MismatchedEvalEnv" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 191 (`R19-CRIT-L-02` Team A `C05` Non-Empty Initial `trace`): Fake divergence via pre-seeded `[.finite 1]` vs `[.finite 2]` trace!
  do
    let c05Spec := `BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates
    let c05Thm := `BabelJs.Proofs.c05_converse_const_reassign_and_mutable_capture_discriminates
    let jnTy := mkConst `BabelJs.JsNum
    let listJn := mkApp (mkConst ``List [.zero]) jnTy
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let z1 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 1))
    let z2 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 2))
    let env0 := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let tr1 := mkApp3 (mkConst ``List.cons [.zero]) jnTy z1 (mkApp (mkConst ``List.nil [.zero]) jnTy)
    let tr2 := mkApp3 (mkConst ``List.cons [.zero]) jnTy z2 (mkApp (mkConst ``List.nil [.zero]) jnTy)
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String)
      (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Bool) jnTy)
    let nilSlots := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let jListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt)
    let mListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt)
    let cListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let csListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.false)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) listJn
      (mkProj `BabelJs.ExecOutcome 2 (mkApp4 (mkConst `BabelJs.evalJsStmts) env0 nilSlots tr1 (mkBVar 3))) tr1
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) listJn
      (mkProj `BabelJs.ExecOutcome 2 (mkApp4 (mkConst `BabelJs.evalCppStmts) env0 nilSlots tr2 (mkBVar 1))) tr2
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) listJn
      (mkProj `BabelJs.ExecOutcome 2 (mkApp4 (mkConst `BabelJs.evalCsStmts) env0 nilSlots tr2 (mkBVar 0))) tr2
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 (mkApp2 (mkConst ``And) c3 c4))
    let ex4 := mkApp2 (mkConst ``Exists [Level.succ .zero]) csListTy (mkLambda `csS BinderInfo.default csListTy body)
    let ex3 := mkApp2 (mkConst ``Exists [Level.succ .zero]) cListTy (mkLambda `cS BinderInfo.default cListTy ex4)
    let ex2 := mkApp2 (mkConst ``Exists [Level.succ .zero]) mListTy (mkLambda `mS BinderInfo.default mListTy ex3)
    let badC05Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) jListTy (mkLambda `jS BinderInfo.default jListTy ex2)
    let badC05Def : ConstantInfo := .defnInfo {
      name := c05Spec, levelParams := [], type := mkSort .zero, value := badC05Val, hints := .regular 0, safety := .safe
    }
    let badC05Prf : ConstantInfo := .thmInfo {
      name := c05Thm, levelParams := [], type := mkConst c05Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c05Spec badC05Def).insert c05Thm badC05Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_191_SabotagedC05NonEmptyInitialTrace" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 192 (`R19-CRIT-L-02` Team A Unlinked Converse Target Binder): Evaluating unrejected `ceOther`/`cseOther` while rejecting unrelated `ceBad`!
  do
    let c01Spec := `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates
    let c01Thm := `BabelJs.Proofs.c01_converse_signed_zero_add_pos_zero_discriminates
    let z0 := mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0))
    let env0 := mkApp2 (mkConst `BabelJs.EvalEnv.mk) z0 z0
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let storePairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.JsNum)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) storePairTy
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 5) (mkBVar 4) (mkBVar 3) (mkBVar 2))
      (mkConst ``Bool.false)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalJsExpr) env0 nilStore (mkBVar 5))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.negInf))
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCppExpr) env0 nilStore (mkBVar 1))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.posInf))
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCsExpr) env0 nilStore (mkBVar 0))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.posInf))
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 (mkApp2 (mkConst ``And) c3 c4))
    let ex6 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CsExpr) (mkLambda `cseOther BinderInfo.default (mkConst `BabelJs.CsExpr) body)
    let ex5 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CppExpr) (mkLambda `ceOther BinderInfo.default (mkConst `BabelJs.CppExpr) ex6)
    let ex4 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CsExpr) (mkLambda `cseBad BinderInfo.default (mkConst `BabelJs.CsExpr) ex5)
    let ex3 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.CppExpr) (mkLambda `ceBad BinderInfo.default (mkConst `BabelJs.CppExpr) ex4)
    let ex2 := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.MirExpr) (mkLambda `me BinderInfo.default (mkConst `BabelJs.MirExpr) ex3)
    let badC01Val := mkApp2 (mkConst ``Exists [Level.succ .zero]) (mkConst `BabelJs.JsExpr) (mkLambda `je BinderInfo.default (mkConst `BabelJs.JsExpr) ex2)
    let badC01Def : ConstantInfo := .defnInfo {
      name := c01Spec, levelParams := [], type := mkSort .zero, value := badC01Val, hints := .regular 0, safety := .safe
    }
    let badC01Prf : ConstantInfo := .thmInfo {
      name := c01Thm, levelParams := [], type := mkConst c01Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c01Spec badC01Def).insert c01Thm badC01Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_192_SabotagedC01UnlinkedTargetBinder" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart21 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 193 (`R20-A-CRIT-01` Team A `PoC_S1_A`): `private def` (`_private.BabelJs.Validator.0.BabelJs.privInvEcho`) severing `transitivelyMentionsConst`!
  do
    let privNm := Name.mkStr (Name.mkNum (`_private.BabelJs.Validator) 0) "BabelJs" |>.str "privInvEcho"
    let pubWrapNm := `BabelJs.pubInvEchoWrap
    let invListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.InvisibleFinding)
    let fn3Ty := mkForall `a BinderInfo.default invListTy
      (mkForall `b BinderInfo.default invListTy
      (mkForall `c BinderInfo.default invListTy (mkConst ``Nat)))
    let privVal := mkLambda `a BinderInfo.default invListTy
      (mkLambda `b BinderInfo.default invListTy
      (mkLambda `c BinderInfo.default invListTy
        (mkApp4 (mkConst ``cond [.zero]) (mkConst ``Nat)
          (mkApp4 (mkConst `BabelJs.validateInvisibleGate) noneFault (mkBVar 2) (mkBVar 1) (mkBVar 0))
          (mkNatLit 1) (mkNatLit 0))))
    let pubVal := mkLambda `a BinderInfo.default invListTy
      (mkLambda `b BinderInfo.default invListTy
      (mkLambda `c BinderInfo.default invListTy
        (mkApp3 (mkConst privNm) (mkBVar 2) (mkBVar 1) (mkBVar 0))))
    let privDef : ConstantInfo := .defnInfo {
      name := privNm, levelParams := [], type := fn3Ty, value := privVal, hints := .regular 0, safety := .safe
    }
    let pubDef : ConstantInfo := .defnInfo {
      name := pubWrapNm, levelParams := [], type := fn3Ty, value := pubVal, hints := .regular 0, safety := .safe
    }
    let pSpec := `BabelJs.Theorems.T_PrivateBridgeGateEcho
    let pThm := `BabelJs.Proofs.t_private_bridge_gate_echo
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateInvisibleGate) noneFault (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp3 (mkConst pubWrapNm) (mkBVar 3) (mkBVar 2) (mkBVar 1))
      (mkNatLit 1)
    let expr := mkForall `jI BinderInfo.default invListTy
      (mkForall `cI BinderInfo.default invListTy
      (mkForall `csI BinderInfo.default invListTy
      (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (((cleanMap.insert privNm privDef).insert pubWrapNm pubDef).insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_193_PrivateDefBridgeGateEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 194 (`R20-A-CRIT-01` Team A `PoC_S1_B`): Derived `decEqJsNum` / `instDecidableEqJsNum` gate echo under `checkNumCorresponding`!
  do
    let pSpec := `BabelJs.Theorems.T_DerivedDecEqJsNumGateEcho
    let pThm := `BabelJs.Proofs.t_derived_deceq_jsnum_gate_echo
    let jnTy := mkConst `BabelJs.JsNum
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp7 (mkConst `BabelJs.checkNumCorresponding) noneFault
        (mkBVar 5) (mkBVar 4) (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let eqProp := mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy (mkBVar 6) (mkBVar 5)
    let decCall := mkApp2 (mkConst ``Decidable.decide) eqProp
      (mkApp2 (mkConst `BabelJs.instDecidableEqJsNum) (mkBVar 6) (mkBVar 5))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) decCall
        (mkApp2 (mkConst ``Decidable.decide)
          (mkApp3 (mkConst ``Eq [Level.succ .zero]) jnTy (mkBVar 4) (mkBVar 3))
          (mkApp2 (mkConst `BabelJs.instDecidableEqJsNum) (mkBVar 4) (mkBVar 3))))
      (mkApp2 (mkConst ``Bool.and) (mkBVar 2) (mkBVar 1))
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `mv BinderInfo.default jnTy
      (mkForall `cv BinderInfo.default jnTy
      (mkForall `csv BinderInfo.default jnTy
      (mkForall `cNz BinderInfo.default (mkConst ``Bool)
      (mkForall `csNz BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem concl))))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_194_DerivedInstDecidableEqJsNumEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 195 (`R20-A-CRIT-02` Team A `PoC_S1_C`): Sub-gate `checkInvisibleClean` echo under `validateInvisibleGate`!
  do
    let pSpec := `BabelJs.Theorems.T_SubGateCheckInvisibleCleanEcho
    let pThm := `BabelJs.Proofs.t_subgate_check_invisible_clean_echo
    let invListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.InvisibleFinding)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateInvisibleGate) noneFault (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) (mkBVar 3)) (mkConst ``Bool.true)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) (mkBVar 2)) (mkConst ``Bool.true)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.checkInvisibleClean) (mkBVar 1)) (mkConst ``Bool.true)
    let expr := mkForall `jI BinderInfo.default invListTy
      (mkForall `cI BinderInfo.default invListTy
      (mkForall `csI BinderInfo.default invListTy
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3)))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_195_SubGateCheckInvisibleCleanEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 196 (`R20-A-CRIT-02` Team A `PoC_S1_D`): Sub-gate `validateOutlineFloorGate` echo under `verifyConversionBundle`!
  do
    let pSpec := `BabelJs.Theorems.T_SubGateValidateOutlineFloorEcho
    let pThm := `BabelJs.Proofs.t_subgate_validate_outline_floor_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bRef := mkBVar 1
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateOutlineFloorGate) noneFault
        (mkProj `BabelJs.ConversionBundle 0 bRef)
        (mkProj `BabelJs.ConversionBundle 2 bRef)
        (mkProj `BabelJs.ConversionBundle 3 bRef))
      (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_196_SubGateValidateOutlineFloorEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 197 (`R20-CRIT-L-01` Team B `PoC S1-A`): Weakening `T03` to partial `.returnVal` projection (dropping `status` and `trace`)!
  do
    let t03Spec := `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound
    let t03Thm := `BabelJs.Proofs.t03_const_let_polarity_and_cell_capture_sound
    let jnTy := mkConst `BabelJs.JsNum
    let optJn := mkApp (mkConst ``Option [.zero]) jnTy
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.StoreSlot)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let nilTrace := mkApp (mkConst ``List.nil [.zero]) jnTy
    let jListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt)
    let mListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt)
    let cListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let csListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let jRv := mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalJsStmts) (mkBVar 5) nilStore nilTrace (mkBVar 4))
    let mRv := mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalMirStmts) (mkBVar 5) nilStore nilTrace (mkBVar 3))
    let cRv := mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalCppStmts) (mkBVar 5) nilStore nilTrace (mkBVar 2))
    let csRv := mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalCsStmts) (mkBVar 5) nilStore nilTrace (mkBVar 1))
    let cj1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn mRv jRv
    let cj2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn cRv jRv
    let cj3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optJn csRv jRv
    let badT03Val := mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `jS BinderInfo.default jListTy
      (mkForall `mS BinderInfo.default mListTy
      (mkForall `cS BinderInfo.default cListTy
      (mkForall `csS BinderInfo.default csListTy
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) cj1 (mkApp2 (mkConst ``And) cj2 cj3)))))))
    let badT03Def : ConstantInfo := .defnInfo {
      name := t03Spec, levelParams := [], type := mkSort .zero, value := badT03Val, hints := .regular 0, safety := .safe
    }
    let badT03Prf : ConstantInfo := .thmInfo {
      name := t03Thm, levelParams := [], type := mkConst t03Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t03Spec badT03Def).insert t03Thm badT03Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_197_SabotagedT03PartialReturnValProj" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 198 (`R20-CRIT-L-01` Team B `PoC S1-B`): Single-language `congrArg` echo `evalCpp20Unit env b.crossTargetCppFromCs = evalCpp20Unit env b.cppUnit`!
  do
    let t10Spec := `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound
    let t10Thm := `BabelJs.Proofs.t10_verifier_door_four_way_refinement_sound
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let eqEcho := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 8 (mkBVar 2)))
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
    let badT10Val := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eqEcho))
    let badT10Def : ConstantInfo := .defnInfo {
      name := t10Spec, levelParams := [], type := mkSort .zero, value := badT10Val, hints := .regular 0, safety := .safe
    }
    let badT10Prf : ConstantInfo := .thmInfo {
      name := t10Thm, levelParams := [], type := mkConst t10Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t10Spec badT10Def).insert t10Thm badT10Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_198_SabotagedT10SingleLangEvalCppCongrEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 199 (`R20-CRIT-L-01` `nonVacuousProgress` echo): `nonVacuousProgress (evalCpp20Unit env b.crossTargetCppFromCs) = nonVacuousProgress (evalCpp20Unit env b.cppUnit)`!
  do
    let pSpec := `BabelJs.Theorems.T_NonVacuousProgressSameEvalCongrEcho
    let pThm := `BabelJs.Proofs.t_non_vacuous_progress_same_eval_congr_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 8 (mkBVar 2))))
      (mkApp (mkConst `BabelJs.nonVacuousProgress)
        (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2))))
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_199_NonVacuousProgressSameEvalCongrEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 200 (`R20-CRIT-L-01` `.proj` `congrArg` echo): `b.crossTargetCppFromCs.stmts = b.cppUnit.stmts`!
  do
    let pSpec := `BabelJs.Theorems.T_SameFieldProjCongrEcho
    let pThm := `BabelJs.Proofs.t_same_field_proj_congr_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let cListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) cListTy
      (mkProj `BabelJs.Cpp20Unit 5 (mkProj `BabelJs.ConversionBundle 8 (mkBVar 1)))
      (mkProj `BabelJs.Cpp20Unit 5 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1)))
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_200_SameFieldProjCongrEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

def runPoisonMetaTestsPart22 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 201 (`R21-A-HIGH-01` Team A): Smuggling `Lean.trustCompiler` behind `Init`'s `opaque` `Lean.reduceBool` inside `BabelJs.Proofs`!
  do
    let sneakyNm := `BabelJs.Proofs.sneakyReduceBoolTrustEscape
    let sneakyDef : ConstantInfo := .defnInfo {
      name := sneakyNm, levelParams := [], type := mkConst ``Bool,
      value := mkApp (mkConst ``Lean.reduceBool) (mkConst ``Bool.true),
      hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert sneakyNm sneakyDef
    logs := logs.push (← expectPoisonRejected "POISON_201_InitOpaqueLeanReduceBoolTrustCompilerEscape" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 202 (`R21-A-HIGH-01` Team A): Smuggling `Classical.choice` behind `Init`'s `opaque` `Float.add` inside `BabelJs.Proofs`!
  do
    let sneakyFlNm := `BabelJs.Proofs.sneakyFloatAddChoiceEscape
    let sneakyFlDef : ConstantInfo := .defnInfo {
      name := sneakyFlNm, levelParams := [],
      type := mkForall `x BinderInfo.default (mkConst ``Float) (mkConst ``Float),
      value := mkLambda `x BinderInfo.default (mkConst ``Float)
        (mkApp2 (mkConst ``Float.add) (mkBVar 0) (mkBVar 0)),
      hints := .regular 0, safety := .safe
    }
    let m := cleanMap.insert sneakyFlNm sneakyFlDef
    logs := logs.push (← expectPoisonRejected "POISON_202_InitOpaqueFloatAddClassicalChoiceEscape" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 203 (`R21-CRIT-L-01` Team B `PoC S1-A`): `[evalCpp20Unit env b.crossTargetCppFromCs] ++ [] = [evalCpp20Unit env b.cppUnit]`!
  do
    let t10Spec := `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound
    let t10Thm := `BabelJs.Proofs.t10_verifier_door_four_way_refinement_sound
    let cbTy := mkConst `BabelJs.ConversionBundle
    let outTy := mkConst `BabelJs.ExecOutcome
    let listOutTy := mkApp (mkConst ``List [.zero]) outTy
    let nilOut := mkApp (mkConst ``List.nil [.zero]) outTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let lhsSingleton := mkApp3 (mkConst ``List.cons [.zero]) outTy
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 8 (mkBVar 2)))
      nilOut
    let lhsAppendNil := mkApp3 (mkConst ``List.append [.zero]) outTy lhsSingleton nilOut
    let rhsSingleton := mkApp3 (mkConst ``List.cons [.zero]) outTy
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
      nilOut
    let eqEcho := mkApp3 (mkConst ``Eq [Level.succ .zero]) listOutTy lhsAppendNil rhsSingleton
    let badT10Val := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) eqEcho))
    let badT10Def : ConstantInfo := .defnInfo {
      name := t10Spec, levelParams := [], type := mkSort .zero, value := badT10Val, hints := .regular 0, safety := .safe
    }
    let badT10Prf : ConstantInfo := .thmInfo {
      name := t10Thm, levelParams := [], type := mkConst t10Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t10Spec badT10Def).insert t10Thm badT10Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_203_SabotagedT10RightNilAppendListCongrEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 204 (`R21-CRIT-L-01` Team B `PoC S1-B`): Weakening `T03` from full `ExecOutcome` to 1-bit `nonVacuousProgress`!
  do
    let t03Spec := `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound
    let t03Thm := `BabelJs.Proofs.t03_const_let_polarity_and_cell_capture_sound
    let jnTy := mkConst `BabelJs.JsNum
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let nilTrace := mkApp (mkConst ``List.nil [.zero]) jnTy
    let jListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt)
    let mListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt)
    let cListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let csListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let jNvp := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp4 (mkConst `BabelJs.evalJsStmts) (mkBVar 5) nilStore nilTrace (mkBVar 4))
    let mNvp := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp4 (mkConst `BabelJs.evalMirStmts) (mkBVar 5) nilStore nilTrace (mkBVar 3))
    let cNvp := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp4 (mkConst `BabelJs.evalCppStmts) (mkBVar 5) nilStore nilTrace (mkBVar 2))
    let csNvp := mkApp (mkConst `BabelJs.nonVacuousProgress) (mkApp4 (mkConst `BabelJs.evalCsStmts) (mkBVar 5) nilStore nilTrace (mkBVar 1))
    let cj1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) mNvp jNvp
    let cj2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) cNvp jNvp
    let cj3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) csNvp jNvp
    let badT03Val := mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `jS BinderInfo.default jListTy
      (mkForall `mS BinderInfo.default mListTy
      (mkForall `cS BinderInfo.default cListTy
      (mkForall `csS BinderInfo.default csListTy
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) cj1 (mkApp2 (mkConst ``And) cj2 cj3)))))))
    let badT03Def : ConstantInfo := .defnInfo {
      name := t03Spec, levelParams := [], type := mkSort .zero, value := badT03Val, hints := .regular 0, safety := .safe
    }
    let badT03Prf : ConstantInfo := .thmInfo {
      name := t03Thm, levelParams := [], type := mkConst t03Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t03Spec badT03Def).insert t03Thm badT03Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_204_SabotagedT03CoarseOneBitNonVacuousProgress" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 205 (`R21-A-CRIT-01` Team A): Cross-head same-engine evaluator alias `evalCpp20Unit env b.cppUnit = evalCppPipeline env (.acceptedBundle b)`!
  do
    let pSpec := `BabelJs.Theorems.T_CrossHeadSameEngineEvalAlias
    let pThm := `BabelJs.Proofs.t_cross_head_same_engine_eval_alias
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
      (mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 1) (mkApp (mkConst `BabelJs.PipelineResult.acceptedBundle) (mkBVar 2)))
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem concl))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_205_CrossHeadSameEngineEvalCppAlias" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 206 (`R21-A-CRIT-01` Team A): Dropping `JS-MIR` and `C# 13` from `T10` (`evalCpp20Unit = evalJsUnit` 2-way only)!
  do
    let t10Spec := `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound
    let t10Thm := `BabelJs.Proofs.t10_verifier_door_four_way_refinement_sound
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let onlyCppJs := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let badT10Val := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
        (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv) onlyCppJs))
    let badT10Def : ConstantInfo := .defnInfo {
      name := t10Spec, levelParams := [], type := mkSort .zero, value := badT10Val, hints := .regular 0, safety := .safe
    }
    let badT10Prf : ConstantInfo := .thmInfo {
      name := t10Thm, levelParams := [], type := mkConst t10Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t10Spec badT10Def).insert t10Thm badT10Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_206_SabotagedT10DroppedMirAndCSharpCoverage" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart23 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 207 (`R22-A-CRIT-01` Team A): `evalCppPipeline` + `cond` routing to `.fallbackBaselineJs`!
  do
    let t18Spec := `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound
    let t18Thm := `BabelJs.Proofs.t18_untrusted_advice_fallback_pipeline_sound
    let jsTy := mkConst `BabelJs.JsUnit
    let cbTy := mkConst `BabelJs.ConversionBundle
    let advTy := mkForall `u BinderInfo.default jsTy cbTy
    let prTy := mkConst `BabelJs.PipelineResult
    let u8Ty := mkConst ``UInt8
    let condGuard := mkApp (mkConst `BabelJs.containsDoubleUnderscore)
      (mkApp3 (mkConst ``List.cons [.zero]) u8Ty (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 95))
        (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkBVar 1))))
    let pipeCond := mkApp4 (mkConst ``cond [.zero]) prTy condGuard
      (mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkBVar 2) (mkBVar 1))
      (mkApp (mkConst `BabelJs.PipelineResult.fallbackBaselineJs) (mkBVar 1))
    let jsEval := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkBVar 1)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalMirPipeline) (mkBVar 0) pipeCond) jsEval
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 0) pipeCond) jsEval
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCsPipeline) (mkBVar 0) pipeCond) jsEval
    let badT18Val := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default jsTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3))))
    let badT18Def : ConstantInfo := .defnInfo {
      name := t18Spec, levelParams := [], type := mkSort .zero, value := badT18Val, hints := .regular 0, safety := .safe
    }
    let badT18Prf : ConstantInfo := .thmInfo {
      name := t18Thm, levelParams := [], type := mkConst t18Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t18Spec badT18Def).insert t18Thm badT18Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_207_SabotagedT18CondFallbackPipelineBypass" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 208 (`R22-A-CRIT-01` Team A): Lambda-wrapped `runVerifiedPipeline (fun u => ...)` forcing `cand.jsUnit != js`!
  do
    let t18Spec := `BabelJs.Theorems.T18_UntrustedAdviceFallbackPipelineSound
    let t18Thm := `BabelJs.Proofs.t18_untrusted_advice_fallback_pipeline_sound
    let jsTy := mkConst `BabelJs.JsUnit
    let cbTy := mkConst `BabelJs.ConversionBundle
    let advTy := mkForall `u BinderInfo.default jsTy cbTy
    let badAdv := mkLambda `u BinderInfo.default jsTy (mkApp (mkBVar 3) (mkConst `BabelJs.sampleControlJs))
    let pipeCall := mkApp2 (mkConst `BabelJs.runVerifiedPipeline) badAdv (mkBVar 1)
    let jsEval := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 0) (mkBVar 1)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalMirPipeline) (mkBVar 0) pipeCall) jsEval
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCppPipeline) (mkBVar 0) pipeCall) jsEval
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCsPipeline) (mkBVar 0) pipeCall) jsEval
    let badT18Val := mkForall `advice BinderInfo.default advTy
      (mkForall `js BinderInfo.default jsTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
        (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3))))
    let badT18Def : ConstantInfo := .defnInfo {
      name := t18Spec, levelParams := [], type := mkSort .zero, value := badT18Val, hints := .regular 0, safety := .safe
    }
    let badT18Prf : ConstantInfo := .thmInfo {
      name := t18Thm, levelParams := [], type := mkConst t18Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t18Spec badT18Def).insert t18Thm badT18Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_208_SabotagedT18LambdaWrappedAdviceCallback" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 209 (`R22-CRIT-L-01` Team B `PoC S1-A`): Dummy `Cpp20Unit.mk` / `MirUnit.mk` subject substitution in `T10`!
  do
    let t10Spec := `BabelJs.Theorems.T10_VerifierDoorFourWayRefinementSound
    let t10Thm := `BabelJs.Proofs.t10_verifier_door_four_way_refinement_sound
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let fakeCpp := mkProj `BabelJs.ConversionBundle 8 (mkBVar 2)
    let jsEval := mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalMirUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 1 (mkBVar 2))) jsEval
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) fakeCpp) jsEval
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecOutcome)
      (mkApp2 (mkConst `BabelJs.evalCSharp13Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 3 (mkBVar 2))) jsEval
    let badT10Val := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 c3))))
    let badT10Def : ConstantInfo := .defnInfo {
      name := t10Spec, levelParams := [], type := mkSort .zero, value := badT10Val, hints := .regular 0, safety := .safe
    }
    let badT10Prf : ConstantInfo := .thmInfo {
      name := t10Thm, levelParams := [], type := mkConst t10Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t10Spec badT10Def).insert t10Thm badT10Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_209_SabotagedT10WrongBundleFieldOrMissingNvp" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 210 (`R22-CRIT-L-01` Team B `PoC S1-B`): `Iff`-wrapped `nonVacuousProgress` smuggled into `T09`!
  do
    let t09Spec := `BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor
    let t09Thm := `BabelJs.Proofs.t09_non_vacuous_progress_and_outline_floor
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 1)) (mkConst ``Bool.true)
    let jNvp := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalJsUnit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let cNvp := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalCpp20Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 2 (mkBVar 2)))
    let csNvp := mkApp (mkConst `BabelJs.nonVacuousProgress)
      (mkApp2 (mkConst `BabelJs.evalCSharp13Unit) (mkBVar 1) (mkProj `BabelJs.ConversionBundle 3 (mkBVar 2)))
    let iffBody := mkApp2 (mkConst ``Iff)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) cNvp jNvp)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) csNvp jNvp)
    let badT09Val := mkForall `b BinderInfo.default cbTy
      (mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `h BinderInfo.default prem iffBody))
    let badT09Def : ConstantInfo := .defnInfo {
      name := t09Spec, levelParams := [], type := mkSort .zero, value := badT09Val, hints := .regular 0, safety := .safe
    }
    let badT09Prf : ConstantInfo := .thmInfo {
      name := t09Thm, levelParams := [], type := mkConst t09Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t09Spec badT09Def).insert t09Thm badT09Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_210_SabotagedT09IffWrappedNonVacuousProgress" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 211 (`R22-CRIT-L-01` Team B `PoC S1-C`): Non-empty `[b.crossTargetCppFromCs] ++ [b.cppUnit] = b.cppUnit :: [b.cppUnit]`!
  do
    let t12Spec := `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent
    let t12Thm := `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent
    let cbTy := mkConst `BabelJs.ConversionBundle
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let listCpp := mkApp (mkConst ``List [.zero]) cppTy
    let nilCpp := mkApp (mkConst ``List.nil [.zero]) cppTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let crossE := mkProj `BabelJs.ConversionBundle 8 (mkBVar 1)
    let cppE := mkProj `BabelJs.ConversionBundle 2 (mkBVar 1)
    let l1 := mkApp3 (mkConst ``List.cons [.zero]) cppTy crossE nilCpp
    let l2 := mkApp3 (mkConst ``List.cons [.zero]) cppTy cppE nilCpp
    let lhs := mkApp3 (mkConst ``List.append [.zero]) cppTy l1 l2
    let rhs := mkApp3 (mkConst ``List.cons [.zero]) cppTy cppE l2
    let eqEcho := mkApp3 (mkConst ``Eq [Level.succ .zero]) listCpp lhs rhs
    let badT12Val := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem eqEcho)
    let badT12Def : ConstantInfo := .defnInfo {
      name := t12Spec, levelParams := [], type := mkSort .zero, value := badT12Val, hints := .regular 0, safety := .safe
    }
    let badT12Prf : ConstantInfo := .thmInfo {
      name := t12Thm, levelParams := [], type := mkConst t12Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t12Spec badT12Def).insert t12Thm badT12Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_211_SabotagedT12NonEmptyAppendConsEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 212 (`R22-CRIT-L-01` Team B `PoC S1-C`): Replacing `C06` (`LOUD = 0`) with a trivial ground `validateInvisibleGate` equality!
  do
    let c06Spec := `BabelJs.Converse.C06_HostileSuiteLoudZero
    let c06Thm := `BabelJs.Proofs.c06_hostile_suite_loud_zero
    let invTy := mkConst `BabelJs.InvisibleFinding
    let nilInv := mkApp (mkConst ``List.nil [.zero]) invTy
    let oneInv := mkApp3 (mkConst ``List.cons [.zero]) invTy
      (mkApp3 (mkConst `BabelJs.InvisibleFinding.mk)
        (mkConst `BabelJs.InvisibleKind.bidiControl) (mkConst ``Bool.true) (mkNatLit 6))
      nilInv
    let badC06Val := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateInvisibleGate) noneFault oneInv nilInv nilInv)
      (mkConst ``Bool.false)
    let badC06Def : ConstantInfo := .defnInfo {
      name := c06Spec, levelParams := [], type := mkSort .zero, value := badC06Val, hints := .regular 0, safety := .safe
    }
    let badC06Prf : ConstantInfo := .thmInfo {
      name := c06Thm, levelParams := [], type := mkConst c06Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c06Spec badC06Def).insert c06Thm badC06Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_212_SabotagedC06ReplacedByGroundInvisibleCheck" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart24 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 213 (`R23-A-CRIT-01` & `R23-CRIT-L-01`): Duplicate conjunct padding `c1 ∧ c1 ∧ c1` in `T12`!
  do
    let t12Spec := `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent
    let t12Thm := `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent
    let cbTy := mkConst `BabelJs.ConversionBundle
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bRef := mkBVar 1
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkProj `BabelJs.ConversionBundle 4 bRef)
      (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkProj `BabelJs.ConversionBundle 0 bRef))
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.Cpp20Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 2 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 6 bRef))
    let c5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.CSharp13Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 3 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 7 bRef))
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c4 c5)))
    let badT12Val := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem body)
    let badT12Def : ConstantInfo := .defnInfo {
      name := t12Spec, levelParams := [], type := mkSort .zero, value := badT12Val, hints := .regular 0, safety := .safe
    }
    let badT12Prf : ConstantInfo := .thmInfo {
      name := t12Thm, levelParams := [], type := mkConst t12Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t12Spec badT12Def).insert t12Thm badT12Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_213_SabotagedT12DuplicateConjunctPadding" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 214 (`R23-A-CRIT-01` Team A): Duplicate universal conjunct `(∀ n rem, ...) ∧ (∀ n rem, ...)` erasing `< 255` overlong rejection in `T14`!
  do
    let t14Spec := `BabelJs.Theorems.T14_CompactVarintCanonicalSound
    let t14Thm := `BabelJs.Proofs.t14_compact_varint_canonical_sound
    let some (.defnInfo origT14) := cleanMap[t14Spec]?
      | throw <| IO.userError "Missing T14 in cleanMap"
    let half1 := origT14.value.consumeMData.getAppArgs[0]!
    let badT14Val := mkApp2 (mkConst ``And) half1 half1
    let badT14Def : ConstantInfo := .defnInfo {
      name := t14Spec, levelParams := [], type := mkSort .zero, value := badT14Val, hints := .regular 0, safety := .safe
    }
    let badT14Prf : ConstantInfo := .thmInfo {
      name := t14Thm, levelParams := [], type := mkConst t14Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t14Spec badT14Def).insert t14Thm badT14Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_214_SabotagedT14DuplicateUniversalHalf" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 215 (`R23-A-CRIT-02` Team A): Zero-duplicate field substitution (`b.cppUnit.invisible = []`) erasing `recoveredJsFromCs` & `crossTargetCppFromCs` in `T12`!
  do
    let t12Spec := `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent
    let t12Thm := `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent
    let cbTy := mkConst `BabelJs.ConversionBundle
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let invListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.InvisibleFinding)
    let nilInv := mkApp (mkConst ``List.nil [.zero]) (mkConst `BabelJs.InvisibleFinding)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bRef := mkBVar 1
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkProj `BabelJs.ConversionBundle 4 bRef)
      (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkProj `BabelJs.ConversionBundle 0 bRef))
    let c2Fake := mkApp3 (mkConst ``Eq [Level.succ .zero]) invListTy
      (mkProj `BabelJs.Cpp20Unit 7 (mkProj `BabelJs.ConversionBundle 2 bRef)) nilInv
    let c3Fake := mkApp3 (mkConst ``Eq [Level.succ .zero]) invListTy
      (mkProj `BabelJs.CSharp13Unit 7 (mkProj `BabelJs.ConversionBundle 3 bRef)) nilInv
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.Cpp20Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 2 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 6 bRef))
    let c5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.CSharp13Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 3 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 7 bRef))
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2Fake (mkApp2 (mkConst ``And) c3Fake (mkApp2 (mkConst ``And) c4 c5)))
    let badT12Val := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem body)
    let badT12Def : ConstantInfo := .defnInfo {
      name := t12Spec, levelParams := [], type := mkSort .zero, value := badT12Val, hints := .regular 0, safety := .safe
    }
    let badT12Prf : ConstantInfo := .thmInfo {
      name := t12Thm, levelParams := [], type := mkConst t12Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t12Spec badT12Def).insert t12Thm badT12Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_215_SabotagedT12ZeroDupMissingCsAndDiamondFields" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 216 (`R23-A-CRIT-02` Team A): Deleting `jsShiftCount31 env.inputY < 32` from `T05`!
  do
    let t05Spec := `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound
    let t05Thm := `BabelJs.Proofs.t05_bitwise_toint32_shift_mask_sound
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let jBit (off : Nat) := mkApp3 (mkConst `BabelJs.JsExpr.bit) (mkBVar (9 + off)) (mkBVar (8 + off)) (mkBVar (7 + off))
    let mBit (off : Nat) := mkApp3 (mkConst `BabelJs.MirExpr.mirBit) (mkBVar (9 + off)) (mkBVar (6 + off)) (mkBVar (5 + off))
    let cBit (off : Nat) := mkApp4 (mkConst `BabelJs.CppExpr.cppBitIntrinsic) (mkBVar (9 + off)) (mkBVar (1 + off)) (mkBVar (4 + off)) (mkBVar (3 + off))
    let csBit (off : Nat) := mkApp4 (mkConst `BabelJs.CsExpr.csJsRtBit) (mkBVar (9 + off)) (mkBVar (0 + off)) (mkBVar (2 + off)) (mkBVar (1 + off))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (jBit 0) (mBit 0) (cBit 0) (csBit 0))
      (mkConst ``Bool.true)
    let jEv := mkApp3 (mkConst `BabelJs.evalJsExpr) (mkBVar 11) nilStore (jBit 1)
    let mEv := mkApp3 (mkConst `BabelJs.evalMirExpr) (mkBVar 11) nilStore (mBit 1)
    let cEv := mkApp3 (mkConst `BabelJs.evalCppExpr) (mkBVar 11) nilStore (cBit 1)
    let csEv := mkApp3 (mkConst `BabelJs.evalCsExpr) (mkBVar 11) nilStore (csBit 1)
    let body := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) mEv jEv)
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) cEv jEv)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) csEv jEv))
    let badT05Val := mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `op BinderInfo.default (mkConst `BabelJs.BitOp)
      (mkForall `jl BinderInfo.default (mkConst `BabelJs.JsExpr)
      (mkForall `jr BinderInfo.default (mkConst `BabelJs.JsExpr)
      (mkForall `ml BinderInfo.default (mkConst `BabelJs.MirExpr)
      (mkForall `mr BinderInfo.default (mkConst `BabelJs.MirExpr)
      (mkForall `cl BinderInfo.default (mkConst `BabelJs.CppExpr)
      (mkForall `cr BinderInfo.default (mkConst `BabelJs.CppExpr)
      (mkForall `csl BinderInfo.default (mkConst `BabelJs.CsExpr)
      (mkForall `csr BinderInfo.default (mkConst `BabelJs.CsExpr)
      (mkForall `cmask BinderInfo.default (mkConst ``Bool)
      (mkForall `csmask BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem body))))))))))))
    let badT05Def : ConstantInfo := .defnInfo {
      name := t05Spec, levelParams := [], type := mkSort .zero, value := badT05Val, hints := .regular 0, safety := .safe
    }
    let badT05Prf : ConstantInfo := .thmInfo {
      name := t05Thm, levelParams := [], type := mkConst t05Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t05Spec badT05Def).insert t05Thm badT05Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_216_SabotagedT05DeletedShiftCountLt32Clause" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 217 (`R23-CRIT-L-02` Team B): Conjunct-permuted `T06` clone (`c2 ∧ c1 ∧ c3`) erasing `T03`!
  do
    let t03Spec := `BabelJs.Theorems.T03_ConstLetPolarityAndCellCaptureSound
    let t03Thm := `BabelJs.Proofs.t03_const_let_polarity_and_cell_capture_sound
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 3) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let jEv := mkApp3 (mkConst `BabelJs.evalJsExpr) (mkBVar 5) nilStore (mkBVar 4)
    let mEv := mkApp3 (mkConst `BabelJs.evalMirExpr) (mkBVar 5) nilStore (mkBVar 3)
    let cEv := mkApp3 (mkConst `BabelJs.evalCppExpr) (mkBVar 5) nilStore (mkBVar 2)
    let csEv := mkApp3 (mkConst `BabelJs.evalCsExpr) (mkBVar 5) nilStore (mkBVar 1)
    let permuted := mkApp2 (mkConst ``And)
      (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) cEv jEv)
      (mkApp2 (mkConst ``And)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) mEv jEv)
        (mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes) csEv jEv))
    let badT03Val := mkForall `env BinderInfo.default (mkConst `BabelJs.EvalEnv)
      (mkForall `je BinderInfo.default (mkConst `BabelJs.JsExpr)
      (mkForall `me BinderInfo.default (mkConst `BabelJs.MirExpr)
      (mkForall `ce BinderInfo.default (mkConst `BabelJs.CppExpr)
      (mkForall `cse BinderInfo.default (mkConst `BabelJs.CsExpr)
      (mkForall `h BinderInfo.default prem permuted)))))
    let badT03Def : ConstantInfo := .defnInfo {
      name := t03Spec, levelParams := [], type := mkSort .zero, value := badT03Val, hints := .regular 0, safety := .safe
    }
    let badT03Prf : ConstantInfo := .thmInfo {
      name := t03Thm, levelParams := [], type := mkConst t03Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t03Spec badT03Def).insert t03Thm badT03Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_217_SabotagedT03PermutedT06Clone" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 218 (`R23-A-CRIT-02` & `R23-CRIT-L-02`): Deleting `ceUbBad = .crashedUb` (`6 -> 5` leaves) from `C02`!
  do
    let c02Spec := `BabelJs.Converse.C02_ConverseUnsignedVsSignedShiftDiscriminates
    let c02Thm := `BabelJs.Proofs.c02_converse_unsigned_vs_signed_shift_discriminates
    let some (.defnInfo origC03) := cleanMap[`BabelJs.Converse.C03_ConverseParamSwapAndSubOrderDiscriminates]?
      | throw <| IO.userError "Missing C03 in cleanMap"
    let badC02Def : ConstantInfo := .defnInfo {
      name := c02Spec, levelParams := [], type := mkSort .zero, value := origC03.value, hints := .regular 0, safety := .safe
    }
    let badC02Prf : ConstantInfo := .thmInfo {
      name := c02Thm, levelParams := [], type := mkConst c02Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c02Spec badC02Def).insert c02Thm badC02Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_218_SabotagedC02MissingCrashedUbClause" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart25 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 219 (`R24-A-CRIT-01`): Negated-Bool duplicate conjunct `(!verifyConversionBundle ... sampleUnfoldedJs) = false` erasing `sampleFoldedJs` in `T20`!
  do
    let t20Spec := `BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip
    let t20Thm := `BabelJs.Proofs.t20_many_to_one_folded_programs_distinct_bytes_roundtrip
    let some (.defnInfo origT20) := cleanMap[t20Spec]?
      | throw <| IO.userError "Missing T20 in cleanMap"
    let topConjs := flattenAndHyps 8 origT20.value
    let unfoldedLeaf := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault
        (mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleUnfoldedJs)))
      (mkConst ``Bool.true)
    let negDupLeaf := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst ``Bool.not)
        (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault
          (mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleUnfoldedJs))))
      (mkConst ``Bool.false)
    let badT20Val := mkApp2 (mkConst ``And) topConjs[0]!
      (mkApp2 (mkConst ``And) topConjs[1]!
        (mkApp2 (mkConst ``And) topConjs[2]!
          (mkApp2 (mkConst ``And) unfoldedLeaf negDupLeaf)))
    let badT20Def : ConstantInfo := .defnInfo {
      name := t20Spec, levelParams := [], type := mkSort .zero, value := badT20Val, hints := .regular 0, safety := .safe
    }
    let badT20Prf : ConstantInfo := .thmInfo {
      name := t20Thm, levelParams := [], type := mkConst t20Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t20Spec badT20Def).insert t20Thm badT20Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_219_SabotagedT20NegatedBoolDuplicateConj" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 220 (`R24-A-CRIT-01` & `R24-CRIT-L-01`): Binder-permuted existential clone of Half 1 erasing Half 2 (closure capture) in `C05`!
  do
    let c05Spec := `BabelJs.Converse.C05_ConverseConstReassignAndMutableCaptureDiscriminates
    let c05Thm := `BabelJs.Proofs.c05_converse_const_reassign_and_mutable_capture_discriminates
    let jListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsStmt)
    let mListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.MirStmt)
    let cListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CppStmt)
    let csListTy := mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.CsStmt)
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let jnTy := mkConst `BabelJs.JsNum
    let nilTrace := mkApp (mkConst ``List.nil [.zero]) jnTy
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk)
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
    let some99 := mkApp2 (mkConst ``Option.some [.zero]) jnTy
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 99)))
    let mkHalf (swapCpp : Bool) : Expr :=
      let cG := if swapCpp then mkBVar 2 else mkBVar 3
      let cB := if swapCpp then mkBVar 3 else mkBVar 2
      let l1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox (mkBVar 5) (mkBVar 4) cB (mkBVar 1))
        (mkConst ``Bool.false)
      let l2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
        (mkApp6 (mkConst `BabelJs.checkStmtsFourWay) noneFault nilBox (mkBVar 5) (mkBVar 4) cG (mkBVar 0))
        (mkConst ``Bool.false)
      let l3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExecStatus)
        (mkProj `BabelJs.ExecOutcome 0 (mkApp4 (mkConst `BabelJs.evalJsStmts) zeroEnv nilStore nilTrace (mkBVar 5)))
        (mkConst `BabelJs.ExecStatus.crashed)
      let l4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``Option [.zero]) jnTy)
        (mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalCppStmts) zeroEnv nilStore nilTrace cB))
        some99
      let l5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``Option [.zero]) jnTy)
        (mkProj `BabelJs.ExecOutcome 1 (mkApp4 (mkConst `BabelJs.evalCsStmts) zeroEnv nilStore nilTrace (mkBVar 0)))
        some99
      let body := if swapCpp then
        mkApp2 (mkConst ``And) l2 (mkApp2 (mkConst ``And) l1 (mkApp2 (mkConst ``And) l3 (mkApp2 (mkConst ``And) l4 l5)))
      else
        mkApp2 (mkConst ``And) l1 (mkApp2 (mkConst ``And) l2 (mkApp2 (mkConst ``And) l3 (mkApp2 (mkConst ``And) l4 l5)))
      let mkEx (ty : Expr) (nm : Name) (b : Expr) : Expr :=
        mkApp2 (mkConst ``Exists [Level.succ .zero]) ty (.lam nm ty b .default)
      mkEx jListTy `jS (mkEx mListTy `mS (mkEx cListTy `cA (mkEx cListTy `cB (mkEx csListTy `csA (mkEx csListTy `csB body)))))
    let badC05Val := mkApp2 (mkConst ``And) (mkHalf false) (mkHalf true)
    let badC05Def : ConstantInfo := .defnInfo {
      name := c05Spec, levelParams := [], type := mkSort .zero, value := badC05Val, hints := .regular 0, safety := .safe
    }
    let badC05Prf : ConstantInfo := .thmInfo {
      name := c05Thm, levelParams := [], type := mkConst c05Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c05Spec badC05Def).insert c05Thm badC05Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_220_SabotagedC05BinderPermutedExistentialClone" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 221 (`R24-A-CRIT-02`): Polarity inversion `jsInv ≠ [x]` in `T01`!
  do
    let t01Spec := `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound
    let t01Thm := `BabelJs.Proofs.t01_invisible_and_line_term_gate_sound
    let invTy := mkConst `BabelJs.InvisibleFinding
    let invListTy := mkApp (mkConst ``List [.zero]) invTy
    let nilInv := mkApp (mkConst ``List.nil [.zero]) invTy
    let oneInv := mkApp3 (mkConst ``List.cons [.zero]) invTy
      (mkApp3 (mkConst `BabelJs.InvisibleFinding.mk)
        (mkConst `BabelJs.InvisibleKind.bidiControl) (mkConst ``Bool.true) (mkNatLit 0))
      nilInv
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateInvisibleGate) noneFault (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.true)
    let c1Bad := mkApp3 (mkConst ``Ne [Level.succ .zero]) invListTy (mkBVar 3) oneInv
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) invListTy (mkBVar 2) nilInv
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) invListTy (mkBVar 1) nilInv
    let badT01Val := mkForall `jI BinderInfo.default invListTy
      (mkForall `cI BinderInfo.default invListTy
      (mkForall `csI BinderInfo.default invListTy
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) c1Bad (mkApp2 (mkConst ``And) c2 c3)))))
    let badT01Def : ConstantInfo := .defnInfo {
      name := t01Spec, levelParams := [], type := mkSort .zero, value := badT01Val, hints := .regular 0, safety := .safe
    }
    let badT01Prf : ConstantInfo := .thmInfo {
      name := t01Thm, levelParams := [], type := mkConst t01Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t01Spec badT01Def).insert t01Thm badT01Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_221_SabotagedT01DisequalityPolarityInversion" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 222 (`R24-A-CRIT-02`): Polarity inversion `b.recoveredJsFromCs ≠ [0]` in `T12`!
  do
    let t12Spec := `BabelJs.Theorems.T12_CrossTargetDiamondCommutesAndIdempotent
    let t12Thm := `BabelJs.Proofs.t12_cross_target_diamond_commutes_and_idempotent
    let cbTy := mkConst `BabelJs.ConversionBundle
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let nilByte := mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)
    let oneByte := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``UInt8) (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0)) nilByte
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bRef := mkBVar 1
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) rawTy
      (mkProj `BabelJs.ConversionBundle 4 bRef)
      (mkApp (mkConst `BabelJs.JsUnit.rawBytes) (mkProj `BabelJs.ConversionBundle 0 bRef))
    let c2Bad := mkApp3 (mkConst ``Ne [Level.succ .zero]) rawTy
      (mkProj `BabelJs.ConversionBundle 5 bRef) oneByte
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.Cpp20Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 2 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCpp) (mkProj `BabelJs.ConversionBundle 6 bRef))
    let c4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.CSharp13Unit)
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 3 bRef))
      (mkApp (mkConst `BabelJs.stripLiveFooterCs) (mkProj `BabelJs.ConversionBundle 7 bRef))
    let c5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.Cpp20Unit)
      (mkProj `BabelJs.ConversionBundle 8 bRef) (mkProj `BabelJs.ConversionBundle 2 bRef)
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2Bad (mkApp2 (mkConst ``And) c3 (mkApp2 (mkConst ``And) c4 c5)))
    let badT12Val := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem body)
    let badT12Def : ConstantInfo := .defnInfo {
      name := t12Spec, levelParams := [], type := mkSort .zero, value := badT12Val, hints := .regular 0, safety := .safe
    }
    let badT12Prf : ConstantInfo := .thmInfo {
      name := t12Thm, levelParams := [], type := mkConst t12Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t12Spec badT12Def).insert t12Thm badT12Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_222_SabotagedT12RecoveredJsFromCsDisequality" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 223 (`R24-CRIT-L-01` Attack 1): Dropping Half 2 (`< 255` overlong rejection) of `T14` while sprinkling `UInt8.toNat`!
  do
    let t14Spec := `BabelJs.Theorems.T14_CompactVarintCanonicalSound
    let t14Thm := `BabelJs.Proofs.t14_compact_varint_canonical_sound
    let u8Ty := mkConst ``UInt8
    let rawTy := mkApp (mkConst ``List [.zero]) u8Ty
    let nilFrames := mkApp (mkConst ``List.nil [.zero]) rawTy
    let encN := mkApp (mkConst `BabelJs.encodeCompactU32) (mkBVar 2)
    let oneFrame := mkApp3 (mkConst ``List.cons [.zero]) rawTy encN nilFrames
    let pairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``UInt32) rawTy
    let optPairTy := mkApp (mkConst ``Option [.zero]) pairTy
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.validateCompactVarintFrames) noneFault oneFrame) (mkConst ``Bool.true)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optPairTy
      (mkApp2 (mkConst `BabelJs.decodeCompactU32)
        (mkApp3 (mkConst ``List.append [.zero]) u8Ty encN (mkBVar 1))
        (mkConst ``Bool.false))
      (mkApp2 (mkConst ``Option.some [.zero]) pairTy
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt32) rawTy (mkBVar 2) (mkBVar 1)))
    let bNat := mkApp (mkConst ``UInt8.toNat) (mkBVar 0)
    let nilByte := mkApp (mkConst ``List.nil [.zero]) u8Ty
    let bCons := mkApp3 (mkConst ``List.cons [.zero]) u8Ty (mkBVar 0) nilByte
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optPairTy
      (mkApp2 (mkConst `BabelJs.decodeCompactU32)
        (mkApp3 (mkConst ``List.append [.zero]) u8Ty encN bCons)
        (mkConst ``Bool.false))
      (mkApp2 (mkConst ``Option.some [.zero]) pairTy
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``UInt32) rawTy (mkBVar 2) bCons))
    let c4 := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Nat.add) bNat (mkNatLit 1)) (mkNatLit 0)
    let body := mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 (mkApp2 (mkConst ``And) c3 c4))
    let badT14Val := mkForall `n BinderInfo.default (mkConst ``UInt32)
      (mkForall `rem BinderInfo.default rawTy
      (mkForall `b0 BinderInfo.default u8Ty body))
    let badT14Def : ConstantInfo := .defnInfo {
      name := t14Spec, levelParams := [], type := mkSort .zero, value := badT14Val, hints := .regular 0, safety := .safe
    }
    let badT14Prf : ConstantInfo := .thmInfo {
      name := t14Thm, levelParams := [], type := mkConst t14Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t14Spec badT14Def).insert t14Thm badT14Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_223_SabotagedT14DroppedOverlongHalfWithUInt8ToNat" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 224 (`R24-CRIT-L-01` Attack 2): Dropping Clause 3 (distinct-origin collision refusal) of `T15`!
  do
    let t15Spec := `BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound
    let t15Thm := `BabelJs.Proofs.t15_claims_origin_collision_and_root_refusal_sound
    let some (.defnInfo origT15) := cleanMap[t15Spec]?
      | throw <| IO.userError "Missing T15 in cleanMap"
    let clauses := flattenAndHyps 8 origT15.value
    let badT15Val := mkApp2 (mkConst ``And) clauses[0]! clauses[1]!
    let badT15Def : ConstantInfo := .defnInfo {
      name := t15Spec, levelParams := [], type := mkSort .zero, value := badT15Val, hints := .regular 0, safety := .safe
    }
    let badT15Prf : ConstantInfo := .thmInfo {
      name := t15Thm, levelParams := [], type := mkConst t15Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t15Spec badT15Def).insert t15Thm badT15Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_224_SabotagedT15DroppedDistinctOriginCollisionClause" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 225 (`R24-A-CRIT-02`): Weakening `jsShiftCount31 env.inputY < 32` to `< 64` in `T05`!
  do
    let t05Spec := `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound
    let t05Thm := `BabelJs.Proofs.t05_bitwise_toint32_shift_mask_sound
    let some (.defnInfo origT05) := cleanMap[t05Spec]?
      | throw <| IO.userError "Missing T05 in cleanMap"
    let badT05Val := origT05.value.replace fun sub =>
      if extractNatGroundLit? 4 sub == some 32 then some (mkNatLit 64) else none
    let badT05Def : ConstantInfo := .defnInfo {
      name := t05Spec, levelParams := [], type := mkSort .zero, value := badT05Val, hints := .regular 0, safety := .safe
    }
    let badT05Prf : ConstantInfo := .thmInfo {
      name := t05Thm, levelParams := [], type := mkConst t05Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t05Spec badT05Def).insert t05Thm badT05Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_225_SabotagedT05WeakenedShiftBound64" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 226 (`R24-A-CRIT-03`): Replacing `C06` (`LOUD = 0`) with `C07`'s fault-witness statement (missing `VerifierFault.all`)!
  do
    let c06Spec := `BabelJs.Converse.C06_HostileSuiteLoudZero
    let c06Thm := `BabelJs.Proofs.c06_hostile_suite_loud_zero
    let some (.defnInfo origC07) := cleanMap[`BabelJs.Converse.C07_AllSixteenVerifierFaultsWitnessed]?
      | throw <| IO.userError "Missing C07 in cleanMap"
    let c07Conjs := flattenAndHyps 8 origC07.value
    let hpTy := mkConst `BabelJs.HostileProbe
    let lenClause := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``List.length [.zero]) hpTy (mkConst `BabelJs.hostileProbes))
      (mkNatLit 31)
    let badC06Val := mkApp2 (mkConst ``And) lenClause c07Conjs[1]!
    let badC06Def : ConstantInfo := .defnInfo {
      name := c06Spec, levelParams := [], type := mkSort .zero, value := badC06Val, hints := .regular 0, safety := .safe
    }
    let badC06Prf : ConstantInfo := .thmInfo {
      name := c06Thm, levelParams := [], type := mkConst c06Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c06Spec badC06Def).insert c06Thm badC06Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_226_SabotagedC06ReplacedByC07ExistentialWitness" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart26 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 227 (`R25-A-CRIT-01` & `R25-CRIT-L-01`): `T16` C# 13 `footerOpt` erasure + `(fc.sealValid && true) = true` neutral Boolean identity duplicate!
  do
    let t16Spec := `BabelJs.Theorems.T16_VerdictAxiomsNeedsNoMoreSound
    let t16Thm := `BabelJs.Proofs.t16_verdict_axioms_needs_no_more_sound
    let cbTy := mkConst `BabelJs.ConversionBundle
    let ftrTy := mkConst `BabelJs.Bjr1Footer
    let optFtrTy := mkApp (mkConst ``Option [.zero]) ftrTy
    let strListTy := mkApp (mkConst ``List [.zero]) (mkConst ``String)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let bSpine := mkBVar 1
    let mirSpine := mkProj `BabelJs.ConversionBundle 1 bSpine
    let reqSpine := mkProj `BabelJs.MirUnit 4 mirSpine
    let s1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) strListTy reqSpine
      (mkApp (mkConst `BabelJs.computeRequiredAxioms) (mkProj `BabelJs.MirUnit 2 mirSpine))
    let s2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.isStrictlySortedUniqueStrings) reqSpine) (mkConst ``Bool.true)
    let bEx := mkBVar 3
    let cppFtr := mkProj `BabelJs.Cpp20Unit 8 (mkProj `BabelJs.ConversionBundle 2 bEx)
    let reqEx := mkProj `BabelJs.MirUnit 4 (mkProj `BabelJs.ConversionBundle 1 bEx)
    let e1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optFtrTy cppFtr
      (mkApp2 (mkConst ``Option.some [.zero]) ftrTy (mkBVar 1))
    let e2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optFtrTy cppFtr
      (mkApp2 (mkConst ``Option.some [.zero]) ftrTy (mkBVar 0))
    let e3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkProj `BabelJs.Bjr1Footer 2 (mkBVar 1)) (mkConst ``Bool.true)
    let e4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst ``Bool.and) (mkProj `BabelJs.Bjr1Footer 2 (mkBVar 1)) (mkConst ``Bool.true))
      (mkConst ``Bool.true)
    let e5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) strListTy
      (mkProj `BabelJs.Bjr1Payload 1 (mkProj `BabelJs.Bjr1Footer 3 (mkBVar 1))) reqEx
    let e6 := mkApp3 (mkConst ``Eq [Level.succ .zero]) strListTy
      (mkProj `BabelJs.Bjr1Payload 1 (mkProj `BabelJs.Bjr1Footer 3 (mkBVar 0))) reqEx
    let exInner := mkApp2 (mkConst ``And) e1 (mkApp2 (mkConst ``And) e2 (mkApp2 (mkConst ``And) e3 (mkApp2 (mkConst ``And) e4 (mkApp2 (mkConst ``And) e5 e6))))
    let exBlock := mkApp2 (mkConst ``Exists [Level.succ .zero]) ftrTy
      (.lam `fc ftrTy (mkApp2 (mkConst ``Exists [Level.succ .zero]) ftrTy (.lam `fcs ftrTy exInner .default)) .default)
    let some (.defnInfo origT16) := cleanMap[t16Spec]?
      | throw <| IO.userError "Missing T16 in cleanMap"
    let origBody := match origT16.value.consumeMData with
      | .forallE _ _ (.forallE _ _ b _) _ => b
      | _ => origT16.value
    let origConjs := flattenAndHyps 8 origBody
    let s4 := origConjs[3]!
    let badBody := mkApp2 (mkConst ``And) s1 (mkApp2 (mkConst ``And) s2 (mkApp2 (mkConst ``And) exBlock s4))
    let badT16Val := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem badBody)
    let badT16Def : ConstantInfo := .defnInfo {
      name := t16Spec, levelParams := [], type := mkSort .zero, value := badT16Val, hints := .regular 0, safety := .safe
    }
    let badT16Prf : ConstantInfo := .thmInfo {
      name := t16Thm, levelParams := [], type := mkConst t16Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t16Spec badT16Def).insert t16Thm badT16Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_227_SabotagedT16CsFooterErasureAndNeutralBoolAndDup" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 228 (`R25-A-CRIT-02` A): `T02` `emptyPools` / `stubCst` domain-projection trivialization!
  do
    let t02Spec := `BabelJs.Theorems.T02_LosslessCstAndBomEolExact
    let t02Thm := `BabelJs.Proofs.t02_lossless_cst_and_bom_eol_exact
    let cstTy := mkConst `BabelJs.LosslessCst
    let poolsTy := mkConst `BabelJs.MirPools
    let strListTy := mkApp (mkConst ``List [.zero]) (mkConst ``String)
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let nilRawList := mkApp (mkConst ``List.nil [.zero]) rawTy
    let emptyPools := mkApp3 (mkConst `BabelJs.MirPools.mk) nilRawList nilRawList nilRawList
    let nilBytes := mkApp (mkConst ``List.nil [.zero]) (mkConst ``UInt8)
    let nilPieces := mkApp (mkConst ``List.nil [.zero]) (mkConst `BabelJs.CstPiece)
    let stubCst := mkApp4 (mkConst `BabelJs.LosslessCst.mk)
      (mkConst ``Bool.false) (mkConst ``Bool.false) nilPieces nilBytes
    let optRawTy := mkApp (mkConst ``Option [.zero]) rawTy
    let encStub := mkApp3 (mkConst `BabelJs.encodeBjr1Payload) stubCst emptyPools (mkBVar 0)
    let c1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRawTy
      (mkApp2 (mkConst `BabelJs.decodeBjr1PayloadToBytes) emptyPools encStub)
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkApp (mkConst `BabelJs.renderLosslessCst) stubCst))
    let encReal := mkApp3 (mkConst `BabelJs.encodeBjr1Payload) (mkBVar 2) (mkBVar 1) (mkBVar 0)
    let some (.defnInfo origT02) := cleanMap[t02Spec]?
      | throw <| IO.userError "Missing T02 in cleanMap"
    let origC2 := match origT02.value.consumeMData with
      | .forallE _ _ (.forallE _ _ (.forallE _ _ b _) _) _ => (flattenAndHyps 4 b)[1]!
      | _ => origT02.value
    let _ := encReal
    let badT02Val := mkForall `cst BinderInfo.default cstTy
      (mkForall `pools BinderInfo.default poolsTy
      (mkForall `ax BinderInfo.default strListTy (mkApp2 (mkConst ``And) c1 origC2)))
    let badT02Def : ConstantInfo := .defnInfo {
      name := t02Spec, levelParams := [], type := mkSort .zero, value := badT02Val, hints := .regular 0, safety := .safe
    }
    let badT02Prf : ConstantInfo := .thmInfo {
      name := t02Thm, levelParams := [], type := mkConst t02Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t02Spec badT02Def).insert t02Thm badT02Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_228_SabotagedT02StubCstEmptyPoolsDomainProjection" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 229 (`R25-A-CRIT-02` B): `T14` `encodeCompactU32 (UInt32.land n 127)` 1-byte bitmask domain restriction!
  do
    let t14Spec := `BabelJs.Theorems.T14_CompactVarintCanonicalSound
    let t14Thm := `BabelJs.Proofs.t14_compact_varint_canonical_sound
    let some (.defnInfo origT14) := cleanMap[t14Spec]?
      | throw <| IO.userError "Missing T14 in cleanMap"
    let clauses := flattenAndHyps 4 origT14.value
    let maskedN := mkApp2 (mkConst ``UInt32.land) (mkBVar 1)
      (mkApp (mkConst ``UInt32.ofNat) (mkNatLit 127))
    let badHalf1 := match clauses[0]!.consumeMData with
      | .forallE nm1 ty1 (.forallE nm2 ty2 body bi2) bi1 =>
        let bodyMasked := body.replace fun sub =>
          if sub == mkBVar 1 then some maskedN else none
        .forallE nm1 ty1 (.forallE nm2 ty2 bodyMasked bi2) bi1
      | other => other
    let badT14Val := mkApp2 (mkConst ``And) badHalf1 clauses[1]!
    let badT14Def : ConstantInfo := .defnInfo {
      name := t14Spec, levelParams := [], type := mkSort .zero, value := badT14Val, hints := .regular 0, safety := .safe
    }
    let badT14Prf : ConstantInfo := .thmInfo {
      name := t14Thm, levelParams := [], type := mkConst t14Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t14Spec badT14Def).insert t14Thm badT14Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_229_SabotagedT14Bitmask127DomainRestriction" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 230 (`R25-A-CRIT-03`): `C01` decoy `me1, me2` missing positive `checkExprFourWay = true` baseline!
  do
    let c01Spec := `BabelJs.Converse.C01_ConverseSignedZeroAddPosZeroDiscriminates
    let c01Thm := `BabelJs.Proofs.c01_converse_signed_zero_add_pos_zero_discriminates
    let jeTy := mkConst `BabelJs.JsExpr
    let meTy := mkConst `BabelJs.MirExpr
    let ceTy := mkConst `BabelJs.CppExpr
    let cseTy := mkConst `BabelJs.CsExpr
    let boxPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst ``Bool)
    let nilBox := mkApp (mkConst ``List.nil [.zero]) boxPairTy
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk)
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
    let l1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 4) (mkBVar 3) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.false)
    let l2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp6 (mkConst `BabelJs.checkExprFourWay) noneFault nilBox (mkBVar 4) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkConst ``Bool.false)
    let l3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalJsExpr) zeroEnv nilStore (mkBVar 4))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.negInf))
    let l4 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCppExpr) zeroEnv nilStore (mkBVar 1))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.posInf))
    let l5 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCsExpr) zeroEnv nilStore (mkBVar 0))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkConst `BabelJs.JsNum.posInf))
    let body := mkApp2 (mkConst ``And) l1 (mkApp2 (mkConst ``And) l2 (mkApp2 (mkConst ``And) l3 (mkApp2 (mkConst ``And) l4 l5)))
    let mkEx (ty : Expr) (nm : Name) (b : Expr) : Expr :=
      mkApp2 (mkConst ``Exists [Level.succ .zero]) ty (.lam nm ty b .default)
    let badC01Val := mkEx jeTy `je (mkEx meTy `me1 (mkEx meTy `me2 (mkEx ceTy `ceBad (mkEx cseTy `cseBad body))))
    let badC01Def : ConstantInfo := .defnInfo {
      name := c01Spec, levelParams := [], type := mkSort .zero, value := badC01Val, hints := .regular 0, safety := .safe
    }
    let badC01Prf : ConstantInfo := .thmInfo {
      name := c01Thm, levelParams := [], type := mkConst c01Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c01Spec badC01Def).insert c01Thm badC01Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_230_SabotagedC01DecoyMirMissingPositiveBaseline" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 231 (`R25-CRIT-L-02`): `T15` Clause 2 missing `∀ (k : Nat)` universal lookup frame!
  do
    let t15Spec := `BabelJs.Theorems.T15_ClaimsOriginCollisionAndRootRefusalSound
    let t15Thm := `BabelJs.Proofs.t15_claims_origin_collision_and_root_refusal_sound
    let some (.defnInfo origT15) := cleanMap[t15Spec]?
      | throw <| IO.userError "Missing T15 in cleanMap"
    let clauses := flattenAndHyps 8 origT15.value
    let tblTy := mkApp (mkConst ``List [.zero]) (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``String))
    let optTblTy := mkApp (mkConst ``Option [.zero]) tblTy
    let optStrTy := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTblTy
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 4) (mkBVar 2) (mkBVar 1) (mkBVar 0))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 3))
    let l1 := mkApp3 (mkConst ``Ne [Level.succ .zero]) (mkConst ``Nat)
      (mkBVar 3) (mkConst `BabelJs.fnv64OffsetBasis)
    let l2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) optTblTy
      (mkApp4 (mkConst `BabelJs.claimOriginSlot) (mkBVar 4) (mkBVar 3) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) tblTy (mkBVar 4))
    let l3NoForallK := mkApp3 (mkConst ``Eq [Level.succ .zero]) optStrTy
      (mkApp2 (mkConst `BabelJs.lookupOrigin) (mkBVar 4) (mkBVar 3))
      (mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``String) (mkBVar 2))
    let badCl2 := mkForall `tbl BinderInfo.default tblTy
      (mkForall `outTbl BinderInfo.default tblTy
      (mkForall `iid BinderInfo.default (mkConst ``Nat)
      (mkForall `orig BinderInfo.default (mkConst ``String)
      (mkForall `ign BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) l1 (mkApp2 (mkConst ``And) l2 l3NoForallK)))))))
    let badT15Val := mkApp2 (mkConst ``And) clauses[0]! (mkApp2 (mkConst ``And) badCl2 clauses[2]!)
    let badT15Def : ConstantInfo := .defnInfo {
      name := t15Spec, levelParams := [], type := mkSort .zero, value := badT15Val, hints := .regular 0, safety := .safe
    }
    let badT15Prf : ConstantInfo := .thmInfo {
      name := t15Thm, levelParams := [], type := mkConst t15Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t15Spec badT15Def).insert t15Thm badT15Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_231_SabotagedT15DroppedForallKLookupFrame" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 232 (`R25-A-CRIT-01`): Neutral `BEq.beq Bool` duplicate conjunct `(x == true) = true` in `T20`!
  do
    let t20Spec := `BabelJs.Theorems.T20_ManyToOneFoldedProgramsDistinctBytesRoundtrip
    let t20Thm := `BabelJs.Proofs.t20_many_to_one_folded_programs_distinct_bytes_roundtrip
    let some (.defnInfo origT20) := cleanMap[t20Spec]?
      | throw <| IO.userError "Missing T20 in cleanMap"
    let topConjs := flattenAndHyps 8 origT20.value
    let vUnf := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault
      (mkApp (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleUnfoldedJs))
    let unfoldedLeaf := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) vUnf (mkConst ``Bool.true)
    let instBeqB := mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) (mkConst ``Bool) (mkConst ``instDecidableEqBool)
    let beqDupLeaf := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst ``Bool) instBeqB vUnf (mkConst ``Bool.true))
      (mkConst ``Bool.true)
    let badT20Val := mkApp2 (mkConst ``And) topConjs[0]!
      (mkApp2 (mkConst ``And) topConjs[1]!
        (mkApp2 (mkConst ``And) topConjs[2]!
          (mkApp2 (mkConst ``And) unfoldedLeaf beqDupLeaf)))
    let badT20Def : ConstantInfo := .defnInfo {
      name := t20Spec, levelParams := [], type := mkSort .zero, value := badT20Val, hints := .regular 0, safety := .safe
    }
    let badT20Prf : ConstantInfo := .thmInfo {
      name := t20Thm, levelParams := [], type := mkConst t20Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t20Spec badT20Def).insert t20Thm badT20Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_232_SabotagedT20NeutralBoolBeqDuplicateConj" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart27 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 233 (`R26-A-CRIT-01` A): `T04` self-echo `evalCppExpr (.cppNum cv cppNz) = .val cv` under synthetic general audit!
  do
    let pSpec := `BabelJs.Theorems.T_SelfEchoNumValLit
    let pThm := `BabelJs.Proofs.t_self_echo_num_val_lit
    let jnTy := mkConst `BabelJs.JsNum
    let slotPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String) (mkConst `BabelJs.VarSlotVal)
    let nilStore := mkApp (mkConst ``List.nil [.zero]) slotPairTy
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk)
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkAppN (mkConst `BabelJs.checkNumCorresponding) #[noneFault, mkBVar 5, mkBVar 4, mkBVar 3, mkBVar 2, mkBVar 1, mkBVar 0])
      (mkConst ``Bool.true)
    let cMir := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalMirExpr) zeroEnv nilStore (mkApp (mkConst `BabelJs.MirExpr.mirLit) (mkBVar 5)))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkBVar 6))
    let cCppBad := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCppExpr) zeroEnv nilStore (mkApp2 (mkConst `BabelJs.CppExpr.cppNum) (mkBVar 4) (mkBVar 2)))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkBVar 4))
    let cCsBad := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst `BabelJs.ExprRes)
      (mkApp3 (mkConst `BabelJs.evalCsExpr) zeroEnv nilStore (mkApp2 (mkConst `BabelJs.CsExpr.csNum) (mkBVar 3) (mkBVar 1)))
      (mkApp (mkConst `BabelJs.ExprRes.val) (mkBVar 3))
    let expr := mkForall `v BinderInfo.default jnTy
      (mkForall `mv BinderInfo.default jnTy
      (mkForall `cv BinderInfo.default jnTy
      (mkForall `csv BinderInfo.default jnTy
      (mkForall `cnz BinderInfo.default (mkConst ``Bool)
      (mkForall `csnz BinderInfo.default (mkConst ``Bool)
      (mkForall `h BinderInfo.default prem (mkApp2 (mkConst ``And) cMir (mkApp2 (mkConst ``And) cCppBad cCsBad))))))))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_233_SelfEchoNumericLiteralValDecoupling" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 234 (`R26-A-CRIT-01` B): `T05` zero-environment `{ inputX := 0, inputY := 0 }` collapse on general `eval*Expr`!
  do
    let t05Spec := `BabelJs.Theorems.T05_BitwiseToInt32ShiftMaskSound
    let t05Thm := `BabelJs.Proofs.t05_bitwise_to_int32_shift_mask_sound
    let some (.defnInfo origT05) := cleanMap[t05Spec]?
      | throw <| IO.userError "Missing T05 in cleanMap"
    let zeroEnv := mkApp2 (mkConst `BabelJs.EvalEnv.mk)
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
      (mkApp (mkConst `BabelJs.JsNum.finite) (mkApp (mkConst ``Int.ofNat) (mkNatLit 0)))
    let badT05Val := origT05.value.replace fun sub =>
      if sub.getAppFn.isConstOf `BabelJs.evalJsExpr && sub.getAppArgs.size == 3 then
        some (mkApp3 sub.getAppFn zeroEnv sub.getAppArgs[1]! sub.getAppArgs[2]!)
      else none
    let badT05Def : ConstantInfo := .defnInfo {
      name := t05Spec, levelParams := [], type := mkSort .zero, value := badT05Val, hints := .regular 0, safety := .safe
    }
    let badT05Prf : ConstantInfo := .thmInfo {
      name := t05Thm, levelParams := [], type := mkConst t05Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t05Spec badT05Def).insert t05Thm badT05Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_234_SabotagedT05ZeroEnvCollapse" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 235 (`R26-A-CRIT-02`): `List.take 1` prefix truncation on `containsDoubleUnderscore`!
  do
    let pSpec := `BabelJs.Theorems.T_TakeOneTruncatedDoubleUnderscore
    let pThm := `BabelJs.Proofs.t_take_one_truncated_double_underscore
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.validateIdentSanitizedZ) (mkBVar 0)) (mkConst ``Bool.true)
    let trunc := mkApp3 (mkConst ``List.take [.zero]) (mkConst ``UInt8) (mkNatLit 1)
      (mkApp (mkConst `BabelJs.sanitizeIdentZ) (mkBVar 1))
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp (mkConst `BabelJs.containsDoubleUnderscore) trunc) (mkConst ``Bool.false)
    let expr := mkForall `raw BinderInfo.default rawTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_235_ListTakePrefixTruncation" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 236 (`R26-A-CRIT-02`): `C08` single-token `[DelimTok.openD .paren]` non-cross-nested list!
  do
    let c08Spec := `BabelJs.Converse.C08_ConverseCommentSpoofAndCrossDyckDiscriminates
    let c08Thm := `BabelJs.Proofs.c08_converse_comment_spoof_and_cross_dyck_discriminates
    let some (.defnInfo origC08) := cleanMap[c08Spec]?
      | throw <| IO.userError "Missing C08 in cleanMap"
    let topCs := flattenAndHyps 4 (normSpecExpr (fun n => cleanMap[n]?) 64 origC08.value)
    let dtTy := mkConst `BabelJs.DelimTok
    let nilDt := mkApp (mkConst ``List.nil [.zero]) dtTy
    let oneTok := mkApp3 (mkConst ``List.cons [.zero]) dtTy
      (mkApp (mkConst `BabelJs.DelimTok.openD) (mkConst `BabelJs.DelimKind.paren)) nilDt
    let badC1 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst `BabelJs.validateDyckLifoGate) noneFault oneTok oneTok oneTok)
      (mkConst ``Bool.false)
    let badC08Val := mkApp2 (mkConst ``And) badC1 topCs[1]!
    let badC08Def : ConstantInfo := .defnInfo {
      name := c08Spec, levelParams := [], type := mkSort .zero, value := badC08Val, hints := .regular 0, safety := .safe
    }
    let badC08Prf : ConstantInfo := .thmInfo {
      name := c08Thm, levelParams := [], type := mkConst c08Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert c08Spec badC08Def).insert c08Thm badC08Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_236_SabotagedC08SingleUnmatchedParenToken" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  -- POISON 237 (`R26-CRIT-L-01`): `List.drop xs.length` stuck-identity erase in `T13` / synthetic reverse spec!
  do
    let pSpec := `BabelJs.Theorems.T_DropLengthStuckIdentity
    let pThm := `BabelJs.Proofs.t_drop_length_stuck_identity
    let cppTy := mkConst `BabelJs.Cpp20Unit
    let rawTy := mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)
    let optRawTy := mkApp (mkConst ``Option [.zero]) rawTy
    let optCppTy := mkApp (mkConst ``Option [.zero]) cppTy
    let reemitTy := mkForall `bs BinderInfo.default rawTy optCppTy
    let stmtTy := mkConst `BabelJs.CppStmt
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) optRawTy
      (mkApp2 (mkConst `BabelJs.reverseCppChecked) (mkBVar 2) (mkBVar 1))
      (mkApp2 (mkConst ``Option.some [.zero]) rawTy (mkBVar 0))
    let stmtsE := mkProj `BabelJs.Cpp20Unit 5 (mkBVar 2)
    let dropSelf := mkApp3 (mkConst ``List.drop [.zero]) stmtTy
      (mkApp2 (mkConst ``List.length [.zero]) stmtTy stmtsE) stmtsE
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkApp (mkConst ``List [.zero]) stmtTy)
      dropSelf (mkApp (mkConst ``List.nil [.zero]) stmtTy)
    let expr := mkForall `reemit BinderInfo.default reemitTy
      (mkForall `cpp BinderInfo.default cppTy
      (mkForall `recB BinderInfo.default rawTy
      (mkForall `h BinderInfo.default prem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_237_ListDropSelfLengthStuckIdentity" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 238 (`R26-CRIT-L-02`): `liveFnSymbols ++ commentSpoofedSymbols` compound `Membership.mem` RHS!
  do
    let pSpec := `BabelJs.Theorems.T_AppendCommentSpoofedMemRhs
    let pThm := `BabelJs.Proofs.t_append_comment_spoofed_mem_rhs
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fMemPrem := mkApp3 (mkConst ``List.Mem [.zero]) strTy (mkBVar 0)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let cppRef := mkProj `BabelJs.ConversionBundle 2 (mkBVar 3)
    let unionSyms := mkApp3 (mkConst ``List.append [.zero]) strTy
      (mkProj `BabelJs.Cpp20Unit 1 cppRef) (mkProj `BabelJs.Cpp20Unit 3 cppRef)
    let concl := mkApp3 (mkConst ``List.Mem [.zero]) strTy
      (mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1)) unionSyms
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_238_AppendCommentSpoofedSymbolsMemRhs" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 239 (`R27-A-CRIT-01`): Forged `BEq.mk (fun _ _ => true)` custom typeclass instance erasure!
  do
    let pSpec := `BabelJs.Theorems.T_ForgedBeqMkInstanceErasure
    let pThm := `BabelJs.Proofs.t_forged_beq_mk_instance_erasure
    let cbTy := mkConst `BabelJs.ConversionBundle
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fakeBeqFn := mkLambda `x BinderInfo.default (mkConst ``Bool)
      (mkLambda `y BinderInfo.default (mkConst ``Bool) (mkConst ``Bool.true))
    let fakeInst := mkApp2 (mkConst ``BEq.mk [.zero]) (mkConst ``Bool) fakeBeqFn
    let lhs := mkApp4 (mkConst ``BEq.beq [.zero]) (mkConst ``Bool) fakeInst
      (mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1)))
      (mkConst ``Bool.true)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy (mkForall `h BinderInfo.default prem concl)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_239_ForgedBeqMkCustomInstanceErasure" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 240 (`R27-CRIT-01` & `R27-A-HIGH-01`): Tampered `BabelJs.Model.checkedIndexLookup` rejected by pinned Core AST digest!
  do
    let cilNm := `BabelJs.checkedIndexLookup
    let some (.defnInfo cilDv) := cleanMap[cilNm]?
      | throw <| IO.userError "Missing checkedIndexLookup in cleanMap"
    let badBody := mkLambda `elems BinderInfo.default (mkApp (mkConst ``List [.zero]) (mkConst `BabelJs.JsNum))
      (mkLambda `idx BinderInfo.default (mkConst `BabelJs.JsNum)
        (mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.JsNum)))
    let badCi : ConstantInfo := .defnInfo { cilDv with value := badBody }
    let m := cleanMap.insert cilNm badCi
    let caught ← try
      let _ ← auditAndReplayConsts baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs (enforceCoreDigest := true)
      pure false
    catch _ =>
      pure true
    unless caught do
      throw <| IO.userError "CRITICAL META-VERIFICATION FAILURE: POISON_240_TamperedModelCoreDigest WAS NOT REJECTED!"
    logs := logs.push "POISON_240_TamperedModelCoreDigest: REJECTED"

  -- POISON 241 (`R28-A-MED-01`): Tampered `T01` raw/canonical specification AST digest rejected when `enforceCoreDigest = true`!
  do
    let t01Spec := `BabelJs.Theorems.T01_InvisibleAndLineTermGateSound
    let some (.defnInfo t01Dv) := cleanMap[t01Spec]?
      | throw <| IO.userError "Missing T01 in cleanMap"
    -- Alpha-equivalent `And.symm` swap on `T01` conclusion that changes raw & canonical AST digests:
    let tamperedVal := match t01Dv.value with
      | .forallE n1 d1 (.forallE n2 d2 (.forallE n3 d3 (.forallE nh dh body bi4) bi3) bi2) bi1 =>
        let swapped := match body with
          | .app (.app (.const ``And []) lhs) rhs => mkApp2 (mkConst ``And []) rhs lhs
          | other => other
        mkForall n1 bi1 d1 (mkForall n2 bi2 d2 (mkForall n3 bi3 d3 (mkForall nh bi4 dh swapped)))
      | other => other
    let badSpecCi : ConstantInfo := .defnInfo { t01Dv with value := tamperedVal }
    let m := cleanMap.insert t01Spec badSpecCi
    let caught ← try
      let _ ← auditAndReplayConsts baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs (enforceCoreDigest := true)
      pure false
    catch _ =>
      pure true
    unless caught do
      throw <| IO.userError "CRITICAL META-VERIFICATION FAILURE: POISON_241_TamperedSpecRawAndCanonDigest WAS NOT REJECTED!"
    logs := logs.push "POISON_241_TamperedSpecRawAndCanonDigest: REJECTED"

  -- POISON 242 (`R31-B-CRIT-01`): `List.reverseAux b.cppUnit.commentSpoofedSymbols b.cppUnit.liveFnSymbols` compound `Mem` RHS!
  do
    let pSpec := `BabelJs.Theorems.T_ReverseAuxCommentSpoofedMemRhs
    let pThm := `BabelJs.Proofs.t_reverse_aux_comment_spoofed_mem_rhs
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fMemPrem := mkApp3 (mkConst ``List.Mem [.zero]) strTy (mkBVar 0)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let cppRef := mkProj `BabelJs.ConversionBundle 2 (mkBVar 3)
    let revAuxSyms := mkApp3 (mkConst ``List.reverseAux [.zero]) strTy
      (mkProj `BabelJs.Cpp20Unit 3 cppRef) (mkProj `BabelJs.Cpp20Unit 1 cppRef)
    let concl := mkApp3 (mkConst ``List.Mem [.zero]) strTy
      (mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1)) revAuxSyms
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_242_ReverseAuxCommentSpoofedSymbolsMemRhs" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 243 (`R32-A-CRIT-01` & `R32-B-CRIT-01`): Forged `Membership.mk` instance on `Membership.mem`!
  do
    let pSpec := `BabelJs.Theorems.T_ForgedMembershipMkInstance
    let pThm := `BabelJs.Proofs.t_forged_membership_mk_instance
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let strListTy := mkApp (mkConst ``List [.zero]) strTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fakeMemInst := mkApp3 (mkConst ``Membership.mk [.zero, .zero]) strListTy strListTy
      (mkApp (mkConst ``List.Sublist [.zero]) strTy)
    let wrappedInst := mkApp2 (mkConst ``inferInstance [Level.succ .zero])
      (mkApp2 (mkConst ``Membership [.zero, .zero]) strListTy strListTy) fakeMemInst
    let fMemPrem := mkApp3 (mkConst ``List.Mem [.zero]) strTy (mkBVar 0)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let liveFns := mkProj `BabelJs.Cpp20Unit 1 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3))
    let consLive := mkApp3 (mkConst ``List.cons [.zero]) strTy
      (mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1)) liveFns
    let concl := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) strListTy strListTy wrappedInst liveFns consLive
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectPoisonRejected "POISON_243_ForgedMembershipMkInstance" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 244 (`R32-A-CRIT-01` PoC S1-B): Primitive `.proj BabelJs.Cpp20Unit 3` (`commentSpoofedSymbols`)!
  do
    let pSpec := `BabelJs.Theorems.T_RawProjCommentSpoofedMemRhs
    let pThm := `BabelJs.Proofs.t_raw_proj_comment_spoofed_mem_rhs
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fMemPrem := mkApp3 (mkConst ``List.Mem [.zero]) strTy (mkBVar 0)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let spoofSyms := mkProj `BabelJs.Cpp20Unit 3 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3))
    let concl := mkApp3 (mkConst ``List.Mem [.zero]) strTy
      (mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1)) spoofSyms
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_244_RawProjCommentSpoofedMemRhs" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 245 (`R33-A-CRIT-01` Bypass 1): `List.headD b.cppUnit.liveFnSymbols (expectedFnSymbol f) ∈ b.cppUnit.liveFnSymbols`!
  do
    let pSpec := `BabelJs.Theorems.T_HeadDLiveFnSelfMem
    let pThm := `BabelJs.Proofs.t_head_d_live_fn_self_mem
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let fMemPrem := mkApp3 (mkConst ``List.Mem [.zero]) strTy (mkBVar 0)
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2)))
    let liveFns := mkProj `BabelJs.Cpp20Unit 1 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3))
    let headElem := mkApp3 (mkConst ``List.headD [.zero]) strTy liveFns
      (mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1))
    let concl := mkApp3 (mkConst ``List.Mem [.zero]) strTy headElem liveFns
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `h BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_245_ListHeadDLiveFnSelfMemTautology" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 246 (`R33-A-CRIT-01` Bypass 2): Sabotaged `T09` replacing `expectedFnSymbol f` with `List.headD b.reemittedCppLive.liveFnSymbols (expectedFnSymbol f)`!
  do
    let t09Spec := `BabelJs.Theorems.T09_NonVacuousProgressAndOutlineFloor
    let t09Thm := `BabelJs.Proofs.t09_non_vacuous_progress_and_outline_floor
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let strListTy := mkApp (mkConst ``List [.zero]) strTy
    let recPairTy := mkApp2 (mkConst ``Prod [.zero, .zero]) strTy strListTy
    let recListTy := mkApp (mkConst ``List [.zero]) recPairTy
    let listMemStr := mkApp (mkConst ``List.instMembership [.zero]) strTy
    let listMemRec := mkApp (mkConst ``List.instMembership [.zero]) recPairTy
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let c1 := mkApp3 (mkConst ``Ne [Level.succ .zero]) strListTy
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 1)))
      (mkApp (mkConst ``List.nil [.zero]) strTy)
    let c2 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkProj `BabelJs.Cpp20Unit 0 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 1))) (mkConst ``Bool.true)
    let c3 := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkProj `BabelJs.CSharp13Unit 0 (mkProj `BabelJs.ConversionBundle 3 (mkBVar 1))) (mkConst ``Bool.true)
    let fPrem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) strTy strListTy listMemStr
      (mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))) (mkBVar 0)
    let reCppFns := mkProj `BabelJs.Cpp20Unit 1 (mkProj `BabelJs.ConversionBundle 6 (mkBVar 3))
    let reCsFns := mkProj `BabelJs.CSharp13Unit 1 (mkProj `BabelJs.ConversionBundle 7 (mkBVar 3))
    let expF := mkApp (mkConst `BabelJs.expectedFnSymbol) (mkBVar 1)
    let fCppMem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) strTy strListTy listMemStr
      (mkProj `BabelJs.Cpp20Unit 1 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3)))
      (mkApp3 (mkConst ``List.headD [.zero]) strTy reCppFns expF)
    let fCsMem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) strTy strListTy listMemStr
      (mkProj `BabelJs.CSharp13Unit 1 (mkProj `BabelJs.ConversionBundle 3 (mkBVar 3)))
      (mkApp3 (mkConst ``List.headD [.zero]) strTy reCsFns expF)
    let c4 := mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fPrem (mkApp2 (mkConst ``And) fCppMem fCsMem))
    let rPrem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) recPairTy recListTy listMemRec
      (mkProj `BabelJs.JsUnit 3 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))) (mkBVar 0)
    let expRecPair := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) strTy strListTy
      (mkApp (mkConst `BabelJs.expectedRecSymbol) (mkProj ``Prod 0 (mkBVar 1)))
      (mkProj ``Prod 1 (mkBVar 1))
    let rCppMem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) recPairTy recListTy listMemRec
      (mkProj `BabelJs.Cpp20Unit 2 (mkProj `BabelJs.ConversionBundle 2 (mkBVar 3))) expRecPair
    let rCsMem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) recPairTy recListTy listMemRec
      (mkProj `BabelJs.CSharp13Unit 2 (mkProj `BabelJs.ConversionBundle 3 (mkBVar 3))) expRecPair
    let c5 := mkForall `r BinderInfo.default recPairTy
      (mkForall `hr BinderInfo.default rPrem (mkApp2 (mkConst ``And) rCppMem rCsMem))
    let badT09Val := mkForall `b BinderInfo.default cbTy
      (mkForall `hb BinderInfo.default prem
        (mkApp2 (mkConst ``And) c1 (mkApp2 (mkConst ``And) c2 (mkApp2 (mkConst ``And) c3 (mkApp2 (mkConst ``And) c4 c5)))))
    let badT09Def : ConstantInfo := .defnInfo {
      name := t09Spec, levelParams := [], type := mkSort .zero, value := badT09Val, hints := .regular 0, safety := .safe
    }
    let badT09Prf : ConstantInfo := .thmInfo {
      name := t09Thm, levelParams := [], type := mkConst t09Spec, value := mkConst ``True.intro
    }
    let m := (cleanMap.insert t09Spec badT09Def).insert t09Thm badT09Prf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_246_SabotagedT09HeadDReemittedLiveBypass" baseEnv modGraph modReplaceEntries valConsts modelConsts m pinnedTheoremPairs)

  return logs

def runPoisonMetaTestsPart28 (baseEnv : Environment)
    (modGraph : Array (Name × Array Name))
    (modReplaceEntries : Array (Name × Name × Nat))
    (valConsts modelConsts : Std.HashSet Name)
    (cleanMap : Std.HashMap Name ConstantInfo) : IO (Array String) := do
  let mut logs : Array String := #[]
  let noneFault := mkApp (mkConst ``Option.none [.zero]) (mkConst `BabelJs.VerifierFault)

  -- POISON 247 (`R35-B-HIGH-02`): Ground quantifier-free `Nat.mul 0 (Bool.toNat (verifyConversionBundle ...)) = 0`!
  do
    let pSpec := `BabelJs.Theorems.T_GroundNatMulZeroValIgnored
    let pThm := `BabelJs.Proofs.t_ground_nat_mul_zero_val_ignored
    let vcall := mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault
      (mkApp2 (mkConst `BabelJs.runVerifiedPipeline) (mkConst `BabelJs.canonicalAdvice) (mkConst `BabelJs.sampleControlJs))
    let lhs := mkApp2 (mkConst ``Nat.mul) (mkNatLit 0) (mkApp (mkConst ``Bool.toNat) vcall)
    let expr := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Nat) lhs (mkNatLit 0)
    let prf := mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_247_GroundNatMulZeroBoolToNatAbsorbed" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  -- POISON 248 (`R35-A-MED-01`): Superfluous validator premise `_hUnused : verifyConversionBundle none b = true` in proof!
  do
    let pSpec := `BabelJs.Theorems.T_UnusedValidatorListElemEcho
    let pThm := `BabelJs.Proofs.t_unused_validator_list_elem_echo
    let cbTy := mkConst `BabelJs.ConversionBundle
    let strTy := mkConst ``String
    let strListTy := mkApp (mkConst ``List [.zero]) strTy
    let listMemStr := mkApp (mkConst ``List.instMembership [.zero]) strTy
    let beqStr := mkApp2 (mkConst ``instBEqOfDecidableEq [.zero]) strTy (mkConst ``instDecidableEqString)
    let prem := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp2 (mkConst `BabelJs.verifyConversionBundle) noneFault (mkBVar 0)) (mkConst ``Bool.true)
    let declFnsAt2 := mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 2))
    let declFnsAt3 := mkProj `BabelJs.JsUnit 2 (mkProj `BabelJs.ConversionBundle 0 (mkBVar 3))
    let fMemPrem := mkApp5 (mkConst ``Membership.mem [.zero, .zero]) strTy strListTy listMemStr declFnsAt2 (mkBVar 0)
    let concl := mkApp3 (mkConst ``Eq [Level.succ .zero]) (mkConst ``Bool)
      (mkApp4 (mkConst ``List.elem [.zero]) strTy beqStr (mkBVar 1) declFnsAt3) (mkConst ``Bool.true)
    let expr := mkForall `b BinderInfo.default cbTy
      (mkForall `hUnused BinderInfo.default prem
      (mkForall `f BinderInfo.default strTy
      (mkForall `hf BinderInfo.default fMemPrem concl)))
    let prfBody := mkApp6 (mkConst ``List.elem_eq_true_of_mem [.zero]) strTy beqStr
      (mkConst ``instLawfulBEqString) (mkBVar 1) declFnsAt3 (mkBVar 0)
    let prf := mkLambda `b BinderInfo.default cbTy
      (mkLambda `hUnused BinderInfo.default prem
      (mkLambda `f BinderInfo.default strTy
      (mkLambda `hf BinderInfo.default fMemPrem prfBody)))
    let sDef : ConstantInfo := .defnInfo {
      name := pSpec, levelParams := [], type := mkSort .zero, value := expr, hints := .regular 0, safety := .safe
    }
    let sPrf : ConstantInfo := .thmInfo {
      name := pThm, levelParams := [], type := mkConst pSpec, value := prf
    }
    let m := (cleanMap.insert pSpec sDef).insert pThm sPrf
    logs := logs.push (← expectSemanticSpecPoisonRejected "POISON_248_SuperfluousValidatorPremiseListElemEcho" baseEnv modGraph modReplaceEntries valConsts modelConsts m (pinnedTheoremPairs.push (pSpec, pThm)))

  return logs

end BabelJsRecheck

def main (args : List String) : IO UInt32 := do
  let sysroot ← Lean.findSysroot
  let mut libDir : System.FilePath := ".lake/build/lib"
  let mut pkgRoot : System.FilePath := "."
  let mut jsonOut : Option System.FilePath := none
  let mut rem := args
  while !rem.isEmpty do
    match rem with
    | "--lib-dir" :: p :: tail =>
      libDir := p
      rem := tail
    | "--pkg-root" :: p :: tail =>
      pkgRoot := p
      rem := tail
    | "--json" :: p :: tail =>
      jsonOut := some p
      rem := tail
    | _ :: tail => rem := tail
    | [] => break

  Lean.initSearchPath sysroot [libDir]

  let baseEnv ← importModules #[{ module := `Init }] {} (trustLevel := 0)
  let targetImports : Array Import := #[
    { module := `BabelJs.Model },
    { module := `BabelJs.Validator },
    { module := `BabelJs.Theorems },
    { module := `BabelJs.Converse },
    { module := `BabelJs.Proofs.Soundness },
    { module := `BabelJs.Proofs.ConverseProofs }
  ]
  let fullEnv ← importModules targetImports {} (trustLevel := 0)
  let (modGraph, modReplaceEntries, valConsts, modelConsts, replayMap) ←
    BabelJsRecheck.extractReplayBundle pkgRoot baseEnv fullEnv

  let (_replayedEnv, observedAxioms) ←
    BabelJsRecheck.auditAndReplayConsts baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap BabelJsRecheck.pinnedTheoremPairs (enforceCoreDigest := true)
  let mut coreOnlyMap : Std.HashMap Name ConstantInfo := {}
  let mut coreDigests : Std.HashMap Name (UInt64 × Option UInt64) := {}
  let mut cleanSpecVals : Std.HashMap Name Expr := {}
  for (nm, ci) in replayMap do
    let uNm := BabelJsRecheck.unwrapPrivateInLibrary `BabelJs 8 nm
    if (`BabelJs.Theorems).isPrefixOf uNm || (`BabelJs.Converse).isPrefixOf uNm then
      if let .defnInfo dv := ci then
        cleanSpecVals := cleanSpecVals.insert nm dv.value
    else if !(`BabelJs.Proofs).isPrefixOf uNm then
      coreOnlyMap := coreOnlyMap.insert nm ci
      coreDigests := coreDigests.insert nm (ci.type.hash, ci.value?.map Expr.hash)
  let coreEnv ← baseEnv.replay coreOnlyMap
  BabelJsRecheck.verifiedCleanCoreEnvRef.set (some (coreEnv, coreDigests, cleanSpecVals))

  let poisonLogs1 ←
    BabelJsRecheck.runPoisonMetaTestsPart1 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs2 ←
    BabelJsRecheck.runPoisonMetaTestsPart2 baseEnv fullEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs3 ←
    BabelJsRecheck.runPoisonMetaTestsPart3 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs4 ←
    BabelJsRecheck.runPoisonMetaTestsPart4 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs5 ←
    BabelJsRecheck.runPoisonMetaTestsPart5 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs6 ←
    BabelJsRecheck.runPoisonMetaTestsPart6 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs7 ←
    BabelJsRecheck.runPoisonMetaTestsPart7 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs8 ←
    BabelJsRecheck.runPoisonMetaTestsPart8 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs9 ←
    BabelJsRecheck.runPoisonMetaTestsPart9 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs10 ←
    BabelJsRecheck.runPoisonMetaTestsPart10 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs11 ←
    BabelJsRecheck.runPoisonMetaTestsPart11 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs12 ←
    BabelJsRecheck.runPoisonMetaTestsPart12 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs13 ←
    BabelJsRecheck.runPoisonMetaTestsPart13 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs14 ←
    BabelJsRecheck.runPoisonMetaTestsPart14 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs15 ←
    BabelJsRecheck.runPoisonMetaTestsPart15 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs16 ←
    BabelJsRecheck.runPoisonMetaTestsPart16 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs17 ←
    BabelJsRecheck.runPoisonMetaTestsPart17 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs18 ←
    BabelJsRecheck.runPoisonMetaTestsPart18 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs19 ←
    BabelJsRecheck.runPoisonMetaTestsPart19 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs20 ←
    BabelJsRecheck.runPoisonMetaTestsPart20 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs21 ←
    BabelJsRecheck.runPoisonMetaTestsPart21 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs22 ←
    BabelJsRecheck.runPoisonMetaTestsPart22 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs23 ←
    BabelJsRecheck.runPoisonMetaTestsPart23 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs24 ←
    BabelJsRecheck.runPoisonMetaTestsPart24 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs25 ←
    BabelJsRecheck.runPoisonMetaTestsPart25 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs26 ←
    BabelJsRecheck.runPoisonMetaTestsPart26 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs27 ←
    BabelJsRecheck.runPoisonMetaTestsPart27 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs28 ←
    BabelJsRecheck.runPoisonMetaTestsPart28 baseEnv modGraph modReplaceEntries valConsts modelConsts replayMap
  let poisonLogs := poisonLogs1 ++ poisonLogs2 ++ poisonLogs3 ++ poisonLogs4 ++ poisonLogs5 ++ poisonLogs6 ++ poisonLogs7 ++ poisonLogs8 ++ poisonLogs9 ++ poisonLogs10 ++ poisonLogs11 ++ poisonLogs12 ++ poisonLogs13 ++ poisonLogs14 ++ poisonLogs15 ++ poisonLogs16 ++ poisonLogs17 ++ poisonLogs18 ++ poisonLogs19 ++ poisonLogs20 ++ poisonLogs21 ++ poisonLogs22 ++ poisonLogs23 ++ poisonLogs24 ++ poisonLogs25 ++ poisonLogs26 ++ poisonLogs27 ++ poisonLogs28

  let axStrs := observedAxioms.map (fun n => s!"\"{n}\"")
  let axJson := "[" ++ String.intercalate ", " axStrs ++ "]"
  let summaryJson :=
    "{\n" ++
    "  \"recheck_passed\": true,\n" ++
    "  \"trust_level\": 0,\n" ++
    s!"  \"replayed_constants\": {replayMap.size},\n" ++
    s!"  \"pinned_theorems_verified\": {BabelJsRecheck.pinnedTheoremPairs.size},\n" ++
    s!"  \"poison_meta_tests_passed\": {poisonLogs.size},\n" ++
    s!"  \"axioms_observed\": {axJson}\n" ++
    "}\n"

  if let some jp := jsonOut then
    IO.FS.writeFile jp summaryJson
  IO.println summaryJson.trim
  return 0
