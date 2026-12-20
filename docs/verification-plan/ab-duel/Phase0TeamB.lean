/-
  Phase 0 Red-Team Adversarial Refutation Suite (`fable` Team B)
  ==============================================================
  Self-contained Core Lean 4 (`Init` + `Std.Tactic.BVDecide`) formalization with
  zero proof holes proving existential refutation theorems (`∃ ..., ... ≠ ...`) for:

    1. Unsound IEEE-754 `x + (+0.0) -> x` algebraic rewrite erasing `-0.0` sign bit.
    2. Unsound `e * 0.0 -> +0.0` strength reduction erasing both `DivChecked` traps
       and IEEE-754 `NaN` / `-0.0` sign semantics (`(-1.0) * (+0.0) = -0.0`, `NaN * 0 = NaN`).
    3. Unsound DCE without `assigned_after` tracking creating orphan `Assign` faults,
       PLUS the newly discovered `opt/mod.rs:1315` bug where `dce_stmt` resets
       `assigned_after := ∅` at `MirStmt::Return` without pruning trailing statements.
    4. Naive forward / local-`Seq` DCE breaking left-nested `(x := 42; y := 7); return x`.
    5. Raw IEEE-754 round-ties-to-even `fp.rem` vs ECMAScript truncated `%` (`fmod`).
    6. NEW Verifier False Negative 1 (`z3_smt.rs:855,1069,1112`): flat-map `Let` modeling
       without alpha-uniqueness / lexical block boundaries accepts `Assign -> Let` inner
       `If`-shadowing (`UNSAT`), whereas emitted C++20 silently returns `1` instead of `2`.
    7. NEW Verifier False Negative 2 (`z3_smt.rs:722,773`): `SymEncoder` drops field names
       in `AllocRecord` (`for (_, fe) in fields`), accepting swapped-field records (`UNSAT`)
       that evaluate to `20` instead of `10` in `interpret_mir`.
    8. NEW Verifier False Negative 3 (`z3_smt.rs:851,1067`): `SymEncoder` & `verify_mir_local_decls`
       ignore `MirStmt::Let.ty`, accepting `MirType::Bool` narrowing on `double` (`UNSAT`)
       that compiles cleanly in C++20 and returns `1` instead of `42`.
-/

import Std.Tactic.BVDecide

namespace FableP0TeamB

/-! ## 1. IEEE-754 Signed-Zero & NaN Model + `x + (+0.0) -> x` Refutation -/

/-- Exact discrete IEEE-754 edge-case domain distinguishing `-0.0`, `+0.0`, `±Inf`, `NaN`, and finite ints. -/
inductive F64Val where
  | posZero
  | negZero
  | finiteNonZero (n : Int)
  | posInf
  | negInf
  | nan
  deriving DecidableEq, Repr

/-- IEEE-754 `fp.add RNE` on signed zeros, infinities, `NaN`, and finite values. -/
def ieeeAdd : F64Val → F64Val → F64Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .posInf, .negInf => .nan
  | .negInf, .posInf => .nan
  | .posInf, _ => .posInf
  | _, .posInf => .posInf
  | .negInf, _ => .negInf
  | _, .negInf => .negInf
  | .negZero, .negZero => .negZero
  | .negZero, .posZero => .posZero
  | .posZero, .negZero => .posZero
  | .posZero, .posZero => .posZero
  | .posZero, x => x
  | .negZero, x => x
  | x, .posZero => x
  | x, .negZero => x
  | .finiteNonZero a, .finiteNonZero b =>
    if a + b == 0 then .posZero else .finiteNonZero (a + b)

/-- IEEE-754 `fp.mul RNE` preserving `-0.0` sign XOR and `0 * Inf = NaN`, `NaN * 0 = NaN`. -/
def ieeeMul : F64Val → F64Val → F64Val
  | .nan, _ => .nan
  | _, .nan => .nan
  | .posInf, .posZero | .posInf, .negZero | .posZero, .posInf | .negZero, .posInf => .nan
  | .negInf, .posZero | .negInf, .negZero | .posZero, .negInf | .negZero, .negInf => .nan
  | .posZero, .posZero => .posZero
  | .negZero, .negZero => .posZero
  | .posZero, .negZero | .negZero, .posZero => .negZero
  | .finiteNonZero n, .posZero | .posZero, .finiteNonZero n =>
    if n < 0 then .negZero else .posZero
  | .finiteNonZero n, .negZero | .negZero, .finiteNonZero n =>
    if n < 0 then .posZero else .negZero
  | .finiteNonZero a, .finiteNonZero b => .finiteNonZero (a * b)
  | .posInf, .finiteNonZero n | .finiteNonZero n, .posInf =>
    if n < 0 then .negInf else .posInf
  | .negInf, .finiteNonZero n | .finiteNonZero n, .negInf =>
    if n < 0 then .posInf else .negInf
  | .posInf, .posInf | .negInf, .negInf => .posInf
  | .posInf, .negInf | .negInf, .posInf => .negInf

/-- Observable reciprocal `1.0 / x` witnessing `-0.0` vs `+0.0` (`-Inf` vs `+Inf`). -/
def ieeeRecip : F64Val → F64Val
  | .posZero => .posInf
  | .negZero => .negInf
  | .nan => .nan
  | .posInf => .posZero
  | .negInf => .negZero
  | .finiteNonZero n => .finiteNonZero (1 / n)

inductive AlgExpr where
  | lit (v : F64Val)
  | var
  | add (e1 e2 : AlgExpr)
  | mul (e1 e2 : AlgExpr)
  deriving DecidableEq, Repr

def evalAlg (x : F64Val) : AlgExpr → F64Val
  | .lit v => v
  | .var => x
  | .add a b => ieeeAdd (evalAlg x a) (evalAlg x b)
  | .mul a b => ieeeMul (evalAlg x a) (evalAlg x b)

/-- Adversarial mutant M02: unsoundly rewrites `e + (+0.0) -> e`. -/
def buggyFoldAddPosZero : AlgExpr → AlgExpr
  | .add e (.lit .posZero) => buggyFoldAddPosZero e
  | .add a b => .add (buggyFoldAddPosZero a) (buggyFoldAddPosZero b)
  | .mul a b => .mul (buggyFoldAddPosZero a) (buggyFoldAddPosZero b)
  | other => other

/-- **Refutation 1a:** `x + (+0.0) -> x` corrupts `x = -0.0` (`+0.0` vs `-0.0` and `1/x`: `+Inf` vs `-Inf`). -/
theorem unsound_add_pos_zero_refuted :
    ∃ (e : AlgExpr) (x : F64Val),
      evalAlg x (buggyFoldAddPosZero e) ≠ evalAlg x e ∧
      ieeeRecip (evalAlg x (buggyFoldAddPosZero e)) ≠ ieeeRecip (evalAlg x e) := by
  refine ⟨.add .var (.lit .posZero), .negZero, ?_⟩
  decide

/-- **Refutation 1b (`bv_decide` on IEEE-754 binary64 bit patterns):**
    `+0.0` (`0x0000000000000000`) and `-0.0` (`0x8000000000000000`) differ in bit 63,
    and unsigned `>>> 0` on `-1` (`0xFFFFFFFF`) differs after unsound `| 0` sign-extension. -/
theorem ieee754_pos_neg_zero_bits_distinct :
    (0x8000000000000000#64 != 0x0000000000000000#64) = true ∧
    (BitVec.zeroExtend 64 (0xFFFFFFFF#32 >>> (0#32 &&& 31#32)) !=
     BitVec.signExtend 64 ((0xFFFFFFFF#32 >>> (0#32 &&& 31#32)) ||| 0#32)) = true := by
  bv_decide

/-! ## 2. Unsound `e * 0.0 -> +0.0` Refutation (Trap Erasure + `NaN` + `-0.0` Sign Erasure) -/

/-- Adversarial mutant M03: unsoundly rewrites `e * (+0.0) -> +0.0`. -/
def buggyFoldMulZero : AlgExpr → AlgExpr
  | .mul _ (.lit .posZero) => .lit .posZero
  | .add a b => .add (buggyFoldMulZero a) (buggyFoldMulZero b)
  | .mul a b => .mul (buggyFoldMulZero a) (buggyFoldMulZero b)
  | other => other

/-- **Refutation 2a:** `x * (+0.0) -> +0.0` fails on BOTH `x = NaN` and `x = -1` (`-0.0` sign erasure). -/
theorem unsound_mul_zero_nan_and_neg_sign_refuted :
    ∃ (e : AlgExpr) (xNan xNeg : F64Val),
      evalAlg xNan (buggyFoldMulZero e) ≠ evalAlg xNan e ∧
      evalAlg xNeg (buggyFoldMulZero e) ≠ evalAlg xNeg e := by
  refine ⟨.mul .var (.lit .posZero), .nan, .finiteNonZero (-1), ?_⟩
  decide

inductive TrapOutcome (α : Type) where
  | ok (v : α)
  | trap
  deriving DecidableEq, Repr

inductive CoreDivExpr where
  | lit (n : Int)
  | mul (a b : CoreDivExpr)
  | divChecked (a b : CoreDivExpr)
  deriving DecidableEq, Repr

def evalCoreDiv : CoreDivExpr → TrapOutcome Int
  | .lit n => .ok n
  | .mul a b =>
    match evalCoreDiv a, evalCoreDiv b with
    | .ok va, .ok vb => .ok (va * vb)
    | _, _ => .trap
  | .divChecked a b =>
    match evalCoreDiv a, evalCoreDiv b with
    | .ok va, .ok vb => if vb == 0 then .trap else .ok (va / vb)
    | _, _ => .trap

def buggyMulZeroEraseTrap : CoreDivExpr → CoreDivExpr
  | .mul _ (.lit 0) => .lit 0
  | .mul a b => .mul (buggyMulZeroEraseTrap a) (buggyMulZeroEraseTrap b)
  | .divChecked a b => .divChecked (buggyMulZeroEraseTrap a) (buggyMulZeroEraseTrap b)
  | .lit n => .lit n

/-- **Refutation 2b:** `(1 / 0) * 0 -> 0` erases deterministic `DivChecked` trap! -/
theorem unsound_mul_zero_trap_erasure_refuted :
    ∃ e : CoreDivExpr, evalCoreDiv (buggyMulZeroEraseTrap e) ≠ evalCoreDiv e := by
  refine ⟨.mul (.divChecked (.lit 1) (.lit 0)) (.lit 0), ?_⟩
  decide

/-! ## 3. Orphan-`Assign` DCE Bugs (Missing `assigned_after` & `opt/mod.rs:1315` Post-`Return` Bug) -/

inductive RhsKind where
  | pureLit (n : Int)
  | impureCall (n : Int)
  deriving DecidableEq, Repr

def isPureRhs : RhsKind → Bool
  | .pureLit _ => true
  | .impureCall _ => false

def rhsVal : RhsKind → Int
  | .pureLit n => n
  | .impureCall n => n

inductive MirDceStmt where
  | skip
  | letDecl (x : Nat) (init : RhsKind)
  | assign (x : Nat) (rhs : RhsKind)
  | seq (s1 s2 : MirDceStmt)
  | ret (v : Int)
  deriving DecidableEq, Repr

/-- Scope well-formedness (`verify_mir_local_decls` for straight-line MIR): every `assign` targets a declared local. -/
def checkLocalDecls (s : MirDceStmt) (decls : List Nat) : Option (List Nat) :=
  match s with
  | .skip | .ret _ => some decls
  | .letDecl x _ => some (x :: decls)
  | .assign x _ => if decls.contains x then some decls else none
  | .seq s1 s2 =>
    match checkLocalDecls s1 decls with
    | some d1 => checkLocalDecls s2 d1
    | none => none

/-- Runtime execution requiring `assign` target to have been declared (`Crash` on orphan `assign`). -/
def execScoped (s : MirDceStmt) (decls : List Nat) (trace : List Int) :
    TrapOutcome (Option Int × List Nat × List Int) :=
  match s with
  | .skip => .ok (none, decls, trace)
  | .letDecl x (.pureLit _) => .ok (none, x :: decls, trace)
  | .letDecl x (.impureCall v) => .ok (none, x :: decls, trace ++ [v])
  | .assign x rhs =>
    if decls.contains x then
      let tr' := match rhs with | .pureLit _ => trace | .impureCall v => trace ++ [v]
      .ok (none, decls, tr')
    else
      .trap
  | .ret v => .ok (some v, decls, trace)
  | .seq s1 s2 =>
    match execScoped s1 decls trace with
    | .trap => .trap
    | .ok (some r, d1, t1) => .ok (some r, d1, t1)
    | .ok (none, d1, t1) => execScoped s2 d1 t1

/-- Buggy DCE #1: drops dead `letDecl x` without checking `assigned_after`! -/
def buggyDceNoAssignedAfter : MirDceStmt → List Nat → MirDceStmt × List Nat
  | .skip, live => (.skip, live)
  | .letDecl x init, live =>
    if !(live.contains x) && isPureRhs init then (.skip, live)
    else (.letDecl x init, live.filter (· != x))
  | .assign x rhs, live =>
    if !(live.contains x) && isPureRhs rhs then (.skip, live)
    else (.assign x rhs, live.filter (· != x))
  | .ret v, _ => (.ret v, [])
  | .seq s1 s2, live =>
    let (s2', lMid) := buggyDceNoAssignedAfter s2 live
    let (s1', lIn) := buggyDceNoAssignedAfter s1 lMid
    (.seq s1' s2', lIn)

/-- **Refutation 3a:** Without `assigned_after`, `let x = 1; x = impureCall(9); return 0` drops `let x = 1`
    and turns `.ok (some 0, ...)` into `.trap` (orphan `Assign`)! -/
theorem orphan_assign_dce_without_assigned_after_refuted :
    ∃ s : MirDceStmt,
      let (sOpt, _) := buggyDceNoAssignedAfter s []
      execScoped sOpt [] [] ≠ execScoped s [] [] := by
  refine ⟨.seq (.letDecl 0 (.pureLit 1)) (.seq (.assign 0 (.impureCall 9)) (.ret 0)), ?_⟩
  decide

/-- Exact model of `sources/src/opt/mod.rs:1147-1318` (`dce_stmt`):
    tracks `(live, assigned)`, EXCEPT `MirStmt::Return` (`line 1315`) resets `assigned := []`
    WITHOUT pruning unreachable statements after `Return` in `Seq`! -/
def currentOptDceStmt : MirDceStmt → List Nat → List Nat → MirDceStmt × List Nat × List Nat
  | .skip, live, ass => (.skip, live, ass)
  | .letDecl x init, live, ass =>
    if !(live.contains x) && !(ass.contains x) && isPureRhs init then
      (.skip, live, ass)
    else
      (.letDecl x init, live.filter (· != x), ass.filter (· != x))
  | .assign x rhs, live, ass =>
    if !(live.contains x) && isPureRhs rhs then
      (.skip, live, ass)
    else
      (.assign x rhs, live.filter (· != x), x :: ass)
  | .ret v, _, _ =>
    -- Exact bug at `sources/src/opt/mod.rs:1315`: resets `assigned_after` to `[]`!
    (.ret v, [], [])
  | .seq s1 s2, live, ass =>
    let (s2', lMid, aMid) := currentOptDceStmt s2 live ass
    let (s1', lIn, aIn) := currentOptDceStmt s1 lMid aMid
    (.seq s1' s2', lIn, aIn)

/-- **Refutation 3b (NEW Bug in `sources/src/opt/mod.rs:1315`):**
    On `let x = 10; return 42; x = impureCall(7)`, the input passes `checkLocalDecls`,
    yet `currentOptDceStmt` deletes `let x = 10` while keeping `x = impureCall(7)`, breaking
    scope well-formedness (`checkLocalDecls` becomes `none` and C++20/C#13 fail to compile)! -/
theorem dce_return_wipes_assigned_after_refuted :
    ∃ s : MirDceStmt,
      (checkLocalDecls s []).isSome = true ∧
      (checkLocalDecls (currentOptDceStmt s [] []).1 []).isSome ≠ (checkLocalDecls s []).isSome := by
  refine ⟨.seq (.letDecl 0 (.pureLit 10)) (.seq (.ret 42) (.assign 0 (.impureCall 7))), ?_⟩
  decide

/-! ## 4. Naive Forward / Local-`Seq` DCE Refutation on Left-Nested `Seq` -/

inductive SeqStmt where
  | assign (x : Nat) (v : Int)
  | seq (s1 s2 : SeqStmt)
  | retVar (x : Nat)
  deriving DecidableEq, Repr

def usedInSibling (x : Nat) : SeqStmt → Bool
  | .assign _ _ => false
  | .seq a b => usedInSibling x a || usedInSibling x b
  | .retVar y => x == y

def naiveLocalSeqDce : SeqStmt → SeqStmt
  | .seq (.assign x v) s2 =>
    if usedInSibling x s2 then .seq (.assign x v) (naiveLocalSeqDce s2) else naiveLocalSeqDce s2
  | .seq s1 s2 => .seq (naiveLocalSeqDce s1) (naiveLocalSeqDce s2)
  | other => other

def execSeqStmt (env : List (Nat × Int)) : SeqStmt → TrapOutcome (List (Nat × Int) × Option Int)
  | .assign x v => .ok ((x, v) :: env, none)
  | .retVar x =>
    match env.find? (fun p => p.1 == x) with
    | some (_, v) => .ok (env, some v)
    | none => .trap
  | .seq s1 s2 =>
    match execSeqStmt env s1 with
    | .trap => .trap
    | .ok (e1, some r) => .ok (e1, some r)
    | .ok (e1, none) => execSeqStmt e1 s2

def runSeqProg (s : SeqStmt) : TrapOutcome (Option Int) :=
  match execSeqStmt [] s with
  | .ok (_, r) => .ok r
  | .trap => .trap

/-- **Refutation 4:** `(x := 42; y := 7); return x` evaluates to `.ok (some 42)`, whereas
    `naiveLocalSeqDce` deletes `x := 42` and produces `.trap`! -/
theorem naive_local_seq_dce_breaks_left_nested_seq_refuted :
    ∃ s : SeqStmt, runSeqProg (naiveLocalSeqDce s) ≠ runSeqProg s := by
  refine ⟨.seq (.seq (.assign 0 42) (.assign 1 7)) (.retVar 0), ?_⟩
  decide

/-! ## 5. Raw IEEE-754 `fp.rem` (Round-Ties-to-Even) vs ECMAScript Truncated `%` (`fmod`) -/

/-- IEEE-754 `fp.rem(x, y)` on positive integers `x, y > 0`: chooses integer quotient `q` nearest to
    `x / y` (ties to even), returning `x - q * y` (which can flip negative even when `x > 0`!). -/
def ieeeRemTieEvenPos (x y : Int) : Int :=
  let qFloor := x / y
  let r := x % y
  if 2 * r > y then
    r - y
  else if 2 * r == y && qFloor % 2 != 0 then
    r - y
  else
    r

/-- ECMAScript / C++ `std::fmod` / Rust `%` truncated remainder (`Int.tmod`). -/
def jsTruncModPos (x y : Int) : Int :=
  Int.tmod x y

/-- **Refutation 5:** Replacing `z3_js_fmod` with raw `fp.rem` fails on `(7, 4)` (`-1 ≠ 3`)
    AND on tie-to-even `(3, 2)` (`-1 ≠ 1`)! -/
theorem ieee_fp_rem_vs_ecmascript_trunc_mod_refuted :
    ∃ x1 y1 x2 y2 : Int,
      y1 > 0 ∧ y2 > 0 ∧
      ieeeRemTieEvenPos x1 y1 ≠ jsTruncModPos x1 y1 ∧
      ieeeRemTieEvenPos x2 y2 ≠ jsTruncModPos x2 y2 := by
  refine ⟨7, 4, 3, 2, ?_⟩
  decide

/-! ## 6. NEW Verifier False Negative 1 (`z3_smt.rs:855,1069`): Block-Shadowed `Let` Inside `If` -/

inductive ShadowStmt where
  | skip
  | letNum (x : Nat) (v : Int)
  | assignNum (x : Nat) (v : Int)
  | ifBranch (thenS elseS : ShadowStmt)
  | seq (s1 s2 : ShadowStmt)
  deriving DecidableEq, Repr

structure ShadowFn where
  body : ShadowStmt
  retVar : Nat
  deriving DecidableEq, Repr

/-- Exact model of `verify_mir_local_decls` (`z3_smt.rs:1067-1116`): allows duplicate/shadowing `Let`! -/
def buggyVerifyDecls (s : ShadowStmt) (decls : List Nat) : Option (List Nat) :=
  match s with
  | .skip => some decls
  | .letNum x _ => some (x :: decls)
  | .assignNum x _ => if decls.contains x then some decls else none
  | .seq a b =>
    match buggyVerifyDecls a decls with
    | some d1 => buggyVerifyDecls b d1
    | none => none
  | .ifBranch t e =>
    match buggyVerifyDecls t decls, buggyVerifyDecls e decls with
    | some _, some _ => some decls
    | _, _ => none

/-- Exact model of `SymEncoder::encode_stmt` (`z3_smt.rs:851-866, 943-975`):
    `Let` mutates the flat `env` identically to `Assign`, and `If` merges outer keys from `env_t`/`env_e`! -/
def flatSymEvalStmt (condVal : Bool) (s : ShadowStmt) (env : Nat → Option Int) :
    Option (Nat → Option Int) :=
  match s with
  | .skip => some env
  | .letNum x v => some (fun k => if k == x then some v else env k)
  | .assignNum x v =>
    match env x with
    | some _ => some (fun k => if k == x then some v else env k)
    | none => none
  | .seq a b =>
    match flatSymEvalStmt condVal a env with
    | some env1 => flatSymEvalStmt condVal b env1
    | none => none
  | .ifBranch t e =>
    match flatSymEvalStmt condVal t env, flatSymEvalStmt condVal e env with
    | some envT, some envE =>
      some (fun k =>
        match env k with
        | some _ => if condVal then envT k else envE k
        | none => none)
    | _, _ => none

def flatSymEvalFn (condVal : Bool) (fn : ShadowFn) : Option Int :=
  match buggyVerifyDecls fn.body [] with
  | none => none
  | some finalDecls =>
    if !(finalDecls.contains fn.retVar) then none
    else
      match flatSymEvalStmt condVal fn.body (fun _ => none) with
      | some envOut => envOut fn.retVar
      | none => none

/-- `validate_function_opt_z3` checks symbolic equivalence across BOTH `condVal = false` and `condVal = true`. -/
def buggyZ3ShadowValidator (orig cand : ShadowFn) : Bool :=
  (flatSymEvalFn false orig).isSome &&
  flatSymEvalFn false orig == flatSymEvalFn false cand &&
  flatSymEvalFn true orig == flatSymEvalFn true cand

/-- True C++20 lexical block semantics (`cpp_emitter.rs:274,345`):
    `if (...) { ... }` pushes a nested block frame; `Let` binds in the top frame (`head`), while
    `Assign` mutates the nearest existing binding across frames! -/
def updateNearestFrame (x : Nat) (v : Int) : List (List (Nat × Int)) → List (List (Nat × Int))
  | [] => []
  | frame :: rest =>
    if frame.any (fun p => p.1 == x) then
      ((x, v) :: frame) :: rest
    else
      frame :: updateNearestFrame x v rest

def lookupFrames (x : Nat) : List (List (Nat × Int)) → Option Int
  | [] => none
  | frame :: rest =>
    match frame.find? (fun p => p.1 == x) with
    | some (_, v) => some v
    | none => lookupFrames x rest

def execCppLexicalStmt (condVal : Bool) (s : ShadowStmt) (frames : List (List (Nat × Int))) :
    List (List (Nat × Int)) :=
  match s with
  | .skip => frames
  | .letNum x v =>
    match frames with
    | [] => [[(x, v)]]
    | f :: rest => ((x, v) :: f) :: rest
  | .assignNum x v => updateNearestFrame x v frames
  | .seq a b => execCppLexicalStmt condVal b (execCppLexicalStmt condVal a frames)
  | .ifBranch t e =>
    let branched :=
      if condVal then execCppLexicalStmt condVal t ([] :: frames)
      else execCppLexicalStmt condVal e ([] :: frames)
    branched.drop 1

def execCppLexicalFn (condVal : Bool) (fn : ShadowFn) : Option Int :=
  let outFrames := execCppLexicalStmt condVal fn.body [[]]
  lookupFrames fn.retVar outFrames

/-- **Refutation 6 (CONFIRMED FALSE NEGATIVE in `z3_smt.rs:855,1069`):**
    `orig`: `let x = 1; if (c) { x = 2; } return x` vs `cand`: `let x = 1; if (c) { let x = 2; } return x`.
    `buggyZ3ShadowValidator orig cand = true` (`UNSAT`!), yet Clang++ (`-Wall -Wextra -Werror` exit 0)
    executes `cand` at `c = true` to `some 1 ≠ some 2`! -/
theorem flat_let_validator_accepts_cpp_shadow_corruption_refuted :
    ∃ (orig cand : ShadowFn) (c : Bool),
      buggyZ3ShadowValidator orig cand = true ∧
      execCppLexicalFn c cand ≠ execCppLexicalFn c orig := by
  refine ⟨
    { body := .seq (.letNum 0 1) (.ifBranch (.assignNum 0 2) .skip), retVar := 0 },
    { body := .seq (.letNum 0 1) (.ifBranch (.letNum 0 2) .skip), retVar := 0 },
    true,
    ?_⟩
  decide

/-! ## 7. NEW Verifier False Negative 2 (`z3_smt.rs:722`): `AllocRecord` Field-Name Erasure -/

/-- Record allocation literal `AllocRecord { record_name: "Pt", fields }` followed by `.x` projection. -/
structure RecAllocProg where
  fields : List (Nat × Int)
  readField : Nat
  deriving DecidableEq, Repr

/-- Exact model of `SymEncoder` (`z3_smt.rs:722`): `for (_, fe) in fields` drops field names and
    compares only the ordered value vector `fields.map Prod.snd` plus `readField`! -/
def namelessRecZ3Validator (orig cand : RecAllocProg) : Bool :=
  (orig.fields.map Prod.snd == cand.fields.map Prod.snd) &&
  (orig.readField == cand.readField)

/-- Exact model of `interpret_mir` (`interp.rs:692-698, 710-720`): inserts `(fname, val)` by name
    (last-write-wins in `BTreeMap::insert`) and reads `fields.get(readField)`! -/
def evalMirRecProg (p : RecAllocProg) : Option Int :=
  match p.fields.reverse.find? (fun kv => kv.1 == p.readField) with
  | some (_, v) => some v
  | none => none

/-- **Refutation 7 (CONFIRMED FALSE NEGATIVE in `z3_smt.rs:722`):**
    `orig = Pt { x: 10, y: 20 }.x` vs `cand = Pt { y: 10, x: 20 }.x`.
    `namelessRecZ3Validator orig cand = true` (`UNSAT`!), yet `interpret_mir` returns `some 20 ≠ some 10`! -/
theorem nameless_record_uf_validator_accepts_field_swap_refuted :
    ∃ orig cand : RecAllocProg,
      namelessRecZ3Validator orig cand = true ∧
      evalMirRecProg cand ≠ evalMirRecProg orig := by
  refine ⟨
    { fields := [(0, 10), (1, 20)], readField := 0 },
    { fields := [(1, 10), (0, 20)], readField := 0 },
    ?_⟩
  decide

/-! ## 8. NEW Verifier False Negative 3 (`z3_smt.rs:851,1067`): Unchecked `MirStmt::Let.ty` Narrowing -/

inductive MirDeclTy where
  | num
  | boolTy
  deriving DecidableEq, Repr

/-- Function `fn(p_n: Num) -> Num { let v_x_0: declTy = p_n; return v_x_0; }`. -/
structure TypedLetFn where
  declTy : MirDeclTy
  deriving DecidableEq, Repr

/-- `SymEncoder` (`z3_smt.rs:851`) and `verify_mir_local_decls` (`z3_smt.rs:1067`) ignore `Let.ty` (`..`),
    propagating the RHS's `SymSort::F64` (`p_n`) unchanged to `Return`! -/
def untypedLetZ3Validator (_orig _cand : TypedLetFn) : Bool :=
  true

/-- C++20 execution (`cpp_emitter.rs:274`): `bool v_v_x_0 = v_p_n; return v_v_x_0;` narrows
    any non-zero `double` to `1` (`clang++ -std=c++20 -Wall -Wextra -Werror` exit status 0)! -/
def execCppTypedLetFn (paramVal : Int) (fn : TypedLetFn) : Int :=
  match fn.declTy with
  | .num => paramVal
  | .boolTy => if paramVal == 0 then 0 else 1

/-- **Refutation 8 (CONFIRMED FALSE NEGATIVE in `z3_smt.rs:851,1067`):**
    `orig` (`let x: Num = p_n; return x`) vs `cand` (`let x: Bool = p_n; return x`) passes Z3 TV
    (`UNSAT`), yet at `p_n = 42` C++20 returns `1 ≠ 42`! -/
theorem untyped_let_validator_accepts_bool_narrowing_refuted :
    ∃ (orig cand : TypedLetFn) (paramVal : Int),
      untypedLetZ3Validator orig cand = true ∧
      execCppTypedLetFn paramVal cand ≠ execCppTypedLetFn paramVal orig := by
  refine ⟨{ declTy := .num }, { declTy := .boolTy }, 42, ?_⟩
  decide

end FableP0TeamB

#print axioms FableP0TeamB.unsound_add_pos_zero_refuted
#print axioms FableP0TeamB.ieee754_pos_neg_zero_bits_distinct
#print axioms FableP0TeamB.unsound_mul_zero_nan_and_neg_sign_refuted
#print axioms FableP0TeamB.unsound_mul_zero_trap_erasure_refuted
#print axioms FableP0TeamB.orphan_assign_dce_without_assigned_after_refuted
#print axioms FableP0TeamB.dce_return_wipes_assigned_after_refuted
#print axioms FableP0TeamB.naive_local_seq_dce_breaks_left_nested_seq_refuted
#print axioms FableP0TeamB.ieee_fp_rem_vs_ecmascript_trunc_mod_refuted
#print axioms FableP0TeamB.flat_let_validator_accepts_cpp_shadow_corruption_refuted
#print axioms FableP0TeamB.nameless_record_uf_validator_accepts_field_swap_refuted
#print axioms FableP0TeamB.untyped_let_validator_accepts_bool_narrowing_refuted
