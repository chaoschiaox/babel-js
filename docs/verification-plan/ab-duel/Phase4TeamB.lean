/-!
# Fable Phase 4 Team B — Red-Team Adversarial Existential Refutations

Self-contained Core Lean 4 (`Init` only, zero axioms beyond standard kernel reduction,
zero proof placeholders) mechanically proving existential refutation theorems
(`∃ ..., ... ≠ ...`) for all confirmed remaining bugs, 4-way divergences, and
Z3 translation-validator false negatives in hardened Phase 4:

1. **B1 — 4-Way Floating-Point / Scientific Exponent Formatting Divergence**
   (`cpp_emitter.rs:661-678` `js_fmt_num` `std::to_chars`, `csharp_emitter.rs:547-556`
   `JsRt.FmtNum` `InvariantCulture`, `ir/mod.rs:345-361` `fmt_js_num`, vs ECMA-262
   `Node.js` `Number::toString` on `1e21`, `1e16`, `1e-5`, and `1e-7`).
2. **B2 — Z3 Translation Validator Circular Call-Unfolding False Negatives**
   (`verify/z3_smt.rs:609-634` + `opt/mod.rs:117` `optimize_with_z3_gate`):
   - Direct self-unfolding accepts `f(x) = f(x)` against baseline `f(x) = x + 1`;
   - Mutual cross-function unfolding accepts `(f(x) = g(x), g(x) = f(x))` against
     baseline `(f(x) = x + 1, g(x) = x + 1)` even if self-unfolding is blocked.
3. **B3 — Z3 Unescaped Delimiter UF Collision & Unreachable-After-Return Escape**
   - `verify/z3_smt.rs:711,926`: `uf_recget_{record_name}_{field}` collides
     `("A_b", "c")` with `("A", "b_c")`, accepting cross-record type-corrupted IR;
   - `verify/z3_smt.rs:847-849,1066`: `encode_stmt` halts on `ret.is_some()` and
     `verify_mir_local_decls` ignores loop depth on `Break`, accepting `Return; Break`
     outside loops which fails `clang++` and `dotnet build` (`CS0139`).
4. **B4 — C# 13 `void` Return/Ternary Compile Failures (`CS0127` / `CS8209`)**
   (`csharp_emitter.rs:343,284,407` vs `typecheck.rs:418,542` & `cpp_emitter.rs:397`).
5. **B5 — String Literal `\0` Truncation (`cpp_emitter.rs:420`), Rust `{s:?}` `\u{..}`
   C# Compile Failure (`CS1009`, `csharp_emitter.rs:366`), and `parse_process_output`
   Newline / `__RETURN__:` Sentinel Corruption (`backend/mod.rs:41-47`)**.
6. **B6 — Native/CLR Stack-Overflow Signal `Crashed` vs `Overflowed` Refinement Failure
   (`backend/mod.rs:56`, `cpp_emitter.rs`, `csharp_emitter.rs`) & Node Stripper
   `for`-Loop `MemberAssign` Step Erasure (`frontend/lexer.rs:514-528`)**.
-/

namespace FableP4TeamB

-- ============================================================================
-- 1. B1: 4-Way Scientific / Large / Small Number Formatting Divergence
-- ============================================================================

/-- Representative IEEE-754 `f64` values exercising exponent thresholds:
    `e21` = 1e21, `e16` = 1e16 (> 2^53 - 1, < 1e21), `em5` = 1e-5, `em7` = 1e-7. -/
inductive SpecialNum
  | e21
  | e16
  | em5
  | em7
  deriving DecidableEq, Repr

/-- ECMA-262 §7.1.12.1 (`Node.js` `String(n)`): fixed decimal for `-6 <= k <= 20`,
    lowercase `e+` for `k >= 21`, lowercase `e-` (no leading zero) for `k <= -7`. -/
def fmtNode : SpecialNum → String
  | .e21 => "1e+21"
  | .e16 => "10000000000000000"
  | .em5 => "0.00001"
  | .em7 => "1e-7"

/-- `ir/mod.rs:345-361` (`fmt_js_num`): Rust `format!("{n}")` never uses scientific
    notation on `f64::Display`. -/
def fmtMir : SpecialNum → String
  | .e21 => "1000000000000000000000"
  | .e16 => "10000000000000000"
  | .em5 => "0.00001"
  | .em7 => "0.0000001"

/-- `backend/cpp_emitter.rs:661-678` (`js_fmt_num`): fixed only up to `9007199254740991.0`,
    then shortest `std::to_chars` (`%g`-style lowercase `e`, two-digit exponent `-05`/`-07`,
    and `"1e+16"` since 5 chars < 17 chars). -/
def fmtCpp : SpecialNum → String
  | .e21 => "1e+21"
  | .e16 => "1e+16"
  | .em5 => "1e-05"
  | .em7 => "1e-07"

/-- `backend/csharp_emitter.rs:547-556` (`JsRt.FmtNum`): `ToString(CultureInfo.InvariantCulture)`
    uses uppercase `'E'` and two-digit negative exponents (`"1E+21"`, `"1E-05"`, `"1E-07"`). -/
def fmtCSharp : SpecialNum → String
  | .e21 => "1E+21"
  | .e16 => "10000000000000000"
  | .em5 => "1E-05"
  | .em7 => "1E-07"

/-- On `1e21`, C# uppercase `"1E+21"` and JS-MIR decimal expansion both diverge from Node/C++ `"1e+21"`. -/
theorem fmt_divergence_1e21 :
    ∃ x : SpecialNum,
      fmtCSharp x ≠ fmtNode x ∧
      fmtMir x ≠ fmtNode x ∧
      fmtCSharp x ≠ fmtCpp x :=
  ⟨.e21, by decide, by decide, by decide⟩

/-- On `1e16` (`10000000000000000`), C++ `std::to_chars` emits `"1e+16"` while Node, JS-MIR, and C# emit `"10000000000000000"`. -/
theorem fmt_divergence_1e16_cpp :
    ∃ x : SpecialNum,
      fmtCpp x ≠ fmtNode x ∧
      fmtCpp x ≠ fmtMir x ∧
      fmtCpp x ≠ fmtCSharp x :=
  ⟨.e16, by decide, by decide, by decide⟩

/-- On `1e-7`, ALL FOUR targets produce pairwise distinct strings
    (`"1e-7"`, `"0.0000001"`, `"1e-07"`, `"1E-07"`). -/
theorem fmt_four_way_pairwise_divergence_1e_neg7 :
    ∃ x : SpecialNum,
      fmtNode x ≠ fmtMir x ∧
      fmtNode x ≠ fmtCpp x ∧
      fmtNode x ≠ fmtCSharp x ∧
      fmtMir x ≠ fmtCpp x ∧
      fmtMir x ≠ fmtCSharp x ∧
      fmtCpp x ≠ fmtCSharp x :=
  ⟨.em7, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 2. B2: Z3 Validator Circular Call-Unfolding False Negatives
--    (`verify/z3_smt.rs:609-634` + `opt/mod.rs:117` `optimize_with_z3_gate`)
-- ============================================================================

inductive FnId
  | f
  | g
  deriving DecidableEq, Repr

inductive CallBody
  | plusOne
  | callFn (callee : FnId)
  deriving DecidableEq, Repr

abbrev Prog2 := FnId → CallBody

/-- Fuel-bounded operational semantics of a 2-function program. -/
def evalProg2 : Nat → Prog2 → FnId → Int → Option Int
  | 0, _, _, _ => none
  | fuel + 1, p, fn, x =>
      match p fn with
      | .plusOne => some (x + 1)
      | .callFn target => evalProg2 fuel p target x

/-- Symbolic encoder matching `SymEncoder::encode_expr` (`z3_smt.rs:609-634`) with
    `inline_budget = 2`, unfolding calls against `baseProg` (`baseline`). -/
def symEncodeBody : Nat → Prog2 → CallBody → Int → Option Int
  | _, _, .plusOne, x => some (x + 1)
  | 0, _, .callFn _, _ => none
  | budget + 1, baseProg, .callFn callee, x =>
      match baseProg callee with
      | .plusOne => symEncodeBody budget baseProg .plusOne x
      | .callFn _ => none

/-- `validate_function_opt_z3` (`z3_smt.rs:1146-1205`): checks whether symbolic encoding
    of `origBody` and `candBody` (unfolded against `baseProg`) agree on test/symbolic input. -/
def z3ValidateUnfolding (baseProg : Prog2) (origBody candBody : CallBody) (x : Int) : Bool :=
  decide (symEncodeBody 2 baseProg origBody x = symEncodeBody 2 baseProg candBody x)

/-- Hardened local check that additionally forbids direct self-unfolding `callee = self`,
    yet STILL unfolds peer functions from `baseProg`. -/
def symEncodeNoSelf (self : FnId) : Nat → Prog2 → CallBody → Int → Option Int
  | _, _, .plusOne, x => some (x + 1)
  | 0, _, .callFn _, _ => none
  | budget + 1, baseProg, .callFn callee, x =>
      if callee = self then none
      else
        match baseProg callee with
        | .plusOne => symEncodeNoSelf self budget baseProg .plusOne x
        | .callFn _ => none

def z3ValidateNoSelf (self : FnId) (baseProg : Prog2) (origBody candBody : CallBody) (x : Int) : Bool :=
  decide (symEncodeNoSelf self 2 baseProg origBody x = symEncodeNoSelf self 2 baseProg candBody x)

def gatePerFn (v : FnId → Prog2 → CallBody → CallBody → Bool) (base cand : Prog2) (fn : FnId) : CallBody :=
  if v fn base (base fn) (cand fn) then cand fn else base fn

def basePlusOne : Prog2
  | .f => .plusOne
  | .g => .plusOne

def candSelfLoop : Prog2
  | .f => .callFn .f
  | .g => .plusOne

def candMutualLoop : Prog2
  | .f => .callFn .g
  | .g => .callFn .f

/-- B2a (Direct self-recursion false negative): `f_orig(x) = x + 1` rewritten to
    `f_cand(x) = f(x)` is accepted by `z3ValidateUnfolding` because `Call(f)` unfolds
    `baseProg.f = plusOne`, turning terminating `some 42` into diverging `none`! -/
theorem z3_self_unfold_circularity_false_accept :
    ∃ (base cand : Prog2) (x : Int) (fuel : Nat),
      z3ValidateUnfolding base (base .f) (cand .f) x = true ∧
      evalProg2 fuel base .f x = some 42 ∧
      evalProg2 fuel (gatePerFn (fun _ b o c => z3ValidateUnfolding b o c x) base cand) .f x = none ∧
      evalProg2 fuel (gatePerFn (fun _ b o c => z3ValidateUnfolding b o c x) base cand) .f x ≠
        evalProg2 fuel base .f x :=
  ⟨basePlusOne, candSelfLoop, 41, 64, by decide, by decide, by decide, by decide⟩

/-- B2b (Mutual assume-guarantee circularity false negative): EVEN when direct self-unfolding
    is blocked (`z3ValidateNoSelf`), validating `f_cand(x) = g(x)` and `g_cand(x) = f(x)`
    independently against `base` accepts BOTH functions, turning `some 42` into `none`! -/
theorem z3_mutual_unfold_circularity_false_accept :
    ∃ (base cand : Prog2) (x : Int) (fuel : Nat),
      z3ValidateNoSelf .f base (base .f) (cand .f) x = true ∧
      z3ValidateNoSelf .g base (base .g) (cand .g) x = true ∧
      evalProg2 fuel base .f x = some 42 ∧
      evalProg2 fuel (gatePerFn (fun fn b o c => z3ValidateNoSelf fn b o c x) base cand) .f x = none ∧
      evalProg2 fuel (gatePerFn (fun fn b o c => z3ValidateNoSelf fn b o c x) base cand) .f x ≠
        evalProg2 fuel base .f x :=
  ⟨basePlusOne, candMutualLoop, 41, 64, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 3. B3: Z3 Unescaped Delimiter UF Collision & Dead-Break-After-Return Escape
-- ============================================================================

structure RecFieldRef where
  recName : String
  field : String
  deriving DecidableEq, Repr

/-- Exact UF symbol constructor from `verify/z3_smt.rs:711`:
    `format!("uf_recget_{record_name}_{field}")`. -/
def z3UfRecGetSymbol (r : RecFieldRef) : String :=
  "uf_recget_" ++ r.recName ++ "_" ++ r.field

def evalRecField (actual : RecFieldRef) (val : Int) (access : RecFieldRef) : Option Int :=
  if access = actual then some val else none

/-- B3a: `("A_b", "c")` and `("A", "b_c")` are distinct `(record_name, field)` pairs,
    yet `z3UfRecGetSymbol` maps both to `"uf_recget_A_b_c"`, so Z3 proves `UNSAT`
    while runtime/codegen crashes (`some 99 ≠ none`). -/
theorem z3_record_uf_delimiter_collision_false_accept :
    ∃ (origAccess candAccess : RecFieldRef),
      origAccess ≠ candAccess ∧
      z3UfRecGetSymbol origAccess = z3UfRecGetSymbol candAccess ∧
      evalRecField origAccess 99 origAccess = some 99 ∧
      evalRecField origAccess 99 candAccess = none ∧
      evalRecField origAccess 99 origAccess ≠ evalRecField origAccess 99 candAccess :=
  ⟨{ recName := "A_b", field := "c" },
   { recName := "A", field := "b_c" },
   by decide, by decide, by decide, by decide, by decide⟩

inductive MiniStmt
  | ret (v : Int)
  | brk
  | seq (a b : MiniStmt)
  deriving DecidableEq, Repr

/-- Mirrors `z3_smt.rs:847-849` (`if ret.is_some() { return Some(()); }`) combined
    with `z3_smt.rs:1066` (`verify_mir_local_decls` accepting `Break` at loopDepth 0). -/
def z3EncodeStmtAfterRet (s : MiniStmt) (retOpt : Option Int) : Option (Option Int) :=
  match retOpt with
  | some r => some (some r)
  | none =>
      match s with
      | .ret v => some (some v)
      | .brk => none
      | .seq a b =>
          match z3EncodeStmtAfterRet a none with
          | some r1 => z3EncodeStmtAfterRet b r1
          | none => none

def z3AcceptsMiniStmt (orig cand : MiniStmt) : Bool :=
  match z3EncodeStmtAfterRet orig none, z3EncodeStmtAfterRet cand none with
  | some (some r1), some (some r2) => decide (r1 = r2)
  | _, _ => false

/-- C++20 and C# 13 syntactic loop-enclosure check (`break;` outside loop is ill-formed). -/
def stmtLoopWellFormed (loopDepth : Nat) : MiniStmt → Bool
  | .ret _ => true
  | .brk => decide (loopDepth > 0)
  | .seq a b => stmtLoopWellFormed loopDepth a && stmtLoopWellFormed loopDepth b

/-- B3b: `cand = Seq(Return(1), Break)` at `loopDepth = 0` is accepted as `UNSAT` by
    `validate_function_opt_z3`, yet rejected at compile time by both `clang++` and `dotnet`! -/
theorem z3_dead_break_after_return_false_accept :
    ∃ (orig cand : MiniStmt),
      z3AcceptsMiniStmt orig cand = true ∧
      stmtLoopWellFormed 0 orig = true ∧
      stmtLoopWellFormed 0 cand = false ∧
      stmtLoopWellFormed 0 orig ≠ stmtLoopWellFormed 0 cand :=
  ⟨.ret 1, .seq (.ret 1) .brk, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 4. B4: C# 13 `void` Return (`CS0127`) & `void` Ternary (`CS8209`) Divergence
-- ============================================================================

inductive ExprTy
  | unit
  | num
  deriving DecidableEq, Repr

inductive VoidConstruct
  | returnExpr (fnRet : ExprTy) (exprTy : ExprTy) (isUnitLit : Bool)
  | exprStmtTernary (branchTy : ExprTy)
  deriving DecidableEq, Repr

/-- `typecheck.rs:418-427` & `542-549`: allows `return voidCall();` in `void` function
    and `cond ? voidCall1() : voidCall2();` as `ExprStmt`. -/
def jsSubsetAccepts : VoidConstruct → Bool
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary _ => true

/-- `cpp_emitter.rs:333,397`: ISO C++20 `[stmt.return]` permits `return void_expr;` in
    `void` functions and `(void)(b ? void_a() : void_b());`. -/
def cpp20Compiles : VoidConstruct → Bool
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary _ => true

/-- `csharp_emitter.rs:343,284,407`: emits `return fn_f();` (`CS0127` when `fnRet = void`
    and not `UnitLit`) and `_ = ((b) ? (fn_f()) : (fn_g()));` (`CS8209` on `void` ternary). -/
def csharp13Compiles : VoidConstruct → Bool
  | .returnExpr .unit .unit isUnitLit => isUnitLit
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary .unit => false
  | .exprStmtTernary .num => true

theorem csharp_void_return_compile_refutation :
    ∃ c : VoidConstruct,
      jsSubsetAccepts c = true ∧
      cpp20Compiles c = true ∧
      csharp13Compiles c = false ∧
      csharp13Compiles c ≠ cpp20Compiles c :=
  ⟨.returnExpr .unit .unit false, by decide, by decide, by decide, by decide⟩

theorem csharp_void_ternary_compile_refutation :
    ∃ c : VoidConstruct,
      jsSubsetAccepts c = true ∧
      cpp20Compiles c = true ∧
      csharp13Compiles c = false ∧
      csharp13Compiles c ≠ jsSubsetAccepts c :=
  ⟨.exprStmtTernary .unit, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 5. B5: C++ `\0` Truncation, C# `\u{..}` Escape Error, and `parse_process_output`
--    Newline / `__RETURN__:` Sentinel Divergence
-- ============================================================================

/-- `cpp_emitter.rs:420` `std::string("...")` invokes `const char*` constructor, which
    stops at the first NUL (`0`) byte, whereas `JS-MIR` and `C#` preserve full length. -/
def takeBeforeNul : List Nat → List Nat
  | [] => []
  | 0 :: _ => []
  | c :: rest => c :: takeBeforeNul rest

def mirUtf16AsciiLen (bytes : List Nat) : Nat := bytes.length
def cppEmittedAsciiLen (bytes : List Nat) : Nat := (takeBeforeNul bytes).length

/-- Witness `"a\0b"` (`[97, 0, 98]`): `JS-MIR` / `C#` length is 3, `C++` `std::string` length is 1. -/
theorem cpp_strlit_embedded_nul_truncation :
    ∃ s : List Nat,
      mirUtf16AsciiLen s = 3 ∧
      cppEmittedAsciiLen s = 1 ∧
      cppEmittedAsciiLen s ≠ mirUtf16AsciiLen s :=
  ⟨[97, 0, 98], by decide, by decide, by decide⟩

/-- Rust `{s:?}` formats ASCII control char `0x1b` (ESC) using brace syntax `\u{1b}`,
    which C# 13 Roslyn rejects with `CS1009` (`csharp_emitter.rs:366`). -/
def rustDebugUsesBraceUnicodeEscape (cp : Nat) : Bool :=
  decide (cp < 0x20 ∧ cp ≠ 0x09 ∧ cp ≠ 0x0a ∧ cp ≠ 0x0d)

def csharpAcceptsStringChar (cp : Nat) : Bool :=
  !rustDebugUsesBraceUnicodeEscape cp

theorem csharp_strlit_control_char_escape_refutation :
    ∃ cp : Nat,
      cp = 0x1b ∧
      rustDebugUsesBraceUnicodeEscape cp = true ∧
      csharpAcceptsStringChar cp = false ∧
      csharpAcceptsStringChar cp ≠ true :=
  ⟨0x1b, rfl, by decide, by decide, by decide⟩

/-- `interp.rs:400` (`MirStmt::Print`) pushes one line entry per `console.log` call,
    whereas `backend/mod.rs:41-47` (`parse_process_output`) splits raw stdout on `'\n'`
    and strips any line starting with `"__RETURN__:"`! Modeled over `List Char` so the
    Lean 4 kernel reduces every step with zero axioms. -/
structure ObsSnap where
  stdoutLines : List (List Char)
  returnVal : Option (List Char)
  deriving DecidableEq, Repr

def mirExecLogs (logs : List (List Char)) (ret : Option (List Char)) : ObsSnap :=
  { stdoutLines := logs, returnVal := ret }

def splitLfAux : List Char → List Char → List (List Char)
  | [], cur => [cur.reverse]
  | '\n' :: rest, cur => cur.reverse :: splitLfAux rest []
  | c :: rest, cur => splitLfAux rest (c :: cur)

def splitLfChars (s : List Char) : List (List Char) := splitLfAux s []

def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], s => some s
  | p :: ps, c :: cs => if p = c then stripPrefixChars ps cs else none
  | _ :: _, [] => none

def retPrefix : List Char := ['_', '_', 'R', 'E', 'T', 'U', 'R', 'N', '_', '_', ':']

def parseProcLogs (logs : List (List Char)) (ret : Option (List Char)) : ObsSnap :=
  let rawLines := (logs.map splitLfChars).flatten ++
    match ret with
    | some r => [retPrefix ++ r]
    | none => []
  rawLines.foldl
    (fun acc ln =>
      match stripPrefixChars retPrefix ln with
      | some rest => { acc with returnVal := some rest }
      | none => { acc with stdoutLines := acc.stdoutLines ++ [ln] })
    { stdoutLines := [], returnVal := none }

/-- B5b-1: `console.log("a\nb")` yields 1 trace element in `JS-MIR` vs 2 in `parse_process_output`. -/
theorem print_embedded_newline_trace_divergence :
    ∃ logs : List (List Char),
      (mirExecLogs logs (some ['0'])).stdoutLines.length = 1 ∧
      (parseProcLogs logs (some ['0'])).stdoutLines.length = 2 ∧
      mirExecLogs logs (some ['0']) ≠ parseProcLogs logs (some ['0']) :=
  ⟨[['a', '\n', 'b']], by decide, by decide, by decide⟩

/-- B5b-2: `console.log("__RETURN__:999")` followed by an OOB trap (`ret = none`) keeps
    `returnVal = none` in `JS-MIR` but forges `returnVal = some "999"` and erases stdout in backends! -/
theorem print_return_sentinel_spoofing_divergence :
    ∃ logs : List (List Char),
      (mirExecLogs logs none).returnVal = none ∧
      (parseProcLogs logs none).returnVal = some ['9', '9', '9'] ∧
      (mirExecLogs logs none).stdoutLines ≠ (parseProcLogs logs none).stdoutLines :=
  ⟨[retPrefix ++ ['9', '9', '9']], by decide, by decide, by decide⟩

-- ============================================================================
-- 6. B6: Stack-Overflow Signal `Crashed` vs `Overflowed` & Node `for`-Step Erasure
-- ============================================================================

inductive Status6
  | exitedZero
  | panicked
  | overflowed
  | crashed
  deriving DecidableEq, Repr

/-- Process exit-code parser (`backend/mod.rs:49-57`): signal termination (`none`) maps
    to `Crashed`, whereas exit `102` (Node `RangeError`) maps to `Overflowed`. -/
def statusFromExitCode : Option Int → Status6
  | some 0 => .exitedZero
  | some 101 => .panicked
  | some 102 => .overflowed
  | _ => .crashed

/-- `ir/interp.rs:104-120` (`rattle_refines` status relation on clean non-`Crashed` spec). -/
def rattleStatusRefines (spec tgt : Status6) : Bool :=
  match spec, tgt with
  | .crashed, _ => true
  | _, .overflowed => true
  | s, t => decide (s = t)

/-- B6a: On deep recursion (`1 + f(n + 1)`), `JS-MIR` and `Node.js` (`exit 102`) yield
    `overflowed`, whereas `Clang++` (`SIGSEGV`, `none`) and `.NET 9` (`SIGABRT`, `none`)
    yield `crashed`, violating `rattle_refines`! -/
theorem stack_overflow_signal_breaks_rattle_refines :
    ∃ (nodeCode nativeSignalCode : Option Int),
      nodeCode = some 102 ∧
      nativeSignalCode = none ∧
      statusFromExitCode nodeCode = .overflowed ∧
      statusFromExitCode nativeSignalCode = .crashed ∧
      rattleStatusRefines (statusFromExitCode nodeCode) (statusFromExitCode nativeSignalCode) = false ∧
      statusFromExitCode nativeSignalCode ≠ statusFromExitCode nodeCode :=
  ⟨some 102, none, rfl, rfl, by decide, by decide, by decide, by decide⟩

/-- `frontend/lexer.rs:514-528` (`strip_types_for_node` invoked by `backend/mod.rs:78`):
    `for`-loop `step` keeps `JsStmt::Assign` (`x = ...`) but replaces `MemberAssign`
    (`c.i = c.i + 1`) with `""` (`_ => String::new()`). -/
inductive ForStepKind
  | localAssign (delta : Nat)
  | memberAssign (delta : Nat)
  deriving DecidableEq, Repr

def mirStepDelta : ForStepKind → Nat
  | .localAssign d => d
  | .memberAssign d => d

def nodeStrippedStepDelta : ForStepKind → Nat
  | .localAssign d => d
  | .memberAssign _ => 0

def runCountLoop : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, cur, limit, stepDelta =>
      if cur < limit then runCountLoop fuel (cur + stepDelta) limit stepDelta
      else some cur

/-- B6b: `for (c.i = 0; c.i < 5; c.i = c.i + 1) {}` terminates with `some 5` in `JS-MIR`,
    `C++20`, and `C# 13`, but diverges (`none`) after `strip_types_for_node` drops `c.i = c.i + 1`! -/
theorem node_stripper_for_member_step_divergence :
    ∃ (step : ForStepKind) (fuel : Nat),
      runCountLoop fuel 0 5 (mirStepDelta step) = some 5 ∧
      runCountLoop fuel 0 5 (nodeStrippedStepDelta step) = none ∧
      runCountLoop fuel 0 5 (mirStepDelta step) ≠
        runCountLoop fuel 0 5 (nodeStrippedStepDelta step) :=
  ⟨.memberAssign 1, 20, by decide, by decide, by decide⟩

end FableP4TeamB

#print axioms FableP4TeamB.fmt_divergence_1e21
#print axioms FableP4TeamB.fmt_divergence_1e16_cpp
#print axioms FableP4TeamB.fmt_four_way_pairwise_divergence_1e_neg7
#print axioms FableP4TeamB.z3_self_unfold_circularity_false_accept
#print axioms FableP4TeamB.z3_mutual_unfold_circularity_false_accept
#print axioms FableP4TeamB.z3_record_uf_delimiter_collision_false_accept
#print axioms FableP4TeamB.z3_dead_break_after_return_false_accept
#print axioms FableP4TeamB.csharp_void_return_compile_refutation
#print axioms FableP4TeamB.csharp_void_ternary_compile_refutation
#print axioms FableP4TeamB.cpp_strlit_embedded_nul_truncation
#print axioms FableP4TeamB.csharp_strlit_control_char_escape_refutation
#print axioms FableP4TeamB.print_embedded_newline_trace_divergence
#print axioms FableP4TeamB.print_return_sentinel_spoofing_divergence
#print axioms FableP4TeamB.stack_overflow_signal_breaks_rattle_refines
#print axioms FableP4TeamB.node_stripper_for_member_step_divergence
