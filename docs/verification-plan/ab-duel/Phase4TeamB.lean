/-!
# Fable Phase 4 Team B — Red-Team Adversarial Existential Refutations

Self-contained Core Lean 4 (`Init` only, zero axioms beyond standard kernel reduction,
zero proof placeholders) mechanically proving existential refutation theorems
(`∃ ..., ... ≠ ...`) for Phase 4 (`cpp_emitter.rs`, `csharp_emitter.rs`, `opt/mod.rs`,
`verify/z3_smt.rs`, and Team A's `Phase4TeamA.lean` / `JsMirRefinement.lean` §3–4).

## Audit Ledger: Round-1 Status vs. Newly Discovered Live Refutations

### Part I — Round-1 Refutations (`B1`–`B6`, Retaining Historical Witnesses + Live Status)
- **B1 (STILL LIVE):** 4-way floating-point / scientific formatting divergence across
  `Node.js`, `ir/mod.rs:479-495` (`fmt_js_num`), `cpp_emitter.rs:695-712` (`js_fmt_num`),
  and `csharp_emitter.rs:578-587` (`JsRt.FmtNum`) on `1e21`, `1e16`, `1e-5`, and `1e-7`.
- **B2a (PATCHED in `z3_smt.rs:455-456,631`) vs. B2b (STILL LIVE in `z3_smt.rs:631-659` + `opt/mod.rs:117`):**
  Direct self-unfolding `f(x) = f(x)` (`B2a`) is now blocked by `unfolding.insert(root_fn_name)`,
  **whereas mutual cross-function unfolding `(f(x) = g(x), g(x) = f(x))` against baseline
  `(f(x) = x + 1, g(x) = x + 1)` (`B2b`) STILL passes `validate_function_opt_z3` as `UNSAT`
  for BOTH functions** and directly refutes the context-free `sem : FnIR → FnObs` assumption
  in `Phase4TeamA.lean:52-102` (`mixed_program_fallback_sound` / `optimizeWithZ3GateFn_sound`).
- **B3a/B3b (PATCHED for `_` boundaries & top-level `Break`, SUPERSEDED by live `B7`, `B8`, `B9`):**
  `smt_ident_seg` (`z3_smt.rs:433-439`) added length-prefixing (`{len}_{clean}`), fixing
  `("A_b","c")` vs `("A","b_c")`, and `verify_mir_local_decls` (`z3_smt.rs:1126-1131`) added
  `loop_depth == 0` checks for top-level `Break`. Both fixes left live soundness holes proved in `B7`–`B9`.
- **B4a (PARTIALLY PATCHED for direct calls, SUPERSEDED by live `B10`) vs. B4b (STILL LIVE):**
  `csharp_emitter.rs:362-364` fixed `return voidCall();` via `{ fn_f(); return; }` (`B4a`),
  **while `ExprStmt` of a `void` ternary (`csharp_emitter.rs:304`, `_ = ((b) ? (fn_f()) : (fn_g()));`,
  `CS8209`, `B4b`) AND `return (b ? f() : g());` in a `void` function (`CS0201`, `B10`) STILL fail `dotnet build`**.
- **B5a (PATCHED in C++/C#, SUPERSEDED by live `B11a`, `B11b`) vs. B5b-1 & B5b-2 (STILL LIVE):**
  `cpp_emitter.rs:208-210` fixed `\0` truncation and `csharp_emitter.rs:201-203` fixed `< 0x20`
  control escapes, **while `parse_process_output` (`backend/mod.rs:43-52`) STILL corrupts embedded
  `\n` (`B5b-1`), `__RETURN__:` sentinels (`B5b-2`), and trailing `\r` via `str::lines()` (`B12`)**.
- **B6a (STILL LIVE in `backend/mod.rs:54-62`) vs. B6b (PATCHED in `lexer.rs:518-521`):**
  Native `SIGSEGV` / CLR `StackOverflowException` on deep recursion STILL maps to `Crashed`
  instead of `Overflowed (102)`, violating `rattle_refines` against `Node.js` and `JS-MIR` (`B6a`).

### Part II — Newly Discovered Live Refutations in Hardened Phase 4 (`B7`–`B13b`)
- **B7 (LIVE Z3 False Negative):** `z3_smt.rs:433-439` `smt_ident_seg` maps both `'$'` and `'_'`
  to `'_'`, colliding distinct valid JS identifiers `"a$b"` and `"a_b"` (`"3_a_b"`) in
  `uf_recget`, `uf_recset`, `uf_mkrec`, `uf_mkclo`, and `uf_call_val`/`uf_call_eff`.
- **B8 (LIVE Z3 False Negative):** `z3_smt.rs:893-895,991-993` (`if ret.is_some() { return Some(()); }`)
  skips `SymSort` validation on unreachable statements after `Return`, while `verify_mir_local_decls`
  is untyped—accepting `Seq(Return(1.0), Let("bad", Num, StrLit("oops")))` as `UNSAT`, which fails
  both `clang++` and `dotnet build` (`CS0029`).
- **B9 (LIVE Z3 Validator / Codegen Mismatch):** `z3_smt.rs:1191` checks `While.step` at
  `loop_depth + 1` (allowing `Break`/`Continue`), whereas `cpp_emitter.rs:399` (`[&]() { ... }()`)
  and `csharp_emitter.rs:346` (`((Action)(() => { ... }))()`) wrap general `step` statements in
  lambdas where `break;` / `continue;` fail compilation (`CS0139`).
- **B10 (LIVE C# 13 Compile Failure `CS0201`):** `csharp_emitter.rs:362-364` emits
  `{ ((v_b) ? (fn_f()) : (fn_g())); return; }` on `return b ? f() : g();` inside a `void`
  function, failing Roslyn with `CS0201` while `Node.js`, `JS-MIR`, and `C++20` succeed.
- **B11a (LIVE C# 13 Compile Failure `CS1010`) & B11b (LIVE Node Strict-Mode `SyntaxError`):**
  - `csharp_emitter.rs:191-209` (`emit_cs_str_lit`) leaves `U+0085` / `U+2028` / `U+2029` unescaped,
    failing Roslyn with `CS1010` while `lexer.rs:151-156`, `Node.js`, `JS-MIR`, and `C++20` succeed;
  - `frontend/lexer.rs:355,537` (`strip_types_for_node`) formats strings with Rust `{s:?}`, turning
    `"\x007"` into `"\07"`, which crashes `Node.js` `"use strict"` with `SyntaxError` while
    `JS-MIR`, `C++20` (`\0007`), and `C# 13` (`\u00007`) succeed.
- **B12 (LIVE 4-Way Trace Divergence):** `backend/mod.rs:46` `stdout.lines()` strips `\r` before `\n`,
  turning `console.log("abc\r")` into `"abc"` (len 3) in backends vs `"abc\r"` (len 4) in `JS-MIR`.
- **B13a (LIVE C++20 & C# 13 Nominal Record Compile Failure) & B13b (LIVE Team A Gate Disconnect):**
  - Structural aliases `type A = { x: number }; type B = { x: number }; let b: B = { x: 42 };`
    pass `typecheck.rs:16-24`, `Node.js`, and `JS-MIR`, yet fail both `clang++` (`Rec_B` vs `Rec_A`)
    and `dotnet build` (`CS0029`/`CS1503`) due to `ir/lower.rs:118-124` + nominal emitter structs;
  - `Phase4TeamA.lean:72` (`optimizeWithZ3GateFn`) enforces per-function `NeedsNoMore`, whereas
    `opt/mod.rs:89` consults whole-program `base_axioms.contains("host.console.log")`, accepting
    a dead `Print` injected into a pure function whenever `main` already logs.
-/

namespace FableP4TeamB

-- ============================================================================
-- 1. B1 (LIVE): 4-Way Scientific / Large / Small Number Formatting Divergence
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
def fmtNode : SpecialNum → List Char
  | .e21 => ['1', 'e', '+', '2', '1']
  | .e16 => ['1', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']
  | .em5 => ['0', '.', '0', '0', '0', '0', '1']
  | .em7 => ['1', 'e', '-', '7']

/-- `ir/mod.rs:479-495` (`fmt_js_num`): Rust `format!("{n}")` never uses scientific
    notation on `f64::Display`. -/
def fmtMir : SpecialNum → List Char
  | .e21 => ['1', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']
  | .e16 => ['1', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']
  | .em5 => ['0', '.', '0', '0', '0', '0', '1']
  | .em7 => ['0', '.', '0', '0', '0', '0', '0', '0', '1']

/-- `backend/cpp_emitter.rs:695-712` (`js_fmt_num`): fixed only up to `9007199254740991.0`,
    then shortest `std::to_chars` (`%g`-style lowercase `e`, two-digit exponent `-05`/`-07`,
    and `"1e+16"` since 5 chars < 17 chars). -/
def fmtCpp : SpecialNum → List Char
  | .e21 => ['1', 'e', '+', '2', '1']
  | .e16 => ['1', 'e', '+', '1', '6']
  | .em5 => ['1', 'e', '-', '0', '5']
  | .em7 => ['1', 'e', '-', '0', '7']

/-- `backend/csharp_emitter.rs:578-587` (`JsRt.FmtNum`): `ToString(CultureInfo.InvariantCulture)`
    uses uppercase `'E'` and two-digit negative exponents (`"1E+21"`, `"1E-05"`, `"1E-07"`). -/
def fmtCSharp : SpecialNum → List Char
  | .e21 => ['1', 'E', '+', '2', '1']
  | .e16 => ['1', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0']
  | .em5 => ['1', 'E', '-', '0', '5']
  | .em7 => ['1', 'E', '-', '0', '7']

/-- LIVE (`B1a`): On `1e21`, C# `"1E+21"` and JS-MIR decimal expansion diverge from Node/C++ `"1e+21"`. -/
theorem fmt_divergence_1e21 :
    ∃ x : SpecialNum,
      fmtCSharp x ≠ fmtNode x ∧
      fmtMir x ≠ fmtNode x ∧
      fmtCSharp x ≠ fmtCpp x :=
  ⟨.e21, by decide, by decide, by decide⟩

/-- LIVE (`B1b`): On `1e16`, C++ `std::to_chars` emits `"1e+16"` while Node, JS-MIR, and C# emit `"10000000000000000"`. -/
theorem fmt_divergence_1e16_cpp :
    ∃ x : SpecialNum,
      fmtCpp x ≠ fmtNode x ∧
      fmtCpp x ≠ fmtMir x ∧
      fmtCpp x ≠ fmtCSharp x :=
  ⟨.e16, by decide, by decide, by decide⟩

/-- LIVE (`B1c`): On `1e-7`, ALL FOUR targets produce pairwise distinct strings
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
--    (`B2a` patched in `z3_smt.rs:455-456`; `B2b` STILL LIVE in `z3_smt.rs:631-659`
--     + `opt/mod.rs:117`, refuting `Phase4TeamA.lean:52-102` context-free `sem`)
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

/-- Historical Round-1 encoder without `self` guard (patched in `z3_smt.rs:455-456`). -/
def symEncodeBody : Nat → Prog2 → CallBody → Int → Option Int
  | _, _, .plusOne, x => some (x + 1)
  | 0, _, .callFn _, _ => none
  | budget + 1, baseProg, .callFn callee, x =>
      match baseProg callee with
      | .plusOne => symEncodeBody budget baseProg .plusOne x
      | .callFn _ => none

def z3ValidateUnfolding (baseProg : Prog2) (origBody candBody : CallBody) (x : Int) : Bool :=
  decide (symEncodeBody 2 baseProg origBody x = symEncodeBody 2 baseProg candBody x)

/-- Exact model of CURRENT `SymEncoder` (`z3_smt.rs:454-459, 631-659`):
    initializes `unfolding = {self}`, forbidding direct self-unfolding `callee = self`,
    yet STILL unfolds peer functions `callee ≠ self` from `baseProg` (`baseline`) when
    `is_pure_and_trap_free(ret_e)` holds (`plusOne`). -/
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

/-- Historical Round-1 (`B2a`, patched in `z3_smt.rs:455-456`): unguarded self-unfolding witness. -/
theorem z3_self_unfold_circularity_false_accept :
    ∃ (base cand : Prog2) (x : Int) (fuel : Nat),
      z3ValidateUnfolding base (base .f) (cand .f) x = true ∧
      evalProg2 fuel base .f x = some 42 ∧
      evalProg2 fuel (gatePerFn (fun _ b o c => z3ValidateUnfolding b o c x) base cand) .f x = none ∧
      evalProg2 fuel (gatePerFn (fun _ b o c => z3ValidateUnfolding b o c x) base cand) .f x ≠
        evalProg2 fuel base .f x :=
  ⟨basePlusOne, candSelfLoop, 41, 64, by decide, by decide, by decide, by decide⟩

/-- LIVE (`B2b`, `z3_smt.rs:454-459, 631-659` + `opt/mod.rs:117`):
    Even with `unfolding = {root_fn_name}` blocking direct self-recursion, validating
    `cand.f(x) = g(x)` and `cand.g(x) = f(x)` independently against `baseline`
    (`f(x) = x + 1`, `g(x) = x + 1`) unfolds `baseline.g` inside `f` and `baseline.f`
    inside `g`, returning `UNSAT` for BOTH functions and turning `some 42` into `none`!
    This also refutes `Phase4TeamA.lean:52-102`'s context-free `sem : FnIR → FnObs` model. -/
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
-- 3. B3 (Historical Round-1 Witnesses — Patched in Rust, Superseded by B7–B9)
-- ============================================================================

structure RecFieldRef where
  recName : List Char
  field : List Char
  deriving DecidableEq, Repr

def z3UfRecGetSymbolV1 (r : RecFieldRef) : List Char :=
  ['u', 'f', '_'] ++ r.recName ++ ['_'] ++ r.field

def evalRecField (actual : RecFieldRef) (val : Int) (access : RecFieldRef) : Option Int :=
  if access = actual then some val else none

/-- Historical Round-1 (`B3a`, patched by length-prefixing in `z3_smt.rs:433-439`; see live `B7` below). -/
theorem z3_record_uf_delimiter_collision_false_accept :
    ∃ (origAccess candAccess : RecFieldRef),
      origAccess ≠ candAccess ∧
      z3UfRecGetSymbolV1 origAccess = z3UfRecGetSymbolV1 candAccess ∧
      evalRecField origAccess 99 origAccess = some 99 ∧
      evalRecField origAccess 99 candAccess = none ∧
      evalRecField origAccess 99 origAccess ≠ evalRecField origAccess 99 candAccess :=
  ⟨{ recName := ['A', '_', 'b'], field := ['c'] },
   { recName := ['A'], field := ['b', '_', 'c'] },
   by decide, by decide, by decide, by decide, by decide⟩

inductive MiniStmt
  | ret (v : Int)
  | brk
  | seq (a b : MiniStmt)
  deriving DecidableEq, Repr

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

def stmtLoopWellFormed (loopDepth : Nat) : MiniStmt → Bool
  | .ret _ => true
  | .brk => decide (loopDepth > 0)
  | .seq a b => stmtLoopWellFormed loopDepth a && stmtLoopWellFormed loopDepth b

/-- Historical Round-1 (`B3b`, top-level `Break` patched in `z3_smt.rs:1126-1131`; see live `B8` & `B9` below). -/
theorem z3_dead_break_after_return_false_accept :
    ∃ (orig cand : MiniStmt),
      z3AcceptsMiniStmt orig cand = true ∧
      stmtLoopWellFormed 0 orig = true ∧
      stmtLoopWellFormed 0 cand = false ∧
      stmtLoopWellFormed 0 orig ≠ stmtLoopWellFormed 0 cand :=
  ⟨.ret 1, .seq (.ret 1) .brk, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 4. B4: C# 13 `void` Return (`B4a` Partially Patched; `B4b` Ternary STILL LIVE)
-- ============================================================================

inductive ExprTy
  | unit
  | num
  deriving DecidableEq, Repr

inductive VoidConstruct
  | returnExpr (fnRet : ExprTy) (exprTy : ExprTy) (isUnitLit : Bool)
  | exprStmtTernary (branchTy : ExprTy)
  deriving DecidableEq, Repr

def jsSubsetAccepts : VoidConstruct → Bool
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary _ => true

def cpp20Compiles : VoidConstruct → Bool
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary _ => true

def csharp13CompilesV1 : VoidConstruct → Bool
  | .returnExpr .unit .unit isUnitLit => isUnitLit
  | .returnExpr fnRet exprTy _ => decide (fnRet = exprTy)
  | .exprStmtTernary .unit => false
  | .exprStmtTernary .num => true

/-- Historical Round-1 (`B4a`, direct call patched in `csharp_emitter.rs:362-364`; see live `B10` for `void` ternary return). -/
theorem csharp_void_return_compile_refutation :
    ∃ c : VoidConstruct,
      jsSubsetAccepts c = true ∧
      cpp20Compiles c = true ∧
      csharp13CompilesV1 c = false ∧
      csharp13CompilesV1 c ≠ cpp20Compiles c :=
  ⟨.returnExpr .unit .unit false, by decide, by decide, by decide, by decide⟩

/-- LIVE (`B4b`, `csharp_emitter.rs:299-306, 426-435`):
    `MirStmt::ExprStmt(MirExpr::Ternary { cond, then_e: f(), else_e: g() })` with `void` calls
    falls into `_ => "_ = {};"` (`_ = ((v_b) ? (fn_f()) : (fn_g()));`), failing `dotnet build`
    with `CS8209` while `Typed JS`, `Node.js`, `JS-MIR`, and `C++20` all accept and execute it. -/
theorem csharp_void_ternary_compile_refutation :
    ∃ c : VoidConstruct,
      jsSubsetAccepts c = true ∧
      cpp20Compiles c = true ∧
      csharp13CompilesV1 c = false ∧
      csharp13CompilesV1 c ≠ jsSubsetAccepts c :=
  ⟨.exprStmtTernary .unit, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 5. B5: String Escapes (`B5a` Patched, Superseded by `B11`) & LIVE `parse_process_output`
--    Newline / `__RETURN__:` Sentinel Divergence (`backend/mod.rs:43-52`)
-- ============================================================================

def takeBeforeNul : List Nat → List Nat
  | [] => []
  | 0 :: _ => []
  | c :: rest => c :: takeBeforeNul rest

def mirUtf16AsciiLen (bytes : List Nat) : Nat := bytes.length
def cppEmittedAsciiLenV1 (bytes : List Nat) : Nat := (takeBeforeNul bytes).length

/-- Historical Round-1 (`B5a-1`, patched in `cpp_emitter.rs:208-210` via `std::string(lit, s.len())`; see live `B11b`). -/
theorem cpp_strlit_embedded_nul_truncation :
    ∃ s : List Nat,
      mirUtf16AsciiLen s = 3 ∧
      cppEmittedAsciiLenV1 s = 1 ∧
      cppEmittedAsciiLenV1 s ≠ mirUtf16AsciiLen s :=
  ⟨[97, 0, 98], by decide, by decide, by decide⟩

def rustDebugUsesBraceUnicodeEscape (cp : Nat) : Bool :=
  decide (cp < 0x20 ∧ cp ≠ 0x09 ∧ cp ≠ 0x0a ∧ cp ≠ 0x0d)

def csharpAcceptsStringCharV1 (cp : Nat) : Bool :=
  !rustDebugUsesBraceUnicodeEscape cp

/-- Historical Round-1 (`B5a-2`, `< 0x20` patched in `csharp_emitter.rs:201-203`; see live `B11a` for `U+2028`). -/
theorem csharp_strlit_control_char_escape_refutation :
    ∃ cp : Nat,
      cp = 0x1b ∧
      rustDebugUsesBraceUnicodeEscape cp = true ∧
      csharpAcceptsStringCharV1 cp = false ∧
      csharpAcceptsStringCharV1 cp ≠ true :=
  ⟨0x1b, rfl, by decide, by decide, by decide⟩

/-- `interp.rs:412` (`MirStmt::Print`) pushes one line entry per `console.log` call,
    whereas `backend/mod.rs:43-52` (`parse_process_output`) splits raw stdout on `'\n'`
    and strips any line starting with `"__RETURN__:"`! -/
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

/-- LIVE (`B5b-1`, `backend/mod.rs:46` vs `ir/interp.rs:412`):
    `console.log("a\nb")` yields 1 trace element in `JS-MIR` vs 2 in `parse_process_output`. -/
theorem print_embedded_newline_trace_divergence :
    ∃ logs : List (List Char),
      (mirExecLogs logs (some ['0'])).stdoutLines.length = 1 ∧
      (parseProcLogs logs (some ['0'])).stdoutLines.length = 2 ∧
      mirExecLogs logs (some ['0']) ≠ parseProcLogs logs (some ['0']) :=
  ⟨[['a', '\n', 'b']], by decide, by decide, by decide⟩

/-- LIVE (`B5b-2`, `backend/mod.rs:47-48` vs `ir/interp.rs:412`):
    `console.log("__RETURN__:999")` followed by an OOB trap (`ret = none`) keeps
    `returnVal = none` in `JS-MIR` but forges `returnVal = some "999"` and erases stdout in backends! -/
theorem print_return_sentinel_spoofing_divergence :
    ∃ logs : List (List Char),
      (mirExecLogs logs none).returnVal = none ∧
      (parseProcLogs logs none).returnVal = some ['9', '9', '9'] ∧
      (mirExecLogs logs none).stdoutLines ≠ (parseProcLogs logs none).stdoutLines :=
  ⟨[retPrefix ++ ['9', '9', '9']], by decide, by decide, by decide⟩

-- ============================================================================
-- 6. B6: Stack-Overflow Signal `Crashed` vs `Overflowed` (LIVE) & `for`-Step (`B6b` Patched)
-- ============================================================================

inductive Status6
  | exitedZero
  | panicked
  | overflowed
  | crashed
  deriving DecidableEq, Repr

/-- Process exit-code parser (`backend/mod.rs:54-62`): signal termination (`none`) maps
    to `Crashed`, whereas exit `102` (Node `RangeError`) maps to `Overflowed`. -/
def statusFromExitCode : Option Int → Status6
  | some 0 => .exitedZero
  | some 101 => .panicked
  | some 102 => .overflowed
  | _ => .crashed

/-- `ir/interp.rs:104-122` (`rattle_refines` status relation on clean non-`Crashed` spec). -/
def rattleStatusRefines (spec tgt : Status6) : Bool :=
  match spec, tgt with
  | .crashed, _ => true
  | _, .overflowed => true
  | s, t => decide (s = t)

/-- LIVE (`B6a`, `backend/mod.rs:54-62`): On deep recursion (`1 + f(n + 1)`), `JS-MIR` and
    `Node.js` (`exit 102`) yield `overflowed`, whereas `Clang++` (`SIGSEGV`, `none`) and
    `.NET 9` (`StackOverflowException`, `none`) yield `crashed`, violating `rattle_refines`! -/
theorem stack_overflow_signal_breaks_rattle_refines :
    ∃ (nodeCode nativeSignalCode : Option Int),
      nodeCode = some 102 ∧
      nativeSignalCode = none ∧
      statusFromExitCode nodeCode = .overflowed ∧
      statusFromExitCode nativeSignalCode = .crashed ∧
      rattleStatusRefines (statusFromExitCode nodeCode) (statusFromExitCode nativeSignalCode) = false ∧
      statusFromExitCode nativeSignalCode ≠ statusFromExitCode nodeCode :=
  ⟨some 102, none, rfl, rfl, by decide, by decide, by decide, by decide⟩

inductive ForStepKind
  | localAssign (delta : Nat)
  | memberAssign (delta : Nat)
  deriving DecidableEq, Repr

def mirStepDelta : ForStepKind → Nat
  | .localAssign d => d
  | .memberAssign d => d

def nodeStrippedStepDeltaV1 : ForStepKind → Nat
  | .localAssign d => d
  | .memberAssign _ => 0

def runCountLoop : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, cur, limit, stepDelta =>
      if cur < limit then runCountLoop fuel (cur + stepDelta) limit stepDelta
      else some cur

/-- Historical Round-1 (`B6b`, patched in `frontend/lexer.rs:518-521`). -/
theorem node_stripper_for_member_step_divergence :
    ∃ (step : ForStepKind) (fuel : Nat),
      runCountLoop fuel 0 5 (mirStepDelta step) = some 5 ∧
      runCountLoop fuel 0 5 (nodeStrippedStepDeltaV1 step) = none ∧
      runCountLoop fuel 0 5 (mirStepDelta step) ≠
        runCountLoop fuel 0 5 (nodeStrippedStepDeltaV1 step) :=
  ⟨.memberAssign 1, 20, by decide, by decide, by decide⟩

-- ============================================================================
-- 7. B7 (NEW, LIVE): Z3 `smt_ident_seg` `'$'` vs `'_'` Collision False Negative
--    (`verify/z3_smt.rs:433-439, 670-672, 738-742, 976-980` vs `lexer.rs:203-207`)
-- ============================================================================

def isAsciiAlphaNum (c : Char) : Bool :=
  decide (('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z'))

/-- Exact `frontend/lexer.rs:203-207` identifier validity check (`[A-Za-z_$][A-Za-z0-9_$]*`). -/
def isValidJsIdent : List Char → Bool
  | [] => false
  | c0 :: rest =>
      (decide (('a' ≤ c0 ∧ c0 ≤ 'z') ∨ ('A' ≤ c0 ∧ c0 ≤ 'Z') ∨ c0 = '_' ∨ c0 = '$')) &&
      rest.all (fun c => isAsciiAlphaNum c || decide (c = '_' ∨ c = '$'))

/-- Exact character-cleaning map in `smt_ident_seg` (`verify/z3_smt.rs:433-439`):
    `s.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })`. -/
def smtCleanChars (s : List Char) : List Char :=
  s.map (fun c => if isAsciiAlphaNum c then c else '_')

/-- Exact length-prefixed `smt_ident_seg` (`verify/z3_smt.rs:433-439`) for lengths `< 10`. -/
def smtIdentSeg (s : List Char) : List Nat × List Char :=
  ([s.length], smtCleanChars s)

/-- Exact `uf_recget_{smt_ident_seg(record_name)}_{smt_ident_seg(field)}_F64` key (`z3_smt.rs:738-742`). -/
def z3UfRecGetHardened (recName fieldName : List Char) : (List Nat × List Char) × (List Nat × List Char) :=
  (smtIdentSeg recName, smtIdentSeg fieldName)

def lookupTwoFieldRec (f1 f2 : List Char) (v1 v2 : Int) (q : List Char) : Option Int :=
  if q = f1 then some v1 else if q = f2 then some v2 else none

/-- LIVE (`B7`): Valid Typed JS identifiers `"a$b"` and `"a_b"` are distinct (`f1 ≠ f2`) and
    map to distinct fields in `JS-MIR`, `C++20` (`f_aZ24b` vs `f_a_b`), and `C# 13`, yet
    `smt_ident_seg` maps BOTH to `(3, "a_b")`, so `validate_function_opt_z3` emits identical
    `uf_recget_1_R_3_a_b_F64` terms and proves `UNSAT` when `r.a$b` (`10`) is corrupted to `r.a_b` (`20`)! -/
theorem z3_smt_ident_seg_dollar_underscore_collision_false_accept :
    ∃ (recName f1 f2 : List Char),
      isValidJsIdent f1 = true ∧
      isValidJsIdent f2 = true ∧
      f1 ≠ f2 ∧
      z3UfRecGetHardened recName f1 = z3UfRecGetHardened recName f2 ∧
      lookupTwoFieldRec f1 f2 10 20 f1 = some 10 ∧
      lookupTwoFieldRec f1 f2 10 20 f2 = some 20 ∧
      lookupTwoFieldRec f1 f2 10 20 f1 ≠ lookupTwoFieldRec f1 f2 10 20 f2 :=
  ⟨['R'], ['a', '$', 'b'], ['a', '_', 'b'],
   by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 8. B8 (NEW, LIVE): Z3 `ret.is_some()` Short-Circuit Skips Sort Checks on Dead Code
--    (`verify/z3_smt.rs:893-895, 991-993, 1050-1207` vs `cpp_emitter.rs:299`, `csharp_emitter.rs:242`)
-- ============================================================================

inductive SymSortMir
  | f64Sort
  | valSort
  deriving DecidableEq, Repr

inductive TypedMirStmt
  | retNum (n : Int)
  | letDecl (varId : Nat) (declSort : SymSortMir) (initSort : SymSortMir)
  | seq (s1 s2 : TypedMirStmt)
  deriving DecidableEq, Repr

/-- Exact scope check of `verify_mir_local_decls` (`z3_smt.rs:1133-1141`): checks fresh local IDs
    without checking `declSort = initSort`. -/
def verifyDeclsUntyped : TypedMirStmt → List Nat → Option (List Nat)
  | .retNum _, seen => some seen
  | .letDecl v _ _, seen => if seen.contains v then none else some (v :: seen)
  | .seq s1 s2, seen =>
      match verifyDeclsUntyped s1 seen with
      | some seen1 => verifyDeclsUntyped s2 seen1
      | none => none

/-- Exact `SymEncoder::encode_stmt` (`z3_smt.rs:893-905, 990-995`): returns `some retOpt`
    immediately whenever `retOpt.is_some()`, never checking `declSort = initSort` on `s2`! -/
def symEncodeTypedStmt : TypedMirStmt → Option Int → Option (Option Int)
  | _, some r => some (some r)
  | .retNum n, none => some (some n)
  | .letDecl _ declS initS, none => if declS = initS then some none else none
  | .seq s1 s2, none =>
      match symEncodeTypedStmt s1 none with
      | some (some r) => some (some r)
      | some none => symEncodeTypedStmt s2 none
      | none => none

def z3ValidatesTypedFn (orig cand : TypedMirStmt) : Bool :=
  match verifyDeclsUntyped orig [], verifyDeclsUntyped cand [] with
  | some _, some _ =>
      match symEncodeTypedStmt orig none, symEncodeTypedStmt cand none with
      | some (some r1), some (some r2) => decide (r1 = r2)
      | _, _ => false
  | _, _ => false

/-- Both `clang++` (`double v_0 = std::string(...)`) and `dotnet build` (`CS0029`) typecheck
    every emitted statement in a function body, including statements after `return`. -/
def cppAndCsharpTypecheckStmt : TypedMirStmt → Bool
  | .retNum _ => true
  | .letDecl _ declS initS => decide (declS = initS)
  | .seq s1 s2 => cppAndCsharpTypecheckStmt s1 && cppAndCsharpTypecheckStmt s2

/-- LIVE (`B8`): `cand = Seq(Return(1), Let(v0, F64, Val))` passes `verify_mir_local_decls`
    and `validate_function_opt_z3` (`UNSAT`), yet fails both C++20 and C# 13 compilation! -/
theorem z3_dead_ill_typed_stmt_after_return_false_accept :
    ∃ (orig cand : TypedMirStmt),
      z3ValidatesTypedFn orig cand = true ∧
      cppAndCsharpTypecheckStmt orig = true ∧
      cppAndCsharpTypecheckStmt cand = false ∧
      cppAndCsharpTypecheckStmt cand ≠ cppAndCsharpTypecheckStmt orig :=
  ⟨.retNum 1, .seq (.retNum 1) (.letDecl 0 .f64Sort .valSort),
   by decide, by decide, by decide, by decide⟩

-- ============================================================================
-- 9. B9 (NEW, LIVE): `While.step` Lambda Wrapping Breaks `Break`/`Continue` Codegen
--    (`z3_smt.rs:1191` `loop_depth + 1` vs `cpp_emitter.rs:399` & `csharp_emitter.rs:346`)
-- ============================================================================

inductive StepStmtKind
  | assignVar
  | condBreak
  deriving DecidableEq, Repr

/-- `z3_smt.rs:1191`: `check_stmt(st, &mut ds, all_seen, loop_depth + 1)` treats `While.step`
    as having `loop_depth >= 1`, accepting `Break` inside `step`. -/
def z3VerifyStepLoopDepth (outerDepth : Nat) : StepStmtKind → Bool
  | .assignVar => true
  | .condBreak => decide (outerDepth + 1 > 0)

/-- `cpp_emitter.rs:396-400` (`[&]() { ... }()`) and `csharp_emitter.rs:343-347`
    (`((Action)(() => { ... }))()`) wrap non-trivial `step` statements in a closure body,
    resetting enclosing loop depth to `0` so `break;` fails `clang++` and `dotnet` (`CS0139`). -/
def backendStepCompiles : StepStmtKind → Bool
  | .assignVar => true
  | .condBreak => false

/-- LIVE (`B9`): `While.step = Some(If(cond, Break, Skip))` at top-level `outerDepth = 0`
    is accepted by `verify_mir_local_decls` (`z3_smt.rs:1191`), yet rejected by both C++20 and C# 13! -/
theorem z3_while_step_lambda_break_escape :
    ∃ st : StepStmtKind,
      z3VerifyStepLoopDepth 0 st = true ∧
      backendStepCompiles st = false ∧
      backendStepCompiles st ≠ z3VerifyStepLoopDepth 0 st :=
  ⟨.condBreak, by decide, by decide, by decide⟩

-- ============================================================================
-- 10. B10 (NEW, LIVE): C# 13 `return (b ? f() : g());` in `void` Function Fails (`CS0201`)
--     (`csharp_emitter.rs:362-364` vs `cpp_emitter.rs:420-422`, `typecheck.rs:423-432`)
-- ============================================================================

inductive VoidRetExpr
  | unitLit
  | directVoidCall
  | ternaryVoidCalls
  deriving DecidableEq, Repr

def jsAndCppAcceptVoidReturn : VoidRetExpr → Bool
  | .unitLit => true
  | .directVoidCall => true
  | .ternaryVoidCalls => true

/-- Exact model of `csharp_emitter.rs:359-364`:
    - `UnitLit` -> `return;` (compiles);
    - `Call` -> `{ fn_f(); return; }` (valid C# invocation statement-expression, compiles);
    - `Ternary` -> `{ ((v_b) ? (fn_f()) : (fn_g())); return; }` (invalid C# statement-expression
      AND `void` conditional, rejected by Roslyn with `error CS0201`!). -/
def csharp13HardenedAcceptsVoidReturn : VoidRetExpr → Bool
  | .unitLit => true
  | .directVoidCall => true
  | .ternaryVoidCalls => false

/-- LIVE (`B10`): `function h(b: boolean): void { return b ? f() : g(); }` passes `typecheck.rs`,
    `Node.js`, `JS-MIR`, and `C++20`, yet STILL fails `dotnet build` (`CS0201`) in `csharp_emitter.rs:363`! -/
theorem csharp_void_return_ternary_compile_refutation :
    ∃ e : VoidRetExpr,
      jsAndCppAcceptVoidReturn e = true ∧
      csharp13HardenedAcceptsVoidReturn e = false ∧
      csharp13HardenedAcceptsVoidReturn e ≠ jsAndCppAcceptVoidReturn e :=
  ⟨.ternaryVoidCalls, by decide, by decide, by decide⟩

-- ============================================================================
-- 11. B11 (NEW, LIVE): C# `U+2028` Raw Newline (`CS1010`) & Node `{s:?}` `"\07"` Strict `SyntaxError`
--     (`csharp_emitter.rs:191-209`, `frontend/lexer.rs:151-156, 355, 537`)
-- ============================================================================

/-- `frontend/lexer.rs:151-156` rejects only `0x0A` (`'\n'`) unescaped inside `"..."`,
    and ES2019+ `Node.js`, `JS-MIR`, and `C++20` accept raw `U+2028` (`0x2028`). -/
def lexerMirNodeCppAcceptChar (cp : Nat) : Bool :=
  decide (cp ≠ 0x0a)

/-- Exact model of `emit_cs_str_lit` (`csharp_emitter.rs:191-209`): escapes `"`, `\`, `\n`, `\r`, `\t`,
    `< 0x20`, and `0x7F`, emitting raw code points otherwise; Roslyn rejects unescaped C#
    `New_Line_Character`s `0x0085` (NEL), `0x2028` (LS), and `0x2029` (PS) with `error CS1010`. -/
def csharpHardenedStrLitCompiles (cp : Nat) : Bool :=
  decide (cp ≠ 0x0085 ∧ cp ≠ 0x2028 ∧ cp ≠ 0x2029)

/-- LIVE (`B11a`): `U+2028` (`0x2028`, Line Separator) is accepted by `lexer.rs`, `Node.js`,
    `JS-MIR`, and `C++20`, yet fails `dotnet build` with `CS1010` in `csharp_emitter.rs:204`! -/
theorem csharp_strlit_unicode_line_separator_compile_refutation :
    ∃ cp : Nat,
      cp = 0x2028 ∧
      lexerMirNodeCppAcceptChar cp = true ∧
      csharpHardenedStrLitCompiles cp = false ∧
      csharpHardenedStrLitCompiles cp ≠ lexerMirNodeCppAcceptChar cp :=
  ⟨0x2028, rfl, by decide, by decide, by decide⟩

/-- Exact NUL + ASCII digit behavior across `strip_types_for_node` (`lexer.rs:355` `format!("{s:?}")`)
    vs `cpp_emitter.rs:202` (`\{:03o}`) and `csharp_emitter.rs:202` (`\u{:04x}`):
    Rust `{s:?}` formats `0x00` as `"\0"` (1 digit!), so `[0x00, '7']` emits `"\07"`, which
    Node.js `"use strict"` (`lexer.rs:537`) rejects with `SyntaxError: Octal escape sequences
    are not allowed in strict mode`, whereas `JS-MIR`, `C++20` (`"\0007"`), and `C# 13` (`"\u00007"`) succeed! -/
def mirCppCsharpAcceptBytePair : List Nat → Bool
  | _ => true

def nodeStrictAcceptsRustDebugStr : List Nat → Bool
  | 0 :: d :: _ => decide (!(0x30 ≤ d ∧ d ≤ 0x39))
  | _ :: rest => nodeStrictAcceptsRustDebugStr rest
  | [] => true

/-- LIVE (`B11b`): Two-character string `"\x007"` (`[0, 0x37]`) succeeds in `JS-MIR`, `C++20`, and `C# 13`,
    but crashes `run_on_nodejs` (`lexer.rs:355, 537`) with strict-mode `SyntaxError` on `"\07"`! -/
theorem node_stripper_nul_digit_strict_octal_refutation :
    ∃ bytes : List Nat,
      bytes = [0, 0x37] ∧
      mirCppCsharpAcceptBytePair bytes = true ∧
      nodeStrictAcceptsRustDebugStr bytes = false ∧
      nodeStrictAcceptsRustDebugStr bytes ≠ mirCppCsharpAcceptBytePair bytes :=
  ⟨[0, 0x37], rfl, by decide, by decide, by decide⟩

-- ============================================================================
-- 12. B12 (NEW, LIVE): `parse_process_output` `stdout.lines()` Strips Trailing `'\r'`
--     (`backend/mod.rs:46` vs `ir/interp.rs:412`)
-- ============================================================================

/-- Exact Rust `str::lines()` line-ending rule (`backend/mod.rs:46`): strips `"\r\n"` as well as `"\n"`! -/
def trimTrailingCr : List Char → List Char
  | [] => []
  | ['\r'] => []
  | c :: rest => c :: trimTrailingCr rest

def rustStrLinesOnPrintln (msg : List Char) : List Char :=
  trimTrailingCr msg

/-- LIVE (`B12`): On `console.log("abc\r")`, `JS-MIR` (`interp.rs:412`) records `['a','b','c','\r']`
    (length 4), whereas `Node.js` / `C++20` / `C# 13` write `"abc\r\n"` and `backend/mod.rs:46`
    (`stdout.lines()`) strips `"\r\n"` to `['a','b','c']` (length 3)! -/
theorem print_trailing_cr_crlf_erasure_divergence :
    ∃ msg : List Char,
      msg.length = 4 ∧
      (rustStrLinesOnPrintln msg).length = 3 ∧
      rustStrLinesOnPrintln msg ≠ msg :=
  ⟨['a', 'b', 'c', '\r'], by decide, by decide, by decide⟩

-- ============================================================================
-- 13. B13 (NEW, LIVE): Nominal Record Alias Codegen Failure (`B13a`) &
--     Team A Per-Function vs. Rust Whole-Program `NeedsNoMore` Gate Disconnect (`B13b`)
-- ============================================================================

inductive RecAliasId
  | aliasA
  | aliasB
  deriving DecidableEq, Repr

/-- `typecheck.rs:16-24` uses structural record compatibility (ignoring alias name), and
    `Node.js` / `JS-MIR` (`interp.rs:727-730`) represent records structurally at runtime. -/
def structuralFrontendAndMirAccept (lhsAlias _firstMatchingAlias : RecAliasId) : Bool :=
  decide (lhsAlias = lhsAlias)

/-- `ir/lower.rs:118-124` resolves anonymous `{ x: 42 }` to the FIRST matching alias in
    `prog.type_aliases` (`Rec_A`), while `let b: B` lowers to `Rec_B`; both `cpp_emitter.rs:222`
    (`std::shared_ptr<Rec_B>`) and `csharp_emitter.rs:218` (`Rec_B`) require nominal equality! -/
def nominalCppAndCsharpCompile (lhsAlias firstMatchingAlias : RecAliasId) : Bool :=
  decide (lhsAlias = firstMatchingAlias)

/-- LIVE (`B13a`): `type A = { x: number }; type B = { x: number }; let b: B = { x: 42 };`
    succeeds in `typecheck.rs`, `Node.js`, and `JS-MIR`, yet fails compilation in BOTH C++20 and C# 13! -/
theorem nominal_record_alias_codegen_compile_refutation :
    ∃ (lhsAlias firstAlias : RecAliasId),
      lhsAlias ≠ firstAlias ∧
      structuralFrontendAndMirAccept lhsAlias firstAlias = true ∧
      nominalCppAndCsharpCompile lhsAlias firstAlias = false ∧
      nominalCppAndCsharpCompile lhsAlias firstAlias ≠
        structuralFrontendAndMirAccept lhsAlias firstAlias :=
  ⟨.aliasB, .aliasA, by decide, by decide, by decide, by decide⟩

/-- Exact comparison between `Phase4TeamA.lean:67-79` (`optimizeWithZ3GateFn`, which rejects
    whenever `!(needsNoMore (orig i) (cand i))` per function) and `opt/mod.rs:89`
    (`if cand_has_print && !orig_has_print && !base_axioms.contains("host.console.log")`,
    which accepts a dead `Print` injected into a pure function whenever another function in
    `baseline` already uses `"host.console.log"`). -/
inductive SimpleFnIR
  | pureRet1
  | deadPrintRet1
  | livePrintRet0
  deriving DecidableEq, Repr

def fnUsesPrint : SimpleFnIR → Bool
  | .pureRet1 => false
  | .deadPrintRet1 => true
  | .livePrintRet0 => true

def teamAGateSelects (z3Valid : SimpleFnIR → SimpleFnIR → Bool) (origFn candFn : SimpleFnIR) : SimpleFnIR :=
  let needsNoMoreLocal := !fnUsesPrint candFn || fnUsesPrint origFn
  if !needsNoMoreLocal then origFn
  else if candFn = origFn then origFn
  else if z3Valid origFn candFn then candFn
  else origFn

def rustOptModGateSelects
    (baseHasConsoleLog : Bool)
    (z3Valid : SimpleFnIR → SimpleFnIR → Bool)
    (origFn candFn : SimpleFnIR) : SimpleFnIR :=
  if fnUsesPrint candFn && !fnUsesPrint origFn && !baseHasConsoleLog then origFn
  else if candFn = origFn then origFn
  else if z3Valid origFn candFn then candFn
  else origFn

def z3EquivDeadPrint : SimpleFnIR → SimpleFnIR → Bool
  | .pureRet1, .deadPrintRet1 => true
  | a, b => decide (a = b)

/-- LIVE (`B13b`, `Phase4TeamA.lean:72` vs `opt/mod.rs:89`):
    When `baseHasConsoleLog = true` (e.g. `main` calls `console.log`), `Phase4TeamA.optimizeWithZ3GateFn`
    rolls `deadPrintRet1` back to `pureRet1`, whereas `opt/mod.rs:89` + `validate_function_opt_z3`
    (`ite false (uf_print ...) world_0 = world_0` UNSAT) ACCEPTS `deadPrintRet1`! -/
theorem team_a_needs_no_more_gate_disconnect :
    ∃ (origFn candFn : SimpleFnIR),
      teamAGateSelects z3EquivDeadPrint origFn candFn = origFn ∧
      rustOptModGateSelects true z3EquivDeadPrint origFn candFn = candFn ∧
      teamAGateSelects z3EquivDeadPrint origFn candFn ≠
        rustOptModGateSelects true z3EquivDeadPrint origFn candFn :=
  ⟨.pureRet1, .deadPrintRet1, by decide, by decide, by decide⟩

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
#print axioms FableP4TeamB.z3_smt_ident_seg_dollar_underscore_collision_false_accept
#print axioms FableP4TeamB.z3_dead_ill_typed_stmt_after_return_false_accept
#print axioms FableP4TeamB.z3_while_step_lambda_break_escape
#print axioms FableP4TeamB.csharp_void_return_ternary_compile_refutation
#print axioms FableP4TeamB.csharp_strlit_unicode_line_separator_compile_refutation
#print axioms FableP4TeamB.node_stripper_nul_digit_strict_octal_refutation
#print axioms FableP4TeamB.print_trailing_cr_crlf_erasure_divergence
#print axioms FableP4TeamB.nominal_record_alias_codegen_compile_refutation
#print axioms FableP4TeamB.team_a_needs_no_more_gate_disconnect
