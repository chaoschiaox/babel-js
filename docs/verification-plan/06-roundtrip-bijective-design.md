# Phase 6: Byte-Identical `JS ↔ C++20 / C# 13` Round-Trip Conversion & Lean 4 + Rattle/AnTT Verification Plan

**Date:** 2026-12-21  
**Focus:** Lossless byte-identical bidirectional conversion (`JS → C++20 → JS` and `JS → C# 13 → JS`) verified by Core Lean 4, AnTT Dual-Kernel Cubical Type Theory, 4-Gate Z3 Meta-Verification, Zero-Shared-Code Rattle `Door::exchange` Firewall, and Dual-Agent `fable` A/B Red-Teaming

---

## 1. Fundamental Investigation: Why Round-Trip Compilation Requires a Coupled Bidirectional Lens

Converting an arbitrary Typed JavaScript file $S_{\text{js}} \in \Sigma^*$ into optimized freestanding C++20 (`clang++ -std=c++20 -O2 -Wall -Wextra -Werror`) and C# 13 (`.NET 9`) while recovering $S_{\text{js}}$ **byte-for-byte** (`[u8] == [u8]`) faces two mathematical obstacles:

1. **Lexical & Trivia Projection:** Comments (`//`, `/* */`), blank lines, indentation, UTF-8 BOM (`0xEF 0xBB 0xBF`), LF (`\n`) vs. CRLF (`\r\n`) line endings, numeric spellings (`1e5` vs. `100000` vs. `-0.0`), and `const` vs. `let` keywords are projected onto canonical IR nodes during parsing.
2. **Semantic Optimization Many-to-One Projection:** Verified optimization passes (`const_fold`, `algebraic_simplify`, `inline_small`, backward-liveness `dce`, and closure conversion) map distinct source ASTs—such as `(10 + 20) * 3`, `30 * 3`, and `90`—onto the same optimized `JS-MIR` expression `NumLit(90.0)`.

### Why Naive "Stash Raw JS in a Comment" Fails Formal Verification
If a converter merely appended `// @raw-js: <base64(S_js)>` to the `.cpp`/`.cs` file and had `reverse` decode the comment while ignoring the live C++20/C# 13 code, **any edit or corruption of the live C++20/C# 13 code** (for example mutating `return (142.0);` to `return (999.0);`, or replacing the entire C++ body with `int main() { return 0; }`) would still silently reverse to the original `S_js`. That breaks semantic coupling (**Shadow-Comment Desync**, Rattle `HC_03`/`HC_04`).

---

## 2. The Coupled Bidirectional Lens + Live `JS-MIR` Decompiler Architecture

Following bidirectional lens decomposition $\Phi : S_{\text{js}} \xrightarrow{\sim} (T_{\text{live}}, \Delta_{\text{compact}})$ paired with Rattle's `compiler/encoding/src/compact.rt` prefix-noninterfering codec and `bootstrap/recheck` dual-oracle lock:

```text
Typed JS Bytes (S_js: &[u8])
   │
   ├──► [1] Lossless CST Lexer: S_js = Trivia_0 · Tok_0 · Trivia_1 · ... · Trivia_N
   │
   ├──► [2] Frontend + Z3-Gated Optimizer -> M_opt: MirProgram
   │          │
   │          ├─► emit_cpp_program(M_opt)    ──► T_cpp (Live Freestanding C++20)
   │          └─► emit_csharp_program(M_opt) ──► T_cs  (Live Self-Contained C# 13)
   │
   └──► [3] MIR-Pool-Coupled Rattle `compact.rt` Complement (Δ):
              • Identifiers in M_opt  -> OP_IDENT_POOL_REF + compact_u32(pool_idx)
              • Float64 bits in M_opt -> OP_NUM_POOL_REF   + compact_u32(pool_idx)
              • Strings in M_opt      -> OP_STR_POOL_REF   + compact_u32(pool_idx)
              • Keywords/operators    -> 1-byte canonical opcodes (0x01..0x2F)
              • Trivia & pre-fold cst -> compact.rt length-framed slices
              • Sealed by RoundtripSealInputs SHA-256 over (sha256(S_js), sha256(T_live), tier, axioms, eol, bom)
```

### Reverse Direction (`reverse_cpp_to_js` & `reverse_csharp_to_js` — Zero Blind Comment Trust)
1. **Independent Footer Split & Canonical Hex Validation:** Splits `(T_live, Footer)`, rejecting missing/duplicate footers, non-lowercase hex, or trailing tokens.
2. **Genuine Live Target Decompilation (`parse_emitted_cpp_to_mir` / `parse_emitted_csharp_to_mir`):** Parses the **live C++20 structs, prototypes, functions, statements, and expressions** (or **live C# 13 classes and static methods**) directly back into `M_recovered: MirProgram` without reading the footer (`parse_emitted_cpp_to_mir(emit_cpp(M)) = Ok(M)`).
3. **Pool-Coupled CST Reconstruction:** Extracts `(ident_pool, num_bits_pool, str_pool)` **from `M_recovered`** and decodes the `BJR1` `compact.rt` stream against those pools to reconstruct `S_recovered: Vec<u8>`.
4. **Mandatory Forward Re-Emission & Seal Lock (`PutGet` + `GetPut`):** Re-compiles `S_recovered` forward under the declared `opt_tier` to `(M_re, T_re_live)` and asserts:
   - `M_re == M_recovered` (under bit-exact IEEE-754 `MirProgram` `Eq`, distinguishing `-0.0` from `+0.0`),
   - `T_re_live == T_live` (**100% byte-for-byte equality of the live C++20 / C# 13 executable code**),
### Symmetric Target-Origin Direction (`C++20 -> JS -> C++20` & `C# 13 -> JS -> C# 13` — `BJC1` / `BJN1`)
5. **Coupled Target-Origin CST Lens (`convert_cpp_to_js_roundtrip` / `reverse_js_to_cpp` & `convert_csharp_to_js_roundtrip` / `reverse_js_to_csharp`):**
   - Partitions arbitrary valid C++20 (`S_cpp: &[u8]`) or C# 13 (`S_cs: &[u8]`) source bytes — including UTF-8 BOM (`0xEF 0xBB 0xBF`), CRLF (`\r\n`) or LF (`\n`), comments, and closure/record lowering — via `lex_target_lossless_cst`, decompiles live target code into canonical typechecked Typed JS (`T_js_live`), couples C++20/C# 13 symbols (`fn_*`, `Rec_*`, `f_*`, `p_*`, `v_*`) and literals directly to `MirCoupledPools::from_target_coupled_mir(&M_js_live)` in `BJC1` (`origin-cpp20`) / `BJN1` (`origin-csharp13`), and hard-gates `recovered_cpp == S_cpp` and `recovered_cs == S_cs` (`[u8] == [u8]`) across converter self-gates, `VerifierDoor::verify_target_origin_roundtrip_pair`, `make verify`, CI, and `deploy/verify-release.sh`.

---

## 3. Complete Conversion Lean 4 + AnTT + Rattle Formal Verification Plan (`Phase 0` – `Phase 6`)

| Phase | Conversion / Compiler Layer | Core Lean 4 Module (`0 sorry`s) | Dual-Agent `fable` A/B Lean Suite (`docs/verification-plan/ab-duel/`) | Live Automated Gate |
|---|---|---|---|---|
| **Phase 0** | Core IR, Constant Folding & Backward-Liveness DCE | `demo/{ConstFold,BugDemo,TestSuite}.lean`, `phase0-implementation/{Complete,DCE-Complete}.lean` | `Phase0TeamA.lean` vs. `Phase0TeamB.lean` | `phase0` + Z3 `Z3_T01`/`Z3_T02`/`Z3_T04` |
| **Phase 1** | Typed JS Frontend, Closure Conversion & Inlining | `phase5-verification/JsMirRefinement.lean` (§1) | `Phase1TeamA.lean` vs. `Phase1TeamB.lean` | `phase1` + Z3 `Z3_T05` |
| **Phase 2** | Monotonic `BlockId` Heap, Bounds-Checked Arrays, Records & GC | `phase5-verification/JsMirRefinement.lean` (§2) | `Phase2TeamA.lean` vs. `Phase2TeamB.lean` | `phase2` + Z3 `Z3_T06` + GC isomorphism |
| **Phase 3** | Structured Loops, `ToInt32` Bitwise & Floyd-Hoare Loop VCs | `phase5-verification/JsMirRefinement.lean` (§3 `bv_decide`) | `Phase3TeamA.lean` vs. `Phase3TeamB.lean` | `phase3` + Z3 `Z3_T03`/`Z3_T07` |
| **Phase 4** | Freestanding C++20 & C# 13 Codegen + Z3 Advice/Fallback Gate | `phase5-verification/JsMirRefinement.lean` (§4) | `Phase4TeamA.lean` vs. `Phase4TeamB.lean` | `phase4` + Z3 `Z3_T10`/`Z3_T12` + `clang++`/`dotnet` |
| **Phase 5** | 4-Way Refinement, Rattle `IsCompiledFrom`, `ids.rt`, `.verdict.axioms`, `recheck` | `phase5-verification/JsMirRefinement.lean` (§4) | `Phase5TeamA.lean` vs. `Phase5TeamB.lean` | `phase5` + `12/12` Z3 + `12/12` mutants |
| **Phase 6** | **Byte-Identical `JS ↔ C++20 / C# 13` Round-Trip + Rattle 8-Stage `Door::exchange` Pipeline** | `phase6-roundtrip/RoundtripBijection.lean` + AnTT `antt-roundtrip/RoundtripProof.antt` | `Phase6TeamA.lean` vs. `Phase6TeamB.lean` | `phase6` + `babel_js_roundtrip_verify` (`CV-1..CV-8`, `RT_Z01..RT_Z12`, `STATEMENT-FAULTS GREEN`, `antt` + `antt-core`) |

---

## 4. Eight-Stage Rattle Formal Verification Pipeline (`sources/roundtrip-verify/` & `rattle_roundtrip.rs`)

1. **`RV-RT-1` (`AnTT` `invisible-characters` Gate):** Zero-shared-code byte scanner rejecting Trojan-Source bidi controls (`CVE-2021-42574`), zero-width format characters, Private-Use codepoints, and non-ASCII live identifiers across JS, C++20, and C# 13.
2. **`RV-RT-2` (`Rattle` `encoding/src/compact.rt` Canonical Bijective Codec):** Verifies 1-byte (`< 255`) / 5-byte (`>= 255`) canonical varints, rejecting overlong `0xFF + <255` frames and trailing bytes.
3. **`RV-RT-3` (`AnTT` `"The Net"` Independent Outline, Strict Dyck Pushdown & Coverage Floor):** Independently lexes JS, C++20, and C# 13 to enforce balanced `() [] {}` pushdown stacks and verify every top-level JS `function` and `type` record is materialized in live C++20 and C# 13 (`NonVacuousProgress` against identity/stub converters).
4. **`RV-RT-4` (`AnTT` `paste-back` Bidirectional & Cross-Target Commuting Diamond):** Verifies `JS -> C++20 -> JS` byte identity, `JS -> C# 13 -> JS` byte identity, C++20/C# 13 re-emission idempotence, and `JS -> C# 13 -> JS -> C++20 == JS -> C++20` byte equality, plus live `clang++` and `dotnet` execution of the round-trip `.cpp`/`.cs` files.
5. **`RV-RT-5` (`AnTT` `second-reading` LF/CRLF/BOM Invariance + `ids.rt` `ClaimsOriginTable` + Brent $O(1)$ Cycle Termination + `RoundtripSealInputs` SHA-256):** Verifies byte-exact round-trip across LF, CRLF (`\r\n`), UTF-8 BOM (`0xEF 0xBB 0xBF`), and comment/folded-expression edge cases.
6. **`RV-RT-6` (`.verdict.axioms` Manifest & Corpus SHA-256 Immutability Recheck):** Re-hashes all on-disk `.js` sample files before and after verification.
7. **`RV-RT-7` (4-Gate Non-Vacuous Z3 Meta-Verification `RT_Z01`–`RT_Z12`):** Every theorem passes `Q1` (`UNSAT` + complete unsat core), `Q2` (per-branch `SAT`), `Q3` (`LHS != RHS` + `¬Conclusion == SAT` witness), and `Q4` (live Rust `VerifierDoor` coupling).
8. **`RV-RT-8` (`AnTT` `statement-faults` `VF_01..VF_12` × `HC_01..HC_12` Cross-Matrix + Live `AnTT` `antt` & `antt-core` Dual-Kernel Proof Check):** Proves `# control = 0` false rejections, `12/12` hostile converters rejected (`LOUD = 0`), `12/12` verifier faults witnessed (`NOW SEEN BY NOBODY = 0`), and checks `docs/verification-plan/antt-roundtrip/RoundtripProof.antt` in both `antt-judge` and `antt-proved`.
