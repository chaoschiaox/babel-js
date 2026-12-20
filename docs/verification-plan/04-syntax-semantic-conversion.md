# Syntax-to-Semantic Conversion & Multi-Target Source Emission

**Date:** 2026-12-20  
**Focus:** Bridging JavaScript concrete syntax → `JS-MIR` semantics → C++20 & C# 13 concrete source text truthfully

---

## 1. The Two Syntax Boundaries in a Source-Emitting Compiler

Unlike a traditional native compiler (which ends at binary machine bytes modeled by an ISA specification like Sail or Rattle's `x86-model`), a verified **JavaScript-to-C++/C# compiler** crosses **two concrete-syntax boundaries**:

```text
Typed JS Text (.js)
    │  Boundary A: Lexing + Parsing + Type/Subset Checking
    ▼
Structured JS-MIR (Mechanized Semantics)
    │  Verified Optimizations + Z3 Per-Function Translation Validation
    ▼
Optimized JS-MIR
    │  Boundary B: Structured Pretty-Printing (`emit_cpp` / `emit_csharp`)
    ▼
C++20 (.cpp) / C# 13 (.cs) ──► Host Compilers (`clang++` / `dotnet`) ──► Executables
```

### Ground Truth from the 2024–2026 Literature (`docs/raw/formal-verification/`)
- **Lexing & parsing:** Verified lexer/parser generators exist (`Coqlex` 2024, `ZipLex` CAV 2026 invertible token lexing/printing, `Verified Earley` ITP 2024, CompCert's ESOP 2012 `MenhirLib` LR(1) validator, CakeML's POPL 2014 PEG parser, `VUPER` CCS 2026, and Rattle's `compiler/syntax` parser proved against `specs/Grammar.antt`), **but no verified ECMAScript parser exists**.
- **Target semantics & pretty-printing:** **No mechanized full C++20/C++23 or C# 13 semantics and no verified C++ or C# pretty-printer with a parse-print round-trip theorem exists** (`CoreC++` and Ramananandro et al. cover object-model fragments only; C# has paper-level fragments only; LLVM does **not** have C++ or C# codegen backends).

---

## 2. How `babel-js` Solves Both Boundaries Without Unsound Claims

### 2.1 Boundary A: Deterministic Recursive-Descent Frontend + Node.js Oracle
1. **Unambiguous Subset Grammar:** By restricting input to strict `let`/`const`, explicit type annotations on functions/records/arrays, mandatory parentheses/braces on control flow, and refusing `eval`/`with`/automatic-semicolon edge cases, `sources/src/frontend/` parses Typed JS deterministically without ambiguity.
2. **Type-Erasure Equivalence with Node.js:** Because `babel-js` strips TypeScript `: Type` annotations cleanly before invoking **Node.js `v22.23.0`** in Layer 3 differential verification, any mismatch between `babel-js`'s parser/typechecker/lowerer and ECMA-262's actual parser/evaluator is immediately exposed by `Node.js ↔ JS-MIR` differential runs!

### 2.2 Boundary B: Fully Parenthesized Canonical Emission + Identifier Hygiene + 4-Way Compilation
The classic bugs in unverified source-to-source emitters are:
1. **Operator precedence mis-parenthesization** (e.g., emitting `a | b == c` in C++/C# where `==` binds tighter than `|`);
2. **Identifier collisions with C++/C# keywords** (e.g., JS variable `class`, `namespace`, `checked`, `template`, `operator`, `ref`, `out`, `internal`) or mangling collisions (`foo_bar` vs `foo$bar`);
3. **Evaluation-order & undefined-behavior drift** (e.g., C++ unsequenced argument evaluation prior to C++17, signed integer overflow UB, `>>`/`<<` shift-by-32 UB, `double` `%` not existing in C++, `-0.0` formatting).

`babel-js` eliminates all three structurally in `emit_cpp.rs` and `emit_csharp.rs`:
- **Canonical Parenthesization & Helper Calls:** Every binary/ternary expression is emitted either through a sequence-point-safe runtime helper call (`js_bit_or(a, b)`, `js_shl(a, b)`, `js_fmod(a, b)`) or wrapped in explicit parentheses `((lhs) + (rhs))`, making precedence bugs syntactically impossible.
- **Sequenced Temporary Hoisting (ANF):** Effectful calls and mutations are sequenced into explicit `let` bindings before binary expressions so C++20 and C# 13 evaluate side effects in identical left-to-right ECMA-262 order.
- **`ids.rt` `PathIdOriginTable` Hygiene:** Every emitted C++ and C# identifier is prefixed/sanitized (`v_<name>_<id>` / `fn_<name>`) and registered in `PathIdOriginTable`, statically rejecting any FNV-1a/Murmur3 collision or reserved C++20/C# 13 keyword collision.
- **Live Compilation + Execution Gate:** Emitted C++20 is compiled with `clang++ -std=c++20 -O2 -Wall -Wextra -Werror` and emitted C# 13 is compiled with `dotnet build -c Release`, then executed and checked against `Node.js` and `JS-MIR` under Rattle's `IsCompiledFrom` + `NonVacuousProgress` relation!

---

## Related Documents

- [`02-core-ir-design.md`](02-core-ir-design.md) — `JS-MIR` to C++20 and C# 13 lowering table
- [`03-verification-strategy.md`](03-verification-strategy.md) — Z3 theorems (`Z3_T03`, `Z3_T11`) and mutants (`M06`, `M07`, `M11`)
- [`../wiki/sources/verified-source-to-source-latest.md`](../wiki/sources/verified-source-to-source-latest.md) — 2024–2026 verified lexer/parser/printer survey
