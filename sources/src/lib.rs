#![forbid(unsafe_code)]
//! `verified_js_compiler` (`babel-js`) library root.
//!
//! Exports all six compiler and formal-verification phases:
//! - `phase0`: Minimal Core IR, bottom-up constant folding, and backward-liveness pure DCE
//! - `frontend`: Typed JavaScript lexer, recursive-descent parser, and static type/subset checker
//! - `ir`: Structured `JS-MIR`, closure conversion, monotonic `BlockId` heap, mark-sweep GC + isomorphism verifier, and seeded `SplitMix64` reference interpreter
//! - `opt`: Verified `JS-MIR` optimizer (`const_fold`, `algebraic_simplify`, `inline_small`, `dce`) with Z3 translation-validation gate & baseline fallback
//! - `backend`: Freestanding C++20 (`clang++` native) and C# 13 (`.NET 9`) emitters + Node.js runner
//! - `verify`: Live Z3 `5.5.0` theorems (`Z3_T01`–`Z3_T12`), 12 adversarial mutants (`M01`–`M12`), Rattle `ids.rt` / `.verdict.axioms` / `recheck` guards, and A/B Team True-Positive vs. False-Negative duel engine

pub mod backend;
pub mod frontend;
pub mod ir;
pub mod opt;
pub mod phase0;
pub mod verify;
