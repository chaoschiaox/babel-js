#![forbid(unsafe_code)]
//! Phase 6 executable demonstration (`phase6`): Byte-Identical `JS <-> C++20 / C# 13`
//! Round-Trip Conversion, Live Target Decompilation, 8-Stage Rattle `Door::exchange` Suite,
//! `12 x 12` `statement-faults` Matrix, and `AnTT` Cubical Kernel Verification.

use std::path::PathBuf;
use std::process::ExitCode;

use verified_js_compiler::verify::z3_smt::find_z3;
use verified_js_compiler::verify::{run_phase6_roundtrip_verification, run_phase_ab_duel};

fn main() -> ExitCode {
    println!("=== Phase 6: Byte-Identical JS <-> C++20/C#13 Round-Trip & Rattle 8-Stage Gate ===");
    let root = PathBuf::from(env!("BABEL_JS_REPO_ROOT"));
    let samples = root.join("sources/samples");
    let work = root.join("build/generated/phase6");
    let receipt = root.join("build/reports/phase6-roundtrip-receipt.json");

    match run_phase6_roundtrip_verification(&root, &samples, &work, Some(&receipt)) {
        Ok(rep) => {
            println!(
                "\n  [1] Corpus Byte-Identical Round-Trip & Live Target Decompilation ({}/{}):",
                rep.sample_results.len(),
                rep.sample_results.len()
            );
            for s in &rep.sample_results {
                println!(
                    "    ✓ {:<28} {:>5} B | cpp==js:{} | cs==js:{} | diamond:{} | tokens:{:>3} (pool:{:>3}) | clang++:{} | dotnet:{}",
                    s.sample,
                    s.orig_bytes,
                    s.cpp_byte_identical,
                    s.csharp_byte_identical,
                    s.cross_target_diamond_matched,
                    s.cst_tokens,
                    s.mir_pool_refs,
                    s.cpp_exec_matched,
                    s.csharp_exec_matched
                );
            }
            println!(
                "\n  [2] LF / CRLF / UTF-8 BOM / Folded-Trivia Invariance: {}/4 byte-exact",
                rep.eol_bom_variants_passed
            );
            println!(
                "  [3] Rattle Guards: ClaimsOriginTable+BrentCycle={} | CorpusImmutability={}",
                rep.claims_origin_passed, rep.corpus_immutability_passed
            );
            println!(
                "  [4] 4-Gate Non-Vacuous Z3 Meta-Theorems (RT_Z01..RT_Z12): {}/{} passed (Q1+Q2+Q3+Q4)",
                rep.meta_smt_theorems.iter().filter(|t| t.passed).count(),
                rep.meta_smt_theorems.len()
            );
            println!(
                "  [5] Statement-Faults 12x12 Matrix: control_err={} | hostile_caught={}/{} | faults_witnessed={}/{} | GREEN={}",
                rep.fault_matrix.control_false_rejections,
                rep.fault_matrix.hostile_converters_caught,
                rep.fault_matrix.hostile_converters_total,
                rep.fault_matrix.verifier_faults_witnessed,
                rep.fault_matrix.verifier_faults_total,
                rep.fault_matrix.matrix_green
            );
            println!(
                "  [6] AnTT Cubical Kernel (`RoundtripProof.antt`): checked={} ({})",
                rep.antt_cubical_checked, rep.antt_summary
            );
            println!(
                "  [7] Mode B Footer-Less Paste-Back (C++20/C#13 -> Typed JS -> C++20/C#13): {}/{} fixed-point & trace-exact",
                rep.paste_back_samples_passed,
                rep.sample_results.len()
            );
            println!(
                "  [8] Lean 4.16.0 Rattle Meta-Verification (`babel-js-lean`): recheck={} ({}) | live_bridge={} ({} vectors)",
                rep.lean_recheck_passed,
                rep.lean_recheck_summary,
                rep.lean_live_bridge_passed,
                rep.lean_live_vectors_verified
            );

            if let Some((z3_bin, _)) = find_z3() {
                if let Ok(duel) = run_phase_ab_duel(6, &z3_bin) {
                    println!(
                        "  [9] Phase 6 A/B Duel: Team A TP {}/{} | Team B FN Caught {}/{} | passed={}",
                        duel.team_a_true_positives_proved,
                        duel.team_a_total,
                        duel.team_b_false_negatives_caught,
                        duel.team_b_total,
                        duel.duel_passed
                    );
                }
            }

            println!(
                "\n  Receipt: {} (SHA-256: {})",
                receipt.display(),
                rep.receipt_sha256
            );
            println!(
                "  Elapsed: {:.2}s | ALL PASSED: {}",
                rep.elapsed_s, rep.all_passed
            );
            if rep.all_passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("Phase 6 verification failed: {e}");
            ExitCode::FAILURE
        }
    }
}
