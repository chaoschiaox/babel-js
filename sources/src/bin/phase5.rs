#![forbid(unsafe_code)]
//! Phase 5 executable demonstration (`phase5`): End-to-End 4-Way Refinement, Rattle 7-Stage Suite & Full A/B Duels.

use std::path::PathBuf;
use std::process::ExitCode;

use verified_js_compiler::verify::run_phase5_full_verification;

fn main() -> ExitCode {
    println!("=== Phase 5: End-to-End 4-Way Refinement, Rattle 7-Stage Suite & A/B Duels ===");
    let root = PathBuf::from(env!("BABEL_JS_REPO_ROOT"));
    let samples = root.join("sources/samples");
    let work = root.join("build/generated");
    let receipt = root.join("build/reports/phase5-verification-receipt.json");

    match run_phase5_full_verification(&samples, &work, Some(&receipt)) {
        Ok(rep) => {
            println!("  Toolchains:");
            println!("    • Z3:     {}", rep.z3_version);
            println!("    • C++20:  {}", rep.cpp_compiler_version);
            println!("    • .NET:   {}", rep.dotnet_version);
            println!("    • Node:   {}", rep.node_version);
            println!(
                "\n  [1] 4-Way Corpus Refinement (Node.js <-> JS-MIR x4 <-> Clang++ <-> .NET 9):"
            );
            for c in &rep.corpus_results {
                println!(
                    "    ✓ {:<28} return={:<10} trace={} seeds={}/4 gc={} node={} cpp={} cs={} nvp={}",
                    c.sample,
                    c.return_val,
                    c.trace_lines,
                    c.mir_seeds_matched,
                    c.gc_collections_verified,
                    c.node_matched,
                    c.cpp_native_matched,
                    c.csharp_matched,
                    c.non_vacuous_progress
                );
            }
            println!(
                "\n  [2] Z3 SMT Proof Suite: {}/{} UNSAT ({} MIR functions TV-validated)",
                rep.z3_theorems.iter().filter(|t| t.proved).count(),
                rep.z3_theorems.len(),
                rep.z3_opt_functions_validated
            );
            println!(
                "  [3] Rattle Guards: ids.rt={} | .verdict.axioms={} | recheck={} | neg/trap={}/6 | fuzz={}/{}",
                rep.ids_collision_suite_passed,
                rep.axiom_audit_passed,
                rep.independent_recheck_passed,
                rep.negative_and_trap_tests_passed,
                rep.fuzz_summary.matched_count,
                rep.fuzz_summary.programs_generated
            );
            println!(
                "  [4] Adversarial Mutants: {}/{} caught",
                rep.mutants.iter().filter(|m| m.caught).count(),
                rep.mutants.len()
            );
            println!("  [5] Dual-Team A/B Verification Duels (Phase 0..5):");
            for d in &rep.ab_duels {
                println!(
                    "    ✓ {} -> Team A TP: {}/{} | Team B FN Caught: {}/{} | passed={}",
                    d.phase_name,
                    d.team_a_true_positives_proved,
                    d.team_a_total,
                    d.team_b_false_negatives_caught,
                    d.team_b_total,
                    d.duel_passed
                );
            }
            println!(
                "\n  Receipt: {} (SHA-256: {})",
                receipt.display(),
                rep.receipt_sha256
            );
            println!(
                "  Elapsed: {:.2}s | ALL PASSED: {}",
                rep.total_elapsed_s, rep.all_passed
            );
            if rep.all_passed {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            }
        }
        Err(e) => {
            eprintln!("Phase 5 verification failed: {e}");
            ExitCode::FAILURE
        }
    }
}
