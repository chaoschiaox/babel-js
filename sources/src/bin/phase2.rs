#![forbid(unsafe_code)]
//! Phase 2 executable demonstration (`phase2`): Monotonic Heap, Arrays, Records & Verified GC + A/B Duel.

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use verified_js_compiler::frontend::{parse_program, typecheck_program};
use verified_js_compiler::ir::{interpret_mir, lower_to_mir, EvalConfig};
use verified_js_compiler::opt::optimize_with_z3_gate;
use verified_js_compiler::verify::run_phase_ab_duel;
use verified_js_compiler::verify::z3_smt::find_z3;

fn main() -> ExitCode {
    println!("=== Phase 2: Monotonic BlockId Heap, Bounds-Checked Arrays, Records & GC ===");
    let root = PathBuf::from(env!("BABEL_JS_REPO_ROOT"));
    let Some((z3_bin, _)) = find_z3() else {
        eprintln!("Z3 not found");
        return ExitCode::FAILURE;
    };

    for sample in ["05_arrays_binary_search.js", "06_records_geometry.js"] {
        let src = fs::read_to_string(root.join("sources/samples").join(sample)).unwrap();
        let parsed = parse_program(&src).expect("parse ok");
        typecheck_program(&parsed).expect("typecheck ok");
        let mir = lower_to_mir(&parsed).expect("lower ok");
        let (opt, _) = optimize_with_z3_gate(&mir, Some(&z3_bin));
        let snap = interpret_mir(
            &opt,
            EvalConfig {
                gc_stress_interval: 2,
                ..EvalConfig::default()
            },
        );
        assert!(snap.gc_isomorphism_verified);
        println!(
            "  ✓ {sample}: return={:?}, verified GC cycles={}, isomorphism={}",
            snap.return_val, snap.gc_collections, snap.gc_isomorphism_verified
        );
    }

    let duel = run_phase_ab_duel(2, &z3_bin).expect("duel ran");
    for line in &duel.ledger {
        println!("  {line}");
    }
    println!(
        "  ✓ Phase 2 A/B Duel: Team A TP {}/{} | Team B FN Caught {}/{} | PASSED: {}",
        duel.team_a_true_positives_proved,
        duel.team_a_total,
        duel.team_b_false_negatives_caught,
        duel.team_b_total,
        duel.duel_passed
    );
    if duel.duel_passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
