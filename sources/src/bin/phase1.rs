#![forbid(unsafe_code)]
//! Phase 1 executable demonstration (`phase1`): Typed JS Frontend, Closures, Recursion & Inlining + A/B Duel.

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use verified_js_compiler::frontend::{parse_program, typecheck_program};
use verified_js_compiler::ir::{interpret_mir, lower_to_mir, non_vacuous_progress, EvalConfig};
use verified_js_compiler::opt::optimize_with_z3_gate;
use verified_js_compiler::verify::run_phase_ab_duel;
use verified_js_compiler::verify::z3_smt::find_z3;

fn main() -> ExitCode {
    println!("=== Phase 1: Typed JS Frontend, Closures, Recursion & Inlining ===");
    let root = PathBuf::from(env!("BABEL_JS_REPO_ROOT"));
    let Some((z3_bin, _)) = find_z3() else {
        eprintln!("Z3 not found");
        return ExitCode::FAILURE;
    };

    for sample in ["03_closures_counter.js", "04_recursion_fib_gcd.js"] {
        let src = fs::read_to_string(root.join("sources/samples").join(sample)).unwrap();
        let parsed = parse_program(&src).expect("parse ok");
        typecheck_program(&parsed).expect("typecheck ok");
        let mir = lower_to_mir(&parsed).expect("lower ok");
        let (opt, gate) = optimize_with_z3_gate(&mir, Some(&z3_bin));
        let s_base = interpret_mir(&mir, EvalConfig::default());
        let s_opt = interpret_mir(&opt, EvalConfig::default());
        assert_eq!(s_base.return_val, s_opt.return_val);
        assert_eq!(s_base.stdout_lines, s_opt.stdout_lines);
        assert!(non_vacuous_progress(&s_opt));
        println!(
            "  ✓ {sample}: {} closed MIR fns ({} Z3-validated), return={:?}",
            opt.functions.len(),
            gate.accepted_count,
            s_opt.return_val
        );
    }

    let duel = run_phase_ab_duel(1, &z3_bin).expect("duel ran");
    for line in &duel.ledger {
        println!("  {line}");
    }
    println!(
        "  ✓ Phase 1 A/B Duel: Team A TP {}/{} | Team B FN Caught {}/{} | PASSED: {}",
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
