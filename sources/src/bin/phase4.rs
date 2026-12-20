#![forbid(unsafe_code)]
//! Phase 4 executable demonstration (`phase4`): Freestanding C++20 Native & C# 13 (.NET 9) Codegen + Z3 TV Gate + A/B Duel.

use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

use verified_js_compiler::backend::{
    compile_and_run_cpp, compile_and_run_csharp, find_cpp_compiler, find_dotnet,
};
use verified_js_compiler::frontend::{parse_program, typecheck_program};
use verified_js_compiler::ir::{interpret_mir, lower_to_mir, rattle_refines, EvalConfig};
use verified_js_compiler::opt::optimize_with_z3_gate;
use verified_js_compiler::verify::run_phase_ab_duel;
use verified_js_compiler::verify::z3_smt::find_z3;

fn main() -> ExitCode {
    println!("=== Phase 4: Multi-Target C++20 Native & C# 13 Codegen + Z3 TV Gate ===");
    let root = PathBuf::from(env!("BABEL_JS_REPO_ROOT"));
    let work = root.join("build/generated/phase4_demo");
    let Some((z3_bin, _)) = find_z3() else {
        eprintln!("Z3 not found");
        return ExitCode::FAILURE;
    };
    let Some((cpp_bin, cpp_ver)) = find_cpp_compiler() else {
        eprintln!("C++ compiler not found");
        return ExitCode::FAILURE;
    };
    let Some((dotnet_bin, dotnet_ver)) = find_dotnet() else {
        eprintln!("dotnet not found");
        return ExitCode::FAILURE;
    };
    println!("  Compilers: {cpp_ver} | .NET {dotnet_ver}");

    for sample in [
        "01_arithmetic_fold.js",
        "03_closures_counter.js",
        "05_arrays_binary_search.js",
    ] {
        let stem = sample.trim_end_matches(".js");
        let src = fs::read_to_string(root.join("sources/samples").join(sample)).unwrap();
        let parsed = parse_program(&src).unwrap();
        typecheck_program(&parsed).unwrap();
        let mir = lower_to_mir(&parsed).unwrap();
        let (opt, _) = optimize_with_z3_gate(&mir, Some(&z3_bin));
        let mir_snap = interpret_mir(&opt, EvalConfig::default());
        let (_, cpp_snap) = compile_and_run_cpp(&cpp_bin, &opt, &work, stem).unwrap();
        let (_, cs_snap) = compile_and_run_csharp(&dotnet_bin, &opt, &work, stem).unwrap();
        assert!(rattle_refines(&mir_snap, &cpp_snap));
        assert!(rattle_refines(&mir_snap, &cs_snap));
        println!(
            "  ✓ {sample}: JS-MIR == C++20 Native == C# 13 ({:?})",
            mir_snap.return_val
        );
    }

    let duel = run_phase_ab_duel(4, &z3_bin).expect("duel ran");
    for line in &duel.ledger {
        println!("  {line}");
    }
    println!(
        "  ✓ Phase 4 A/B Duel: Team A TP {}/{} | Team B FN Caught {}/{} | PASSED: {}",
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
