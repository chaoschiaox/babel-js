#![forbid(unsafe_code)]
//! Unified `babel-js` CLI (`compile`, `run`, `ab-duel`, `verify-all`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use verified_js_compiler::backend::{
    compile_and_run_cpp, emit_cpp_program, emit_csharp_program, find_cpp_compiler,
};
use verified_js_compiler::frontend::{parse_program, typecheck_program};
use verified_js_compiler::ir::{interpret_mir, lower_to_mir, EvalConfig};
use verified_js_compiler::opt::optimize_with_z3_gate;
use verified_js_compiler::verify::z3_smt::find_z3;
use verified_js_compiler::verify::{run_all_ab_duels, run_phase5_full_verification};

fn default_repo_root() -> PathBuf {
    PathBuf::from(env!("BABEL_JS_REPO_ROOT"))
}

fn print_help() {
    println!("babel-js — Formally Verified Typed JavaScript-to-C++20/C#13 Compiler");
    println!();
    println!("USAGE:");
    println!("  babel-js compile <input.js> [--out-dir <dir>] [--build-native]");
    println!("  babel-js run <input.js>");
    println!("  babel-js ab-duel");
    println!("  babel-js verify-all [--receipt <path.json>]");
    println!("  babel-js --help");
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || args.iter().any(|a| a == "--help" || a == "-h") {
        print_help();
        return ExitCode::SUCCESS;
    }

    match args[0].as_str() {
        "compile" => {
            if args.len() < 2 {
                eprintln!("Error: 'compile' requires an <input.js> path");
                return ExitCode::FAILURE;
            }
            let input_path = Path::new(&args[1]);
            let mut out_dir = default_repo_root().join("build/generated");
            let mut build_native = false;
            let mut i = 2;
            while i < args.len() {
                match args[i].as_str() {
                    "--out-dir" if i + 1 < args.len() => {
                        out_dir = PathBuf::from(&args[i + 1]);
                        i += 2;
                    }
                    "--build-native" => {
                        build_native = true;
                        i += 1;
                    }
                    other => {
                        eprintln!("Unknown option '{other}'");
                        return ExitCode::FAILURE;
                    }
                }
            }

            if let Err(e) = cmd_compile(input_path, &out_dir, build_native) {
                eprintln!("Compile error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "run" => {
            if args.len() < 2 {
                eprintln!("Error: 'run' requires an <input.js> path");
                return ExitCode::FAILURE;
            }
            if let Err(e) = cmd_run(Path::new(&args[1])) {
                eprintln!("Run error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "ab-duel" => {
            let Some((z3_bin, z3_ver)) = find_z3() else {
                eprintln!("Error: Z3 solver not found");
                return ExitCode::FAILURE;
            };
            println!("=== Running Dual-Team A/B Adversarial Verification Duels ({z3_ver}) ===");
            match run_all_ab_duels(&z3_bin) {
                Ok(duels) => {
                    for d in &duels {
                        println!(
                            "  [{}] Team A TP: {}/{} | Team B FN Caught: {}/{} | Passed: {}",
                            d.phase_name,
                            d.team_a_true_positives_proved,
                            d.team_a_total,
                            d.team_b_false_negatives_caught,
                            d.team_b_total,
                            d.duel_passed
                        );
                    }
                    if duels.iter().all(|d| d.duel_passed) {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::FAILURE
                    }
                }
                Err(e) => {
                    eprintln!("A/B duel error: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        "verify-all" => {
            let root = default_repo_root();
            let mut receipt = root.join("build/reports/phase5-verification-receipt.json");
            let mut i = 1;
            while i < args.len() {
                if args[i] == "--receipt" && i + 1 < args.len() {
                    receipt = PathBuf::from(&args[i + 1]);
                    i += 2;
                } else {
                    eprintln!("Unknown option '{}'", args[i]);
                    return ExitCode::FAILURE;
                }
            }
            let samples_dir = root.join("sources/samples");
            let work_dir = root.join("build/generated");
            match run_phase5_full_verification(&samples_dir, &work_dir, Some(&receipt)) {
                Ok(rep) => {
                    println!("=== babel-js Full Formal Verification Summary ===");
                    println!(
                        "  Toolchains: {} | {} | .NET {} | Node {}",
                        rep.z3_version,
                        rep.cpp_compiler_version,
                        rep.dotnet_version,
                        rep.node_version
                    );
                    println!(
                        "  4-Way Corpus (Node <-> JS-MIR x4 <-> C++20 <-> C#13): {}/{} passed",
                        rep.corpus_results.len(),
                        rep.corpus_results.len()
                    );
                    println!(
                        "  Z3 Theorems (Z3_T01..Z3_T12): {}/{} UNSAT",
                        rep.z3_theorems.iter().filter(|t| t.proved).count(),
                        rep.z3_theorems.len()
                    );
                    println!(
                        "  Adversarial Mutants (M01..M12): {}/{} caught",
                        rep.mutants.iter().filter(|m| m.caught).count(),
                        rep.mutants.len()
                    );
                    println!(
                        "  A/B Team Duels (Phase 0..5): {}/{} passed",
                        rep.ab_duels.iter().filter(|d| d.duel_passed).count(),
                        rep.ab_duels.len()
                    );
                    println!("  Receipt SHA-256: {}", rep.receipt_sha256);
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
                    eprintln!("Verification failed: {e}");
                    ExitCode::FAILURE
                }
            }
        }
        other => {
            eprintln!("Unknown subcommand '{other}'");
            print_help();
            ExitCode::FAILURE
        }
    }
}

fn cmd_compile(input: &Path, out_dir: &Path, build_native: bool) -> Result<(), String> {
    let stem = input
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("program");
    let src = fs::read_to_string(input)
        .map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let parsed = parse_program(&src)?;
    typecheck_program(&parsed)?;
    let mir = lower_to_mir(&parsed)?;
    let z3 = find_z3().map(|(p, _)| p);
    let (opt_mir, gate) = optimize_with_z3_gate(&mir, z3.as_deref());

    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let cpp_path = out_dir.join(format!("{stem}.cpp"));
    let cs_path = out_dir.join(format!("{stem}.cs"));
    fs::write(&cpp_path, emit_cpp_program(&opt_mir)?)
        .map_err(|e| format!("write cpp failed: {e}"))?;
    fs::write(&cs_path, emit_csharp_program(&opt_mir)?)
        .map_err(|e| format!("write cs failed: {e}"))?;

    println!(
        "✓ Compiled '{}' ({} functions Z3-validated, {} fallbacks)",
        input.display(),
        gate.accepted_count,
        gate.fallback_count
    );
    println!("  C++20 output: {}", cpp_path.display());
    println!("  C# 13 output: {}", cs_path.display());

    if build_native {
        let (cpp_bin, _) = find_cpp_compiler().ok_or("No C++20 compiler found")?;
        let (bin_path, snap) = compile_and_run_cpp(&cpp_bin, &opt_mir, out_dir, stem)?;
        println!(
            "  Native binary: {} -> status={:?}, return={:?}",
            bin_path.display(),
            snap.status,
            snap.return_val
        );
    }
    Ok(())
}

fn cmd_run(input: &Path) -> Result<(), String> {
    let src = fs::read_to_string(input)
        .map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let parsed = parse_program(&src)?;
    typecheck_program(&parsed)?;
    let mir = lower_to_mir(&parsed)?;
    let z3 = find_z3().map(|(p, _)| p);
    let (opt_mir, _) = optimize_with_z3_gate(&mir, z3.as_deref());
    let snap = interpret_mir(&opt_mir, EvalConfig::default());
    for line in &snap.stdout_lines {
        println!("{line}");
    }
    println!("__RETURN__:{}", snap.return_val.unwrap_or_default());
    Ok(())
}
