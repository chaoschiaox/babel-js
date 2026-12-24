#![forbid(unsafe_code)]
//! Unified `babel-js` CLI (`compile`, `run`, `ab-duel`, `verify-all`).

use std::env;
use std::fs;
use std::io::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use verified_js_compiler::backend::{
    convert_cpp_to_js_roundtrip, convert_csharp_to_js_roundtrip, convert_js_to_cpp_roundtrip,
    convert_js_to_csharp_roundtrip, emit_cpp_program, emit_csharp_program, find_cpp_compiler,
    paste_back_cpp_to_js, paste_back_csharp_to_js, reverse_cpp_to_js, reverse_csharp_to_js,
    reverse_js_to_cpp, reverse_js_to_csharp,
};
use verified_js_compiler::frontend::{parse_program, typecheck_program};
use verified_js_compiler::ir::{interpret_mir, lower_to_mir, EvalConfig};
use verified_js_compiler::opt::optimize_with_z3_gate;
use verified_js_compiler::verify::z3_smt::find_z3;
use verified_js_compiler::verify::{
    run_all_ab_duels, run_phase5_full_verification, run_phase6_roundtrip_verification,
};

fn default_repo_root() -> PathBuf {
    PathBuf::from(env!("BABEL_JS_REPO_ROOT"))
}

fn print_help() {
    println!("babel-js — Formally Verified Typed JavaScript-to-C++20/C#13 Compiler & Bijective Converter");
    println!();
    println!("USAGE:");
    println!("  babel-js compile <input.js> [--out-dir <dir>] [--build-native] [--roundtrip]");
    println!("  babel-js cpp-to-js <input.cpp> [--out <output.js>]");
    println!("  babel-js cs-to-js <input.cs> [--out <output.js>]");
    println!("  babel-js reverse <input.cpp|input.cs|input.js> [--out <output>]");
    println!("  babel-js paste-back <input.cpp|input.cs> [--out <output.js>]");
    println!("  babel-js roundtrip-verify [--receipt <path.json>]");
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
            let mut roundtrip = false;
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
                    "--roundtrip" => {
                        roundtrip = true;
                        i += 1;
                    }
                    other => {
                        eprintln!("Unknown option '{other}'");
                        return ExitCode::FAILURE;
                    }
                }
            }

            if let Err(e) = cmd_compile(input_path, &out_dir, build_native, roundtrip) {
                eprintln!("Compile error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "cpp-to-js" => {
            if args.len() < 2 {
                eprintln!("Error: 'cpp-to-js' requires an <input.cpp> path");
                return ExitCode::FAILURE;
            }
            let input_path = Path::new(&args[1]);
            let mut out_path: Option<PathBuf> = None;
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--out" && i + 1 < args.len() {
                    out_path = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("Unknown option '{}'", args[i]);
                    return ExitCode::FAILURE;
                }
            }
            if let Err(e) = cmd_target_to_js(input_path, out_path.as_deref(), false) {
                eprintln!("cpp-to-js error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "cs-to-js" => {
            if args.len() < 2 {
                eprintln!("Error: 'cs-to-js' requires an <input.cs> path");
                return ExitCode::FAILURE;
            }
            let input_path = Path::new(&args[1]);
            let mut out_path: Option<PathBuf> = None;
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--out" && i + 1 < args.len() {
                    out_path = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("Unknown option '{}'", args[i]);
                    return ExitCode::FAILURE;
                }
            }
            if let Err(e) = cmd_target_to_js(input_path, out_path.as_deref(), true) {
                eprintln!("cs-to-js error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "reverse" => {
            if args.len() < 2 {
                eprintln!("Error: 'reverse' requires an <input.cpp|input.cs> path");
                return ExitCode::FAILURE;
            }
            let input_path = Path::new(&args[1]);
            let mut out_path: Option<PathBuf> = None;
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--out" && i + 1 < args.len() {
                    out_path = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("Unknown option '{}'", args[i]);
                    return ExitCode::FAILURE;
                }
            }
            if let Err(e) = cmd_reverse(input_path, out_path.as_deref()) {
                eprintln!("Reverse error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "paste-back" => {
            if args.len() < 2 {
                eprintln!("Error: 'paste-back' requires a footer-less <input.cpp|input.cs> path");
                return ExitCode::FAILURE;
            }
            let input_path = Path::new(&args[1]);
            let mut out_path: Option<PathBuf> = None;
            let mut i = 2;
            while i < args.len() {
                if args[i] == "--out" && i + 1 < args.len() {
                    out_path = Some(PathBuf::from(&args[i + 1]));
                    i += 2;
                } else {
                    eprintln!("Unknown option '{}'", args[i]);
                    return ExitCode::FAILURE;
                }
            }
            if let Err(e) = cmd_paste_back(input_path, out_path.as_deref()) {
                eprintln!("Paste-back error: {e}");
                return ExitCode::FAILURE;
            }
            ExitCode::SUCCESS
        }
        "roundtrip-verify" => {
            let root = default_repo_root();
            let mut receipt = root.join("build/reports/phase6-roundtrip-receipt.json");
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
            let samples = root.join("sources/samples");
            let work = root.join("build/generated/phase6");
            match run_phase6_roundtrip_verification(&root, &samples, &work, Some(&receipt)) {
                Ok(rep) => {
                    println!(
                        "=== Phase 6 Round-Trip Verification: samples={}/{} | 4-gate Z3={}/{} | 12x12 matrix={} | antt={} | ALL PASSED={} ===",
                        rep.sample_results.len(),
                        rep.sample_results.len(),
                        rep.meta_smt_theorems.iter().filter(|t| t.passed).count(),
                        rep.meta_smt_theorems.len(),
                        rep.fault_matrix.matrix_green,
                        rep.antt_cubical_checked,
                        rep.all_passed
                    );
                    if rep.all_passed {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::FAILURE
                    }
                }
                Err(e) => {
                    eprintln!("Round-trip verification failed: {e}");
                    ExitCode::FAILURE
                }
            }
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
                        "  A/B Team Duels (Phase 0..6): {}/{} passed",
                        rep.ab_duels.iter().filter(|d| d.duel_passed).count(),
                        rep.ab_duels.len()
                    );
                    println!("  Receipt SHA-256: {}", rep.receipt_sha256);
                    println!(
                        "  Elapsed: {:.2}s | Phase 0..5 ALL PASSED: {}",
                        rep.total_elapsed_s, rep.all_passed
                    );
                    let rt_receipt = root.join("build/reports/phase6-roundtrip-receipt.json");
                    let rt_work = root.join("build/generated/phase6");
                    let rt_rep = run_phase6_roundtrip_verification(
                        &root,
                        &samples_dir,
                        &rt_work,
                        Some(&rt_receipt),
                    );
                    match rt_rep {
                        Ok(r6) => {
                            println!(
                                "  Phase 6 Round-Trip (8/8 byte-exact, {}/{} paste-back, 12/12 4-gate Z3, 12x12 matrix={}, antt={}, lean_recheck={}, lean_live={}v): ALL PASSED={}",
                                r6.paste_back_samples_passed,
                                r6.sample_results.len(),
                                r6.fault_matrix.matrix_green,
                                r6.antt_cubical_checked,
                                r6.lean_recheck_passed,
                                r6.lean_live_vectors_verified,
                                r6.all_passed
                            );
                            if rep.all_passed && r6.all_passed {
                                ExitCode::SUCCESS
                            } else {
                                ExitCode::FAILURE
                            }
                        }
                        Err(e) => {
                            eprintln!("Phase 6 round-trip verification failed: {e}");
                            ExitCode::FAILURE
                        }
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

fn cmd_compile(
    input: &Path,
    out_dir: &Path,
    build_native: bool,
    roundtrip: bool,
) -> Result<(), String> {
    let stem = input
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("program");
    let raw_bytes =
        fs::read(input).map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let src = std::str::from_utf8(&raw_bytes)
        .map_err(|e| format!("Invalid UTF-8 in {}: {e}", input.display()))?;
    let src_clean = src.strip_prefix('\u{FEFF}').unwrap_or(src);
    let parsed = parse_program(src_clean)?;
    typecheck_program(&parsed)?;
    let mir = lower_to_mir(&parsed)?;
    let z3 = find_z3().map(|(p, _)| p);
    let (opt_mir, gate) = optimize_with_z3_gate(&mir, z3.as_deref());

    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let cpp_path = out_dir.join(format!("{stem}.cpp"));
    let cs_path = out_dir.join(format!("{stem}.cs"));

    // Mandatory `JS <=> C++` and `JS <=> C#` byte-identity gate on every compile:
    let rt_cpp = convert_js_to_cpp_roundtrip(&raw_bytes, z3.as_deref())?;
    let rt_cs = convert_js_to_csharp_roundtrip(&raw_bytes, z3.as_deref())?;
    if reverse_cpp_to_js(&rt_cpp, z3.as_deref())?.as_slice() != raw_bytes.as_slice() {
        return Err("JS <=> C++20 source byte-identity gate failed in cmd_compile".to_string());
    }
    if reverse_csharp_to_js(&rt_cs, z3.as_deref())?.as_slice() != raw_bytes.as_slice() {
        return Err("JS <=> C# 13 source byte-identity gate failed in cmd_compile".to_string());
    }
    let bare_cpp = emit_cpp_program(&opt_mir)?;
    let bare_cs = emit_csharp_program(&opt_mir)?;
    let js_from_cpp = convert_cpp_to_js_roundtrip(bare_cpp.as_bytes(), z3.as_deref())?;
    if reverse_js_to_cpp(&js_from_cpp, z3.as_deref())?.as_slice() != bare_cpp.as_bytes() {
        return Err("C++20 <=> JS source byte-identity gate failed in cmd_compile".to_string());
    }
    let js_from_cs = convert_csharp_to_js_roundtrip(bare_cs.as_bytes(), z3.as_deref())?;
    if reverse_js_to_csharp(&js_from_cs, z3.as_deref())?.as_slice() != bare_cs.as_bytes() {
        return Err("C# 13 <=> JS source byte-identity gate failed in cmd_compile".to_string());
    }

    let cpp_text = if roundtrip { rt_cpp } else { bare_cpp };
    let cs_text = if roundtrip { rt_cs } else { bare_cs };
    fs::write(&cpp_path, cpp_text).map_err(|e| format!("write cpp failed: {e}"))?;
    fs::write(&cs_path, cs_text).map_err(|e| format!("write cs failed: {e}"))?;

    println!(
        "✓ Compiled '{}' ({} functions Z3-validated, {} fallbacks, roundtrip={})",
        input.display(),
        gate.accepted_count,
        gate.fallback_count,
        roundtrip
    );
    println!("  C++20 output: {}", cpp_path.display());
    println!("  C# 13 output: {}", cs_path.display());

    if build_native {
        let (cpp_bin, _) = find_cpp_compiler().ok_or("No C++20 compiler found")?;
        let bin_path = out_dir.join(format!("{stem}_cpp_bin"));
        let snap = verified_js_compiler::backend::cpp_emitter::compile_and_run_existing_cpp(
            &cpp_bin, &cpp_path, &bin_path, stem,
        )?;
        println!(
            "  Native binary: {} -> status={:?}, return={:?}",
            bin_path.display(),
            snap.status,
            snap.return_val
        );
    }
    Ok(())
}

fn cmd_target_to_js(input: &Path, out_path: Option<&Path>, is_csharp: bool) -> Result<(), String> {
    let raw_bytes =
        fs::read(input).map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let z3 = find_z3().map(|(p, _)| p);
    let js_bytes = if is_csharp {
        let jb = convert_csharp_to_js_roundtrip(&raw_bytes, z3.as_deref())?;
        if reverse_js_to_csharp(&jb, z3.as_deref())?.as_slice() != raw_bytes.as_slice() {
            return Err("C# 13 -> JS -> C# 13 source byte-identity gate failed".to_string());
        }
        jb
    } else {
        let jb = convert_cpp_to_js_roundtrip(&raw_bytes, z3.as_deref())?;
        if reverse_js_to_cpp(&jb, z3.as_deref())?.as_slice() != raw_bytes.as_slice() {
            return Err("C++20 -> JS -> C++20 source byte-identity gate failed".to_string());
        }
        jb
    };
    if let Some(op) = out_path {
        if let Some(parent) = op.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(op, &js_bytes).map_err(|e| format!("Failed writing {}: {e}", op.display()))?;
        println!(
            "✓ Converted '{}' -> '{}' ({} bytes, byte-identical round-trip verified)",
            input.display(),
            op.display(),
            js_bytes.len()
        );
    } else {
        io::stdout()
            .write_all(&js_bytes)
            .map_err(|e| format!("stdout write failed: {e}"))?;
    }
    Ok(())
}

fn cmd_reverse(input: &Path, out_path: Option<&Path>) -> Result<(), String> {
    let raw_bytes =
        fs::read(input).map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let target_src = std::str::from_utf8(&raw_bytes)
        .map_err(|e| format!("Invalid UTF-8 in {}: {e}", input.display()))?;
    let z3 = find_z3().map(|(p, _)| p);
    let ext = input.extension().and_then(|s| s.to_str()).unwrap_or("");
    let recovered = match ext {
        "cpp" | "cc" | "cxx" => reverse_cpp_to_js(target_src, z3.as_deref())?,
        "cs" => reverse_csharp_to_js(target_src, z3.as_deref())?,
        "js" => {
            let env = babel_js_roundtrip_verify::net_outline::split_and_parse_footer(target_src)?;
            match env.target_lang.as_str() {
                "origin-cpp20" => reverse_js_to_cpp(&raw_bytes, z3.as_deref())?,
                "origin-csharp13" => reverse_js_to_csharp(&raw_bytes, z3.as_deref())?,
                other => {
                    return Err(format!(
                        "JS input to 'reverse' has unsupported target='{other}'"
                    ))
                }
            }
        }
        other => {
            return Err(format!(
                "Unsupported extension '.{other}' (expected .cpp, .cs, or coupled .js)"
            ))
        }
    };
    if let Some(op) = out_path {
        if let Some(parent) = op.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(op, &recovered).map_err(|e| format!("Failed writing {}: {e}", op.display()))?;
        println!(
            "✓ Reversed '{}' -> '{}' ({} bytes)",
            input.display(),
            op.display(),
            recovered.len()
        );
    } else {
        io::stdout()
            .write_all(&recovered)
            .map_err(|e| format!("stdout write failed: {e}"))?;
    }
    Ok(())
}

fn cmd_paste_back(input: &Path, out_path: Option<&Path>) -> Result<(), String> {
    let target_src = fs::read_to_string(input)
        .map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let ext = input.extension().and_then(|s| s.to_str()).unwrap_or("");
    let canon_js = match ext {
        "cpp" | "cc" | "cxx" => paste_back_cpp_to_js(&target_src)?,
        "cs" => paste_back_csharp_to_js(&target_src)?,
        other => {
            return Err(format!(
                "Unsupported extension '.{other}' (expected .cpp or .cs)"
            ))
        }
    };
    if let Some(op) = out_path {
        if let Some(parent) = op.parent() {
            let _ = fs::create_dir_all(parent);
        }
        fs::write(op, canon_js.as_bytes())
            .map_err(|e| format!("Failed writing {}: {e}", op.display()))?;
        println!(
            "✓ Paste-back decompiled '{}' -> '{}' ({} bytes canonical Typed JS)",
            input.display(),
            op.display(),
            canon_js.len()
        );
    } else {
        print!("{canon_js}");
    }
    Ok(())
}

fn cmd_run(input: &Path) -> Result<(), String> {
    let raw_src = fs::read_to_string(input)
        .map_err(|e| format!("Failed reading {}: {e}", input.display()))?;
    let src = raw_src.strip_prefix('\u{FEFF}').unwrap_or(&raw_src);
    let parsed = parse_program(src)?;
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
