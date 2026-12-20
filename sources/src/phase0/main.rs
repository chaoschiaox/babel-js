#![forbid(unsafe_code)]
//! Phase 0 executable demonstration & A/B Formal Verification Duel (`phase0`).

use std::process::ExitCode;

use verified_js_compiler::phase0::core_ir::{
    const_fold, dce, optimize_phase0, run_program, Expr, Stmt, Value,
};
use verified_js_compiler::verify::run_phase_ab_duel;
use verified_js_compiler::verify::z3_smt::find_z3;

fn main() -> ExitCode {
    println!("=== Phase 0: Minimal Verified Core IR + A/B Formal Verification Gate ===");

    let program = Stmt::Seq(
        Box::new(Stmt::Seq(
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign(
                    "x".to_string(),
                    Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0))),
                )),
                Box::new(Stmt::Assign(
                    "dead".to_string(),
                    Expr::Mul(Box::new(Expr::NumLit(999.0)), Box::new(Expr::NumLit(2.0))),
                )),
            )),
            Box::new(Stmt::Assign(
                "y".to_string(),
                Expr::Add(Box::new(Expr::NumLit(4.0)), Box::new(Expr::NumLit(5.0))),
            )),
        )),
        Box::new(Stmt::Ret(Expr::Add(
            Box::new(Expr::Var("x".to_string())),
            Box::new(Expr::Var("y".to_string())),
        ))),
    );

    let orig_res = run_program(&program).expect("Original program must succeed");
    let folded_res = run_program(&const_fold(&program)).expect("Folded program must succeed");
    let opt_res = run_program(&optimize_phase0(&program)).expect("Optimized program must succeed");
    assert_eq!(orig_res, Some(Value::Num(14.0)));
    assert_eq!(folded_res, orig_res);
    assert_eq!(opt_res, orig_res);

    let trapping = Stmt::Seq(
        Box::new(Stmt::Assign(
            "bad".to_string(),
            Expr::DivChecked(Box::new(Expr::NumLit(1.0)), Box::new(Expr::NumLit(0.0))),
        )),
        Box::new(Stmt::Ret(Expr::NumLit(0.0))),
    );
    assert!(run_program(&trapping).is_err());
    assert!(run_program(&dce(&trapping)).is_err());

    println!("  ✓ Core IR evaluation & optimization parity: {opt_res:?}");

    let Some((z3_bin, _)) = find_z3() else {
        eprintln!("Z3 binary required for Phase 0 A/B duel");
        return ExitCode::FAILURE;
    };
    match run_phase_ab_duel(0, &z3_bin) {
        Ok(duel) => {
            for line in &duel.ledger {
                println!("  {line}");
            }
            println!(
                "  ✓ Phase 0 A/B Duel: Team A TP {}/{} | Team B FN Caught {}/{} | PASSED: {}",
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
        Err(e) => {
            eprintln!("Phase 0 A/B duel failed: {e}");
            ExitCode::FAILURE
        }
    }
}
