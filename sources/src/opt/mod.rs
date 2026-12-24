//! Verified `JS-MIR` optimization pipeline (`const_fold`, `algebraic_simplify`,
//! `inline_small`, backward-liveness `dce`) gated as untrusted Rattle-style "advice"
//! behind live Z3 SMT translation validation with automatic baseline fallback.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::Path;

use crate::ir::{
    js_to_int32, js_to_uint32, BinOp, MirExpr, MirFunction, MirProgram, MirStmt, UnOp,
};
use crate::verify::z3_smt::validate_function_opt_z3;

/// Per-function optimization and Z3 validation summary.
#[derive(Debug, Clone)]
pub struct FunctionOptRecord {
    /// Function name.
    pub name: String,
    /// Whether the optimizer changed the function's IR.
    pub ir_changed: bool,
    /// Whether Z3 SMT translation validation proved `UNSAT` equivalence.
    pub z3_validated: bool,
    /// Whether baseline fallback was triggered.
    pub fell_back_to_baseline: bool,
    /// Diagnostic detail.
    pub detail: String,
}

/// Whole-program optimization gate report.
#[derive(Debug, Clone)]
pub struct OptGateReport {
    /// Per-function records.
    pub functions: Vec<FunctionOptRecord>,
    /// Count of functions optimized and accepted by Z3 + `NeedsNoMore`.
    pub accepted_count: usize,
    /// Count of functions rolled back to baseline.
    pub fallback_count: usize,
}

/// Apply all four `JS-MIR` optimization passes without Z3 gating (used as the untrusted
/// candidate proposer before `optimize_with_z3_gate` validates each function).
pub fn propose_optimized_program(prog: &MirProgram) -> MirProgram {
    let inlined = inline_small_functions(prog);
    let folded = const_fold_program(&inlined);
    let alg = algebraic_simplify_program(&folded);
    let folded2 = const_fold_program(&alg);
    dce_program(&folded2)
}

/// Run the optimization pipeline as untrusted Rattle-style **advice**, validating every
/// modified function via Z3 SMT equivalence checking + `NeedsNoMore` host-axiom monotonicity,
/// and falling back per function to unoptimized baseline `JS-MIR` if not proved equivalent.
pub fn optimize_with_z3_gate(
    baseline: &MirProgram,
    z3_path: Option<&Path>,
) -> (MirProgram, OptGateReport) {
    let candidate = propose_optimized_program(baseline);
    let base_axioms: BTreeSet<String> = baseline.required_axioms.iter().cloned().collect();

    let cand_map: HashMap<String, &MirFunction> = candidate
        .functions
        .iter()
        .map(|f| (f.name.clone(), f))
        .collect();

    let mut accepted_prog = baseline.clone();
    let mut final_fns = Vec::with_capacity(baseline.functions.len());
    let mut records = Vec::with_capacity(baseline.functions.len());
    let mut accepted_count = 0usize;
    let mut fallback_count = 0usize;

    for (fn_idx, orig_fn) in baseline.functions.iter().enumerate() {
        let Some(&cand_fn) = cand_map.get(&orig_fn.name) else {
            final_fns.push(orig_fn.clone());
            fallback_count += 1;
            records.push(FunctionOptRecord {
                name: orig_fn.name.clone(),
                ir_changed: false,
                z3_validated: false,
                fell_back_to_baseline: true,
                detail: "Candidate missing function; kept baseline".to_string(),
            });
            continue;
        };

        let ir_changed = cand_fn != orig_fn;

        // Check Rattle `NeedsNoMore`: candidate must never introduce a Print/host axiom absent from baseline
        let orig_has_print = stmt_uses_print(&orig_fn.body);
        let cand_has_print = stmt_uses_print(&cand_fn.body);
        if cand_has_print && !orig_has_print && !base_axioms.contains("host.console.log") {
            final_fns.push(orig_fn.clone());
            fallback_count += 1;
            records.push(FunctionOptRecord {
                name: orig_fn.name.clone(),
                ir_changed,
                z3_validated: false,
                fell_back_to_baseline: true,
                detail: "NeedsNoMore violation: introduced undeclared host print; fell back"
                    .to_string(),
            });
            continue;
        }

        if !ir_changed {
            final_fns.push(orig_fn.clone());
            accepted_count += 1;
            records.push(FunctionOptRecord {
                name: orig_fn.name.clone(),
                ir_changed: false,
                z3_validated: true,
                fell_back_to_baseline: false,
                detail: "IR unchanged (reflexively equivalent)".to_string(),
            });
            continue;
        }

        match z3_path {
            Some(z3) => match validate_function_opt_z3(z3, &accepted_prog, orig_fn, cand_fn) {
                Ok(detail) => {
                    accepted_prog.functions[fn_idx] = cand_fn.clone();
                    final_fns.push(cand_fn.clone());
                    accepted_count += 1;
                    records.push(FunctionOptRecord {
                        name: orig_fn.name.clone(),
                        ir_changed: true,
                        z3_validated: true,
                        fell_back_to_baseline: false,
                        detail,
                    });
                }
                Err(reason) => {
                    final_fns.push(orig_fn.clone());
                    fallback_count += 1;
                    records.push(FunctionOptRecord {
                        name: orig_fn.name.clone(),
                        ir_changed: true,
                        z3_validated: false,
                        fell_back_to_baseline: true,
                        detail: format!("Z3 declined candidate ({reason}); fell back to baseline"),
                    });
                }
            },
            None => {
                // Fail-closed per `validated_advice_fallback_sound`: never accept unvalidated advice
                final_fns.push(orig_fn.clone());
                fallback_count += 1;
                records.push(FunctionOptRecord {
                    name: orig_fn.name.clone(),
                    ir_changed: true,
                    z3_validated: false,
                    fell_back_to_baseline: true,
                    detail: "Z3 binary unavailable; kept unoptimized baseline".to_string(),
                });
            }
        }
    }

    let mut final_axioms = Vec::new();
    if final_fns.iter().any(|f| stmt_uses_print(&f.body)) {
        final_axioms.push("host.console.log".to_string());
    }
    for ax in &baseline.required_axioms {
        if ax != "host.console.log" && !final_axioms.contains(ax) {
            final_axioms.push(ax.clone());
        }
    }

    let out_prog = MirProgram {
        records: baseline.records.clone(),
        functions: final_fns,
        required_axioms: final_axioms,
    };
    (
        out_prog,
        OptGateReport {
            functions: records,
            accepted_count,
            fallback_count,
        },
    )
}

fn stmt_uses_print(s: &MirStmt) -> bool {
    match s {
        MirStmt::Print { .. } => true,
        MirStmt::Seq(a, b) => stmt_uses_print(a) || stmt_uses_print(b),
        MirStmt::If { then_s, else_s, .. } => stmt_uses_print(then_s) || stmt_uses_print(else_s),
        MirStmt::While { step, body, .. } => {
            step.as_deref().is_some_and(stmt_uses_print) || stmt_uses_print(body)
        }
        _ => false,
    }
}

/// Check whether `expr` is strictly pure AND guaranteed never to trap (no calls, no array OOB).
pub fn is_pure_and_trap_free(expr: &MirExpr) -> bool {
    match expr {
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => true,
        MirExpr::Unary { expr: inner, .. } => is_pure_and_trap_free(inner),
        MirExpr::Binary { lhs, rhs, .. } => {
            is_pure_and_trap_free(lhs) && is_pure_and_trap_free(rhs)
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            is_pure_and_trap_free(cond)
                && is_pure_and_trap_free(then_e)
                && is_pure_and_trap_free(else_e)
        }
        MirExpr::StrLen { str_expr } => is_pure_and_trap_free(str_expr),
        MirExpr::ArrayLen { array } => is_pure_and_trap_free(array),
        // Calls, closures, allocations, and ArrayGet (which traps on OOB!) are NOT dropped as dead
        MirExpr::Call { .. }
        | MirExpr::MakeClosure { .. }
        | MirExpr::CallClosure { .. }
        | MirExpr::AllocArray { .. }
        | MirExpr::ArrayGet { .. }
        | MirExpr::AllocRecord { .. }
        | MirExpr::RecordGet { .. } => false,
    }
}

// ============================================================================
// Pass 1: Bottom-Up Constant Folding (IEEE-754 & ToInt32 Exact)
// ============================================================================

/// Fold constant subexpressions across an entire `MirProgram`.
pub fn const_fold_program(prog: &MirProgram) -> MirProgram {
    MirProgram {
        records: prog.records.clone(),
        functions: prog
            .functions
            .iter()
            .map(|f| MirFunction {
                name: f.name.clone(),
                params: f.params.clone(),
                ret_ty: f.ret_ty.clone(),
                body: const_fold_stmt(&f.body),
            })
            .collect(),
        required_axioms: prog.required_axioms.clone(),
    }
}

/// Fold constant subexpressions inside a `MirStmt`.
pub fn const_fold_stmt(stmt: &MirStmt) -> MirStmt {
    match stmt {
        MirStmt::Skip => MirStmt::Skip,
        MirStmt::Let { name, ty, init } => MirStmt::Let {
            name: name.clone(),
            ty: ty.clone(),
            init: const_fold_expr(init),
        },
        MirStmt::Assign { name, value } => MirStmt::Assign {
            name: name.clone(),
            value: const_fold_expr(value),
        },
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => MirStmt::ArraySet {
            array: const_fold_expr(array),
            index: const_fold_expr(index),
            value: const_fold_expr(value),
        },
        MirStmt::ArrayPush { array, value } => MirStmt::ArrayPush {
            array: const_fold_expr(array),
            value: const_fold_expr(value),
        },
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => MirStmt::RecordSet {
            record: const_fold_expr(record),
            record_name: record_name.clone(),
            field: field.clone(),
            value: const_fold_expr(value),
        },
        MirStmt::Print { expr, ty } => MirStmt::Print {
            expr: const_fold_expr(expr),
            ty: ty.clone(),
        },
        MirStmt::ExprStmt(e) => MirStmt::ExprStmt(const_fold_expr(e)),
        MirStmt::Seq(s1, s2) => {
            MirStmt::Seq(Box::new(const_fold_stmt(s1)), Box::new(const_fold_stmt(s2)))
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let fc = const_fold_expr(cond);
            match fc {
                MirExpr::BoolLit(true) => const_fold_stmt(then_s),
                MirExpr::BoolLit(false) => const_fold_stmt(else_s),
                other => MirStmt::If {
                    cond: other,
                    then_s: Box::new(const_fold_stmt(then_s)),
                    else_s: Box::new(const_fold_stmt(else_s)),
                },
            }
        }
        MirStmt::While { cond, step, body } => MirStmt::While {
            cond: const_fold_expr(cond),
            step: step.as_ref().map(|s| Box::new(const_fold_stmt(s))),
            body: Box::new(const_fold_stmt(body)),
        },
        MirStmt::Break => MirStmt::Break,
        MirStmt::Continue => MirStmt::Continue,
        MirStmt::Return(e) => MirStmt::Return(const_fold_expr(e)),
    }
}

/// Fold constant subexpressions inside a `MirExpr`.
pub fn const_fold_expr(expr: &MirExpr) -> MirExpr {
    match expr {
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => expr.clone(),
        MirExpr::Unary { op, expr: inner } => {
            let fi = const_fold_expr(inner);
            match (op, &fi) {
                (UnOp::Neg, MirExpr::NumLit(n)) => MirExpr::NumLit(-*n),
                (UnOp::Not, MirExpr::BoolLit(b)) => MirExpr::BoolLit(!*b),
                (UnOp::BitNot, MirExpr::NumLit(n)) => MirExpr::NumLit(f64::from(!js_to_int32(*n))),
                _ => MirExpr::Unary {
                    op: *op,
                    expr: Box::new(fi),
                },
            }
        }
        MirExpr::Binary { op, lhs, rhs } => {
            let fl = const_fold_expr(lhs);
            let fr = const_fold_expr(rhs);
            match (op, &fl, &fr) {
                (BinOp::Add, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::NumLit(a + b),
                (BinOp::Sub, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::NumLit(a - b),
                (BinOp::Mul, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::NumLit(a * b),
                (BinOp::Div, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::NumLit(a / b),
                (BinOp::Rem, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::NumLit(a % b),
                (BinOp::Eq, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a == b),
                (BinOp::Ne, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a != b),
                (BinOp::Eq, MirExpr::BoolLit(a), MirExpr::BoolLit(b)) => MirExpr::BoolLit(a == b),
                (BinOp::Ne, MirExpr::BoolLit(a), MirExpr::BoolLit(b)) => MirExpr::BoolLit(a != b),
                (BinOp::Eq, MirExpr::StrLit(a), MirExpr::StrLit(b)) => MirExpr::BoolLit(a == b),
                (BinOp::Ne, MirExpr::StrLit(a), MirExpr::StrLit(b)) => MirExpr::BoolLit(a != b),
                (BinOp::Lt, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a < b),
                (BinOp::Le, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a <= b),
                (BinOp::Gt, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a > b),
                (BinOp::Ge, MirExpr::NumLit(a), MirExpr::NumLit(b)) => MirExpr::BoolLit(a >= b),
                (BinOp::And, MirExpr::BoolLit(false), _) => MirExpr::BoolLit(false),
                (BinOp::And, MirExpr::BoolLit(true), _) => fr,
                (BinOp::Or, MirExpr::BoolLit(true), _) => MirExpr::BoolLit(true),
                (BinOp::Or, MirExpr::BoolLit(false), _) => fr,
                (BinOp::BitAnd, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    MirExpr::NumLit(f64::from(js_to_int32(*a) & js_to_int32(*b)))
                }
                (BinOp::BitOr, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    MirExpr::NumLit(f64::from(js_to_int32(*a) | js_to_int32(*b)))
                }
                (BinOp::BitXor, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    MirExpr::NumLit(f64::from(js_to_int32(*a) ^ js_to_int32(*b)))
                }
                (BinOp::Shl, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    let s = js_to_uint32(*b) & 31;
                    MirExpr::NumLit(f64::from(js_to_int32(*a).wrapping_shl(s)))
                }
                (BinOp::ShrSigned, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    let s = js_to_uint32(*b) & 31;
                    MirExpr::NumLit(f64::from(js_to_int32(*a).wrapping_shr(s)))
                }
                (BinOp::ShrUnsigned, MirExpr::NumLit(a), MirExpr::NumLit(b)) => {
                    let s = js_to_uint32(*b) & 31;
                    MirExpr::NumLit(f64::from(js_to_uint32(*a).wrapping_shr(s)))
                }
                (BinOp::StrConcat, MirExpr::StrLit(a), MirExpr::StrLit(b)) => {
                    MirExpr::StrLit(format!("{a}{b}"))
                }
                _ => MirExpr::Binary {
                    op: *op,
                    lhs: Box::new(fl),
                    rhs: Box::new(fr),
                },
            }
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            let fc = const_fold_expr(cond);
            match fc {
                MirExpr::BoolLit(true) => const_fold_expr(then_e),
                MirExpr::BoolLit(false) => const_fold_expr(else_e),
                other => MirExpr::Ternary {
                    cond: Box::new(other),
                    then_e: Box::new(const_fold_expr(then_e)),
                    else_e: Box::new(const_fold_expr(else_e)),
                },
            }
        }
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(const_fold_expr).collect(),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), const_fold_expr(v)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(const_fold_expr(closure)),
            args: args.iter().map(const_fold_expr).collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems.iter().map(const_fold_expr).collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(const_fold_expr(array)),
            index: Box::new(const_fold_expr(index)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(const_fold_expr(array)),
        },
        MirExpr::StrLen { str_expr } => {
            let fs = const_fold_expr(str_expr);
            if let MirExpr::StrLit(ref s) = fs {
                MirExpr::NumLit(s.encode_utf16().count() as f64)
            } else {
                MirExpr::StrLen {
                    str_expr: Box::new(fs),
                }
            }
        }
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), const_fold_expr(v)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(const_fold_expr(record)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
    }
}

// ============================================================================
// Pass 2: IEEE-754-Safe Algebraic Simplification
// ============================================================================

/// Apply Z3-verified IEEE-754-safe and boolean/bitwise algebraic identities.
///
/// Critically: `x + 0.0 -> x` is NOT applied because `-0.0 + +0.0 == +0.0` in IEEE-754!
/// Only `x + (-0.0) -> x` (and `(-0.0) + x -> x`) preserves both `-0.0` and `NaN`!
pub fn algebraic_simplify_program(prog: &MirProgram) -> MirProgram {
    MirProgram {
        records: prog.records.clone(),
        functions: prog
            .functions
            .iter()
            .map(|f| MirFunction {
                name: f.name.clone(),
                params: f.params.clone(),
                ret_ty: f.ret_ty.clone(),
                body: alg_stmt(&f.body),
            })
            .collect(),
        required_axioms: prog.required_axioms.clone(),
    }
}

fn is_neg_zero(e: &MirExpr) -> bool {
    matches!(e, MirExpr::NumLit(n) if *n == 0.0 && n.is_sign_negative())
}

fn alg_stmt(s: &MirStmt) -> MirStmt {
    match s {
        MirStmt::Skip => MirStmt::Skip,
        MirStmt::Let { name, ty, init } => MirStmt::Let {
            name: name.clone(),
            ty: ty.clone(),
            init: alg_expr(init),
        },
        MirStmt::Assign { name, value } => MirStmt::Assign {
            name: name.clone(),
            value: alg_expr(value),
        },
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => MirStmt::ArraySet {
            array: alg_expr(array),
            index: alg_expr(index),
            value: alg_expr(value),
        },
        MirStmt::ArrayPush { array, value } => MirStmt::ArrayPush {
            array: alg_expr(array),
            value: alg_expr(value),
        },
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => MirStmt::RecordSet {
            record: alg_expr(record),
            record_name: record_name.clone(),
            field: field.clone(),
            value: alg_expr(value),
        },
        MirStmt::Print { expr, ty } => MirStmt::Print {
            expr: alg_expr(expr),
            ty: ty.clone(),
        },
        MirStmt::ExprStmt(e) => MirStmt::ExprStmt(alg_expr(e)),
        MirStmt::Seq(a, b) => MirStmt::Seq(Box::new(alg_stmt(a)), Box::new(alg_stmt(b))),
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => MirStmt::If {
            cond: alg_expr(cond),
            then_s: Box::new(alg_stmt(then_s)),
            else_s: Box::new(alg_stmt(else_s)),
        },
        MirStmt::While { cond, step, body } => MirStmt::While {
            cond: alg_expr(cond),
            step: step.as_ref().map(|st| Box::new(alg_stmt(st))),
            body: Box::new(alg_stmt(body)),
        },
        MirStmt::Break => MirStmt::Break,
        MirStmt::Continue => MirStmt::Continue,
        MirStmt::Return(e) => MirStmt::Return(alg_expr(e)),
    }
}

fn alg_expr(e: &MirExpr) -> MirExpr {
    match e {
        MirExpr::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            let si = alg_expr(inner);
            if let MirExpr::Unary {
                op: UnOp::Not,
                expr: inner2,
            } = si
            {
                *inner2
            } else {
                MirExpr::Unary {
                    op: UnOp::Not,
                    expr: Box::new(si),
                }
            }
        }
        MirExpr::Unary { op, expr: inner } => MirExpr::Unary {
            op: *op,
            expr: Box::new(alg_expr(inner)),
        },
        MirExpr::Binary { op, lhs, rhs } => {
            let sl = alg_expr(lhs);
            let sr = alg_expr(rhs);
            match op {
                // IEEE-754 exact identity (`Z3_T02` UNSAT): x + (-0.0) == x even for x = -0.0 and x = NaN!
                BinOp::Add if is_neg_zero(&sr) => sl,
                BinOp::Add if is_neg_zero(&sl) => sr,
                // Boolean short-circuit right identities (since `sl` is statically typed `Bool`!)
                BinOp::And if sr == MirExpr::BoolLit(true) => sl,
                BinOp::Or if sr == MirExpr::BoolLit(false) => sl,
                // Idempotent `(e | 0) | 0 -> e | 0` (`JsMirRefinement.js_bitor_zero_idempotent`)
                BinOp::BitOr if matches!(sr, MirExpr::NumLit(n) if n == 0.0) => {
                    if matches!(
                        sl,
                        MirExpr::Binary {
                            op: BinOp::BitOr
                                | BinOp::BitAnd
                                | BinOp::BitXor
                                | BinOp::Shl
                                | BinOp::ShrSigned,
                            ..
                        }
                    ) {
                        sl
                    } else {
                        MirExpr::Binary {
                            op: *op,
                            lhs: Box::new(sl),
                            rhs: Box::new(sr),
                        }
                    }
                }
                _ => MirExpr::Binary {
                    op: *op,
                    lhs: Box::new(sl),
                    rhs: Box::new(sr),
                },
            }
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(alg_expr(cond)),
            then_e: Box::new(alg_expr(then_e)),
            else_e: Box::new(alg_expr(else_e)),
        },
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(alg_expr).collect(),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), alg_expr(v)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(alg_expr(closure)),
            args: args.iter().map(alg_expr).collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems.iter().map(alg_expr).collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(alg_expr(array)),
            index: Box::new(alg_expr(index)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(alg_expr(array)),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(alg_expr(str_expr)),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), alg_expr(v)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(alg_expr(record)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
        other => other.clone(),
    }
}

// ============================================================================
// Pass 3: Non-Recursive Pure Single-Expression Function Inlining
// ============================================================================

/// Inline small non-recursive functions whose body is `Return(pure_expr)` when all call-site
/// arguments are pure and each parameter is referenced at most once (or arguments are atomic).
pub fn inline_small_functions(prog: &MirProgram) -> MirProgram {
    let mut inlineable: HashMap<String, (Vec<String>, MirExpr)> = HashMap::new();
    for f in &prog.functions {
        if f.name == "main" || f.name.starts_with("closure_fn_") || f.name.starts_with("fnwrap_") {
            continue;
        }
        if let MirStmt::Return(ref ret_e) = f.body {
            if is_pure_and_trap_free(ret_e) && !expr_calls(&f.name, ret_e) {
                let pnames = f.params.iter().map(|(n, _)| n.clone()).collect();
                inlineable.insert(f.name.clone(), (pnames, ret_e.clone()));
            }
        }
    }

    if inlineable.is_empty() {
        return prog.clone();
    }

    MirProgram {
        records: prog.records.clone(),
        functions: prog
            .functions
            .iter()
            .map(|f| MirFunction {
                name: f.name.clone(),
                params: f.params.clone(),
                ret_ty: f.ret_ty.clone(),
                body: inline_in_stmt(&f.body, &inlineable),
            })
            .collect(),
        required_axioms: prog.required_axioms.clone(),
    }
}

fn expr_calls(target: &str, e: &MirExpr) -> bool {
    match e {
        MirExpr::Call { callee, args } => {
            callee == target || args.iter().any(|a| expr_calls(target, a))
        }
        MirExpr::Unary { expr: inner, .. } => expr_calls(target, inner),
        MirExpr::Binary { lhs, rhs, .. } => expr_calls(target, lhs) || expr_calls(target, rhs),
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => expr_calls(target, cond) || expr_calls(target, then_e) || expr_calls(target, else_e),
        MirExpr::MakeClosure {
            func_name,
            captures,
            ..
        } => func_name == target || captures.iter().any(|(_, c)| expr_calls(target, c)),
        MirExpr::CallClosure { closure, args, .. } => {
            expr_calls(target, closure) || args.iter().any(|a| expr_calls(target, a))
        }
        MirExpr::AllocArray { elems, .. } => elems.iter().any(|el| expr_calls(target, el)),
        MirExpr::ArrayGet { array, index, .. } => {
            expr_calls(target, array) || expr_calls(target, index)
        }
        MirExpr::ArrayLen { array } => expr_calls(target, array),
        MirExpr::StrLen { str_expr } => expr_calls(target, str_expr),
        MirExpr::AllocRecord { fields, .. } => fields.iter().any(|(_, v)| expr_calls(target, v)),
        MirExpr::RecordGet { record, .. } => expr_calls(target, record),
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => false,
    }
}

fn inline_in_stmt(s: &MirStmt, inlineable: &HashMap<String, (Vec<String>, MirExpr)>) -> MirStmt {
    match s {
        MirStmt::Skip => MirStmt::Skip,
        MirStmt::Let { name, ty, init } => MirStmt::Let {
            name: name.clone(),
            ty: ty.clone(),
            init: inline_in_expr(init, inlineable),
        },
        MirStmt::Assign { name, value } => MirStmt::Assign {
            name: name.clone(),
            value: inline_in_expr(value, inlineable),
        },
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => MirStmt::ArraySet {
            array: inline_in_expr(array, inlineable),
            index: inline_in_expr(index, inlineable),
            value: inline_in_expr(value, inlineable),
        },
        MirStmt::ArrayPush { array, value } => MirStmt::ArrayPush {
            array: inline_in_expr(array, inlineable),
            value: inline_in_expr(value, inlineable),
        },
        MirStmt::RecordSet {
            record,
            record_name,
            field,
            value,
        } => MirStmt::RecordSet {
            record: inline_in_expr(record, inlineable),
            record_name: record_name.clone(),
            field: field.clone(),
            value: inline_in_expr(value, inlineable),
        },
        MirStmt::Print { expr, ty } => MirStmt::Print {
            expr: inline_in_expr(expr, inlineable),
            ty: ty.clone(),
        },
        MirStmt::ExprStmt(e) => MirStmt::ExprStmt(inline_in_expr(e, inlineable)),
        MirStmt::Seq(a, b) => MirStmt::Seq(
            Box::new(inline_in_stmt(a, inlineable)),
            Box::new(inline_in_stmt(b, inlineable)),
        ),
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => MirStmt::If {
            cond: inline_in_expr(cond, inlineable),
            then_s: Box::new(inline_in_stmt(then_s, inlineable)),
            else_s: Box::new(inline_in_stmt(else_s, inlineable)),
        },
        MirStmt::While { cond, step, body } => MirStmt::While {
            cond: inline_in_expr(cond, inlineable),
            step: step
                .as_ref()
                .map(|st| Box::new(inline_in_stmt(st, inlineable))),
            body: Box::new(inline_in_stmt(body, inlineable)),
        },
        MirStmt::Break => MirStmt::Break,
        MirStmt::Continue => MirStmt::Continue,
        MirStmt::Return(e) => MirStmt::Return(inline_in_expr(e, inlineable)),
    }
}

fn inline_in_expr(e: &MirExpr, inlineable: &HashMap<String, (Vec<String>, MirExpr)>) -> MirExpr {
    match e {
        MirExpr::Call { callee, args } => {
            let new_args: Vec<MirExpr> =
                args.iter().map(|a| inline_in_expr(a, inlineable)).collect();
            if let Some((params, body_expr)) = inlineable.get(callee) {
                if params.len() == new_args.len() && new_args.iter().all(is_pure_and_trap_free) {
                    let subst: HashMap<String, MirExpr> =
                        params.iter().cloned().zip(new_args).collect();
                    return subst_vars(body_expr, &subst);
                }
            }
            MirExpr::Call {
                callee: callee.clone(),
                args: new_args,
            }
        }
        MirExpr::Unary { op, expr: inner } => MirExpr::Unary {
            op: *op,
            expr: Box::new(inline_in_expr(inner, inlineable)),
        },
        MirExpr::Binary { op, lhs, rhs } => MirExpr::Binary {
            op: *op,
            lhs: Box::new(inline_in_expr(lhs, inlineable)),
            rhs: Box::new(inline_in_expr(rhs, inlineable)),
        },
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(inline_in_expr(cond, inlineable)),
            then_e: Box::new(inline_in_expr(then_e, inlineable)),
            else_e: Box::new(inline_in_expr(else_e, inlineable)),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), inline_in_expr(v, inlineable)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(inline_in_expr(closure, inlineable)),
            args: args.iter().map(|a| inline_in_expr(a, inlineable)).collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems
                .iter()
                .map(|a| inline_in_expr(a, inlineable))
                .collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(inline_in_expr(array, inlineable)),
            index: Box::new(inline_in_expr(index, inlineable)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(inline_in_expr(array, inlineable)),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(inline_in_expr(str_expr, inlineable)),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), inline_in_expr(v, inlineable)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(inline_in_expr(record, inlineable)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
        MirExpr::NumLit(_)
        | MirExpr::BoolLit(_)
        | MirExpr::StrLit(_)
        | MirExpr::UnitLit
        | MirExpr::Var(_) => e.clone(),
    }
}

fn subst_vars(e: &MirExpr, subst: &HashMap<String, MirExpr>) -> MirExpr {
    match e {
        MirExpr::Var(name) => subst.get(name).cloned().unwrap_or_else(|| e.clone()),
        MirExpr::Unary { op, expr: inner } => MirExpr::Unary {
            op: *op,
            expr: Box::new(subst_vars(inner, subst)),
        },
        MirExpr::Binary { op, lhs, rhs } => MirExpr::Binary {
            op: *op,
            lhs: Box::new(subst_vars(lhs, subst)),
            rhs: Box::new(subst_vars(rhs, subst)),
        },
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => MirExpr::Ternary {
            cond: Box::new(subst_vars(cond, subst)),
            then_e: Box::new(subst_vars(then_e, subst)),
            else_e: Box::new(subst_vars(else_e, subst)),
        },
        MirExpr::Call { callee, args } => MirExpr::Call {
            callee: callee.clone(),
            args: args.iter().map(|a| subst_vars(a, subst)).collect(),
        },
        MirExpr::MakeClosure {
            func_name,
            env_record,
            captures,
            param_types,
            ret_type,
        } => MirExpr::MakeClosure {
            func_name: func_name.clone(),
            env_record: env_record.clone(),
            captures: captures
                .iter()
                .map(|(k, v)| (k.clone(), subst_vars(v, subst)))
                .collect(),
            param_types: param_types.clone(),
            ret_type: ret_type.clone(),
        },
        MirExpr::CallClosure {
            closure,
            args,
            ret_type,
        } => MirExpr::CallClosure {
            closure: Box::new(subst_vars(closure, subst)),
            args: args.iter().map(|a| subst_vars(a, subst)).collect(),
            ret_type: ret_type.clone(),
        },
        MirExpr::AllocArray { elem_ty, elems } => MirExpr::AllocArray {
            elem_ty: elem_ty.clone(),
            elems: elems.iter().map(|a| subst_vars(a, subst)).collect(),
        },
        MirExpr::ArrayGet {
            array,
            index,
            elem_ty,
        } => MirExpr::ArrayGet {
            array: Box::new(subst_vars(array, subst)),
            index: Box::new(subst_vars(index, subst)),
            elem_ty: elem_ty.clone(),
        },
        MirExpr::ArrayLen { array } => MirExpr::ArrayLen {
            array: Box::new(subst_vars(array, subst)),
        },
        MirExpr::StrLen { str_expr } => MirExpr::StrLen {
            str_expr: Box::new(subst_vars(str_expr, subst)),
        },
        MirExpr::AllocRecord {
            record_name,
            fields,
        } => MirExpr::AllocRecord {
            record_name: record_name.clone(),
            fields: fields
                .iter()
                .map(|(k, v)| (k.clone(), subst_vars(v, subst)))
                .collect(),
        },
        MirExpr::RecordGet {
            record,
            record_name,
            field,
            field_ty,
        } => MirExpr::RecordGet {
            record: Box::new(subst_vars(record, subst)),
            record_name: record_name.clone(),
            field: field.clone(),
            field_ty: field_ty.clone(),
        },
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {
            e.clone()
        }
    }
}

// ============================================================================
// Pass 4: Backward-Liveness Effect-Safe Dead Code Elimination
// ============================================================================

/// Eliminate dead pure `Let` and `Assign` statements across an entire `MirProgram`.
pub fn dce_program(prog: &MirProgram) -> MirProgram {
    let empty = HashSet::new();
    MirProgram {
        records: prog.records.clone(),
        functions: prog
            .functions
            .iter()
            .map(|f| {
                let pruned = clean_skips(&f.body);
                let (opt_body, _, _) = dce_stmt(&pruned, &empty, &empty, &empty, &empty);
                MirFunction {
                    name: f.name.clone(),
                    params: f.params.clone(),
                    ret_ty: f.ret_ty.clone(),
                    body: clean_skips(&opt_body),
                }
            })
            .collect(),
        required_axioms: prog.required_axioms.clone(),
    }
}

fn collect_expr_vars(e: &MirExpr, out: &mut HashSet<String>) {
    match e {
        MirExpr::Var(v) => {
            out.insert(v.clone());
        }
        MirExpr::Unary { expr: inner, .. } => collect_expr_vars(inner, out),
        MirExpr::Binary { lhs, rhs, .. } => {
            collect_expr_vars(lhs, out);
            collect_expr_vars(rhs, out);
        }
        MirExpr::Ternary {
            cond,
            then_e,
            else_e,
        } => {
            collect_expr_vars(cond, out);
            collect_expr_vars(then_e, out);
            collect_expr_vars(else_e, out);
        }
        MirExpr::Call { args, .. } => {
            for a in args {
                collect_expr_vars(a, out);
            }
        }
        MirExpr::MakeClosure { captures, .. } => {
            for (_, v) in captures {
                collect_expr_vars(v, out);
            }
        }
        MirExpr::CallClosure { closure, args, .. } => {
            collect_expr_vars(closure, out);
            for a in args {
                collect_expr_vars(a, out);
            }
        }
        MirExpr::AllocArray { elems, .. } => {
            for el in elems {
                collect_expr_vars(el, out);
            }
        }
        MirExpr::ArrayGet { array, index, .. } => {
            collect_expr_vars(array, out);
            collect_expr_vars(index, out);
        }
        MirExpr::ArrayLen { array } => collect_expr_vars(array, out),
        MirExpr::StrLen { str_expr } => collect_expr_vars(str_expr, out),
        MirExpr::AllocRecord { fields, .. } => {
            for (_, v) in fields {
                collect_expr_vars(v, out);
            }
        }
        MirExpr::RecordGet { record, .. } => collect_expr_vars(record, out),
        MirExpr::NumLit(_) | MirExpr::BoolLit(_) | MirExpr::StrLit(_) | MirExpr::UnitLit => {}
    }
}

fn dce_stmt(
    stmt: &MirStmt,
    live_after: &HashSet<String>,
    assigned_after: &HashSet<String>,
    break_live: &HashSet<String>,
    continue_live: &HashSet<String>,
) -> (MirStmt, HashSet<String>, HashSet<String>) {
    match stmt {
        MirStmt::Skip => (MirStmt::Skip, live_after.clone(), assigned_after.clone()),
        MirStmt::Let { name, ty, init } => {
            if !live_after.contains(name)
                && !assigned_after.contains(name)
                && is_pure_and_trap_free(init)
            {
                (MirStmt::Skip, live_after.clone(), assigned_after.clone())
            } else {
                let mut live = live_after.clone();
                live.remove(name);
                collect_expr_vars(init, &mut live);
                let mut next_assigned = assigned_after.clone();
                next_assigned.remove(name);
                (
                    MirStmt::Let {
                        name: name.clone(),
                        ty: ty.clone(),
                        init: init.clone(),
                    },
                    live,
                    next_assigned,
                )
            }
        }
        MirStmt::Assign { name, value } => {
            if !live_after.contains(name) && is_pure_and_trap_free(value) {
                (MirStmt::Skip, live_after.clone(), assigned_after.clone())
            } else {
                let mut live = live_after.clone();
                live.remove(name);
                collect_expr_vars(value, &mut live);
                let mut next_assigned = assigned_after.clone();
                next_assigned.insert(name.clone());
                (
                    MirStmt::Assign {
                        name: name.clone(),
                        value: value.clone(),
                    },
                    live,
                    next_assigned,
                )
            }
        }
        MirStmt::ArraySet {
            array,
            index,
            value,
        } => {
            let mut live = live_after.clone();
            collect_expr_vars(array, &mut live);
            collect_expr_vars(index, &mut live);
            collect_expr_vars(value, &mut live);
            (stmt.clone(), live, assigned_after.clone())
        }
        MirStmt::ArrayPush { array, value } => {
            let mut live = live_after.clone();
            collect_expr_vars(array, &mut live);
            collect_expr_vars(value, &mut live);
            (stmt.clone(), live, assigned_after.clone())
        }
        MirStmt::RecordSet { record, value, .. } => {
            let mut live = live_after.clone();
            collect_expr_vars(record, &mut live);
            collect_expr_vars(value, &mut live);
            (stmt.clone(), live, assigned_after.clone())
        }
        MirStmt::Print { expr, .. } => {
            let mut live = live_after.clone();
            collect_expr_vars(expr, &mut live);
            (stmt.clone(), live, assigned_after.clone())
        }
        MirStmt::ExprStmt(e) => {
            if is_pure_and_trap_free(e) {
                (MirStmt::Skip, live_after.clone(), assigned_after.clone())
            } else {
                let mut live = live_after.clone();
                collect_expr_vars(e, &mut live);
                (stmt.clone(), live, assigned_after.clone())
            }
        }
        MirStmt::Seq(s1, s2) => {
            if stmt_definitely_exits(s1) {
                return dce_stmt(s1, live_after, assigned_after, break_live, continue_live);
            }
            let (s2_opt, live_mid, assigned_mid) =
                dce_stmt(s2, live_after, assigned_after, break_live, continue_live);
            let (s1_opt, live_before, assigned_before) =
                dce_stmt(s1, &live_mid, &assigned_mid, break_live, continue_live);
            (
                MirStmt::Seq(Box::new(s1_opt), Box::new(s2_opt)),
                live_before,
                assigned_before,
            )
        }
        MirStmt::If {
            cond,
            then_s,
            else_s,
        } => {
            let (t_opt, lt, at) = dce_stmt(
                then_s,
                live_after,
                assigned_after,
                break_live,
                continue_live,
            );
            let (e_opt, le, ae) = dce_stmt(
                else_s,
                live_after,
                assigned_after,
                break_live,
                continue_live,
            );
            let mut live: HashSet<String> = lt.union(&le).cloned().collect();
            collect_expr_vars(cond, &mut live);
            let assigned: HashSet<String> = at.union(&ae).cloned().collect();
            (
                MirStmt::If {
                    cond: cond.clone(),
                    then_s: Box::new(t_opt),
                    else_s: Box::new(e_opt),
                },
                live,
                assigned,
            )
        }
        MirStmt::While { cond, step, body } => {
            let mut loop_live = live_after.clone();
            let mut loop_assigned = assigned_after.clone();
            loop {
                let prev_len = loop_live.len() + loop_assigned.len();
                collect_expr_vars(cond, &mut loop_live);
                let (step_live, step_ass) = if let Some(st) = step {
                    let (_, sl, sa) =
                        dce_stmt(st, &loop_live, &loop_assigned, live_after, &loop_live);
                    (sl, sa)
                } else {
                    (loop_live.clone(), loop_assigned.clone())
                };
                let body_exit: HashSet<String> = step_live.union(&loop_live).cloned().collect();
                let body_ass_exit: HashSet<String> =
                    step_ass.union(&loop_assigned).cloned().collect();
                let (_, bl, ba) =
                    dce_stmt(body, &body_exit, &body_ass_exit, live_after, &step_live);
                loop_live.extend(bl);
                loop_live.extend(step_live);
                loop_assigned.extend(ba);
                loop_assigned.extend(step_ass);
                if loop_live.len() + loop_assigned.len() == prev_len {
                    break;
                }
            }
            let (step_opt, step_in, step_ass_in) = match step {
                Some(st) => {
                    let (so, sl, sa) =
                        dce_stmt(st, &loop_live, &loop_assigned, live_after, &loop_live);
                    (Some(Box::new(so)), sl, sa)
                }
                None => (None, loop_live.clone(), loop_assigned.clone()),
            };
            let body_exit: HashSet<String> = step_in.union(&loop_live).cloned().collect();
            let body_ass_exit: HashSet<String> =
                step_ass_in.union(&loop_assigned).cloned().collect();
            let (body_opt, _, body_ass) =
                dce_stmt(body, &body_exit, &body_ass_exit, live_after, &step_in);
            let mut total_assigned = loop_assigned;
            total_assigned.extend(body_ass);
            (
                MirStmt::While {
                    cond: cond.clone(),
                    step: step_opt,
                    body: Box::new(body_opt),
                },
                loop_live,
                total_assigned,
            )
        }
        MirStmt::Break => (MirStmt::Break, break_live.clone(), assigned_after.clone()),
        MirStmt::Continue => (
            MirStmt::Continue,
            continue_live.clone(),
            assigned_after.clone(),
        ),
        MirStmt::Return(e) => {
            let mut live = HashSet::new();
            collect_expr_vars(e, &mut live);
            (MirStmt::Return(e.clone()), live, HashSet::new())
        }
    }
}

fn stmt_definitely_exits(s: &MirStmt) -> bool {
    match s {
        MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => true,
        MirStmt::Seq(a, b) => stmt_definitely_exits(a) || stmt_definitely_exits(b),
        MirStmt::If { then_s, else_s, .. } => {
            stmt_definitely_exits(then_s) && stmt_definitely_exits(else_s)
        }
        _ => false,
    }
}

fn clean_skips(s: &MirStmt) -> MirStmt {
    fn collect_cleaned(stmt: &MirStmt, out: &mut Vec<MirStmt>) -> bool {
        match stmt {
            MirStmt::Skip => false,
            MirStmt::Seq(a, b) => {
                if collect_cleaned(a, out) {
                    true
                } else {
                    collect_cleaned(b, out)
                }
            }
            MirStmt::If {
                cond,
                then_s,
                else_s,
            } => {
                let ct = clean_skips(then_s);
                let ce = clean_skips(else_s);
                let exits = stmt_definitely_exits(&ct) && stmt_definitely_exits(&ce);
                out.push(MirStmt::If {
                    cond: cond.clone(),
                    then_s: Box::new(ct),
                    else_s: Box::new(ce),
                });
                exits
            }
            MirStmt::While { cond, step, body } => {
                let cleaned_step = step.as_ref().and_then(|st| {
                    let cs = clean_skips(st);
                    if cs == MirStmt::Skip {
                        None
                    } else {
                        Some(Box::new(cs))
                    }
                });
                out.push(MirStmt::While {
                    cond: cond.clone(),
                    step: cleaned_step,
                    body: Box::new(clean_skips(body)),
                });
                false
            }
            other => {
                let exits = stmt_definitely_exits(other);
                out.push(other.clone());
                exits
            }
        }
    }
    let mut flat = Vec::new();
    let _ = collect_cleaned(s, &mut flat);
    crate::ir::lower::seq_from_vec(flat)
}
